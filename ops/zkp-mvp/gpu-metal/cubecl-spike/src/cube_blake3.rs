//! BLAKE3 in CubeCL: a transcription of hashline's two-pass Metal column-leaf
//! hash (`k_hash_chunk` + `k_hash_merge`, HL_A28_HASH, its default), unkeyed or
//! KEYED (`keyed = 1`: the key as the IV and KEYED_HASH in every flag word, as
//! `blake3::Hasher::new_keyed` and hashline's `HashArgs.keyed`), plus the 64-byte
//! hash that salts a leaf (`salt_leaf_keyed`: leaf || salt) and joins two Merkle
//! nodes (`hash_pair_keyed`: left || right), each under its D19 profile key.
//!
//! Column j is the little-endian bytes of enc[0*nn + j], enc[1*nn + j], ...,
//! enc[(rows-1)*nn + j] (zkp-core `pcs::hash_columns_keyed`).
//!
//! Pass 1: one unit per (column, 1024-byte chunk): the chunk's chaining value
//! (a one-chunk column compresses its last block with ROOT and writes the leaf).
//! Pass 2: one unit per column of more than one chunk: the reference
//! chaining-value stack over the stored values, the last parent with ROOT.
//!
//! Hardening: `address_type = "dynamic"` on every kernel; every global index is
//! formed in `usize` ([`enc_off`], [`cv_off`], [`leaf_off`]); the chunk
//! arithmetic stays in u32 without overflow (rows per chunk, not bytes); zero
//! rows give the hash of the empty input, as the CPU does.

use cubecl::prelude::*;
use cubecl::server::Handle;

use crate::cube_ntt::{mul_checked, pick_address};

const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;
const KEYED_HASH: u32 = 16;

#[cube]
fn b3_iv(#[comptime] i: usize) -> u32 {
    let mut v = 0u32;
    if comptime![i == 0] { v = 0x6A09_E667u32; }
    if comptime![i == 1] { v = 0xBB67_AE85u32; }
    if comptime![i == 2] { v = 0x3C6E_F372u32; }
    if comptime![i == 3] { v = 0xA54F_F53Au32; }
    if comptime![i == 4] { v = 0x510E_527Fu32; }
    if comptime![i == 5] { v = 0x9B05_688Cu32; }
    if comptime![i == 6] { v = 0x1F83_D9ABu32; }
    if comptime![i == 7] { v = 0x5BE0_CD19u32; }
    v
}

#[cube]
fn rotr(x: u32, #[comptime] n: u32) -> u32 {
    (x >> n) | (x << comptime![32 - n])
}

#[cube]
fn b3_g(s: &mut Array<u32>, #[comptime] a: usize, #[comptime] b: usize, #[comptime] c: usize, #[comptime] d: usize, mx: u32, my: u32) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr(s[d] ^ s[a], 16u32);
    s[c] = s[c] + s[d];
    s[b] = rotr(s[b] ^ s[c], 12u32);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr(s[d] ^ s[a], 8u32);
    s[c] = s[c] + s[d];
    s[b] = rotr(s[b] ^ s[c], 7u32);
}

/// The compression function: out[i] = state[i] ^ state[i + 8], i < 8 (the
/// chaining value, and the first 32 bytes of a ROOT output with counter 0).
#[cube]
fn b3_compress(cv: &Array<u32>, m: &Array<u32>, counter: u64, block_len: u32, flags: u32, out: &mut Array<u32>) {
    let mut s = Array::<u32>::new(16usize);
    #[unroll]
    for i in 0..8usize {
        s[i] = cv[i];
        s[i + 8] = b3_iv(i);
    }
    s[12] = u32::cast_from(counter & 0xFFFF_FFFFu64);
    s[13] = u32::cast_from(counter >> 32u64);
    s[14] = block_len;
    s[15] = flags;
    // round 0
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[0usize], m[1usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[2usize], m[3usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[4usize], m[5usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[6usize], m[7usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[8usize], m[9usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[10usize], m[11usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[12usize], m[13usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[14usize], m[15usize]);
    // round 1
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[2usize], m[6usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[3usize], m[10usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[7usize], m[0usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[4usize], m[13usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[1usize], m[11usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[12usize], m[5usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[9usize], m[14usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[15usize], m[8usize]);
    // round 2
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[3usize], m[4usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[10usize], m[12usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[13usize], m[2usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[7usize], m[14usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[6usize], m[5usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[9usize], m[0usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[11usize], m[15usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[8usize], m[1usize]);
    // round 3
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[10usize], m[7usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[12usize], m[9usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[14usize], m[3usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[13usize], m[15usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[4usize], m[0usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[11usize], m[2usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[5usize], m[8usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[1usize], m[6usize]);
    // round 4
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[12usize], m[13usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[9usize], m[11usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[15usize], m[10usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[14usize], m[8usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[7usize], m[2usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[5usize], m[3usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[0usize], m[1usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[6usize], m[4usize]);
    // round 5
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[9usize], m[14usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[11usize], m[5usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[8usize], m[12usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[15usize], m[1usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[13usize], m[3usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[0usize], m[10usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[2usize], m[6usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[4usize], m[7usize]);
    // round 6
    b3_g(&mut s, 0usize, 4usize, 8usize, 12usize, m[11usize], m[15usize]);
    b3_g(&mut s, 1usize, 5usize, 9usize, 13usize, m[5usize], m[0usize]);
    b3_g(&mut s, 2usize, 6usize, 10usize, 14usize, m[1usize], m[9usize]);
    b3_g(&mut s, 3usize, 7usize, 11usize, 15usize, m[8usize], m[6usize]);
    b3_g(&mut s, 0usize, 5usize, 10usize, 15usize, m[14usize], m[10usize]);
    b3_g(&mut s, 1usize, 6usize, 11usize, 12usize, m[2usize], m[12usize]);
    b3_g(&mut s, 2usize, 7usize, 8usize, 13usize, m[3usize], m[4usize]);
    b3_g(&mut s, 3usize, 4usize, 9usize, 14usize, m[7usize], m[13usize]);
    #[unroll]
    for i in 0..8usize {
        out[i] = s[i] ^ s[i + 8];
    }
}

/// Address of element (row e, column j) of the rows x nn matrix: e * nn + j.
#[cube]
pub fn enc_off(e: u32, nn: u32, j: u32) -> usize {
    usize::cast_from(e) * usize::cast_from(nn) + usize::cast_from(j)
}

/// Address of word 0 of chunk c's chaining value of column j: (c * nn + j) * 8.
#[cube]
pub fn cv_off(c: u32, nn: u32, j: u32) -> usize {
    (usize::cast_from(c) * usize::cast_from(nn) + usize::cast_from(j)) * 8usize
}

/// Address of word 0 of digest j (8 words a digest).
#[cube]
pub fn leaf_off(j: u32) -> usize {
    usize::cast_from(j) * 8usize
}

/// The 8 key words: the profile key for a keyed hash, BLAKE3's IV otherwise.
#[cube]
fn b3_key_words(key: &[u32], kw: &mut Array<u32>, #[comptime] keyed: bool) {
    #[unroll]
    for i in 0..8usize {
        if comptime![keyed] {
            kw[i] = key[i];
        } else {
            kw[i] = b3_iv(i);
        }
    }
}

/// The flags every compression carries: KEYED_HASH under a key, else none.
#[cube]
fn b3_base_flags(#[comptime] keyed: bool) -> u32 {
    let mut f = 0u32;
    if comptime![keyed] {
        f |= KEYED_HASH;
    }
    f
}

/// The chunks of a column of `rows` words (128 words a 1024-byte chunk); a
/// column of zero rows is one empty chunk (BLAKE3 of the empty input).
#[cube]
fn b3_n_chunks(rows: u32) -> u32 {
    let mut n = rows / 128u32;
    if rows % 128u32 != 0u32 {
        n += 1u32;
    }
    if n == 0u32 {
        n = 1u32;
    }
    n
}

/// The 16 message words of block `blk` of chunk `chunk` of column j.
#[cube]
fn b3_load_block(enc: &[u64], rows: u32, nn: u32, j: u32, chunk: u32, blk: u32, w: &mut Array<u32>) {
    let e0 = chunk * 128u32 + blk * 8u32;
    #[unroll]
    for t in 0..8usize {
        let e = e0 + u32::cast_from(t);
        let mut v = 0u64;
        if e < rows {
            v = enc[enc_off(e, nn, j)];
        }
        w[2 * t] = u32::cast_from(v & 0xFFFF_FFFFu64);
        w[2 * t + 1] = u32::cast_from(v >> 32u64);
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_b3_chunk(enc: &[u64], cvs: &mut [u32], leaves: &mut [u32], key: &[u32], rows: u32, nn: u32, #[comptime] keyed: bool) {
    let j = ABSOLUTE_POS_X;
    let c = ABSOLUTE_POS_Y;
    let n_chunks = b3_n_chunks(rows);
    if j < nn && c < n_chunks {
        // the words of this chunk (0 only for the empty column), then its bytes
        let mut rows_here = 0u32;
        if rows > c * 128u32 {
            rows_here = rows - c * 128u32;
        }
        if rows_here > 128u32 {
            rows_here = 128u32;
        }
        let chunk_bytes = rows_here * 8u32;
        let mut n_blocks = (chunk_bytes + 63u32) / 64u32;
        if n_blocks == 0u32 {
            n_blocks = 1u32;
        }
        let base = b3_base_flags(keyed);
        let mut kw = Array::<u32>::new(8usize);
        b3_key_words(key, &mut kw, keyed);
        let mut cv = Array::<u32>::new(8usize);
        let mut nxt = Array::<u32>::new(8usize);
        let mut block = Array::<u32>::new(16usize);
        #[unroll]
        for i in 0..8usize {
            cv[i] = kw[i];
        }
        let mut blk = 0u32;
        while blk < n_blocks {
            b3_load_block(enc, rows, nn, j, c, blk, &mut block);
            let last = blk + 1u32 == n_blocks;
            let mut len = 64u32;
            let mut fl = 0u32;
            fl |= base;
            if blk == 0u32 {
                fl |= CHUNK_START;
            }
            if last {
                len = chunk_bytes - blk * 64u32;
                fl |= CHUNK_END;
                if n_chunks == 1u32 {
                    fl |= ROOT;
                }
            }
            b3_compress(&cv, &block, u64::cast_from(c), len, fl, &mut nxt);
            #[unroll]
            for i in 0..8usize {
                cv[i] = nxt[i];
            }
            blk += 1u32;
        }
        if n_chunks == 1u32 {
            let o = leaf_off(j);
            #[unroll]
            for i in 0..8usize {
                leaves[o + i] = cv[i];
            }
        } else {
            let o = cv_off(c, nn, j);
            #[unroll]
            for i in 0..8usize {
                cvs[o + i] = cv[i];
            }
        }
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_b3_merge(cvs: &[u32], leaves: &mut [u32], key: &[u32], rows: u32, nn: u32, #[comptime] keyed: bool) {
    let j = ABSOLUTE_POS_X;
    let n_chunks = b3_n_chunks(rows);
    if j < nn && n_chunks > 1u32 {
        let base = b3_base_flags(keyed);
        let mut kw = Array::<u32>::new(8usize);
        b3_key_words(key, &mut kw, keyed);
        let mut stack = Array::<u32>::new(320usize);
        let mut sp = 0u32;
        let mut cv = Array::<u32>::new(8usize);
        let mut nxt = Array::<u32>::new(8usize);
        let mut pb = Array::<u32>::new(16usize);
        let mut c = 0u32;
        while c + 1u32 < n_chunks {
            let o = cv_off(c, nn, j);
            #[unroll]
            for i in 0..8usize {
                cv[i] = cvs[o + i];
            }
            let mut total_chunks = c + 1u32;
            while (total_chunks & 1u32) == 0u32 {
                sp -= 1u32;
                #[unroll]
                for i in 0..8usize {
                    pb[i] = stack[usize::cast_from(sp * 8u32) + i];
                    pb[8 + i] = cv[i];
                }
                let mut fl = 0u32;
                fl |= base;
                fl |= PARENT;
                b3_compress(&kw, &pb, 0u64, 64u32, fl, &mut nxt);
                #[unroll]
                for i in 0..8usize {
                    cv[i] = nxt[i];
                }
                total_chunks = total_chunks >> 1u32;
            }
            #[unroll]
            for i in 0..8usize {
                stack[usize::cast_from(sp * 8u32) + i] = cv[i];
            }
            sp += 1u32;
            c += 1u32;
        }
        let mut right = Array::<u32>::new(8usize);
        let o = cv_off(n_chunks - 1u32, nn, j);
        #[unroll]
        for i in 0..8usize {
            right[i] = cvs[o + i];
        }
        while sp > 0u32 {
            sp -= 1u32;
            #[unroll]
            for i in 0..8usize {
                pb[i] = stack[usize::cast_from(sp * 8u32) + i];
                pb[8 + i] = right[i];
            }
            let mut fl = 0u32;
            fl |= base;
            fl |= PARENT;
            if sp == 0u32 {
                fl |= ROOT;
            }
            b3_compress(&kw, &pb, 0u64, 64u32, fl, &mut nxt);
            #[unroll]
            for i in 0..8usize {
                right[i] = nxt[i];
            }
        }
        let o = leaf_off(j);
        #[unroll]
        for i in 0..8usize {
            leaves[o + i] = right[i];
        }
    }
}

/// out[i] = BLAKE3 (keyed or not) of the 64 bytes left_i || right_i: one block,
/// CHUNK_START | CHUNK_END | ROOT. `pairs` = true: left_i, right_i are digests 2i
/// and 2i + 1 of `a` (a Merkle level, `hash_pair_keyed`); false: digest i of `a`
/// and digest i of `b` (a leaf and its salt, `salt_leaf_keyed`).
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_b3_pair(a: &[u32], b: &[u32], out: &mut [u32], key: &[u32], n: u32, #[comptime] pairs: bool, #[comptime] keyed: bool) {
    let i = ABSOLUTE_POS_X;
    if i < n {
        let base = b3_base_flags(keyed);
        let mut kw = Array::<u32>::new(8usize);
        b3_key_words(key, &mut kw, keyed);
        let mut block = Array::<u32>::new(16usize);
        if comptime![pairs] {
            let o = usize::cast_from(i) * 16usize;
            #[unroll]
            for t in 0..16usize {
                block[t] = a[o + t];
            }
        } else {
            let o = leaf_off(i);
            #[unroll]
            for t in 0..8usize {
                block[t] = a[o + t];
                block[8 + t] = b[o + t];
            }
        }
        let mut fl = 0u32;
        fl |= base;
        fl |= CHUNK_START;
        fl |= CHUNK_END;
        fl |= ROOT;
        let mut h = Array::<u32>::new(8usize);
        b3_compress(&kw, &block, 0u64, 64u32, fl, &mut h);
        let o = leaf_off(i);
        #[unroll]
        for t in 0..8usize {
            out[o + t] = h[t];
        }
    }
}

/// A device key (8 little-endian words of a 32-byte BLAKE3 key).
pub fn key_handle(client: &Client, key: &[u8; 32]) -> Handle {
    client.create_from_slice(key)
}

/// The column leaves of the rows x nn matrix `enc` (`enc_len` >= rows * nn words)
/// into `leaves` (nn * 8 u32), unkeyed (`key` None) or keyed. `cvs` must hold
/// n_chunks * nn * 8 u32 when a column has more than one chunk (n_chunks =
/// ceil(rows / 128)). Every size checked; `addr` forced or picked from the
/// largest buffer. Returns the address width used.
#[allow(clippy::too_many_arguments)]
pub fn enqueue_leaves(
    client: &Client, enc: &Handle, enc_len: usize, cvs: Option<&Handle>, leaves: &Handle, key: Option<&Handle>, rows: u32, nn: u32,
    addr: Option<AddressType>,
) -> Result<AddressType, String> {
    if nn == 0 {
        return Err("leaves: zero columns".into());
    }
    let words = mul_checked(rows as usize, nn as usize, "leaves: rows x nn")?;
    if enc_len < words {
        return Err(format!("leaves: {enc_len} words for {rows} rows x {nn}"));
    }
    let chunks = (rows as usize).div_ceil(128).max(1);
    let chunks_u32 = u32::try_from(chunks).map_err(|_| format!("leaves: {chunks} chunks a column"))?;
    let leaves_len = mul_checked(nn as usize, 8, "leaves: nn x 8")?;
    let cvs_len = if chunks > 1 { mul_checked(mul_checked(chunks, nn as usize, "leaves: chunks x nn")?, 8, "leaves: cvs words")? } else { 0 };
    let cvs_h = match (chunks > 1, cvs) {
        (true, Some(h)) => h,
        (true, None) => return Err(format!("leaves: {chunks} chunks a column and no chaining-value buffer")),
        (false, _) => leaves,
    };
    let addr = pick_address(addr, enc_len.max(cvs_len).max(leaves_len))?;
    // a zero-row matrix: no word is read, but the argument needs a handle
    let enc_arg_len = enc_len.max(1);
    let keyed = key.is_some();
    let key_h = key.unwrap_or(leaves);
    let tg = 64u32;
    // SAFETY: the kernels read enc below rows x nn, write cvs below chunks x nn x 8
    // and leaves below nn x 8 (all checked above), and `addr` addresses them all
    unsafe {
        k_b3_chunk::launch_unchecked(
            client,
            CubeCount::Static(nn.div_ceil(tg), chunks_u32, 1),
            CubeDim::new_1d(tg),
            addr,
            BufferArg::from_raw_parts(enc.clone(), enc_arg_len),
            BufferArg::from_raw_parts(cvs_h.clone(), cvs_len.max(leaves_len)),
            BufferArg::from_raw_parts(leaves.clone(), leaves_len),
            BufferArg::from_raw_parts(key_h.clone(), 8),
            rows,
            nn,
            keyed,
        );
        if chunks > 1 {
            k_b3_merge::launch_unchecked(
                client,
                CubeCount::Static(nn.div_ceil(256), 1, 1),
                CubeDim::new_1d(256),
                addr,
                BufferArg::from_raw_parts(cvs_h.clone(), cvs_len),
                BufferArg::from_raw_parts(leaves.clone(), leaves_len),
                BufferArg::from_raw_parts(key_h.clone(), 8),
                rows,
                nn,
                keyed,
            );
        }
    }
    Ok(addr)
}

/// out[i] = hash(a_i || b_i) for i < n (salted leaves), or, with `b` None,
/// hash(a_{2i} || a_{2i+1}) (one Merkle level); keyed under `key` if given.
pub fn enqueue_pairs(client: &Client, a: &Handle, b: Option<&Handle>, out: &Handle, key: Option<&Handle>, n: u32) -> Result<(), String> {
    if n == 0 {
        return Ok(());
    }
    let pairs = b.is_none();
    let out_len = mul_checked(n as usize, 8, "pairs: out words")?;
    let a_len = if pairs { mul_checked(out_len, 2, "pairs: in words")? } else { out_len };
    let addr = pick_address(None, a_len)?;
    let keyed = key.is_some();
    let tg = 64u32;
    // SAFETY: reads a below a_len (and b below out_len), writes out below out_len
    unsafe {
        k_b3_pair::launch_unchecked(
            client,
            CubeCount::Static(n.div_ceil(tg), 1, 1),
            CubeDim::new_1d(tg),
            addr,
            BufferArg::from_raw_parts(a.clone(), a_len),
            BufferArg::from_raw_parts(b.unwrap_or(a).clone(), out_len),
            BufferArg::from_raw_parts(out.clone(), out_len),
            BufferArg::from_raw_parts(key.unwrap_or(out).clone(), 8),
            n,
            pairs,
            keyed,
        );
    }
    Ok(())
}

/// The salted Merkle root of a ZK commitment on the device: leaf_j' =
/// hash_leafkey(leaf_j || salt_j), then the tree of `MerkleTree::build_keyed`
/// under the node key. `leaves`: nn digests (nn a power of two).
pub fn salted_root(
    client: &Client, leaves: &Handle, salts: &Handle, nn: u32, leaf_key: Option<&Handle>, node_key: Option<&Handle>,
) -> Result<[u8; 32], String> {
    if nn == 0 || !nn.is_power_of_two() {
        return Err(format!("salted_root: {nn} leaves is not a power of two"));
    }
    let mut level = client.empty(mul_checked(nn as usize, 32, "salted_root: bytes")?);
    enqueue_pairs(client, leaves, Some(salts), &level, leaf_key, nn)?;
    let mut m = nn;
    while m > 1 {
        let next = client.empty((m as usize / 2) * 32);
        enqueue_pairs(client, &level, None, &next, node_key, m / 2)?;
        level = next;
        m /= 2;
    }
    let b = client.read_one_unchecked(level);
    let mut root = [0u8; 32];
    root.copy_from_slice(&b[..32]);
    Ok(root)
}
