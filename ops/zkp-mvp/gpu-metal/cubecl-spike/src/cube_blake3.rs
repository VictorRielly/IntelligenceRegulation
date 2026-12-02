//! BLAKE3 column leaves in CubeCL: a transcription of hashline's two-pass Metal
//! leaf hash (`k_hash_chunk` + `k_hash_merge`, HL_A28_HASH, its default). Column
//! j is the little-endian bytes of enc[0*nn + j], enc[1*nn + j], ...,
//! enc[(rows-1)*nn + j] (zkp-core `pcs::hash_columns`). Unkeyed form only.
//!
//! Pass 1: one unit per (column, 1024-byte chunk): the chunk's chaining value
//! (a one-chunk column compresses its last block with ROOT and writes the leaf).
//! Pass 2: one unit per column of more than one chunk: the reference
//! chaining-value stack over the stored values, the last parent with ROOT.

use cubecl::prelude::*;

const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;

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

/// The 16 message words of block `blk` of chunk `chunk` of column j.
#[cube]
fn b3_load_block(enc: &[u64], rows: u32, nn: u32, j: u32, chunk: u32, blk: u32, w: &mut Array<u32>) {
    let e0 = chunk * 128u32 + blk * 8u32;
    #[unroll]
    for t in 0..8usize {
        let e = e0 + u32::cast_from(t);
        let mut v = 0u64;
        if e < rows {
            v = enc[usize::cast_from(e * nn + j)];
        }
        w[2 * t] = u32::cast_from(v & 0xFFFF_FFFFu64);
        w[2 * t + 1] = u32::cast_from(v >> 32u64);
    }
}

#[cube(launch_unchecked)]
pub fn k_b3_chunk(enc: &[u64], cvs: &mut [u32], leaves: &mut [u32], rows: u32, nn: u32) {
    let j = ABSOLUTE_POS_X;
    let c = ABSOLUTE_POS_Y;
    let total = rows * 8u32;
    let n_chunks = (total + 1023u32) / 1024u32;
    if j < nn && c < n_chunks {
        let mut chunk_bytes = total - c * 1024u32;
        if chunk_bytes > 1024u32 {
            chunk_bytes = 1024u32;
        }
        let n_blocks = (chunk_bytes + 63u32) / 64u32;
        let mut cv = Array::<u32>::new(8usize);
        let mut nxt = Array::<u32>::new(8usize);
        let mut block = Array::<u32>::new(16usize);
        #[unroll]
        for i in 0..8usize {
            cv[i] = b3_iv(i);
        }
        let mut blk = 0u32;
        while blk < n_blocks {
            b3_load_block(enc, rows, nn, j, c, blk, &mut block);
            let last = blk + 1u32 == n_blocks;
            let mut len = 64u32;
            let mut fl = 0u32;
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
            #[unroll]
            for i in 0..8usize {
                leaves[usize::cast_from(j * 8u32) + i] = cv[i];
            }
        } else {
            #[unroll]
            for i in 0..8usize {
                cvs[usize::cast_from((c * nn + j) * 8u32) + i] = cv[i];
            }
        }
    }
}

#[cube(launch_unchecked)]
pub fn k_b3_merge(cvs: &[u32], leaves: &mut [u32], rows: u32, nn: u32) {
    let j = ABSOLUTE_POS_X;
    let n_chunks = (rows * 8u32 + 1023u32) / 1024u32;
    if j < nn && n_chunks > 1u32 {
        let mut kw = Array::<u32>::new(8usize);
        #[unroll]
        for i in 0..8usize {
            kw[i] = b3_iv(i);
        }
        let mut stack = Array::<u32>::new(320usize);
        let mut sp = 0u32;
        let mut cv = Array::<u32>::new(8usize);
        let mut nxt = Array::<u32>::new(8usize);
        let mut pb = Array::<u32>::new(16usize);
        let mut c = 0u32;
        while c + 1u32 < n_chunks {
            #[unroll]
            for i in 0..8usize {
                cv[i] = cvs[usize::cast_from((c * nn + j) * 8u32) + i];
            }
            let mut total_chunks = c + 1u32;
            while (total_chunks & 1u32) == 0u32 {
                sp -= 1u32;
                #[unroll]
                for i in 0..8usize {
                    pb[i] = stack[usize::cast_from(sp * 8u32) + i];
                    pb[8 + i] = cv[i];
                }
                b3_compress(&kw, &pb, 0u64, 64u32, PARENT, &mut nxt);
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
        #[unroll]
        for i in 0..8usize {
            right[i] = cvs[usize::cast_from(((n_chunks - 1u32) * nn + j) * 8u32) + i];
        }
        while sp > 0u32 {
            sp -= 1u32;
            #[unroll]
            for i in 0..8usize {
                pb[i] = stack[usize::cast_from(sp * 8u32) + i];
                pb[8 + i] = right[i];
            }
            let mut fl = 0u32;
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
        #[unroll]
        for i in 0..8usize {
            leaves[usize::cast_from(j * 8u32) + i] = right[i];
        }
    }
}

/// Enqueue the leaves of the rows x nn matrix `enc` into `leaves` (nn * 8 u32),
/// `cvs` holding n_chunks * nn * 8 u32 when a column has more than one chunk.
pub fn enqueue_leaves(client: &Client, enc: &cubecl::server::Handle, cvs: &cubecl::server::Handle, leaves: &cubecl::server::Handle, rows: u32, nn: u32) {
    let chunks = (rows * 8).div_ceil(1024);
    let tg = 64u32;
    unsafe {
        k_b3_chunk::launch_unchecked(
            client,
            CubeCount::Static(nn.div_ceil(tg), chunks, 1),
            CubeDim::new_1d(tg),
            BufferArg::from_raw_parts(enc.clone(), (rows * nn) as usize),
            BufferArg::from_raw_parts(cvs.clone(), (chunks.max(2) * nn * 8) as usize),
            BufferArg::from_raw_parts(leaves.clone(), (nn * 8) as usize),
            rows,
            nn,
        );
        if chunks > 1 {
            k_b3_merge::launch_unchecked(
                client,
                CubeCount::Static(nn.div_ceil(256), 1, 1),
                CubeDim::new_1d(256),
                BufferArg::from_raw_parts(cvs.clone(), (chunks * nn * 8) as usize),
                BufferArg::from_raw_parts(leaves.clone(), (nn * 8) as usize),
                rows,
                nn,
            );
        }
    }
}
