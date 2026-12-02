//! The Goldilocks NTT in CubeCL: the same transform as zkp-core's `ntt.rs`
//! (bit-reversal, then radix-2 Cooley-Tukey stages len = 2, 4, ..., n with
//! w = tw[k * (max_n / len)]), organised as hashline's fused two-pass Metal NTT
//! (`k_ntt_head` / `k_ntt_tail` in `metal_kernels.metal`, A27 defaults):
//!
//!   HEAD: one cube per 2048-element tile of the bit-reversed working array:
//!         gather its inputs, run stages 1..min(log_n, 11) in shared memory
//!         (two stages per pass, radix 4 in registers; stages <= 6 multiply by
//!         powers of 2 with shifts, the others by the compact twiddle table).
//!   TAIL: stages 12..log_n, a cube holding 2048 / 2^(log_n - 11) consecutive
//!         columns of stride-2^11 groups, two stages per pass.
//!
//! Same twiddles, same butterflies, same order of stages: the words are the CPU's.
//!
//! ADDRESSING (hardening). Every kernel is `address_type = "dynamic"`: the host
//! picks the width of `usize` per launch, 32-bit while every buffer has at most
//! u32::MAX elements (`AddressType::from_len`), 64-bit above. Every index into a
//! global buffer is formed in `usize` by [`row_off`] / [`pad_off`]; only in-row
//! positions (< 2^log_n <= 2^31) and twiddle indices (< 2^max_log <= 2^31) stay in
//! u32. The host sizes are checked (`checked_mul`, explicit errors, no truncating
//! casts), and zero rows launch nothing.
//!
//! HEAD INPUT MODES: copy (a plain NTT), the zero-padded RS row, and the hiding
//! row of `MODE_ZK` (zkp-core `encode_buffer.rs` `initialize_row`, hashline's
//! `head_input` mode 2): coefficients minus the row's pads, the pads appended,
//! all times the coset powers.

use cubecl::prelude::*;
use cubecl::server::Handle;

use crate::cube_field::{gl_add, gl_mul, gl_mul_mulhi, gl_mul_pow2, gl_sub, rev_bits};
use zkp_core::field::Fp;
use zkp_core::ntt::NttTables;

pub const TILE_LOG: u32 = 11;
pub const TILE: u32 = 1 << TILE_LOG;

/// Head input mode: 0 = natural-order copy (a plain NTT), 1 = the zero-padded
/// RS row (`rs_encode`: coefficients below 2^log_src, zeros above), 2 = the
/// hiding row (`MODE_ZK`).
pub const MODE_COPY: u32 = 0;
pub const MODE_PLAIN: u32 = 1;
pub const MODE_ZK: u32 = 2;

/// The address of word 0 of row `r` of rows of 2^log words: `r << log`, formed
/// in `usize` (64-bit under `AddressType::U64`).
#[cube]
pub fn row_off(r: u32, log: u32) -> usize {
    usize::cast_from(r) << usize::cast_from(log)
}

/// The address of pad 0 of row `r` (rows of q pads): `r * q` in `usize`.
#[cube]
pub fn pad_off(r: u32, q: u32) -> usize {
    usize::cast_from(r) * usize::cast_from(q)
}

#[cube]
fn fmul(x: u64, w: u64, #[comptime] mulhi: bool) -> u64 {
    let mut r = 0u64;
    if comptime![mulhi] {
        r = gl_mul_mulhi(x, w);
    } else {
        r = gl_mul(x, w);
    }
    r
}

/// x times stage s's twiddle k inside the head: the power-of-2 form for s <= pow2,
/// otherwise the compact table hw[k << (11 - s)] (= tw[k << (max_log - s)]).
#[cube]
fn head_mul(s: u32, k: u32, x: u64, hw: &[u64], hx: &[u32], #[comptime] pow2: u32, #[comptime] mulhi: bool) -> u64 {
    let mut r = 0u64;
    if s <= pow2 {
        r = gl_mul_pow2(x, hx[usize::cast_from(k << (6u32 - s))]);
    } else {
        r = fmul(x, hw[usize::cast_from(k << (11u32 - s))], mulhi);
    }
    r
}

/// Position i (< 2^log_n) of row r of the transform's input, per mode
/// (hashline `head_input`; zkp-core `encode_buffer.rs` `initialize_row`):
///   COPY:  src[r << log_n + i]
///   PLAIN: i < ns ? src[r << log_src + i] : 0                  (ns = 2^log_src)
///   ZK:    i < ns:          (c_i - (i < q ? pad_i : 0)) * pows_i
///          ns <= i < ns+q:  (ns + j < q ? pad_j - pad_{ns+j} : pad_j) * pows_i,  j = i - ns
///          above:           0
#[cube]
#[allow(clippy::too_many_arguments)]
fn head_input(
    src: &[u64],
    pads: &[u64],
    pows: &[u64],
    r: u32,
    i: u32,
    log_n: u32,
    log_src: u32,
    q: u32,
    #[comptime] mode: u32,
    #[comptime] mulhi: bool,
) -> u64 {
    let mut x = 0u64;
    if comptime![mode == 0] {
        x = src[row_off(r, log_n) + usize::cast_from(i)];
    } else {
        let ns = 1u32 << log_src;
        if comptime![mode == 1] {
            if i < ns {
                x = src[row_off(r, log_src) + usize::cast_from(i)];
            }
        } else {
            let pb = pad_off(r, q);
            if i < ns {
                let c = src[row_off(r, log_src) + usize::cast_from(i)];
                let mut v = c;
                if i < q {
                    v = gl_sub(c, pads[pb + usize::cast_from(i)]);
                }
                x = fmul(v, pows[usize::cast_from(i)], mulhi);
            } else {
                if i < ns + q {
                    let j = i - ns;
                    let pj = pads[pb + usize::cast_from(j)];
                    let mut v = pj;
                    if ns + j < q {
                        v = gl_sub(pj, pads[pb + usize::cast_from(ns + j)]);
                    }
                    x = fmul(v, pows[usize::cast_from(i)], mulhi);
                }
            }
        }
    }
    x
}

#[cube(launch_unchecked, address_type = "dynamic")]
#[allow(clippy::too_many_arguments)]
pub fn k_head(
    src: &[u64],
    pads: &[u64],
    pows: &[u64],
    dst: &mut [u64],
    hw: &[u64],
    hx: &[u32],
    log_n: u32,
    log_src: u32,
    q: u32,
    scale: u64,
    apply_scale: u32,
    #[comptime] mode: u32,
    #[comptime] pow2: u32,
    #[comptime] mulhi: bool,
) {
    let tid = UNIT_POS_X;
    let nth = CUBE_DIM_X;
    let mut sh = Shared::<[u64]>::new_slice(2048usize);
    let mut l = log_n;
    if l > 11u32 {
        l = 11u32;
    }
    let tile = 1u32 << l;
    let r = CUBE_POS_Y;
    let base = CUBE_POS_X << l;
    let mut k = tid;
    while k < tile {
        let i = rev_bits(base + k, log_n);
        sh[usize::cast_from(k)] = head_input(src, pads, pows, r, i, log_n, log_src, q, mode, mulhi);
        k += nth;
    }
    sync_cube();
    let mut s0 = 1u32;
    // stages s0 and s0 + 1 in one pass: the four elements i0, i0 + h, i0 + 2h, i0 + 3h
    while s0 < l {
        let h = 1u32 << (s0 - 1u32);
        let mut b = tid;
        while b < (tile >> 2u32) {
            let grp = b >> (s0 - 1u32);
            let kk = b & (h - 1u32);
            let i0 = (grp << (s0 + 1u32)) + kk;
            let ia = usize::cast_from(i0);
            let ib = usize::cast_from(i0 + h);
            let ic = usize::cast_from(i0 + 2u32 * h);
            let id = usize::cast_from(i0 + 3u32 * h);
            let a = sh[ia];
            let bb = sh[ib];
            let c = sh[ic];
            let d = sh[id];
            let t1 = head_mul(s0, kk, bb, hw, hx, pow2, mulhi);
            let a1 = gl_add(a, t1);
            let b1 = gl_sub(a, t1);
            let t2 = head_mul(s0, kk, d, hw, hx, pow2, mulhi);
            let c1 = gl_add(c, t2);
            let d1 = gl_sub(c, t2);
            let t3 = head_mul(s0 + 1u32, kk, c1, hw, hx, pow2, mulhi);
            let t4 = head_mul(s0 + 1u32, kk + h, d1, hw, hx, pow2, mulhi);
            sh[ia] = gl_add(a1, t3);
            sh[ic] = gl_sub(a1, t3);
            sh[ib] = gl_add(b1, t4);
            sh[id] = gl_sub(b1, t4);
            b += nth;
        }
        sync_cube();
        s0 += 2u32;
    }
    // the single stage left over, if any (radix 2)
    while s0 <= l {
        let half_len = 1u32 << (s0 - 1u32);
        let mut b = tid;
        while b < (tile >> 1u32) {
            let grp = b >> (s0 - 1u32);
            let kk = b & (half_len - 1u32);
            let i0 = (grp << s0) + kk;
            let iu = usize::cast_from(i0);
            let iv = usize::cast_from(i0 + half_len);
            let u = sh[iu];
            let v = head_mul(s0, kk, sh[iv], hw, hx, pow2, mulhi);
            sh[iu] = gl_add(u, v);
            sh[iv] = gl_sub(u, v);
            b += nth;
        }
        sync_cube();
        s0 += 1u32;
    }
    let out0 = row_off(r, log_n) + usize::cast_from(base);
    let mut k = tid;
    while k < tile {
        let x = sh[usize::cast_from(k)];
        let mut y = x;
        if apply_scale != 0u32 {
            y = fmul(x, scale, mulhi);
        }
        dst[out0 + usize::cast_from(k)] = y;
        k += nth;
    }
}

#[cube(launch_unchecked, address_type = "dynamic")]
#[allow(clippy::too_many_arguments)]
pub fn k_tail(
    a: &mut [u64],
    tw: &[u64],
    log_n: u32,
    max_log: u32,
    scale: u64,
    apply_scale: u32,
    #[comptime] mulhi: bool,
) {
    let tid = UNIT_POS_X;
    let nth = CUBE_DIM_X;
    let mut sh = Shared::<[u64]>::new_slice(2048usize);
    let g = log_n - 11u32;
    let cc = 2048u32 >> g; // consecutive groups per cube
    let low0 = CUBE_POS_X * cc;
    let row = row_off(CUBE_POS_Y, log_n);
    let mut t = tid;
    while t < 2048u32 {
        let c = t % cc;
        let h = t / cc;
        sh[usize::cast_from(h * cc + c)] = a[row + usize::cast_from(low0 + c + (h << 11u32))];
        t += nth;
    }
    sync_cube();
    let mut s0 = 12u32;
    while s0 < log_n {
        let hs = s0 - 12u32;
        let hh = 1u32 << hs;
        let st0 = 1u32 << (max_log - s0);
        let st1 = 1u32 << (max_log - s0 - 1u32);
        let mut b = tid;
        while b < 512u32 {
            let c = b % cc;
            let hb = b / cc;
            let grp = hb >> hs;
            let kh = hb & (hh - 1u32);
            let h0 = (grp << (hs + 2u32)) + kh;
            let kk = low0 + c + (kh << 11u32);
            let w0 = tw[usize::cast_from(kk * st0)];
            let w1 = tw[usize::cast_from(kk * st1)];
            let w2 = tw[usize::cast_from((kk + (hh << 11u32)) * st1)];
            let i0 = usize::cast_from(h0 * cc + c);
            let i1 = usize::cast_from((h0 + hh) * cc + c);
            let i2 = usize::cast_from((h0 + 2u32 * hh) * cc + c);
            let i3 = usize::cast_from((h0 + 3u32 * hh) * cc + c);
            let x0 = sh[i0];
            let x1 = sh[i1];
            let x2 = sh[i2];
            let x3 = sh[i3];
            let t1 = fmul(x1, w0, mulhi);
            let y0 = gl_add(x0, t1);
            let y1 = gl_sub(x0, t1);
            let t2 = fmul(x3, w0, mulhi);
            let y2 = gl_add(x2, t2);
            let y3 = gl_sub(x2, t2);
            let t3 = fmul(y2, w1, mulhi);
            sh[i0] = gl_add(y0, t3);
            sh[i2] = gl_sub(y0, t3);
            let t4 = fmul(y3, w2, mulhi);
            sh[i1] = gl_add(y1, t4);
            sh[i3] = gl_sub(y1, t4);
            b += nth;
        }
        sync_cube();
        s0 += 2u32;
    }
    while s0 <= log_n {
        let hs = s0 - 12u32;
        let half_h = 1u32 << hs;
        let stride = 1u32 << (max_log - s0);
        let mut b = tid;
        while b < 1024u32 {
            let c = b % cc;
            let hb = b / cc;
            let grp = hb >> hs;
            let kh = hb & (half_h - 1u32);
            let h0 = (grp << (hs + 1u32)) + kh;
            let h1 = h0 + half_h;
            let kk = low0 + c + (kh << 11u32);
            let w = tw[usize::cast_from(kk * stride)];
            let iu = usize::cast_from(h0 * cc + c);
            let iv = usize::cast_from(h1 * cc + c);
            let u = sh[iu];
            let v = fmul(sh[iv], w, mulhi);
            sh[iu] = gl_add(u, v);
            sh[iv] = gl_sub(u, v);
            b += nth;
        }
        sync_cube();
        s0 += 1u32;
    }
    let mut t = tid;
    while t < 2048u32 {
        let c = t % cc;
        let h = t / cc;
        let x = sh[usize::cast_from(h * cc + c)];
        let mut y = x;
        if apply_scale != 0u32 {
            y = fmul(x, scale, mulhi);
        }
        a[row + usize::cast_from(low0 + c + (h << 11u32))] = y;
        t += nth;
    }
}

/// The exponents e with hw[32 j] = 2^e mod p (j < 32), as hashline's
/// `head_pow2_buffers` finds them; None if one is missing (cannot happen).
pub fn pow2_exponents(hw: &[Fp]) -> Option<Vec<u32>> {
    let mut pow = std::collections::HashMap::new();
    let mut x = Fp::ONE;
    for e in 0..192u32 {
        pow.insert(x.0, e);
        x = x.add(x);
    }
    (0..32usize).map(|j| pow.get(&hw[32 * j].0).copied()).collect()
}

/// The compact head table: hw[m] = tw[m << (max_log - 11)], m < 1024.
pub fn compact(tw: &[Fp], max_log: u32) -> Vec<Fp> {
    let sh = max_log - TILE_LOG;
    (0..(1usize << (TILE_LOG - 1))).map(|m| tw[m << sh]).collect()
}

pub fn as_bytes(v: &[u64]) -> &[u8] {
    // SAFETY: u64 has no padding; the slice is valid for len * 8 bytes
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}
pub fn fp_bytes(v: &[Fp]) -> &[u8] {
    // SAFETY: Fp is repr(transparent) over u64
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}
pub fn u32_bytes(v: &[u32]) -> &[u8] {
    // SAFETY: as above
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}
pub fn to_u64s(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}
pub fn to_u32s(b: &[u8]) -> Vec<u32> {
    b.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}

/// `a * b` or an error naming `what` (every host size goes through this).
pub fn mul_checked(a: usize, b: usize, what: &str) -> Result<usize, String> {
    a.checked_mul(b).ok_or_else(|| format!("{what}: {a} x {b} overflows usize"))
}

/// The address width for a launch whose largest buffer holds `max_elems`
/// elements: the forced one if any (it must be able to address them), else
/// 32-bit up to u32::MAX elements and 64-bit above.
pub fn pick_address(forced: Option<AddressType>, max_elems: usize) -> Result<AddressType, String> {
    let need = AddressType::from_len(max_elems);
    match forced {
        Some(AddressType::U32) if need == AddressType::U64 => {
            Err(format!("32-bit addressing forced for a buffer of {max_elems} elements (> u32::MAX)"))
        }
        Some(a) => Ok(a),
        None => Ok(need),
    }
}

/// The hiding row's inputs on the device: rows x q pads (row-major) and the
/// coset powers h^i, i < 2^log_n of the forward transform.
pub struct ZkInputs<'a> {
    pub pads: &'a Handle,
    pub pads_len: usize,
    pub pows: &'a Handle,
    pub pows_len: usize,
    pub q: u32,
}

/// Device-resident twiddle tables (forward, inverse) for one max_log.
pub struct CubeNtt {
    pub client: Client,
    pub max_log: u32,
    tw: [Handle; 2],
    tw_len: usize,
    hw: [Handle; 2],
    hx: [Handle; 2],
    pub pow2: u32,
    pub mulhi: bool,
    pub threads: u32,
    /// None: the width [`pick_address`] chooses per launch; Some: forced (the
    /// addressing bench and the 64-bit identity pass).
    pub addr: Option<AddressType>,
}

impl CubeNtt {
    pub fn new(client: Client, ntt: &NttTables, mulhi: bool) -> CubeNtt {
        let max_log = ntt.max_log;
        assert!(max_log >= TILE_LOG && max_log <= 31);
        let (fw, inv) = ntt.twiddle_tables();
        let hwf = compact(fw, max_log);
        let hwi = compact(inv, max_log);
        let (hxf, hxi) = (pow2_exponents(&hwf), pow2_exponents(&hwi));
        let pow2 = if hxf.is_some() && hxi.is_some() { 6 } else { 0 };
        let hxf = hxf.unwrap_or_else(|| vec![0; 32]);
        let hxi = hxi.unwrap_or_else(|| vec![0; 32]);
        let tw = [client.create_from_slice(fp_bytes(fw)), client.create_from_slice(fp_bytes(inv))];
        let hw = [client.create_from_slice(fp_bytes(&hwf)), client.create_from_slice(fp_bytes(&hwi))];
        let hx = [client.create_from_slice(u32_bytes(&hxf)), client.create_from_slice(u32_bytes(&hxi))];
        CubeNtt { client, max_log, tw, tw_len: fw.len(), hw, hx, pow2, mulhi, threads: 512, addr: None }
    }

    pub fn with_addr(mut self, addr: Option<AddressType>) -> CubeNtt {
        self.addr = addr;
        self
    }

    /// Enqueue the transform of `rows` rows of 2^log_n from `src` into `dst`
    /// (out of place; `dst` holds `dst_len >= rows * 2^log_n` words). `inverse`
    /// selects the inverse twiddles; `scale` multiplies every output. `mode` /
    /// `log_src` as in the head kernel; `zk` is required for (only) `MODE_ZK`.
    /// Every size is checked; zero rows enqueue nothing. Returns the address
    /// width used.
    #[allow(clippy::too_many_arguments)]
    pub fn enqueue(
        &self, src: &Handle, src_len: usize, dst: &Handle, dst_len: usize, rows: u32, log_n: u32, log_src: u32, mode: u32,
        inverse: bool, scale: Option<u64>, zk: Option<&ZkInputs>,
    ) -> Result<AddressType, String> {
        if log_n < 1 || log_n > self.max_log || log_n > TILE_LOG + 11 {
            return Err(format!("ntt: log_n = {log_n} outside 1..={}", self.max_log.min(TILE_LOG + 11)));
        }
        if log_src > log_n || (mode == MODE_COPY && log_src != log_n) {
            return Err(format!("ntt: log_src = {log_src} does not fit log_n = {log_n} in mode {mode}"));
        }
        let n = 1usize << log_n;
        let n_total = mul_checked(rows as usize, n, "ntt: rows x 2^log_n")?;
        let src_need = mul_checked(rows as usize, 1usize << log_src, "ntt: rows x 2^log_src")?;
        if src_len < src_need || dst_len < n_total {
            return Err(format!("ntt: buffers of {src_len} / {dst_len} words for {rows} rows of 2^{log_src} -> 2^{log_n}"));
        }
        let mut max_elems = src_len.max(dst_len).max(self.tw_len);
        let (pads, pads_len, pows, pows_len, q) = match (mode, zk) {
            (MODE_ZK, Some(z)) => {
                let q = z.q as usize;
                if (1usize << log_src) + q > n {
                    return Err(format!("ntt zk: 2^{log_src} + q = {q} exceeds 2^{log_n}"));
                }
                if z.pads_len < mul_checked(rows as usize, q, "ntt zk: rows x q")? || z.pows_len < n {
                    return Err(format!("ntt zk: {} pads / {} powers for {rows} rows x q = {q}, 2^{log_n}", z.pads_len, z.pows_len));
                }
                max_elems = max_elems.max(z.pads_len).max(z.pows_len);
                (z.pads, z.pads_len, z.pows, z.pows_len, z.q)
            }
            (MODE_ZK, None) => return Err("ntt: MODE_ZK without pads and powers".into()),
            (_, Some(_)) => return Err("ntt: pads and powers given outside MODE_ZK".into()),
            (_, None) => (src, src_len, src, src_len, 0u32),
        };
        let addr = pick_address(self.addr, max_elems)?;
        if rows == 0 {
            return Ok(addr);
        }
        let t = inverse as usize;
        let l = log_n.min(TILE_LOG);
        let tile = 1u32 << l;
        let head_scales = scale.is_some() && log_n <= TILE_LOG;
        let th = (tile / 4).clamp(1, self.threads);
        // SAFETY: every index the kernels form is below the lengths checked above
        // (rows x 2^log_n outputs, rows x 2^log_src inputs, rows x q pads, 2^log_n
        // powers, the 2^max_log twiddle tables) and `addr` can address them all
        unsafe {
            k_head::launch_unchecked(
                &self.client,
                CubeCount::Static((1u32 << log_n) / tile, rows, 1),
                CubeDim::new_1d(th),
                addr,
                BufferArg::from_raw_parts(src.clone(), src_len),
                BufferArg::from_raw_parts(pads.clone(), pads_len),
                BufferArg::from_raw_parts(pows.clone(), pows_len),
                BufferArg::from_raw_parts(dst.clone(), dst_len),
                BufferArg::from_raw_parts(self.hw[t].clone(), 1024),
                BufferArg::from_raw_parts(self.hx[t].clone(), 32),
                log_n,
                log_src,
                q,
                scale.unwrap_or(1),
                head_scales as u32,
                mode,
                self.pow2,
                self.mulhi,
            );
        }
        if log_n > TILE_LOG {
            let th = (TILE / 4).min(self.threads);
            unsafe {
                k_tail::launch_unchecked(
                    &self.client,
                    CubeCount::Static(1u32 << (log_n - TILE_LOG), rows, 1),
                    CubeDim::new_1d(th),
                    addr,
                    BufferArg::from_raw_parts(dst.clone(), dst_len),
                    BufferArg::from_raw_parts(self.tw[t].clone(), self.tw_len),
                    log_n,
                    self.max_log,
                    scale.unwrap_or(1),
                    scale.is_some() as u32,
                    self.mulhi,
                );
            }
        }
        Ok(addr)
    }

    /// Forward NTT of `rows` rows (host in, host out).
    pub fn forward_host(&self, data: &[u64], rows: u32, log_n: u32) -> Result<Vec<u64>, String> {
        let bytes = mul_checked(data.len(), 8, "forward_host bytes")?;
        let src = self.client.create_from_slice(as_bytes(data));
        let dst = self.client.empty(bytes);
        self.enqueue(&src, data.len(), &dst, data.len(), rows, log_n, log_n, MODE_COPY, false, None, None)?;
        Ok(to_u64s(&self.client.read_one_unchecked(dst)))
    }

    /// The commitment's row encoding as hashline's `metal_commit` /
    /// `metal_commit_zk` compute it: every row of 2^log_n evaluations -> inverse
    /// NTT (x 1/n) -> forward NTT of 2^log_nn whose input is the zero-padded row
    /// (`zk` None) or the hiding row (`zk`: pads rows x q, coset powers
    /// 2^log_nn). Returns the device encoding (rows x 2^log_nn words).
    pub fn commit_encode(
        &self, src: &Handle, rows: u32, log_n: u32, log_nn: u32, zk: Option<&ZkInputs>,
    ) -> Result<(Handle, usize), String> {
        let n_words = mul_checked(rows as usize, 1usize << log_n, "encode: rows x n")?;
        let e_words = mul_checked(rows as usize, 1usize << log_nn, "encode: rows x nn")?;
        let ninv = Fp::new(1u64 << log_n).inv().0;
        let t = self.client.empty(mul_checked(n_words.max(1), 8, "encode: t bytes")?);
        let e = self.client.empty(mul_checked(e_words.max(1), 8, "encode: e bytes")?);
        self.enqueue(src, n_words, &t, n_words, rows, log_n, log_n, MODE_COPY, true, Some(ninv), None)?;
        let mode = if zk.is_some() { MODE_ZK } else { MODE_PLAIN };
        self.enqueue(&t, n_words, &e, e_words, rows, log_nn, log_n, mode, false, None, zk)?;
        Ok((e, e_words))
    }

    /// `commit_encode` from host data back to the host.
    pub fn commit_encode_host(&self, data: &[u64], rows: u32, log_n: u32, log_nn: u32) -> Result<Vec<u64>, String> {
        let src = self.client.create_from_slice(as_bytes(data));
        let (e, _) = self.commit_encode(&src, rows, log_n, log_nn, None)?;
        Ok(to_u64s(&self.client.read_one_unchecked(e)))
    }
}
