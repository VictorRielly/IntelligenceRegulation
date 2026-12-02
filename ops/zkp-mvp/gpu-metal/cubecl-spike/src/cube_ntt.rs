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

use cubecl::prelude::*;
use cubecl::server::Handle;

use crate::cube_field::{gl_add, gl_mul, gl_mul_mulhi, gl_mul_pow2, gl_sub, rev_bits};
use zkp_core::field::Fp;
use zkp_core::ntt::NttTables;

pub const TILE_LOG: u32 = 11;
pub const TILE: u32 = 1 << TILE_LOG;

/// Head input mode: 0 = natural-order copy (a plain NTT), 1 = the zero-padded
/// RS row (`rs_encode`: coefficients below 2^log_src, zeros above).
pub const MODE_COPY: u32 = 0;
pub const MODE_PLAIN: u32 = 1;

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

#[cube(launch_unchecked)]
#[allow(clippy::too_many_arguments)]
pub fn k_head(
    src: &[u64],
    dst: &mut [u64],
    hw: &[u64],
    hx: &[u32],
    log_n: u32,
    log_src: u32,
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
        let mut x = 0u64;
        if comptime![mode == 0] {
            x = src[usize::cast_from((r << log_n) + i)];
        } else {
            if i < (1u32 << log_src) {
                x = src[usize::cast_from((r << log_src) + i)];
            }
        }
        sh[usize::cast_from(k)] = x;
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
    let out0 = (r << log_n) + base;
    let mut k = tid;
    while k < tile {
        let x = sh[usize::cast_from(k)];
        let mut y = x;
        if apply_scale != 0u32 {
            y = fmul(x, scale, mulhi);
        }
        dst[usize::cast_from(out0 + k)] = y;
        k += nth;
    }
}

#[cube(launch_unchecked)]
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
    let row = CUBE_POS_Y << log_n;
    let mut t = tid;
    while t < 2048u32 {
        let c = t % cc;
        let h = t / cc;
        sh[usize::cast_from(h * cc + c)] = a[usize::cast_from(row + low0 + c + (h << 11u32))];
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
        a[usize::cast_from(row + low0 + c + (h << 11u32))] = y;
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
        CubeNtt { client, max_log, tw, tw_len: fw.len(), hw, hx, pow2, mulhi, threads: 512 }
    }

    /// Enqueue the transform of `rows` rows of 2^log_n from `src` into `dst`
    /// (out of place; `dst` holds rows * 2^log_n words). `inverse` selects the
    /// inverse twiddles; `scale` multiplies every output. `mode`/`log_src` as
    /// in the head kernel.
    #[allow(clippy::too_many_arguments)]
    pub fn enqueue(
        &self, src: &Handle, src_len: usize, dst: &Handle, rows: u32, log_n: u32, log_src: u32, mode: u32,
        inverse: bool, scale: Option<u64>,
    ) {
        assert!(log_n >= 1 && log_n <= self.max_log && log_n <= TILE_LOG + 11);
        let t = inverse as usize;
        let l = log_n.min(TILE_LOG);
        let tile = 1u32 << l;
        let n_total = (rows as usize) << log_n;
        let head_scales = scale.is_some() && log_n <= TILE_LOG;
        let th = (tile / 4).clamp(1, self.threads);
        unsafe {
            k_head::launch_unchecked(
                &self.client,
                CubeCount::Static((1u32 << log_n) / tile, rows, 1),
                CubeDim::new_1d(th),
                BufferArg::from_raw_parts(src.clone(), src_len),
                BufferArg::from_raw_parts(dst.clone(), n_total),
                BufferArg::from_raw_parts(self.hw[t].clone(), 1024),
                BufferArg::from_raw_parts(self.hx[t].clone(), 32),
                log_n,
                log_src,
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
                    BufferArg::from_raw_parts(dst.clone(), n_total),
                    BufferArg::from_raw_parts(self.tw[t].clone(), self.tw_len),
                    log_n,
                    self.max_log,
                    scale.unwrap_or(1),
                    scale.is_some() as u32,
                    self.mulhi,
                );
            }
        }
    }

    /// Forward NTT of `rows` rows (host in, host out).
    pub fn forward_host(&self, data: &[u64], rows: u32, log_n: u32) -> Vec<u64> {
        let src = self.client.create_from_slice(as_bytes(data));
        let dst = self.client.empty(data.len() * 8);
        self.enqueue(&src, data.len(), &dst, rows, log_n, log_n, MODE_COPY, false, None);
        to_u64s(&self.client.read_one_unchecked(dst))
    }

    /// The commitment's row encoding as hashline's `metal_commit` computes it
    /// (plain form): every row of 2^log_n evaluations -> inverse NTT (x 1/n) ->
    /// zero-padded forward NTT of 2^log_nn.
    pub fn commit_encode_host(&self, data: &[u64], rows: u32, log_n: u32, log_nn: u32) -> Vec<u64> {
        let ninv = Fp::new(1u64 << log_n).inv().0;
        let src = self.client.create_from_slice(as_bytes(data));
        let t = self.client.empty(data.len() * 8);
        let e = self.client.empty(((rows as usize) << log_nn) * 8);
        self.enqueue(&src, data.len(), &t, rows, log_n, log_n, MODE_COPY, true, Some(ninv));
        self.enqueue(&t, data.len(), &e, rows, log_nn, log_n, MODE_PLAIN, false, None);
        to_u64s(&self.client.read_one_unchecked(e))
    }
}
