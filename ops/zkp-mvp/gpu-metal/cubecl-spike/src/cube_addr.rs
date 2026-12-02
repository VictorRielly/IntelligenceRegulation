//! Addressing checks (hardening).
//!
//! `k_addr_probe` evaluates, on the device, the very `#[cube]` offset functions
//! the NTT and BLAKE3 kernels index with ([`row_off`], [`pad_off`], [`enc_off`],
//! [`cv_off`], [`leaf_off`]) on logical sizes whose offsets exceed 2^32, and
//! writes them out as u64; the host compares them with exact u64 arithmetic.
//! Under 64-bit addressing they must be equal; under 32-bit addressing they must
//! be the values reduced mod 2^32 (which shows the probe can see a wrap).
//!
//! `k_fill`, `k_gather_rows` and `k_gather_cols` serve the real-buffer run
//! (`large`): a matrix of more than 2^32 words generated on the device from its
//! indices (the CPU regenerates any row), and sparse reads of its rows and
//! columns back to the host.

use cubecl::prelude::*;

use crate::cube_blake3::{cv_off, enc_off, leaf_off};
use crate::cube_ntt::{pad_off, row_off};

/// One case: 8 u32 parameters in, 6 offsets out (as u64):
///   par = [r, log_n, i, q, e, nn, j, c]
///   out = [row_off(r, log_n) + i, pad_off(r, q) + i, enc_off(e, nn, j),
///          cv_off(c, nn, j) + 7, leaf_off(j) + 7, row_off(r, log_n)]
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_addr_probe(par: &[u32], out: &mut [u64], cases: u32) {
    let t = ABSOLUTE_POS_X;
    if t < cases {
        let p = usize::cast_from(t) * 8usize;
        let o = usize::cast_from(t) * 6usize;
        let r = par[p];
        let log_n = par[p + 1];
        let i = par[p + 2];
        let q = par[p + 3];
        let e = par[p + 4];
        let nn = par[p + 5];
        let j = par[p + 6];
        let c = par[p + 7];
        out[o] = u64::cast_from(row_off(r, log_n) + usize::cast_from(i));
        out[o + 1] = u64::cast_from(pad_off(r, q) + usize::cast_from(i));
        out[o + 2] = u64::cast_from(enc_off(e, nn, j));
        out[o + 3] = u64::cast_from(cv_off(c, nn, j) + 7usize);
        out[o + 4] = u64::cast_from(leaf_off(j) + 7usize);
        out[o + 5] = u64::cast_from(row_off(r, log_n));
    }
}

/// SplitMix64's output function (the same as the host's `mix64`).
#[cube]
pub fn mix64(x: u64) -> u64 {
    let mut z = x + 0x9E37_79B9_7F4A_7C15u64;
    z = (z ^ (z >> 30u64)) * 0xBF58_476D_1CE4_E5B9u64;
    z = (z ^ (z >> 27u64)) * 0x94D0_49BB_1331_11EBu64;
    z ^ (z >> 31u64)
}

/// out[r << log_n + i] = mix64(seed ^ (r << 32 | i)) >> 1 (a canonical word),
/// for a (2^log_n / 256, rows) grid of 256-unit cubes.
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_fill(out: &mut [u64], log_n: u32, seed: u64) {
    let i = ABSOLUTE_POS_X;
    let r = CUBE_POS_Y;
    if i < (1u32 << log_n) {
        let key = (u64::cast_from(r) << 32u64) | u64::cast_from(i);
        out[row_off(r, log_n) + usize::cast_from(i)] = mix64(seed ^ key) >> 1u64;
    }
}

/// out[s << log_n + i] = src[sel[s] << log_n + i]: whole rows.
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_gather_rows(src: &[u64], sel: &[u32], out: &mut [u64], log_n: u32) {
    let i = ABSOLUTE_POS_X;
    let s = CUBE_POS_Y;
    if i < (1u32 << log_n) {
        out[row_off(s, log_n) + usize::cast_from(i)] = src[row_off(sel[usize::cast_from(s)], log_n) + usize::cast_from(i)];
    }
}

/// out[r * ncols + x] = src[r * nn + cols[x]]: the chosen columns, row-major.
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_gather_cols(src: &[u64], cols: &[u32], out: &mut [u64], nn: u32, ncols: u32) {
    let x = ABSOLUTE_POS_X;
    let r = CUBE_POS_Y;
    if x < ncols {
        out[enc_off(r, ncols, x)] = src[enc_off(r, nn, cols[usize::cast_from(x)])];
    }
}

/// The host's copy of [`mix64`].
pub fn mix64_host(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Row r of the `k_fill` matrix, on the host.
pub fn fill_row_host(seed: u64, r: u32, n: usize) -> Vec<u64> {
    (0..n).map(|i| mix64_host(seed ^ (((r as u64) << 32) | i as u64)) >> 1).collect()
}
