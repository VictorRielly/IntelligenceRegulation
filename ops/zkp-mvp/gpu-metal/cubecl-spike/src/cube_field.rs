//! Goldilocks arithmetic (p = 2^64 - 2^32 + 1) written once in CubeCL, a line for
//! line transcription of zkp-core's `field.rs` (and of hashline's MSL copy of it,
//! `gl_add` / `gl_sub` / `mul_64x64` / `gl_reduce128` / `gl_mul_pow2`): canonical
//! values (< p) in and out, so every result is the word the CPU computes.

use cubecl::prelude::*;

/// Fp::new: one conditional subtraction.
#[cube]
pub fn gl_canon(v: u64) -> u64 {
    let mut r = v;
    if v >= 0xFFFF_FFFF_0000_0001u64 {
        r = v - 0xFFFF_FFFF_0000_0001u64;
    }
    r
}

/// Fp::add: overflowing add, + EPS on carry, then Fp::new.
#[cube]
pub fn gl_add(a: u64, b: u64) -> u64 {
    let mut r = a + b;
    if r < a {
        r += 0xFFFF_FFFFu64;
    }
    gl_canon(r)
}

/// Fp::sub: overflowing sub, - EPS on borrow.
#[cube]
pub fn gl_sub(a: u64, b: u64) -> u64 {
    let mut r = a - b;
    if a < b {
        r -= 0xFFFF_FFFFu64;
    }
    r
}

/// field.rs `reduce128` of (x_lo, x_hi), line for line.
#[cube]
pub fn gl_reduce128(x_lo: u64, x_hi: u64) -> u64 {
    let x_hi_hi = x_hi >> 32u64;
    let x_hi_lo = x_hi & 0xFFFF_FFFFu64;
    let mut t0 = x_lo - x_hi_hi;
    if x_lo < x_hi_hi {
        t0 -= 0xFFFF_FFFFu64;
    }
    let t1 = x_hi_lo * 0xFFFF_FFFFu64;
    let mut res = t0 + t1;
    if res < t0 {
        res += 0xFFFF_FFFFu64;
    }
    gl_canon(res)
}

/// The full 128-bit product from four 32x32->64 products (as hashline's MSL
/// `mul_64x64`), then the Goldilocks reduction.
#[cube]
pub fn gl_mul(a: u64, b: u64) -> u64 {
    let m = 0xFFFF_FFFFu64;
    let a0 = a & m;
    let a1 = a >> 32u64;
    let b0 = b & m;
    let b1 = b >> 32u64;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32u64) + (p01 & m) + (p10 & m);
    let lo = (p00 & m) | (mid << 32u64);
    let hi = p11 + (p01 >> 32u64) + (p10 >> 32u64) + (mid >> 32u64);
    gl_reduce128(lo, hi)
}

/// The same product through CubeCL's own `mul_hi` (lowered on Metal to a
/// 32-bit-half simulation) plus the wrapping low product.
#[cube]
pub fn gl_mul_mulhi(a: u64, b: u64) -> u64 {
    let lo = a * b;
    let hi = a.mul_hi(b);
    gl_reduce128(lo, hi)
}

#[cube]
pub fn gl_neg(a: u64) -> u64 {
    let mut r = 0u64;
    if a != 0u64 {
        r = 0xFFFF_FFFF_0000_0001u64 - a;
    }
    r
}

/// x * 2^e mod p for e < 192 by shifts and reductions (hashline's `gl_mul_pow2`):
/// 2^64 = 2^32 - 1 and 2^96 = -1 mod p.
#[cube]
pub fn gl_mul_pow2(x: u64, e: u32) -> u64 {
    let neg = e >= 96u32;
    let mut e2 = e;
    if neg {
        e2 = e - 96u32;
    }
    let top = e2 >= 64u32;
    let mut e3 = e2;
    if top {
        e3 = e2 - 64u32;
    }
    let s = u64::cast_from(e3);
    let mut hi = 0u64;
    if e3 != 0u32 {
        hi = x >> (64u64 - s);
    }
    let y = gl_reduce128(x << s, hi);
    let mut z = y;
    if top {
        z = gl_reduce128(0u64, y);
    }
    let mut out = z;
    if neg {
        out = gl_neg(z);
    }
    out
}

/// Reverse the low `log_n` bits of `i` (1 <= log_n <= 32).
#[cube]
pub fn rev_bits(i: u32, log_n: u32) -> u32 {
    i.reverse_bits() >> (32u32 - log_n)
}

/// The probe: for each pair, the raw 64-bit operations and the field operations.
/// out[8i..8i+8] = (a+b wrapping, a-b wrapping, a*b wrapping (low 64), mul_hi(a,b),
///                  gl_add, gl_sub, gl_mul (limbs), gl_mul (mul_hi))
#[cube(launch_unchecked, address_type = "dynamic")]
pub fn k_probe(a: &[u64], b: &[u64], out: &mut [u64]) {
    let i = ABSOLUTE_POS;
    if i < a.len() {
        let x = a[i];
        let y = b[i];
        out[8 * i] = x + y;
        out[8 * i + 1] = x - y;
        out[8 * i + 2] = x * y;
        out[8 * i + 3] = x.mul_hi(y);
        out[8 * i + 4] = gl_add(x, y);
        out[8 * i + 5] = gl_sub(x, y);
        out[8 * i + 6] = gl_mul(x, y);
        out[8 * i + 7] = gl_mul_mulhi(x, y);
    }
}
