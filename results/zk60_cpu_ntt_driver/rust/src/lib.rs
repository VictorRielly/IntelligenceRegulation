// Exact field bodies from the pinned source in emit_slice.py.

pub const P: u64 = 0xFFFF_FFFF_0000_0001;
const EPSILON: u64 = 0xFFFF_FFFF; // 2^64 mod p = 2^32 - 1
/// Multiplicative generator of F_p^*.
pub const GENERATOR: u64 = 7;
/// Non-residue defining the extension: u^2 = 7.
pub const NONRESIDUE: u64 = 7;
pub const TWO_ADICITY: u32 = 32;


#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Fp(pub u64);

impl Fp {
    pub const ONE: Fp = Fp(1);

    #[inline(always)]
    pub fn new(v: u64) -> Fp {
        if v >= P { Fp(v - P) } else { Fp(v) }
    }
    #[inline(always)]
    pub fn add(self, rhs: Fp) -> Fp {
        let (r, c) = self.0.overflowing_add(rhs.0);
        let r = if c { r.wrapping_add(EPSILON) } else { r };
        Fp::new(r)
    }
    #[inline(always)]
    pub fn sub(self, rhs: Fp) -> Fp {
        let (r, b) = self.0.overflowing_sub(rhs.0);
        Fp(if b { r.wrapping_sub(EPSILON) } else { r })
    }
    #[inline(always)]
    pub fn mul(self, rhs: Fp) -> Fp {
        reduce128((self.0 as u128) * (rhs.0 as u128))
    }
    #[inline(always)]
    pub fn square(self) -> Fp {
        self.mul(self)
    }
    pub fn pow(self, mut e: u64) -> Fp {
        let mut base = self;
        let mut acc = Fp::ONE;
        while e > 0 {
            if e & 1 == 1 { acc = acc.mul(base); }
            base = base.square();
            e >>= 1;
        }
        acc
    }
    /// 2^k-th primitive root of unity.
    pub fn two_adic_root(k: u32) -> Fp {
        assert!(k <= TWO_ADICITY);
        // g^((p-1)/2^32) has exact order 2^32.
        let r32 = Fp(GENERATOR).pow((P - 1) >> TWO_ADICITY);
        r32.pow(1u64 << (TWO_ADICITY - k))
    }
}

#[inline(always)]
fn reduce128(x: u128) -> Fp {
    let x_lo = x as u64;
    let x_hi = (x >> 64) as u64;
    let x_hi_hi = x_hi >> 32;
    let x_hi_lo = x_hi & EPSILON;
    let (mut t0, borrow) = x_lo.overflowing_sub(x_hi_hi);
    if borrow {
        t0 = t0.wrapping_sub(EPSILON);
    }
    let t1 = x_hi_lo * EPSILON;
    let (res, carry) = t0.overflowing_add(t1);
    let res = if carry { res.wrapping_add(EPSILON) } else { res };
    Fp::new(res)
}

/// Reverse exactly log low bits by reading them least-significant first.
pub fn proposed_bit_reversed_slot(mut position: usize, mut log: u32) -> usize {
    let mut reversed = 0usize;
    while log != 0 {
        reversed = 2 * reversed + position % 2;
        position /= 2;
        log -= 1;
    }
    reversed
}

/// Forward projection of NttTables::new, using a serial while loop.
pub fn proposed_forward_twiddles(max_log: u32) -> Vec<Fp> {
    let w = Fp::two_adic_root(max_log);
    let half = (1usize << max_log) / 2;
    let count = if half < 1 { 1 } else { half };
    let mut twiddles = Vec::with_capacity(count);
    let mut cur = Fp::ONE;
    let mut j = 0;
    while j < count {
        twiddles.push(cur);
        cur = cur.mul(w);
        j += 1;
    }
    twiddles
}

/// Serial out-of-place form of forward_butterflies for a group or tile fragment.
pub fn proposed_forward_width_pass(
    lo: &[Fp], hi: &[Fp], tw: &[Fp], stride: usize, offset: usize,
) -> (Vec<Fp>, Vec<Fp>) {
    let count = if lo.len() < hi.len() { lo.len() } else { hi.len() };
    let mut low = Vec::with_capacity(count);
    let mut high = Vec::with_capacity(count);
    let mut j = 0;
    while j < count {
        let u = lo[j];
        let v = hi[j].mul(tw[(offset + j) * stride]);
        low.push(u.add(v));
        high.push(u.sub(v));
        j += 1;
    }
    (low, high)
}

include!("driver.rs");
