pub mod field;
use field::Fp2;

/// Exact post-Target-1b `bat_kernel.rs::add_eq_slice` (lines 96-118)
pub fn add_eq_slice(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2) {
    if let Some((&x, rest)) = point.split_first() {
        let mid = span / 2;
        let split = mid.saturating_sub(skip).min(dst.len());
        let (left, right) = dst.split_at_mut(split);
        if right.is_empty() {
            if !left.is_empty() {
                add_eq_slice(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));
            }
        } else {
            let right_scale = scale.mul(x);
            if !left.is_empty() {
                add_eq_slice(left, skip, mid, rest, scale.sub(right_scale));
            }
            add_eq_slice(right, skip + split - mid, mid, rest, right_scale);
        }
    } else {
        debug_assert_eq!((span, skip, dst.len()), (1, 0, 1));
        dst[0] = dst[0].add(scale);
    }
}

/// Exact pre-Target-1b `bat_kernel.rs::add_eq_slice` (for refactor re-proof benchmark)
pub fn add_eq_slice_pre1b(dst: &mut [Fp2], skip: usize, span: usize, point: &[Fp2], scale: Fp2) {
    if let Some((&x, rest)) = point.split_first() {
        let mid = span / 2;
        let split = mid.saturating_sub(skip).min(dst.len());
        let (left, right) = dst.split_at_mut(split);
        if !left.is_empty() {
            add_eq_slice_pre1b(left, skip, mid, rest, scale.mul(Fp2::ONE.sub(x)));
        }
        if !right.is_empty() {
            add_eq_slice_pre1b(right, skip + split - mid, mid, rest, scale.mul(x));
        }
    } else {
        debug_assert_eq!((span, skip, dst.len()), (1, 0, 1));
        dst[0] = dst[0].add(scale);
    }
}
