pub mod field;
use field::Fp2;

pub const TILE_WORDS: usize = 1 << 12;
pub const SUFFIX_LOG: usize = 8;
pub const MICROTILE_WORDS: usize = 1 << SUFFIX_LOG;
pub const MICROTILES_PER_TILE: usize = TILE_WORDS / MICROTILE_WORDS;
pub const MAX_GROUPS: usize = 32;
pub const UNGROUPED: u8 = u8::MAX;

/// Flat-arena representation of `bat_kernel.rs::Term<'a>` (`a6fb204c4`, lines 91-96).
/// Aeneas does not yet support nested borrows (`&[Term<'a>]` containing `&'a [Fp2]` or
/// `&[&[Fp2]]`), so `point: Option<&'a [Fp2]>` is represented as an index range
/// `(point_start, point_len)` into a flat `points_buf: &[Fp2]` slice (`has_point = false`
/// represents `None`), and suffix keys are stored as value arrays `[Fp2; SUFFIX_LOG]`.
#[derive(Clone, Copy)]
pub struct Term {
    pub column: usize,
    pub len: usize,
    pub has_point: bool,
    pub point_start: usize,
    pub point_len: usize,
    pub amount: Fp2,
}

/// Exact `bat_kernel.rs::add_eq_slice` (`a6fb204c4`, lines 101-123 — verbatim!).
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
                // scale * (1 - x) = scale - scale * x in the exact field.
                // Share the product only when the tile needs both children.
                add_eq_slice(left, skip, mid, rest, scale.sub(right_scale));
            }
            add_eq_slice(right, skip + split - mid, mid, rest, right_scale);
        }
    } else {
        debug_assert_eq!((span, skip, dst.len()), (1, 0, 1));
        dst[0] = dst[0].add(scale);
    }
}

/// Factored 4-line constant-term inner loop from `add_terms` / `add_grouped_tile`.
pub fn add_const_slice(dst: &mut [Fp2], amount: Fp2) {
    let mut j = 0;
    while j < dst.len() {
        dst[j] = dst[j].add(amount);
        j += 1;
    }
}

/// Per-tile baseline worker (normalized `while`-loop body of `add_terms`'s
/// `launch_tiles` closure, `a6fb204c4` lines 129-145).
pub fn add_terms_tile(dst: &mut [Fp2], start: usize, terms: &[Term], points_buf: &[Fp2]) {
    let end = start + dst.len();
    let mut i = 0;
    while i < terms.len() {
        let t = terms[i];
        i += 1;
        let lo = start.max(t.column);
        let hi = end.min(t.column + t.len);
        if lo >= hi {
            continue;
        }
        let range = &mut dst[lo - start..hi - start];
        if t.has_point {
            let point = &points_buf[t.point_start..t.point_start + t.point_len];
            add_eq_slice(range, lo - t.column, t.len, point, t.amount);
        } else {
            add_const_slice(range, t.amount);
        }
    }
}

/// Exact 8-coordinate suffix slice equality (normalized explicit loop for `*key == suffix`,
/// comparing all 16 raw `u64` limbs).
pub fn suffix_eq(a: &[Fp2], b: &[Fp2]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].c0.0 != b[i].c0.0 || a[i].c1.0 != b[i].c1.0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Normalized `while`-loop preflight from `try_add_grouped_terms` (`a6fb204c4`, lines 153-194).
/// Returns `Some((groups, keys))` iff grouping is admissible; `None` triggers full fallback.
pub fn preflight_groups(
    weights_len: usize,
    terms: &[Term],
    points_buf: &[Fp2],
) -> Option<(Vec<u8>, Vec<[Fp2; SUFFIX_LOG]>)> {
    if weights_len % TILE_WORDS != 0 {
        return None;
    }
    let mut keys: Vec<[Fp2; SUFFIX_LOG]> = Vec::with_capacity(MAX_GROUPS);
    let mut groups: Vec<u8> = Vec::with_capacity(terms.len());
    let mut shared = false;
    let mut idx = 0;
    while idx < terms.len() {
        let t = terms[idx];
        idx += 1;
        let end = t.column.checked_add(t.len)?;
        if end > weights_len {
            return None;
        }
        let group = if t.has_point {
            let pt_end = t.point_start.checked_add(t.point_len)?;
            if pt_end > points_buf.len() {
                return None;
            }
            let point = &points_buf[t.point_start..pt_end];
            if point.len() >= usize::BITS as usize || (1usize << point.len()) != t.len {
                return None;
            }
            if point.len() < SUFFIX_LOG {
                UNGROUPED
            } else {
                if t.column % t.len != 0 {
                    return None;
                }
                let suffix = &point[point.len() - SUFFIX_LOG..];
                let mut found: Option<usize> = None;
                let mut k = 0;
                while k < keys.len() {
                    if suffix_eq(&keys[k], suffix) {
                        found = Some(k);
                        break;
                    }
                    k += 1;
                }
                if let Some(g) = found {
                    shared = true;
                    g as u8
                } else {
                    if keys.len() == MAX_GROUPS {
                        return None;
                    }
                    let g = keys.len();
                    let key: [Fp2; SUFFIX_LOG] = [
                        suffix[0], suffix[1], suffix[2], suffix[3],
                        suffix[4], suffix[5], suffix[6], suffix[7],
                    ];
                    keys.push(key);
                    g as u8
                }
            }
        } else {
            UNGROUPED
        };
        groups.push(group);
    }
    if !shared {
        return None;
    }
    Some((groups, keys))
}

/// Normalized `bat_kernel.rs::add_grouped_tile` (`a6fb204c4`, lines 206-261):
/// exact same control flow, `scales` array, high-prefix `add_eq_slice` deposits,
/// ungrouped `add_eq_slice` / `add_const_slice` fallback, and low-suffix `add_eq_slice`
/// flushes with `!scale.is_zero()` skip, over flat `points_buf` + value `keys`.
pub fn add_grouped_tile(
    dst: &mut [Fp2],
    start: usize,
    terms: &[Term],
    points_buf: &[Fp2],
    groups: &[u8],
    keys: &[[Fp2; SUFFIX_LOG]],
) {
    let end = start + dst.len();
    let mut scales = [[Fp2::ZERO; MICROTILES_PER_TILE]; MAX_GROUPS];
    let mut i = 0;
    while i < terms.len() {
        let t = terms[i];
        let group = groups[i];
        i += 1;
        let lo = start.max(t.column);
        let hi = end.min(t.column + t.len);
        if lo >= hi {
            continue;
        }
        if group != UNGROUPED {
            assert!(t.has_point);
            let high = &points_buf[t.point_start..t.point_start + (t.point_len - SUFFIX_LOG)];
            let group = group as usize;
            add_eq_slice(
                &mut scales[group][(lo - start) / MICROTILE_WORDS..(hi - start) / MICROTILE_WORDS],
                (lo - t.column) / MICROTILE_WORDS,
                t.len / MICROTILE_WORDS,
                high,
                t.amount,
            );
        } else {
            let range = &mut dst[lo - start..hi - start];
            if t.has_point {
                let point = &points_buf[t.point_start..t.point_start + t.point_len];
                add_eq_slice(range, lo - t.column, t.len, point, t.amount);
            } else {
                add_const_slice(range, t.amount);
            }
        }
    }
    let mut g = 0;
    while g < keys.len() {
        let mut b = 0;
        while b < MICROTILES_PER_TILE {
            let scale = scales[g][b];
            if !scale.is_zero() {
                add_eq_slice(
                    &mut dst[b * MICROTILE_WORDS..(b + 1) * MICROTILE_WORDS],
                    0,
                    MICROTILE_WORDS,
                    &keys[g],
                    scale,
                );
            }
            b += 1;
        }
        g += 1;
    }
}
