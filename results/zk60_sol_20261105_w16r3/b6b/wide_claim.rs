//! B6b wide-row source-claim adapter. This is not a PCS or a wire format.
//!
//! Keep source message words at the same flat positions, then give each
//! verifier-derived evaluation site two adjacent, dedicated scalar cells.
//! A wide claim is a sum of row/column products, not a legacy `ZClaim`,
//! whose parts must all share one column key.

#[cfg(not(feature = "native"))]
#[path = "../../../ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs"]
#[allow(dead_code)]
pub mod field;
#[cfg(feature = "native")]
pub use zkp_core::field;

use field::{Fp, Fp2, P};

pub mod row_fold;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Geometry,
    Bounds,
    Arity,
    NonCanonical,
    EmptyClaim,
    SiteSchedule,
    ZeroMaskCoefficient,
}

fn capacity(log: u32) -> Result<usize, Error> {
    1usize.checked_shl(log).ok_or(Error::Geometry)
}

fn canonical(x: Fp2) -> bool {
    x.c0.0 < P && x.c1.0 < P
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Layout {
    width_log: u32,
    message_words: usize,
    eval_sites: usize,
    rows: usize,
    capacity_words: usize,
}

impl Layout {
    pub fn new(width_log: u32, message_words: usize, eval_sites: usize) -> Result<Self, Error> {
        let width = capacity(width_log)?;
        if width < 2 || message_words == 0 {
            return Err(Error::Geometry);
        }
        let mask_words = eval_sites.checked_mul(2).ok_or(Error::Geometry)?;
        let words = message_words
            .checked_add(mask_words)
            .ok_or(Error::Geometry)?;
        let rows = words.div_ceil(width);
        let capacity_words = rows.checked_mul(width).ok_or(Error::Geometry)?;
        Ok(Self {
            width_log,
            message_words,
            eval_sites,
            rows,
            capacity_words,
        })
    }

    pub fn rows(self) -> usize {
        self.rows
    }

    pub fn capacity_words(self) -> usize {
        self.capacity_words
    }

    pub fn mask_pair(self, site: usize) -> Result<[usize; 2], Error> {
        if site >= self.eval_sites {
            return Err(Error::SiteSchedule);
        }
        let re = self.message_words + 2 * site;
        Ok([re, re + 1])
    }

    /// Reuse the native message allocation when it has capacity. The
    /// caller supplies independent base-field pairs in verifier site order
    /// and an unused-message sampler. Per-row RS pads are separate and
    /// remain a caller obligation. No hidden words are read from the old
    /// reserved rows or silently filled with zeroes.
    pub fn pack_owned(
        self,
        mut message: Vec<Fp>,
        masks: &[[Fp; 2]],
        mut unused_word: impl FnMut() -> Fp,
    ) -> Result<Vec<Fp>, Error> {
        if message.len() != self.message_words {
            return Err(Error::Bounds);
        }
        if masks.len() != self.eval_sites {
            return Err(Error::SiteSchedule);
        }
        if message
            .iter()
            .chain(masks.iter().flatten())
            .any(|v| v.0 >= P)
        {
            return Err(Error::NonCanonical);
        }
        message
            .try_reserve_exact(self.capacity_words - self.message_words)
            .map_err(|_| Error::Geometry)?;
        message.extend(masks.iter().flatten().copied());
        while message.len() < self.capacity_words {
            let v = unused_word();
            if v.0 >= P {
                return Err(Error::NonCanonical);
            }
            message.push(v);
        }
        Ok(message)
    }

    pub fn data_claim(self, parts: &[LogicalPart<'_>], evaluation: bool) -> Result<Claim, Error> {
        if parts.is_empty() {
            return Err(Error::EmptyClaim);
        }
        let mut terms = Vec::new();
        for part in parts {
            if part.point.is_some() != evaluation {
                return Err(Error::Arity);
            }
            self.split(*part, &mut terms)?;
        }
        Ok(Claim {
            layout: self,
            kind: if evaluation {
                ClaimKind::UnmaskedEval
            } else {
                ClaimKind::Sum
            },
            terms,
        })
    }

    /// The caller chooses each ordinal from the *native verifier's* slot
    /// schedule. The encoded proof does not supply a site or a layout.
    /// Preserve caller order while requiring all sites exactly once.
    pub fn eval_claims(self, sites: &[EvalSite<'_>]) -> Result<Vec<Claim>, Error> {
        if sites.len() != self.eval_sites {
            return Err(Error::SiteSchedule);
        }
        let mut used = vec![false; self.eval_sites];
        let mut claims = Vec::with_capacity(sites.len());
        for site in sites {
            let [re, im] = self.mask_pair(site.ordinal)?;
            if std::mem::replace(&mut used[site.ordinal], true) {
                return Err(Error::SiteSchedule);
            }
            if !canonical(site.mask_coefficient) {
                return Err(Error::NonCanonical);
            }
            if site.mask_coefficient.is_zero() {
                return Err(Error::ZeroMaskCoefficient);
            }
            let mut claim = self.data_claim(site.parts, true)?;
            claim.kind = ClaimKind::Site(site.ordinal);
            claim
                .terms
                .push(self.term(re, 0, site.mask_coefficient, None));
            claim
                .terms
                .push(self.term(im, 0, site.mask_coefficient.mul(Fp2::U), None));
            claims.push(claim);
        }
        Ok(claims)
    }

    fn term(self, physical: usize, log: u32, coefficient: Fp2, point: Option<&[Fp2]>) -> Term {
        let width = 1usize << self.width_log;
        Term {
            row: physical / width,
            column: physical % width,
            log,
            coefficient,
            point: point.map(<[Fp2]>::to_vec),
        }
    }

    /// Split each logical cube into dyadic pieces. A piece is aligned both
    /// in the logical cube and in the physical columns. This makes the two
    /// prefixes known integers and leaves the same low-bit cube on both
    /// sides. Source points use the native MSB-first order.
    fn split(self, part: LogicalPart<'_>, terms: &mut Vec<Term>) -> Result<(), Error> {
        let length = capacity(part.log)?;
        if part
            .offset
            .checked_add(length)
            .is_none_or(|end| end > self.message_words)
        {
            return Err(Error::Bounds);
        }
        if part.point.is_some_and(|p| p.len() != part.log as usize) {
            return Err(Error::Arity);
        }
        if !canonical(part.coefficient)
            || part.point.is_some_and(|p| p.iter().any(|&v| !canonical(v)))
        {
            return Err(Error::NonCanonical);
        }
        let mut logical = 0usize;
        while logical < length {
            let physical = part.offset + logical;
            let remaining_log = usize::BITS - (length - logical).leading_zeros() - 1;
            let chunk_log = self
                .width_log
                .min(remaining_log)
                .min(logical.trailing_zeros())
                .min(physical.trailing_zeros());
            let (coeff, suffix) = if let Some(point) = part.point {
                let (prefix, suffix) = point.split_at((part.log - chunk_log) as usize);
                (
                    part.coefficient.mul(eq(prefix, logical >> chunk_log)),
                    Some(suffix),
                )
            } else {
                (part.coefficient, None)
            };
            terms.push(self.term(physical, chunk_log, coeff, suffix));
            logical += 1usize << chunk_log;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct LogicalPart<'a> {
    pub offset: usize,
    pub log: u32,
    pub coefficient: Fp2,
    /// `None` is the all-ones sum used by the H balance identity.
    pub point: Option<&'a [Fp2]>,
}

#[derive(Clone, Copy, Debug)]
pub struct EvalSite<'a> {
    pub ordinal: usize,
    pub parts: &'a [LogicalPart<'a>],
    pub mask_coefficient: Fp2,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Term {
    row: usize,
    column: usize,
    log: u32,
    coefficient: Fp2,
    point: Option<Vec<Fp2>>,
}

fn eq(point: &[Fp2], index: usize) -> Fp2 {
    point.iter().enumerate().fold(Fp2::ONE, |acc, (i, &x)| {
        let bit = (index >> (point.len() - i - 1)) & 1;
        acc.mul(if bit == 0 { Fp2::ONE.sub(x) } else { x })
    })
}

fn eq_inner(a: &[Fp2], b: &[Fp2]) -> Fp2 {
    a.iter().zip(b).fold(Fp2::ONE, |acc, (&x, &y)| {
        acc.mul(Fp2::ONE.sub(x).mul(Fp2::ONE.sub(y)).add(x.mul(y)))
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Claim {
    layout: Layout,
    kind: ClaimKind,
    terms: Vec<Term>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ClaimKind {
    UnmaskedEval,
    Site(usize),
    Sum,
}

/// The first fold sees A rows followed by H rows. Their commitments and
/// registration times remain separate. Appending missing Boolean rows adds
/// zero coefficient entries, not new committed message or mask rows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RowUnion {
    a: Layout,
    h: Layout,
    rows: usize,
}

impl RowUnion {
    pub fn new(a: Layout, h: Layout) -> Result<Self, Error> {
        if a.width_log != h.width_log {
            return Err(Error::Geometry);
        }
        Ok(Self {
            a,
            h,
            rows: a.rows.checked_add(h.rows).ok_or(Error::Geometry)?,
        })
    }

    /// Evaluate the batched source-claim coefficient on the public fold
    /// point. A and H are assigned by the caller's typed native schedule.
    /// The batching draw and committed root binding are separate protocol
    /// operations, not performed by this arithmetic helper.
    pub fn batched_coefficient_at(
        self,
        a: &[(&Claim, Fp2)],
        h: &[(&Claim, Fp2)],
        rows: &[Fp2],
        columns: &[Fp2],
    ) -> Result<Fp2, Error> {
        check_point(self.rows, self.a.width_log, rows, columns)?;
        let mut result = Fp2::ZERO;
        for (source, offset, claims) in [(self.a, 0, a), (self.h, self.a.rows, h)] {
            for &(claim, weight) in claims {
                if claim.layout != source {
                    return Err(Error::Geometry);
                }
                if !canonical(weight) {
                    return Err(Error::NonCanonical);
                }
                result = result.add(weight.mul(claim.project(offset, rows, columns)));
            }
        }
        Ok(result)
    }
}

fn check_point(rows: usize, width_log: u32, r: &[Fp2], c: &[Fp2]) -> Result<(), Error> {
    let row_log = usize::BITS - (rows - 1).leading_zeros();
    if r.len() != row_log as usize || c.len() != width_log as usize {
        return Err(Error::Arity);
    }
    if r.iter().chain(c).any(|&x| !canonical(x)) {
        return Err(Error::NonCanonical);
    }
    Ok(())
}

impl Claim {
    pub fn terms(&self) -> usize {
        self.terms.len()
    }

    /// Reference value on physical message words, without RS padding.
    pub fn evaluate(&self, words: &[Fp]) -> Result<Fp2, Error> {
        if words.len() != self.layout.capacity_words {
            return Err(Error::Bounds);
        }
        let n = 1usize << self.layout.width_log;
        let mut total = Fp2::ZERO;
        for t in &self.terms {
            let lo = t.row * n + t.column;
            for (i, &x) in words[lo..lo + (1usize << t.log)].iter().enumerate() {
                if x.0 >= P {
                    return Err(Error::NonCanonical);
                }
                let w = t.point.as_ref().map_or(Fp2::ONE, |p| eq(p, i));
                total = total.add(t.coefficient.mul(w).mul_base(x));
            }
        }
        Ok(total)
    }

    /// Sparse MLE of the claim's coefficient tensor. This is the public
    /// functional a row-fold verifier needs at its terminal point. No
    /// wide-row vector or all-cells tensor is built. Row points are for the
    /// smallest Boolean cube containing the real rows, with missing rows 0.
    pub fn coefficient_at(&self, rows: &[Fp2], columns: &[Fp2]) -> Result<Fp2, Error> {
        check_point(self.layout.rows, self.layout.width_log, rows, columns)?;
        Ok(self.project(0, rows, columns))
    }

    fn project(&self, row_offset: usize, rows: &[Fp2], columns: &[Fp2]) -> Fp2 {
        self.terms.iter().fold(Fp2::ZERO, |acc, t| {
            let (prefix, suffix) = columns.split_at(columns.len() - t.log as usize);
            let col_prefix = eq(prefix, t.column >> t.log);
            let col_suffix = t.point.as_ref().map_or(Fp2::ONE, |p| eq_inner(p, suffix));
            acc.add(
                t.coefficient
                    .mul(eq(rows, row_offset + t.row))
                    .mul(col_prefix)
                    .mul(col_suffix),
            )
        })
    }
}

#[cfg(test)]
mod tests;
