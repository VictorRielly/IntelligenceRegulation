//! B3's public feature-piece map. The logical padded tensor used by the
//! integer builder and down projection is separate from committed storage.
use super::layout::Dom;
use super::shape::Shape;
use crate::field::Fp2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FeaturePiece {
    pub first_feature: usize,
    pub features: usize,
    pub word_offset: usize,
    pub words: usize,
    pub log: usize,
    pub prefix: usize,
    pub prefix_len: usize,
}

impl FeaturePiece {
    pub fn weight(&self, feature_point: &[Fp2]) -> Fp2 {
        assert!(feature_point.len() >= self.prefix_len);
        (0..self.prefix_len).fold(Fp2::ONE, |w, j| {
            let r = feature_point[j];
            w.mul(if (self.prefix >> (self.prefix_len-1-j)) & 1 == 1 {r} else {Fp2::ONE.sub(r)})
        })
    }

    pub fn restricted_point(&self, point: &[Fp2], token_log: usize) -> Vec<Fp2> {
        assert!(point.len() >= token_log+self.prefix_len);
        point[..token_log].iter().chain(&point[token_log+self.prefix_len..]).copied().collect()
    }
}

#[cfg(test)]
thread_local! {static DISABLED:std::cell::Cell<bool>=const {std::cell::Cell::new(false)};}
#[cfg(test)]
pub(crate) fn test_disabled() -> bool {DISABLED.with(|x| x.get())}
#[cfg(test)]
pub(crate) fn set_test_disabled(value: bool) {DISABLED.with(|x| x.set(value));}

/// Only an in-process B1+B2 baseline; no release environment switch.
#[cfg(test)]
pub(crate) struct BaselineGuard {was:bool}
#[cfg(test)]
impl BaselineGuard {
    pub(crate) fn new() -> Self {
        let was=test_disabled(); set_test_disabled(true); Self {was}
    }
}
#[cfg(test)]
impl Drop for BaselineGuard {fn drop(&mut self) {set_test_disabled(self.was);}}

/// The approved 7/8 feature construction, including its scaled ragged test
/// fixture. Every local cube must contain complete PCS rows. Other R3
/// geometries keep their existing F construction; no short-piece P-3 lift
/// or different prefix partition is silently substituted.
pub(crate) fn pieces(sh: &Shape) -> Option<[FeaturePiece;3]> {
    if !super::shape::is_w16r3_profile(sh.profile) || !sh.tokens.is_power_of_two()
        || sh.tokens != sh.t_pad || sh.f_pad < 8 || sh.hidden != 7*(sh.f_pad/8)
        || sh.tokens*(sh.f_pad/8) < 1usize << sh.log_cols {
        return None;
    }
    #[cfg(test)]
    if test_disabled() {return None;}
    let fp=sh.f_pad;
    let make=|first,features,prefix,prefix_len| FeaturePiece {
        first_feature:first,features,word_offset:sh.tokens*first,
        words:sh.tokens*features,log:(sh.tokens*features).trailing_zeros() as usize,
        prefix,prefix_len,
    };
    Some([make(0,fp/2,0,1),make(fp/2,fp/4,2,2),make(3*fp/4,fp/8,6,3)])
}

impl Shape {
    /// Commitment/helper/query extent; never the logical multilinear cube.
    pub(crate) fn storage_size(&self, dom: Dom) -> usize {
        if dom == Dom::F && pieces(self).is_some() {self.tokens*self.hidden}
        else {self.size(dom)}
    }
}

pub(crate) fn logical_index(sh: &Shape, index: usize) -> usize {
    logical_index_in(pieces(sh).as_ref(),sh.f_pad,index)
}

/// Parallel readers capture this public map before dispatch. Their worker
/// threads need not share the caller's test-only baseline switch.
pub(crate) fn logical_index_in(parts:Option<&[FeaturePiece;3]>,f_pad:usize,index:usize)->usize {
    let Some(parts)=parts else {return index};
    for p in parts {
        if (p.word_offset..p.word_offset+p.words).contains(&index) {
            let local=index-p.word_offset;
            return (local/p.features)*f_pad+p.first_feature+local%p.features;
        }
    }
    panic!("B3 packed index outside the public feature domain");
}

pub(crate) fn pack_plane<T:Copy>(sh: &Shape, values: &[T]) -> Vec<T> {
    assert_eq!(values.len(),sh.size(Dom::F));
    let Some(parts)=pieces(sh) else {return values.to_vec()};
    let mut out=Vec::with_capacity(sh.storage_size(Dom::F));
    for p in parts {
        for t in 0..sh.tokens {
            out.extend_from_slice(&values[t*sh.f_pad+p.first_feature..t*sh.f_pad+p.first_feature+p.features]);
        }
    }
    assert_eq!(out.len(),sh.storage_size(Dom::F));
    out
}

pub(crate) fn descriptor(sh: &Shape) -> Option<String> {
    pieces(sh).map(|parts| format!("B3 F packed token-major pieces {:?}; logical f_pad={}; PCS log_cols={}; normalized suffix lift [1,1/2,1/4]",
        parts,sh.f_pad,sh.log_cols))
}
