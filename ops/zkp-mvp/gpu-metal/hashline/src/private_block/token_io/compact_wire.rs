//! Keep the native endpoint verifier and its transcript, with compact
//! authenticated paths selected by the classifier's expected block profile.

mod joint;

use super::*;
use super::super::wire::compact;
use astra_column_multiproof::retained::{EndpointFrame, Opening};

impl StageSegGeom<'_> {
    fn compact_endpoint(&self) -> Result<EndpointFrame, String> {
        let [(edge, groups, rows)] = self.closes.as_slice() else {
            return Err("compact classifier endpoint requires one closing".into());
        };
        let bd = Dim::of(&self.lay.params);
        let hiding = |d: &Dim, groups: usize, rows: usize| -> Opening {
            compact::opening((groups + 1) * d.vec * 16, d.checks, rows, d.path)
        };
        let openings = [
            compact::opening(2 * MASK_VEC * 16, self.mask_checks(), self.lay.m_rows(), MASK_PATH),
            hiding(&bd, self.a_groups, self.lay.a_rows),
            hiding(&bd, self.h_groups, self.lay.h_rows),
            hiding(edge, *groups, *rows),
        ];
        let prefix_bytes = self.len() - SEG_TRAILER - openings.iter()
            .map(|o| o.native_len()).collect::<Result<Vec<_>, _>>()?.into_iter().sum::<usize>();
        Ok(EndpointFrame { prefix_bytes, commits_boundary: self.has_b_root, openings })
    }

    pub(crate) fn classify_limit(&self, sh: &Shape) -> usize {
        self.len() + if compact::selected(sh) { 8 + 4 * 4 } else { 0 }
    }

    pub(crate) fn encode_classifier(&self, sh: &Shape, segment: &StageSegment,
              binding: &Digest, start: &Digest, end: &Digest) -> Result<Vec<u8>, String> {
        let native = self.encode(segment, binding, start, end)?;
        if !compact::selected(sh) { return Ok(native); }
        Ok(self.compact_endpoint()?.encode(&native, &sh.hash_tag())?)
    }

    pub(crate) fn decode_classifier(&self, sh: &Shape, bytes: &[u8], binding: &Digest,
              start: &Digest, incoming: &Digest) -> Result<(StageSegment, Digest), String> {
        if !compact::selected(sh) { return self.decode(bytes, binding, start); }
        if bytes.len() > self.classify_limit(sh) { return Err("compact endpoint exceeds limit".into()); }
        let raw = self.compact_endpoint()?.decode(bytes, incoming, &sh.hash_tag())?;
        self.decode(&raw, binding, start)
    }
}
