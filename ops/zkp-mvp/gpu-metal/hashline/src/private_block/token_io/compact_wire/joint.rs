//! The first joint frame carries the J root before any native stage words.
//! The last carries exactly one bounded J opening before its trailer.
//! Preserve native endpoint M/A/H and the separate input token opening.

use super::super::*;
use super::super::super::wire::joint::{header, take, MAGIC, OUT_INDEX, TOTAL};
use astra_column_multiproof::{retained::Opening, wide::JointWire};
use zk60_b6b_opening_dev::row_fold::native::JointProof;

enum Attachment<'a> { In(&'a Digest), Out(&'a JointWire, &'a JointProof) }
enum Expect<'a> { In(&'a Digest), Out(&'a JointWire) }
enum Decoded { In(Digest), Out(JointProof) }

impl StageSegGeom<'_> {
    fn joint_openings(&self, incoming: bool) -> Result<(Vec<Opening>, usize), String> {
        if self.total != TOTAL || self.magic != MAGIC || self.has_b_root
            || self.index != (if incoming { 0 } else { OUT_INDEX })
            || self.closes.len() != usize::from(incoming) {
            return Err("joint endpoint geometry does not match installed stage".into());
        }
        let bd = Dim::of(&self.lay.params);
        let hide = |d: &Dim, g, r| super::super::super::wire::compact::opening((g + 1) * d.vec * 16, d.checks, r, d.path);
        let mut openings = vec![
            super::super::super::wire::compact::opening(2 * MASK_VEC * 16, self.mask_checks(), self.lay.m_rows(), MASK_PATH),
            hide(&bd, self.a_groups, self.lay.a_rows),
            hide(&bd, self.h_groups, self.lay.h_rows),
        ];
        if let Some((d, g, r)) = self.closes.first() {
            openings.push(hide(d, *g, *r));
        }
        let suffix = openings.iter().try_fold(SEG_TRAILER, |n, x| {
            n.checked_add(x.native_len()?).ok_or("joint endpoint suffix overflow")
        })?;
        let prefix = self.len().checked_sub(suffix).ok_or("joint endpoint prefix size")?;
        if prefix < SEG_HEADER + 3 * 32 { return Err("truncated joint endpoint geometry".into()); }
        Ok((openings, prefix))
    }

    pub(crate) fn joint_limit(&self, ending: Option<&JointWire>) -> Result<usize, String> {
        let (openings, _) = self.joint_openings(ending.is_none())?;
        let attachment = ending.map_or(32, JointWire::encoded_len);
        self.len().checked_add(attachment).and_then(|n| n.checked_add(4 * openings.len())).ok_or("joint endpoint limit overflow".into())
    }

    fn encode_joint(&self, sh: &Shape, s: &StageSegment, binding: &Digest, start: &Digest, end: &Digest,
                    attachment: Attachment<'_>) -> Result<Vec<u8>, String> {
        let (openings, prefix) = self.joint_openings(matches!(&attachment, Attachment::In(_)))?;
        let ordinary = self.encode(s, binding, start, end)?;
        let mut raw = &ordinary[..];
        let leading = take(&mut raw, prefix)?;
        let mut out = leading[..SEG_HEADER].to_vec();
        if let Attachment::In(root) = &attachment { out.extend_from_slice(root.as_slice()); }
        out.extend_from_slice(&leading[SEG_HEADER..]);
        let tag = sh.hash_tag();
        for opener in openings {
            opener.encode(&mut out, take(&mut raw, opener.native_len()?)?, &tag)?;
        }
        let limit = match attachment {
            Attachment::In(_) => self.joint_limit(None)?,
            Attachment::Out(wire, proof) => {
                out.extend_from_slice(&wire.encode(proof)?);
                self.joint_limit(Some(wire))?
            }
        };
        out.extend_from_slice(take(&mut raw, SEG_TRAILER)?);
        if !raw.is_empty() || out.len() > limit { return Err("joint endpoint encoded extent".into()); }
        Ok(out)
    }

    fn decode_joint(&self, sh: &Shape, bytes: &[u8], binding: &Digest, start: &Digest,
                    expected: Expect<'_>) -> Result<(StageSegment, Decoded, Digest), String> {
        let (openings, prefix) = self.joint_openings(matches!(&expected, Expect::In(_)))?;
        let limit = self.joint_limit(match &expected { Expect::In(_) => None, Expect::Out(w) => Some(w) })?;
        if bytes.len() > limit { return Err("joint endpoint exceeds its geometry".into()); }
        let mut raw = header(bytes, self.index, binding, start)?;
        let j_root = if matches!(&expected, Expect::In(_)) {
            Some(take(&mut raw, 32)?.try_into().map_err(|_| "joint root size")?)
        } else { None };
        let prefix_body = take(&mut raw, prefix - SEG_HEADER)?;
        let mut roots = prefix_body;
        let a: &Digest = take(&mut roots, 32)?.try_into().map_err(|_| "joint endpoint A root")?;
        let h: &Digest = take(&mut roots, 32)?.try_into().map_err(|_| "joint endpoint H root")?;
        let m: &Digest = take(&mut roots, 32)?.try_into().map_err(|_| "joint endpoint M root")?;
        let mut keys = vec![m, a, h];
        if let Expect::In(incoming) = &expected { keys.push(incoming); }
        let mut plain = bytes[..SEG_HEADER].to_vec();
        plain.extend_from_slice(prefix_body);
        let tag = sh.hash_tag();
        for (opening, root) in openings.into_iter().zip(keys) {
            plain.extend_from_slice(&opening.decode(&mut raw, root, &tag)?);
        }
        let attach = match expected {
            Expect::In(_) => Decoded::In(j_root.ok_or("missing joint root")?),
            Expect::Out(wire) => Decoded::Out(wire.decode(take(&mut raw, wire.encoded_len())?)?),
        };
        plain.extend_from_slice(take(&mut raw, SEG_TRAILER)?);
        if !raw.is_empty() { return Err("trailing joint endpoint bytes".into()); }
        let (segment, end) = self.decode(&plain, binding, start)?;
        Ok((segment, attach, end))
    }

    pub(crate) fn encode_joint_in(&self, sh: &Shape, s: &StageSegment, root: &Digest, binding: &Digest, start: &Digest, end: &Digest) -> Result<Vec<u8>, String> {
        self.encode_joint(sh, s, binding, start, end, Attachment::In(root))
    }

    pub(crate) fn decode_joint_in(&self, sh: &Shape, bytes: &[u8], incoming: &Digest, binding: &Digest, start: &Digest) -> Result<(StageSegment, Digest, Digest), String> {
        let (s, Decoded::In(root), end) = self.decode_joint(sh, bytes, binding, start, Expect::In(incoming))? else {
            return Err("not a joint input endpoint".into());
        };
        Ok((s, root, end))
    }

    pub(crate) fn encode_joint_out(&self, sh: &Shape, s: &StageSegment, wire: &JointWire, proof: &JointProof,
                                 binding: &Digest, start: &Digest, end: &Digest) -> Result<Vec<u8>, String> {
        self.encode_joint(sh, s, binding, start, end, Attachment::Out(wire, proof))
    }

    pub(crate) fn decode_joint_out(&self, sh: &Shape, bytes: &[u8], wire: &JointWire, binding: &Digest, start: &Digest) -> Result<(StageSegment, JointProof, Digest), String> {
        let (s, Decoded::Out(proof), end) = self.decode_joint(sh, bytes, binding, start, Expect::Out(wire))? else {
            return Err("not a joint output endpoint".into());
        };
        Ok((s, proof, end))
    }
}
