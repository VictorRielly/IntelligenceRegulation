use super::*;
use astra_column_multiproof::{retained::Opening, Columns};
use zkp_core::hashtag::HashTag;

pub(super) const MAGIC: &[u8; 8] = b"HLB6BB01";
// File-format allocation ceiling. Native tower verification checks each
// position, path depth, fold count, response size and commitment separately.
pub(super) const MAX_TOWER: usize = 1 << 20;

pub(crate) fn selected(sh: &super::super::shape::Shape) -> bool {
    super::super::shape::is_w16b6b_shield_profile(sh.profile)
}

pub(crate) fn opening(clear: usize, count: usize, rows: usize, depth: usize) -> Opening {
    Opening { clear_bytes: clear, columns: Columns { count, rows, depth: depth as u32 } }
}

pub(super) fn empty() -> OpeningZk {
    OpeningZk { group_vecs: Vec::new(), prox_vec: Vec::new(), columns: Vec::new() }
}

pub(super) fn is_empty(o: &OpeningZk) -> bool {
    o.group_vecs.is_empty() && o.prox_vec.is_empty() && o.columns.is_empty()
}

pub(super) fn valid_ah(seg: &Segment, layout: &Layout, geom: SegGeom) -> bool {
    let sh = layout.shape();
    if selected(sh) {
        geom.l == 28 && geom.k > 0 && geom.k + 1 < geom.l && geom.sites == 2
            && is_empty(&seg.a_open) && is_empty(&seg.h_open)
            && seg.b6b_open.as_ref().is_some_and(|b| !b.is_empty() && b.len() <= MAX_TOWER)
    } else {
        let d = Dim::block(layout);
        seg.b6b_open.is_none() && d.hiding_ok(&seg.a_open, sh.a_groups(), layout.a_rows)
            && d.hiding_ok(&seg.h_open, sh.h_groups(), layout.h_rows)
    }
}

fn mask(layout: &Layout) -> Opening {
    opening(2 * MASK_VEC * 16, MASK_CHECKS, layout.m_rows(), MASK_PATH)
}

fn boundary(layout: &Layout, geom: SegGeom) -> Opening {
    let d = Dim::endpoint(layout);
    opening((geom.sites + 1) * d.vec * 16, d.checks, geom.boundary_rows, d.path)
}

pub(super) fn write(out: &mut Vec<u8>, s: &Segment, layout: &Layout, geom: SegGeom) -> Result<(), String> {
    let tag = layout.shape().hash_tag();
    let tower = s.b6b_open.as_ref().ok_or("missing compact A/H opening")?;
    let mut bytes = write_mask_and_tower(out, &s.mask_open, tower, layout)?;
    bytes.clear();
    s.in_open.write_bytes(&mut bytes);
    boundary(layout, geom).encode(out, &bytes, &tag)?;
    Ok(())
}

fn restore(r: &mut Reader<'_>, opening: Opening, root: &Digest, tag: &HashTag) -> Result<Vec<u8>, String> {
    let mut rest = &r.bytes[r.pos..];
    let bytes = opening.decode(&mut rest, root, tag)?;
    r.pos = r.bytes.len() - rest.len();
    Ok(bytes)
}

pub(super) fn read(r: &mut Reader<'_>, layout: &Layout, geom: SegGeom,
                   mask_root: &Digest, incoming: &Digest) -> Result<(MaskOpening, Vec<u8>, OpeningZk), String> {
    let tag = layout.shape().hash_tag();
    let (mask, tower) = read_mask_and_tower(r, layout, mask_root)?;
    let data = restore(r, boundary(layout, geom), incoming, &tag)?;
    let mut br = Reader { bytes: &data, pos: 0 };
    let edge = br.hiding(Dim::endpoint(layout), geom.sites, geom.boundary_rows)?;
    if br.pos != data.len() {
        return Err("compact opening disagrees with native geometry".into());
    }
    Ok((mask, tower, edge))
}

pub(super) fn write_mask_and_tower(out: &mut Vec<u8>, mask_open: &MaskOpening, tower: &[u8], layout: &Layout) -> Result<Vec<u8>, String> {
    let tag = layout.shape().hash_tag();
    let mut bytes = Vec::new();
    mask_open.write_bytes(&mut bytes);
    mask(layout).encode(out, &bytes, &tag)?;
    out.extend_from_slice(&(tower.len() as u32).to_le_bytes());
    out.extend_from_slice(tower);
    Ok(bytes)
}

pub(super) fn read_mask_and_tower(r: &mut Reader<'_>, layout: &Layout, mask_root: &Digest) -> Result<(MaskOpening, Vec<u8>), String> {
    let tag = layout.shape().hash_tag();
    let mask_bytes = restore(r, mask(layout), mask_root, &tag)?;
    let mut mr = Reader { bytes: &mask_bytes, pos: 0 };
    let mask = mr.mask(layout.m_rows())?;
    let len = u32::from_le_bytes(r.take::<4>()?) as usize;
    if len == 0 || len > MAX_TOWER { return Err("compact A/H opening exceeds limit".into()); }
    let end = r.pos.checked_add(len).ok_or("compact A/H extent overflow")?;
    let tower = r.bytes.get(r.pos..end).ok_or("truncated compact A/H opening")?.to_vec();
    r.pos = end;
    if mr.pos != mask_bytes.len() { return Err("compact opening disagrees with native geometry".into()); }
    Ok((mask, tower))
}
