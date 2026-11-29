"""Build an additive W16B6B classifier source overlay in an empty directory."""

import argparse
from pathlib import Path
import shutil


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "ops/zkp-mvp/gpu-metal/hashline").is_dir())
NATIVE = REPO / "ops/zkp-mvp/gpu-metal"
WIRE = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129/multiproof"


def edit(p, pairs):
    content = p.read_text()
    for before, after in pairs:
        n = content.count(before)
        if n != 1:
            raise ValueError(f"{p.name}: expected one source anchor, got {n}: {before[:110]!r}")
        content = content.replace(before, after, 1)
    p.write_text(content)


def prepare(dest):
    dest.mkdir()
    shutil.copytree(NATIVE / "hashline/src", dest / "src")
    shutil.copytree(NATIVE / "hashline/examples", dest / "examples")
    for n in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(NATIVE / "hashline" / n, dest / n)
    for alias in ("private-block-kernel", "private-block-kernel-shaped"):
        edit(dest / "Cargo.toml", [(f'path = "../{alias}"', f'path = "{NATIVE/alias}"')])
    edit(dest / "Cargo.toml", [('zkp-core = { path = "../zkp-core" }',
        f'zkp-core = {{ path = "{NATIVE/"zkp-core"}" }}\n'
        f'zk60-b6b-opening-dev = {{ path = "{HERE.parent/"native"}" }}\n'
        f'astra-column-multiproof = {{ path = "{WIRE}", features = ["wide-rung"] }}')])
    edit(dest / "Cargo.toml", [("[features]\n", "[features]\nb6b-core-probe = []\n")])
    pb = dest / "src/private_block"
    cli = pb / "token_io"
    shutil.copyfile(HERE / "block_compact.rs", pb / "block_compact.rs")
    edit(dest / "src/private_block.rs", [("mod protocol;", "mod protocol;\nmod block_compact;")])
    add_profile(pb, cli)
    add_core(pb, cli)


def add_profile(pb, cli):
    shp = pb / "shape.rs"
    old = shp.read_text()
    shield = next(line for line in old.splitlines() if line.startswith("AccuracyProfile{profile:W16R2_SHIELD_T128_H24,"))
    compact = shield.replace("W16R2_SHIELD_T128_H24", "W16B6B_SHIELD_T128_H24").removesuffix(",")
    lookup = "pub(crate) fn accuracy_spec(profile:&str)->Option<&'static AccuracyProfile> {"
    edit(shp, [
        ("pub(crate) const W16R2_PROFILES:[AccuracyProfile;3]=[",
         'pub(crate) const W16B6B_SHIELD_T128_H24: &str = "hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/1";\n'
         f"static W16B6B_SPEC: AccuracyProfile = {compact};\n"
         "pub(crate) const W16R2_PROFILES:[AccuracyProfile;3]=["),
        (lookup, lookup + "if profile == W16B6B_SHIELD_T128_H24 {return Some(&W16B6B_SPEC); } "),
        ("    W16R2_PROFILES.iter().any(|s| s.profile == profile)",
         "    profile == W16B6B_SHIELD_T128_H24 || W16R2_PROFILES.iter().any(|s| s.profile == profile)"),
        ("    W16_PROFILES.iter().chain(W16R2_PROFILES.iter()).any(|s| s.profile == profile)",
         "    W16_PROFILES.iter().any(|s| s.profile == profile) || is_w16r2_profile(profile)"),
        ("let rows=(s.tokens.next_power_of_two()*s.width.next_power_of_two()).div_ceil(1usize<<s.log_cols).max(1)+super::endpoint_g::MASK_ROWS;",
         "let edge_log = if profile == W16B6B_SHIELD_T128_H24 {12} else {s.log_cols};\n"
         "        let rows=(s.tokens.next_power_of_two()*s.width.next_power_of_two()).div_ceil(1usize<<edge_log).max(1)+super::endpoint_g::MASK_ROWS;"),
        ("s.log_cols,inv_rate,f_e,rows,None,None,None,None));",
         "s.log_cols,inv_rate,f_e,rows,\n"
         "            (profile == W16B6B_SHIELD_T128_H24).then_some(12),\n"
         "            (profile == W16B6B_SHIELD_T128_H24).then_some(8),None,None));"),
        ("if inv_rate != W16R2_INV_RATE || log_cols != W16R2_LOG_COLS || e_rate != inv_rate || e_log_n != log_cols {",
         "let edge = if profile == W16B6B_SHIELD_T128_H24 {(12,8)} else {(log_cols,inv_rate)};\n"
         "            if inv_rate != W16R2_INV_RATE || log_cols != W16R2_LOG_COLS || (e_log_n,e_rate) != edge {"),
    ])
    edit(pb / "run.rs", [
        ("pub(crate) const W16R2_DEV_CLASSIFY_RUN_PROFILES: [(&str, &str); 1] =",
         'pub(crate) const RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV: &str = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6b-dev-only/1";\n'
         "pub(crate) const W16R2_DEV_CLASSIFY_RUN_PROFILES: [(&str, &str); 1] ="),
        ("pub(crate) fn w16r2_dev_classify_block(run: &str) -> Option<&'static str> {",
         """pub(crate) fn w16r2_dev_classify_block(run: &str) -> Option<&'static str> {
    if run == RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV {
        return Some(super::shape::W16B6B_SHIELD_T128_H24);
    }"""),
    ])
    edit(cli / "classify_tied.rs", [
        ("super::super::run::RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV => Ok(TiedSource::Shieldstral),",
         "super::super::run::RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV | super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV => Ok(TiedSource::Shieldstral),"),
    ])
    edit(cli / "classify.rs", [
        ("pub(crate) fn chunk_overlap_of(run_profile: &str) -> Result<usize, String> {",
         """pub(crate) fn chunk_overlap_of(run_profile: &str) -> Result<usize, String> {
    if run_profile == super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV {
        return Ok(8);
    }"""),
        ("let omitted = super::run::omitted_bound(col.len(), special, special_field, l + 2);",
         "let omitted = super::run::omitted_bound(col.len(), special, special_field, l + 2)\n"
         "        + if super::super::block_compact::enabled(sh) {l as f64 * super::super::block_compact::tower_error()} else {0.0};"),
    ])
    edit(cli / "classify_w16r2.rs", [
        ('pub(crate) const DEV_W16R2_SWITCH: &str = "--dev-w16r2-public-content-only";',
         'pub(crate) const DEV_W16R2_SWITCH: &str = "--dev-w16r2-public-content-only";\n'
         'pub(crate) const DEV_W16B6B_SWITCH: &str = "--dev-w16b6b-public-content-only";\n'
         'pub(crate) const B6B_DEV_SCOPE: &str = "W16B6B unregistered public-content development proof with a compact A/H tower and W16B1 boundaries. Not production or a privacy acceptance.";'),
        ("pub(crate) fn w16r2_dev_run_profile_of(sh: &Shape) -> Result<&'static str, String> {",
         """pub(crate) fn w16r2_dev_run_profile_of(sh: &Shape) -> Result<&'static str, String> {
    if sh.profile == super::super::super::shape::W16B6B_SHIELD_T128_H24 {
        return Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV);
    }"""),
        ("/// whether a command's flags carry the switch",
         """pub(crate) fn wants_w16b6b(f: &[(String, String)]) -> bool {
    flag(f, DEV_W16B6B_SWITCH).is_some()
}

pub(crate) fn load_export_w16b6b(path: &Path) -> Result<ExportPublic, String> {
    let pick = |seed: &Shape| {
        if seed.profile != R13_SHIELD_T128_H24 {
            return Err("B6b classifier only admits the pinned Shieldstral T128 export".into());
        }
        let compare = w16r2_dev_seed_of(seed)?;
        let sh = Shape::accuracy_trained(super::super::super::shape::W16B6B_SHIELD_T128_H24,
            &seed.norm_calibration(), seed.f_e, seed.accuracy_gate_shift)?;
        sh.check_trained_class()?;
        if (sh.tokens, sh.width, sh.hidden, sh.q_heads, sh.head_dim, sh.kv_heads, sh.log_cols)
            != (compare.tokens, compare.width, compare.hidden, compare.q_heads, compare.head_dim, compare.kv_heads, compare.log_cols)
            || sh.norm_calibration() != compare.norm_calibration()
            || sh.accuracy_stack() != compare.accuracy_stack()
            || sh.accuracy_registry() != compare.accuracy_registry()
            || sh.q_pad() != compare.q_pad()
        {
            return Err("B6b profile changes the installed integer relation".into());
        }
        Ok(sh)
    };
    ExportPublic::load_keeping_at(path, pick, w16r2_dev_run_profile_of, false).map(|(p,_)| p)
}

/// whether a command's flags carry the switch"""),
    ])
    c = cli / "classify_cli.rs"
    edit(c, [
        ("if w16r2::wants_w16r2(f) {\n        w16r2::load_export_w16r2(path, false).map(|(p, _)| p)",
         """if w16r2::wants_w16b6b(f) {
        if w16r2::wants_w16r2(f) { return Err("choose one development profile".into()); }
        w16r2::load_export_w16b6b(path)
    } else if w16r2::wants_w16r2(f) {
        w16r2::load_export_w16r2(path, false).map(|(p, _)| p)"""),
        ("js(if w16r2::is_dev(st.profile()) { w16r2::DEV_SCOPE }",
         "js(if st.profile() == super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV {w16r2::B6B_DEV_SCOPE} else if w16r2::is_dev(st.profile()) { w16r2::DEV_SCOPE }"),
    ])
    raw = c.read_text()
    marker = "&[w16r2::DEV_W16R2_SWITCH]"
    assert raw.count(marker) == 4
    c.write_text(raw.replace(marker, "&[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH]"))


def add_core(pb, cli):
    p = pb / "protocol.rs"
    edit(p, [
        ("pub(super) fn ntt_log_at(sh: &Shape) -> u32 {\n",
         "pub(super) fn ntt_log_at(sh: &Shape) -> u32 {\n"
         "    if super::block_compact::enabled(sh) { return 21; }\n"),
        ("if need.iter().any(|k| *k > NTT_LOG_MAX as usize) {",
         "let cap = if super::block_compact::enabled(sh) {21} else {NTT_LOG_MAX};\n"
         "    if need.iter().any(|k| *k > cap as usize) {"),
        ("pub(crate) struct CoreProof {", "pub(crate) struct CoreProof {\n"
         "    pub b6b_open: Option<Vec<u8>>,"),
        ("    a: pcs::CommittedZk,\n    a_root:",
         "    a: Option<pcs::CommittedZk>,\n    a_wide: Option<super::block_compact::Source>,\n    a_root:"),
        ("wit + looked + built + 8 * (self.deltas.len() + self.act_idx.len() + self.a.data.len() + self.a.pads.len() + self.mc.encoded.len()) + 32 * self.a.salts.len()",
         """wit + looked + built + 8 * (self.deltas.len() + self.act_idx.len() + self.mc.encoded.len())
            + self.a.as_ref().map_or(0, |a| 8*(a.data.len()+a.pads.len())+32*a.salts.len())
            + self.a_wide.as_ref().map_or(0, super::block_compact::Source::host_bytes)"""),
        ("""rng.fill_fp(&mut a_data[lay.a_mask_base * n..]);
    ph.mark(Half::Commit, "A: mask + proximity rows (fresh randomness)", ((lay.a_rows - lay.a_mask_base) * n) as u64, "words");
    // STAGE 17 (ruling T-1): this profile's hash tag. At a legacy-rule
    // profile `HashTag::legacy()` makes this the identical unkeyed call.
    let tag = sh.hash_tag();
    let mut a = pcs::commit_zk_owned_tagged(&params, a_data, ntt, &zko, rng, &tag);
    a.mask_rows = lay.a_site_rows();
    a.prox_mask_row = Some(lay.a_prox);
    let a_root = a.commitment().root;""",
         """let tag = sh.hash_tag();
    let (a, a_wide, a_root) = if super::block_compact::enabled(sh) {
        let compact = super::block_compact::Source::new(lay, a_data, false, ntt)?;
        let root = compact.root();
        (None, Some(compact), root)
    } else {
        rng.fill_fp(&mut a_data[lay.a_mask_base * n..]);
        ph.mark(Half::Commit, "A: mask + proximity rows (fresh randomness)", ((lay.a_rows - lay.a_mask_base) * n) as u64, "words");
        let mut a = pcs::commit_zk_owned_tagged(&params, a_data, ntt, &zko, rng, &tag);
        a.mask_rows = lay.a_site_rows();
        a.prox_mask_row = Some(lay.a_prox);
        let root = a.commitment().root;
        (Some(a), None, root)
    };"""),
        ("        a,\n        a_root,\n        mc,\n        mask_root,",
         "        a,\n        a_wide,\n        a_root,\n        mc,\n        mask_root,"),
        ("        mut a,\n        a_root,\n        mc,\n        mask_root,",
         "        a,\n        a_wide,\n        a_root,\n        mc,\n        mask_root,"),
        ('absorb_root(tr, b"A", &a_root, lay.a_rows, sh.log_cols);',
         'super::block_compact::absorb_source(lay, false, &a_root, tr)?;'),
        ('absorb_root(tr, b"H", &h_root, lay.h_rows, sh.log_cols);',
         'super::block_compact::absorb_source(lay, true, &h_root, tr)?;'),
        ('absorb_root(tr, b"A", &v.a_root, lay.a_rows, sh.log_cols);',
         'super::block_compact::absorb_source(lay, false, &v.a_root, tr)?;'),
        ('absorb_root(tr, b"H", &v.h_root, lay.h_rows, sh.log_cols);',
         'super::block_compact::absorb_source(lay, true, &v.h_root, tr)?;'),
        ("    rng.fill_fp(&mut h_data[lay.h_mask_base * n..]);",
         "    if !super::block_compact::enabled(sh) { rng.fill_fp(&mut h_data[lay.h_mask_base * n..]); }"),
        ("""    let mut h = pcs::commit_zk_owned_tagged(&params, h_data, ntt, &zko, rng, &tag);
    h.mask_rows = lay.h_site_rows().into_iter().chain(lay.h_u_rows()).collect();
    h.prox_mask_row = Some(lay.h_prox);
    let h_root = h.commitment().root;""",
         """    let (h, h_wide, h_root) = if super::block_compact::enabled(sh) {
        let compact = super::block_compact::Source::new(lay, h_data, true, ntt)?;
        let root = compact.root();
        (None, Some(compact), root)
    } else {
        let mut h = pcs::commit_zk_owned_tagged(&params, h_data, ntt, &zko, rng, &tag);
        h.mask_rows = lay.h_site_rows().into_iter().chain(lay.h_u_rows()).collect();
        h.prox_mask_row = Some(lay.h_prox);
        let root = h.commitment().root;
        (Some(h), None, root)
    };"""),
        ("    let pd = ProverData { data: [a.data.as_slice(), h.data.as_slice(), io_data[0], io_data[1]], masks: &mc.masks };",
         """    let aw = if let Some(c) = &a_wide { c.words() } else { &a.as_ref().ok_or("missing A commitment")?.data };
    let hw = if let Some(c) = &h_wide { c.words() } else { &h.as_ref().ok_or("missing H commitment")?.data };
    let pd = ProverData { data: [aw, hw, io_data[0], io_data[1]], masks: &mc.masks };"""),
        ("        let _resident = super::argument::resident_rows(&a, &h);",
         "        let _resident = a.as_ref().zip(h.as_ref()).map(|(a,h)| super::argument::resident_rows(a,h));"),
        ("    Ok(CoreProof {\n        a_root,",
         "    Ok(CoreProof {\n        b6b_open,\n        a_root,"),
        ("pub(crate) struct CoreView<'a> {",
         "pub(crate) struct CoreView<'a> {\n"
         "    pub b6b_open: Option<&'a [u8]>,"),
        ("""    super::hash_domain::paths_are_the_tree_depth("A", &params, v.a_open)?;
    super::hash_domain::paths_are_the_tree_depth("H", &params, v.h_open)?;""",
         """    if super::block_compact::enabled(sh) != v.b6b_open.is_some() {
        return Err("block opening does not match the expected profile".into());
    }
    if v.b6b_open.is_some() {
        if [v.a_open, v.h_open].iter().any(|o| !o.group_vecs.is_empty() || !o.prox_vec.is_empty() || !o.columns.is_empty()) {
            return Err("legacy and compact A/H openings cannot coexist".into());
        }
    } else {
        super::hash_domain::paths_are_the_tree_depth("A", &params, v.a_open)?;
        super::hash_domain::paths_are_the_tree_depth("H", &params, v.h_open)?;
    }"""),
    ])
    raw = p.read_text()
    begin = raw.index("    check_opening(&ac,", raw.index("    Ok(CoreAhead {"))
    end = raw.index("    let _ = hc.len();", begin) + len("    let _ = hc.len();")
    old = raw[begin:end]
    wrapped = """    let (a_open, h_open, b6b_open) = if let (Some(a), Some(h)) = (&a_wide, &h_wide) {
        let proof = super::block_compact::prove(lay, a, h, &ac, &hc, ntt, tr)?;
        let wire = super::block_compact::wire(lay)?.encode(&proof, &a_root, &h_root)
            .map_err(|e| format!("compact A/H wire: {e}"))?;
        (pcs::OpeningZk::default(), pcs::OpeningZk::default(), Some(wire))
    } else {
        let mut a = a.ok_or("missing legacy A")?;
        let mut h = h.ok_or("missing legacy H")?;
"""+ old + "\n        (a_open, h_open, None)\n    };"
    p.write_text(raw[:begin]+wrapped+raw[end:])
    # Compact verification consumes exactly the same M and IO claims.
    q = p.read_text()
    first = q.index("    check_opening(&ac,", q.index("pub(crate) fn verify_core("))
    q = q[:first] + """    if let Some(wire) = v.b6b_open {
        let proof = super::block_compact::wire(lay)?.decode(wire, &v.a_root, &v.h_root)
            .map_err(|e| format!("compact A/H wire: {e}"))?;
        super::block_compact::verify(lay, v.a_root, v.h_root, &ac, &hc, &proof, ntt, tr)?;
        return Ok(([ic, oc], order));
    }
""" + q[first:]
    # The single-block and test legacy constructors never carry B6b.
    import re
    q = re.sub(r"(let view = CoreView \{\n)(\s*)(a_root:)", r"\1\2b6b_open: None,\n\2\3", q)
    p.write_text(q)
    edit(pb / "run.rs", [
        ("        let view = CoreView {\n", "        let view = CoreView {\n            b6b_open: None,\n"),
    ])
    for path, origin in ((pb/"run_fork.rs", "frame"), (cli/"run.rs", "seg"), (cli/"classify_run.rs", "seg")):
        edit(path, [(f"let view = CoreView {{ a_root: {origin}.a_root,",
                     f"let view = CoreView {{ b6b_open: None, a_root: {origin}.a_root,")])
    # There are several independent receipt modeling/export tests which use
    # the legacy CoreView. They continue to test their original profile.
    for test_path in pb.parent.rglob("*tests.rs"):
        before = test_path.read_text()
        new = re.sub(r"(CoreView \{\s*)(a_root:)", r"\1b6b_open: None, \2", before)
        if new != before:
            test_path.write_text(new)
    r2 = pb / "w16r2_tests.rs"
    raw = r2.read_text()
    marker = "CoreProof { slots: core.slots.clone(),"
    if raw.count(marker) != 4:
        raise ValueError("expected four frozen legacy CoreProof update expressions")
    r2.write_text(raw.replace(marker, "CoreProof { b6b_open: None, slots: core.slots.clone(),"))
    # The isolated directory has no relative sibling zkp-core. Keep the
    # existing source assertions pinned to the same maintained crate.
    tests = pb / "hash_domain_tests.rs"
    old_path = 'include_str!("../../../zkp-core/src/'
    raw = tests.read_text()
    if raw.count(old_path) != 6:
        raise ValueError("unexpected frozen hash-domain source references")
    tests.write_text(raw.replace(old_path, f'include_str!("{NATIVE/"zkp-core/src"}/'))
    # Feature-gated first-block probe for qualifying the real slot source
    # before the separately-owned segment writer has been applied. It never
    # produces an accepted artifact or emits witness values.
    s = p.read_text()
    start = s.index("    let hf_hits_start =", s.index("pub(crate) fn prove_core_after_with("))
    s = s[:start] + """    #[cfg(feature = "b6b-core-probe")]
    let mut probe_prefix = (super::block_compact::enabled(sh) && std::env::var_os("HL_B6B_CORE_PROBE").is_some())
        .then(|| Transcript::clone_state(tr));
""" + s[start:]
    start = s.index("    Ok(CoreProof {\n        b6b_open,")
    end = s.index("\n}\n", start)
    block = s[start:end]
    assert block.endswith("    })")
    block = block.replace("    Ok(CoreProof {", "    let result = CoreProof {", 1)[:-1]+";"
    s = s[:start] + block + """
    #[cfg(feature = "b6b-core-probe")]
    if let Some(ref mut replay) = probe_prefix {
        let view = CoreView {
            b6b_open: result.b6b_open.as_deref(),
            a_root: result.a_root, h_root: result.h_root, mask_root: result.mask_root,
            slots: &result.slots, mask_open: &result.mask_open,
            a_open: &result.a_open, h_open: &result.h_open,
        };
        let mut replay_phases = timing::Phases::start();
        let (io_claims, _) = verify_core(sh, lay, blk, view, ntt, replay, &mut replay_phases)?;
        if (replay.state(), replay.counter()) != (tr.state(), tr.counter())
            || io_claims.iter().zip(&result.io_claims).any(|(a,b)| a.len()!=b.len())
        {
            return Err("B6b real block core: prover/verifier sequence drift".into());
        }
        let n = result.b6b_open.as_ref().ok_or("missing B6b probe proof")?.len();
        return Err(format!("B6B_REAL_CORE_PROBE_ACCEPTED: {n} compact A/H bytes, verified M and native slots; intentionally stopped before frame transport"));
    }
    Ok(result)""" + s[end:]
    p.write_text(s)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("destination", type=Path)
    prepare(ap.parse_args().destination.resolve())
