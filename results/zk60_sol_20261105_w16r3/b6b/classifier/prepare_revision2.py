"""Assemble the detached W16B6B /2 public development qualification candidate.

The explicit /2 selector uses W2 rate 1/8. Frozen /1 keeps rate 1/32 and its
original accounting and profile identity. Native qualification is separate.
"""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from integrated_base import NATIVE_REL, fixed_revision, git
from overlay import REPO, edit
from prepare_hardening import prepare as prepare_hardening


BLOCK = "W16B6B_SHIELD_T128_H24"
RUN = "RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV"
# The annotated w16b6b-dev-v1 tag. Freeze the commit, not a moving ref,
# so the one-argument proof preparer works after /1 has landed in hashline.
INTEGRATED_V1_BASE = "a9b7709603193dc90e29f856cf9ffd23d8ff9435"
TRANSPORT_V2 = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129/transport_v2.patch"
V2_FIGURE = "column-plus-logup-derived-plus-pcs-field-and-sumcheck-plus-one-b6b-attached-tower-per-block-delta-half-bound"
V2_WHOLE_RUN_WORDS = ("whole-run-floor-97-bits-60-openings-" + V2_FIGURE
                      + "-with-27-boundary-openings-at-the-unique-decoding-radius-d59")


def add_block_identity(pb):
    path = pb / "shape.rs"
    body = path.read_text()
    v1 = next(line for line in body.splitlines() if line.startswith(f"pub(crate) const {BLOCK}:"))
    spec = next(line for line in body.splitlines() if line.startswith("static W16B6B_SPEC:"))
    edit(path, [
        (v1 + "\n" + spec, v1 + "\n" + spec + "\n" + v1.replace(BLOCK, BLOCK+"_V2").replace('/1"', '/2"')
         + "\n" + spec.replace("W16B6B_SPEC", "W16B6B_SPEC_V2").replace(BLOCK, BLOCK+"_V2")
         + f'''\n\npub(crate) fn is_w16b6b_profile(profile: &str) -> bool {{
    matches!(profile, {BLOCK} | {BLOCK}_V2)
}}'''),
        (f"{{if profile == {BLOCK} {{return Some(&W16B6B_SPEC); }}",
         f"{{if profile == {BLOCK}_V2 {{return Some(&W16B6B_SPEC_V2); }} if profile == {BLOCK} {{return Some(&W16B6B_SPEC); }}"),
        (f"    profile == {BLOCK} || W16R2_PROFILES", "    is_w16b6b_profile(profile) || W16R2_PROFILES"),
        (f"if profile == {BLOCK} {{12}} else", "if is_w16b6b_profile(profile) {12} else"),
        (f"(profile == {BLOCK}).then_some(12)", "is_w16b6b_profile(profile).then_some(12)"),
        (f"(profile == {BLOCK}).then_some(8)", "is_w16b6b_profile(profile).then_some(8)"),
        (f"if profile == {BLOCK} {{(12,8)}} else", "if is_w16b6b_profile(profile) {(12,8)} else"),
        ('''/// A string that ends in `/1` is the pre-F12 version of the string with `/2`
/// in its place; this returns that successor.''', '''/// For the F12 migrations a string that ends in `/1` precedes its `/2`
/// counterpart. The two explicitly post-F12 W16B6B `/1` development IDs
/// remain live alongside W16B6B `/2`; their suffix is not an F12 marker.'''),
        ('''pub(crate) fn pre_f12_successor(profile: &str) -> Option<String> {
    profile.strip_suffix("/1")''', f'''pub(crate) fn pre_f12_successor(profile: &str) -> Option<String> {{
    if matches!(profile, {BLOCK} | super::run::{RUN}) {{ return None; }}
    profile.strip_suffix("/1")'''),
    ])


def add_run_identity(pb):
    path = pb / "run.rs"
    v1 = next(line for line in path.read_text().splitlines() if line.startswith(f"pub(crate) const {RUN}:"))
    edit(path, [
        (v1, v1 + "\n" + v1.replace(RUN, RUN+"_V2").replace('/1"', '/2"')),
        (f"pub(crate) fn w16r2_dev_classify_block(run: &str) -> Option<&'static str> {{\n",
         f'''pub(crate) fn w16r2_dev_classify_block(run: &str) -> Option<&'static str> {{
    if run == {RUN}_V2 {{
        return Some(super::shape::{BLOCK}_V2);
    }}
'''),
    ])
    tok = pb / "token_io"
    edit(tok / "classify_tied.rs", [
        (f" | super::super::run::{RUN} => Ok(TiedSource::Shieldstral)",
         f" | super::super::run::{RUN} | super::super::run::{RUN}_V2 => Ok(TiedSource::Shieldstral)"),
    ])
    classify = tok / "classify.rs"
    census = next(line for line in classify.read_text().splitlines() if f"v.push((super::super::run::{RUN}," in line)
    edit(classify, [
        (f"    if run_profile == super::super::run::{RUN} {{",
         f"    if matches!(run_profile, super::super::run::{RUN} | super::super::run::{RUN}_V2) {{"),
        (census, census + "\n" + census.replace(RUN, RUN+"_V2").replace(BLOCK, BLOCK+"_V2")),
    ])
    edit(pb / "s24_tests.rs", [
        (f"    v.push(super::range16_tests::built(super::shape::{BLOCK}));",
         f"    v.push(super::range16_tests::built(super::shape::{BLOCK}));\n    v.push(super::range16_tests::built(super::shape::{BLOCK}_V2));"),
        ("super::shape::W16_PROFILES.len() + super::shape::W16R2_PROFILES.len() + 1);",
         "super::shape::W16_PROFILES.len() + super::shape::W16R2_PROFILES.len() + 2);"),
        (f"if sh.profile == super::shape::{BLOCK} {{", "if super::shape::is_w16b6b_profile(sh.profile) {"),
    ])


def add_cli(pb):
    tok = pb / "token_io"
    cli_src = tok / "classify_cli.rs"
    edit(tok / "classify_w16r2.rs", [
        ('pub(crate) const DEV_W16B6B_SWITCH: &str = "--dev-w16b6b-public-content-only";',
         'pub(crate) const DEV_W16B6B_SWITCH: &str = "--dev-w16b6b-public-content-only";\n'
         'pub(crate) const DEV_W16B6B_V2_SWITCH: &str = "--dev-w16b6b-v2-public-content-only";'),
        (f"    if sh.profile == super::super::super::shape::{BLOCK} {{",
         f'''    if sh.profile == super::super::super::shape::{BLOCK}_V2 {{
        return Ok(super::super::super::run::{RUN}_V2);
    }}
    if sh.profile == super::super::super::shape::{BLOCK} {{'''),
        ('''pub(crate) fn wants_w16b6b(f: &[(String, String)]) -> bool {
    flag(f, DEV_W16B6B_SWITCH).is_some()
}''', f'''pub(crate) fn selected_w16b6b_block(f: &[(String, String)]) -> Result<Option<&'static str>, String> {{
    let v1 = flag(f, DEV_W16B6B_SWITCH).is_some();
    let v2 = flag(f, DEV_W16B6B_V2_SWITCH).is_some();
    if (v1 && v2) || ((v1 || v2) && wants_w16r2(f)) {{ return Err("choose one development profile".into()); }}
    Ok(if v2 {{ Some(super::super::super::shape::{BLOCK}_V2) }}
       else if v1 {{ Some(super::super::super::shape::{BLOCK}) }} else {{ None }})
}}'''),
        ("""pub(crate) fn load_export_w16b6b(path: &Path) -> Result<ExportPublic, String> {
    let pick = |seed: &Shape| {""",
         f"""pub(crate) fn load_export_w16b6b(path: &Path, block_profile: &'static str) -> Result<ExportPublic, String> {{
    use super::super::super::shape::{{{BLOCK}, {BLOCK}_V2}};
    let pick: fn(&Shape) -> Result<Shape, String> = match block_profile {{
        {BLOCK} => |seed| w16b6b_dev_seed_of(seed, {BLOCK}),
        {BLOCK}_V2 => |seed| w16b6b_dev_seed_of(seed, {BLOCK}_V2),
        _ => return Err("unknown compact classifier profile".into()),
    }};
    ExportPublic::load_keeping_at(path, pick, w16r2_dev_run_profile_of, false).map(|(p,_)| p)
}}

fn w16b6b_dev_seed_of(seed: &Shape, block_profile: &'static str) -> Result<Shape, String> {{"""),
        (f"let sh = Shape::accuracy_trained(super::super::super::shape::{BLOCK},", "let sh = Shape::accuracy_trained(block_profile,"),
        ("""        Ok(sh)
    };
    ExportPublic::load_keeping_at(path, pick, w16r2_dev_run_profile_of, false).map(|(p,_)| p)
}""", """        Ok(sh)
}"""),
        ("// [A25] the W16R2 development profile's tests (test code only)", f'''#[cfg(test)]
#[test]
fn compact_revision_selectors_never_alias() {{
    let f = |names: &[&str]| names.iter().map(|n| ((*n).to_owned(), "true".to_owned())).collect::<Vec<_>>();
    assert_eq!(selected_w16b6b_block(&f(&[])).unwrap(), None);
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16R2_SWITCH])).unwrap(), None);
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16B6B_SWITCH])).unwrap(), Some(super::super::super::shape::{BLOCK}));
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16B6B_V2_SWITCH])).unwrap(), Some(super::super::super::shape::{BLOCK}_V2));
    for pair in [[DEV_W16B6B_SWITCH, DEV_W16B6B_V2_SWITCH], [DEV_W16R2_SWITCH, DEV_W16B6B_SWITCH],
                 [DEV_W16R2_SWITCH, DEV_W16B6B_V2_SWITCH]] {{
        assert!(selected_w16b6b_block(&f(&pair)).is_err());
    }}
    let missing = Path::new("not-an-export");
    assert!(load_export_w16b6b(missing, super::super::super::shape::{BLOCK}).is_err());
    assert!(load_export_w16b6b(missing, super::super::super::shape::{BLOCK}_V2).is_err());
}}

// [A25] the W16R2 development profile's tests (test code only)'''),
    ])
    edit(cli_src, [
        ('''    if w16r2::wants_w16b6b(f) {
        if w16r2::wants_w16r2(f) { return Err("choose one development profile".into()); }
        w16r2::load_export_w16b6b(path)''', '''    if let Some(block) = w16r2::selected_w16b6b_block(f)? {
        w16r2::load_export_w16b6b(path, block)'''),
        (f"if st.profile() == super::super::run::{RUN} {{w16r2::B6B_DEV_SCOPE}}",
         "if super::super::shape::is_w16b6b_profile(st.sh().profile) {w16r2::B6B_DEV_SCOPE}"),
    ])
    switches = "&[w16r2::DEV_W16R2_SWITCH,w16r2::DEV_W16B6B_SWITCH]"
    src = cli_src.read_text()
    if src.count(switches) != 4:
        raise ValueError("the same development selectors must be present on exactly four public CLI entries")
    cli_src.write_text(src.replace(switches, switches[:-1] + ",w16r2::DEV_W16B6B_V2_SWITCH]"))


def select_core_by_revision(pb):
    base = pb / "block_compact.rs"
    edit(base, [
        ("    RowUnion,", "    Layout as WideLayout, RowUnion,"),
        (f"pub(super) fn enabled(sh: &Shape) -> bool {{ sh.profile == {BLOCK} }}",
         f"""pub(super) fn enabled(sh: &Shape) -> bool {{ super::shape::is_w16b6b_profile(sh.profile) }}

pub(super) fn revision2(sh: &Shape) -> bool {{ sh.profile == super::shape::{BLOCK}_V2 }}"""),
        ("""    let union = RowUnion::new(a.layout(), h.layout()).map_err(err)?;
    let first = Geometry::from_layouts(union, policy(275), 21, 1<<15, policy(120), 20).map_err(err)?;""",
         """    tower_at(a.layout(), h.layout(), revision2(lay.shape()))
}

// /2 fixes the measured rate 1/8; the /1 geometry is unchanged.
const V2_W2_CHECKS: usize = 138;
const V2_W2_CODE_LOG: u32 = 18;

fn tower_at(a: WideLayout, h: WideLayout, v2: bool) -> Result<Tower, String> {
    let union = RowUnion::new(a, h).map_err(err)?;
    let (w2_checks, w2_code_log) = if v2 { (V2_W2_CHECKS, V2_W2_CODE_LOG) } else { (120, 20) };
    let first = Geometry::from_layouts(union, policy(275), 21, 1<<15, policy(w2_checks), w2_code_log).map_err(err)?;"""),
        ("    Tower::new(first,", "    let tower = Tower::new(first,"),
        ("    ).map_err(err)\n}\n\npub(super) struct Source {",
         """    ).map_err(err)?;
    let s = tower.wire_shapes();
    let geometry = |x: zk60_b6b_opening_dev::row_fold::native::Shape| (x.width(), x.pads(), x.checks(), x.depth());
    if geometry(s.a) != geometry(s.h) { return Err("W16B6B sources have inconsistent code geometry".into()); }
    Ok(if v2 { tower.allow_zero_draws() } else { tower })
}

pub(super) struct Source {"""),
        ("    masks: super::argument::CompactSlotMasks,", "    masks: Option<super::argument::CompactSlotMasks>,"),
        ("""        data.truncate(mask_base * lay.n());
        let (packed, masks) = schedules(lay)?[usize::from(is_h)]
            .prepare_data_and_site_masks(&data, &mut coins).map_err(err)?;""",
         """        let schedule = schedules(lay)?[usize::from(is_h)];
        let (packed, masks) = if revision2(lay.shape()) {
            data.truncate(mask_base * lay.n());
            let (packed, masks) = schedule.prepare_data_and_site_masks(&data, &mut coins).map_err(err)?;
            (packed, Some(super::argument::CompactSlotMasks::new(mask_base, masks)))
        } else {
            (schedule.prepare_prover(&mut data, &mut coins).map_err(err)?, None)
        };"""),
        ("masks: super::argument::CompactSlotMasks::new(mask_base, masks)", "masks"),
        ("pub(super) fn slot_masks(&self) -> &super::argument::CompactSlotMasks { &self.masks }",
         "pub(super) fn slot_masks(&self) -> Option<&super::argument::CompactSlotMasks> { self.masks.as_ref() }"),
        ("self.masks.host_bytes()", "self.masks.as_ref().map_or(0, super::argument::CompactSlotMasks::host_bytes)"),
    ])
    edit(pb / "argument.rs", [
        ("|| !super::block_compact::enabled(ctx.lay.shape())", "|| !super::block_compact::revision2(ctx.lay.shape())"),
    ])
    edit(pb / "protocol.rs", [
        ("""        if let (Some(a), Some(h)) = (&a_wide, &h_wide) {
            super::argument::argument_with_compact_masks(&mut side, &ctx, tr, ph, checked, [a.slot_masks(), h.slot_masks()])?""",
         """        if super::block_compact::revision2(sh) {
            let a = a_wide.as_ref().and_then(|c| c.slot_masks()).ok_or("missing compact A slot masks")?;
            let h = h_wide.as_ref().and_then(|c| c.slot_masks()).ok_or("missing compact H slot masks")?;
            super::argument::argument_with_compact_masks(&mut side, &ctx, tr, ph, checked, [a, h])?"""),
    ])


def add_accounting(pb):
    # Derive from the same tower geometry as the verifier. The source rows
    # and site counts are fixed for the installed layout, including /2.
    edit(pb / "block_compact.rs", [
        ("/// W16B6B checked accounting", '''pub(super) fn classifier_tower_error(sh: &Shape) -> f64 {
    if !enabled(sh) { return 0.0; }
    if !revision2(sh) { return tower_error(); }
    static V2: std::sync::OnceLock<f64> = std::sync::OnceLock::new();
    *V2.get_or_init(|| {
        let layout = |rows: usize, sites| WideLayout::new(20, rows << 14, sites).expect("fixed installed W16B6B schedule");
        let tower = tower_at(layout(2280, 111), layout(2516, 44), true).expect("fixed installed W16B6B tower");
        tower_error_of(&tower)
    })
}

/// W16B6B checked accounting'''),
        ("    fn b6b_tower_allowance_is_the_itemised_sum_of_its_wire_shapes()", '''    fn b6b_v2_is_a_separate_opt_in_with_exact_opening_counts() {
        let c = shape::NormCalibration {
            tn: 9, cn_a: 848, cn_m: 1716, ceps: 2439,
            sh_ao: 7, sh_qkv: 8, sh_s: 7, sh_o: 9, sh_g: 8, sh_h: 16, sh_z: 8,
        };
        let v1 = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24, &c, 9, 20).unwrap();
        let v2 = Shape::accuracy_trained(shape::W16B6B_SHIELD_T128_H24_V2, &c, 9, 20).unwrap();
        assert!(!revision2(&v1) && revision2(&v2));
        assert_ne!(v1.hash_tag(), v2.hash_tag());
        assert!(run::RunShape::new(v1.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV).is_ok());
        assert!(run::RunShape::new(v2.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2).is_ok());
        assert!(run::RunShape::new(v1.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2).is_err());
        assert!(run::RunShape::new(v2.clone(), 26, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV).is_err());
        assert!(!run::CLASSIFY_RUN_PROFILES.contains(&run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2));
        let mut v1_col = vec![0.0; 7];
        let mut v2_col = vec![0.0; 7];
        let (v1_special, _) = crate::private_block::token_io::run::push_classifier_block_openings(&v1, 26, &mut v1_col);
        let (v2_special, _) = crate::private_block::token_io::run::push_classifier_block_openings(&v2, 26, &mut v2_col);
        assert_eq!((v1_col.len(), v1_special), (112, 79));
        assert_eq!((v2_col.len(), v2_special), (60, 27));
        // The shared token-run accountant still has its original rule.
        let mut other = vec![0.0; 7];
        let (other_special, _) = crate::private_block::token_io::run::push_block_openings(&v2, 26, &mut other);
        assert_eq!((other.len(), other_special), (112, 79));
        let tower_v1 = tower(&Layout::for_shape(&v1).unwrap()).unwrap();
        let tower_v2 = tower(&Layout::for_shape(&v2).unwrap()).unwrap();
        let g1 = tower_v1.wire_shapes().w2;
        let g2 = tower_v2.wire_shapes().w2;
        assert_eq!((g1.width(), g1.pads(), g1.checks(), g1.depth()), (1<<15, 120, 120, 20));
        assert_eq!((g2.width(), g2.pads(), g2.checks(), g2.depth()), (1<<15, 138, 138, 18));
        assert_eq!(g1.logical_rows(), g2.logical_rows());
        assert_eq!(tower_v1.wire_shapes().fold_rounds, tower_v2.wire_shapes().fold_rounds);
        assert_eq!(classifier_tower_error(&v2), tower_error_of(&tower_v2));
    }

    #[test]
    fn b6b_tower_allowance_is_the_itemised_sum_of_its_wire_shapes()'''),
        ("    #[test]\n    fn b6b_v2_is_a_separate_opt_in_with_exact_opening_counts()", f'''    #[test]
    fn b6b_v2_parameter_words_match_the_coordinator_text() {{
        // Public test statement with the installed T128 geometry and D27
        // tier. No witness, published proof or checkpoint is generated.
        let (st, _, _) = classify::census_classify_statement(run::{RUN}_V2, 26);
        let line = st.parameter_line().unwrap();
        let words = line.split('/').find(|part| part.starts_with("whole-run-floor-")).unwrap();
        assert_eq!(words, "{V2_WHOLE_RUN_WORDS}");
        println!("W16B6B_V2_WHOLE_RUN={{words}}");
    }}

    #[test]
    fn b6b_v2_is_a_separate_opt_in_with_exact_opening_counts()'''),
    ])
    tok = pb / "token_io"
    edit(tok / "run.rs", [
        ("/// the explicit PCS-field-and-sumcheck bound", '''/// Price only the retained commitments here in /2. The classifier caller
/// adds the complete tower allowance separately. The shared token-run rule
/// and the legacy classifier rule are not changed.
pub(crate) fn push_classifier_block_openings(sh: &Shape, l: usize, col: &mut Vec<f64>) -> (usize, f64) {
    if !super::super::block_compact::revision2(sh) { return push_block_openings(sh, l, col); }
    let mask = mask_opening_log2();
    for _ in 0..l { col.push(mask); }
    let r = sh.column_regime();
    let edge = regular_opening_log2(r, sh.endpoint_log_n, sh.endpoint_inv_rate, sh.opened_cols);
    for _ in 0..=l { col.push(edge); }
    let field = regular_opening_field_log2(r, sh.endpoint_log_n, sh.endpoint_inv_rate);
    (l + 1, (l + 1) as f64 * field.exp2())
}

/// the explicit PCS-field-and-sumcheck bound'''),
        ('''pub(crate) fn whole_run_words(w: &WholeRun, figure: &str) -> String {
    let base''', f'''pub(crate) fn whole_run_words(w: &WholeRun, figure: &str) -> String {{
    whole_run_words_in_scope(w, figure, "block-and-boundary")
}}

pub(crate) fn classifier_whole_run_words(sh: &Shape, w: &WholeRun) -> String {{
    if super::super::block_compact::revision2(sh) {{
        return whole_run_words_in_scope(w, "{V2_FIGURE}", "boundary");
    }}
    whole_run_words(w, "column-plus-logup-derived-plus-pcs-field-and-sumcheck-bound")
}}

fn whole_run_words_in_scope(w: &WholeRun, figure: &str, openings: &str) -> String {{
    let base'''),
        ("-with-{}-block-and-boundary-openings-at-the-unique-decoding-radius-d59",
         "-with-{}-{openings}-openings-at-the-unique-decoding-radius-d59"),
    ])
    edit(tok / "classify.rs", [
        ("super::run::push_block_openings(sh, l, &mut col)",
         "super::run::push_classifier_block_openings(sh, l, &mut col)"),
        ("+ if super::super::block_compact::enabled(sh) {l as f64 * super::super::block_compact::tower_error()} else {0.0};",
         "+ l as f64 * super::super::block_compact::classifier_tower_error(sh);"),
        ('super::run::whole_run_words(&self.whole_run, "column-plus-logup-derived-plus-pcs-field-and-sumcheck-bound")',
         'super::run::classifier_whole_run_words(sh, &self.whole_run)'),
    ])
    edit(pb / "block_compact.rs", [
        ('''    let lines = (s.fold_rounds[0] << s.a.depth()) + (s.fold_rounds[1] << s.w2.depth())
        + (s.fold_rounds[2] << s.w3.depth()) + (1usize << s.w4.depth());''',
         '''    let lines = ((s.fold_rounds[0] as u64) << s.a.depth()) + ((s.fold_rounds[1] as u64) << s.w2.depth())
        + ((s.fold_rounds[2] as u64) << s.w3.depth()) + (1u64 << s.w4.depth());'''),
    ])


def prepare_tagged(work, integrated_base=INTEGRATED_V1_BASE):
    hashline = prepare_hardening(work, pending=True, integrated_base=integrated_base)
    pb = hashline / "src/private_block"
    add_block_identity(pb)
    add_run_identity(pb)
    add_cli(pb)
    select_core_by_revision(pb)
    add_accounting(pb)
    # Astra owns the wire hook. A shared framing family never supplies the
    # native statement identity or geometry.
    subprocess.run(["git", "apply", "--check", str(TRANSPORT_V2)], cwd=hashline, check=True)
    subprocess.run(["git", "apply", str(TRANSPORT_V2)], cwd=hashline, check=True)
    return hashline


def prepare(work, integrated_base=INTEGRATED_V1_BASE):
    work = Path(work).resolve()
    base = fixed_revision(integrated_base)
    # For a pure /1 base keep the original full integration-manifest check.
    if git("rev-parse", f"{base}:{NATIVE_REL}") == git("rev-parse", f"{INTEGRATED_V1_BASE}:{NATIVE_REL}"):
        return prepare_tagged(work, base)

    # D84 is a separately reviewed additive tree. Compose its exact
    # committed bytes, not the benchmark worktree, with the tagged /2 delta.
    sys.path.insert(0, str(Path(__file__).resolve().parent / "d84"))
    from rehearse_revision2_speed import composed, extract_reviewed_speed

    with TemporaryDirectory(prefix="integrated-speed-v1-", dir=work.parent) as temp:
        source, expected = extract_reviewed_speed(Path(temp), base)
        composed(work, source, expected, revision_prepare=prepare_tagged)
    return work / "hashline"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--integrated-base", default=INTEGRATED_V1_BASE,
                    help="full commit ID of the pinned /1 or independently gated D84 native base")
    args = ap.parse_args()
    print(prepare(args.work, args.integrated_base))
