//! **[A25] THE W16R2 DEVELOPMENT CLASSIFIER PROFILE** (lane A25, 2026-11-07, the media app's
//! speed lane; `results/zk60_a25_app_20261107/README.md`). A `#[path]` child of
//! `classify_cli.rs`.
//!
//! The classifier run (stage IN-C, the 26 Shieldstral blocks, stage OUT-C on one transcript,
//! the verdict public) with its BLOCKS at the opt-in, unregistered W16R2 block profile
//! (`shape::W16R2_SHIELD_T128_H24`: D59, W16 at code rate 1/2, `Q = 280`) instead of the
//! registered R13 one (`R13_SHIELD_T128_H24`). The run profile is its own string
//! ([`super::super::super::run::RUN_PROFILE_CLASSIFY_W16R2_SHIELD_T128_DEV`]), so its own
//! transcript domain, run seed domain and trained statement identity; the stages IN-C and
//! OUT-C, the input endpoint, the policies, the tied tables and the chunk plan are the R13
//! classifier's, unchanged.
//!
//! **How a run gets it.** Only through the explicit switch [`DEV_W16R2_SWITCH`] on `prove`,
//! `verify`, `input-owner`, `label`, `serve` and `check-serve`. With the switch the export's
//! own seed shape (the registered R13 Shieldstral T128 shape) is mapped to its W16R2 twin
//! ([`w16r2_dev_seed_of`]: the same geometry, calibration, `f_e` and gate seed, every field
//! compared) and the digest pass loads every layer through the same checked `load_layer` at
//! that shape (`ExportPublic::load_keeping_at`): the same block objects, the same digests.
//! Without it every command is byte for byte what it was. A verifier must be given the switch
//! to load the export under this profile, and it pins the W16R2 trained statement identity
//! (`--expect-statement`), which names both profiles; an R13 verifier refuses a W16R2 receipt
//! and the reverse (the statement's re-render, then the transcript).
//!
//! **Scope (the rulings this respects).** A DEVELOPMENT profile for PUBLIC development posts
//! of the media app only. It is NOT registered for real content: efficiency plan A10
//! ("register W16R2 for real content") waits for the W16R2 privacy gate on GPU-made bundles,
//! D60's conditions and Victor's ruling. D58's privacy statement covers the named r16b CPU
//! binary only; nothing here is a privacy acceptance, and nothing here is production (D63).
//! The statement says so in its `scope`.

use super::*;
use super::super::super::shape::{W16R2_SHIELD_T128_H24, R13_SHIELD_T128_H24};

/// **the switch** that opts one command into the W16R2 development classifier profile
pub(crate) const DEV_W16R2_SWITCH: &str = "--dev-w16r2-public-content-only";
pub(crate) const DEV_W16B6B_SWITCH: &str = "--dev-w16b6b-public-content-only";
pub(crate) const DEV_W16B6B_V2_SWITCH: &str = "--dev-w16b6b-v2-public-content-only";
pub(crate) const DEV_W16B6J_SWITCH: &str = "--dev-w16b6j-public-content-only";
pub(crate) const DEV_W16B6J_V2_SWITCH: &str = "--dev-w16b6j-v2-public-content-only";
pub(crate) const B6B_DEV_SCOPE: &str = "W16B6B unregistered public-content development proof with a compact A/H tower and W16B1 boundaries. Not production or a privacy acceptance.";

/// the statement's `scope` under a W16R2 development profile (every other profile keeps the
/// scope it had, byte for byte)
pub(crate) const DEV_SCOPE: &str = "a DEVELOPMENT classifier proof (lane A25) under the UNREGISTERED W16R2 development run profile (blocks at W16R2_SHIELD_T128_H24: D59 rate 1/2, Q 280): for PUBLIC development content only; not registered for real content (efficiency plan A10 awaits the W16R2 privacy gate on GPU-made bundles, D60's conditions and Victor's ruling); the approved integer model's verdict on the content under a pre-registered policy; the margin row and the embedding re-derived from the pinned tied tensor; one external endpoint; the verdict bit and the content length are public (D45); NOT a privacy acceptance; not production (D63)";

/// the W16R2 twin of each R13 seed this switch admits (the export's own block profile, then
/// the block profile the development run is proved at)
fn twins() -> Vec<(&'static str, &'static str)> {
    #[allow(unused_mut)]
    let mut v = vec![(R13_SHIELD_T128_H24, W16R2_SHIELD_T128_H24)];
    // test builds: the R13 h24 development rung's W16R2 twin (the public R13 loader fixture)
    #[cfg(test)]
    v.push((super::super::super::shape::R13_RUNG_H24, super::super::super::shape::W16R2_RUNG_H24));
    v
}

/// **the export's seed mapped to its W16R2 twin**: the export's own seed must be an R13 shape
/// this switch admits; the twin is built through the same R13 door (`Shape::accuracy_trained`)
/// at the seed's calibration, `f_e` and gate seed, passes the trained class, and must equal
/// the seed in every field but the profile, the name and the PCS's rate and `Q` (refused by
/// name otherwise, before any layer is read)
pub(crate) fn w16r2_dev_seed_of(seed: &Shape) -> Result<Shape, String> {
    let block = twins().into_iter().find(|(r13, _)| *r13 == seed.profile).map(|(_, w)| w).ok_or_else(|| {
        format!("{DEV_W16R2_SWITCH}: the export's block profile {} has no W16R2 development twin (this build admits the R13 Shieldstral T128 export only)", seed.profile)
    })?;
    let sh = Shape::accuracy_trained(block, &seed.norm_calibration(), seed.f_e, seed.accuracy_gate_shift).map_err(|e| format!("{DEV_W16R2_SWITCH}: the W16R2 twin of {}: {e}", seed.profile))?;
    sh.check_trained_class()?;
    let geo = |s: &Shape| ((s.tokens, s.width, s.hidden, s.q_heads, s.head_dim, s.kv_heads, s.log_cols), (s.f_e, s.accuracy_gate_shift, s.t_pad, s.d_pad, s.f_pad, s.trained_calibration));
    if geo(&sh) != geo(seed) || sh.norm_calibration() != seed.norm_calibration() || sh.accuracy_stack() != seed.accuracy_stack() || sh.accuracy_registry() != seed.accuracy_registry() || sh.q_pad() != seed.q_pad() {
        return Err(format!("{DEV_W16R2_SWITCH}: the W16R2 twin {} differs from the export's seed {} outside the profile and the PCS geometry", sh.profile, seed.profile));
    }
    if !super::super::super::shape::is_w16r2_profile(sh.profile) {
        return Err(format!("{DEV_W16R2_SWITCH}: {} is not a W16R2 profile", sh.profile));
    }
    Ok(sh)
}

/// the W16R2 development classifier run profile of a W16R2 twin block shape
pub(crate) fn w16r2_dev_run_profile_of(sh: &Shape) -> Result<&'static str, String> {
    if sh.profile == super::super::super::shape::W16B6B_SHIELD_T128_H24_V2 {
        return Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2);
    }
    if sh.profile == super::super::super::shape::W16B6B_SHIELD_T128_H24 {
        return Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV);
    }
    #[cfg(test)]
    if sh.profile == super::super::super::shape::W16R2_RUNG_H24 {
        return Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16R2_RUNG_H24_TEST);
    }
    super::super::super::run::W16R2_DEV_CLASSIFY_RUN_PROFILES
        .iter()
        .find(|(_, b)| *b == sh.profile)
        .map(|(r, _)| *r)
        .ok_or_else(|| format!("{DEV_W16R2_SWITCH}: no W16R2 development classifier run profile names the block profile {}", sh.profile))
}

/// **the digest pass under the W16R2 development profile** (`keep`: every block kept, the
/// servers' form): `ExportPublic::load_keeping_at` with the twin of the export's seed
pub(crate) fn load_export_w16r2(path: &Path, keep: bool) -> Result<(ExportPublic, Vec<BlockPublic>), String> {
    ExportPublic::load_keeping_at(path, w16r2_dev_seed_of, w16r2_dev_run_profile_of, keep)
}

pub(crate) fn wants_joint(f: &[(String, String)]) -> bool {
    flag(f, DEV_W16B6J_SWITCH).is_some()
}

pub(crate) fn wants_joint_v2(f: &[(String, String)]) -> bool {
    flag(f, DEV_W16B6J_V2_SWITCH).is_some()
}

pub(crate) fn load_export_joint(path: &Path) -> Result<ExportPublic, String> {
    use super::super::super::shape::W16B6B_SHIELD_T128_H24_V2;
    let select_run = |shape: &Shape| {
        if shape.profile != W16B6B_SHIELD_T128_H24_V2 {
            return Err("joint classifier requires compact revision 2 blocks".into());
        }
        Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV)
    };
    ExportPublic::load_keeping_at(path, |seed| w16b6b_dev_seed_of(seed, W16B6B_SHIELD_T128_H24_V2), select_run, false)
        .map(|(public, _)| public)
}

pub(crate) fn load_export_joint_v2(path: &Path) -> Result<ExportPublic, String> {
    use super::super::super::shape::W16B6B_SHIELD_T128_H24_V3;
    let select_run = |shape: &Shape| {
        if shape.profile != W16B6B_SHIELD_T128_H24_V3 {
            return Err("joint v2 classifier requires salted-leaf compact revision 3 blocks".into());
        }
        Ok(super::super::super::run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2)
    };
    ExportPublic::load_keeping_at(path, |seed| w16b6b_dev_seed_of(seed, W16B6B_SHIELD_T128_H24_V3), select_run, false)
        .map(|(public, _)| public)
}

pub(crate) fn selected_w16b6b_block(f: &[(String, String)]) -> Result<Option<&'static str>, String> {
    let v1 = flag(f, DEV_W16B6B_SWITCH).is_some();
    let v2 = flag(f, DEV_W16B6B_V2_SWITCH).is_some();
    if [v1, v2, wants_w16r2(f), wants_joint(f), wants_joint_v2(f)].into_iter().filter(|on| *on).count() > 1 { return Err("choose one development profile".into()); }
    Ok(if v2 { Some(super::super::super::shape::W16B6B_SHIELD_T128_H24_V2) }
       else if v1 { Some(super::super::super::shape::W16B6B_SHIELD_T128_H24) } else { None })
}

pub(crate) fn load_export_w16b6b(path: &Path, block_profile: &'static str) -> Result<ExportPublic, String> {
    use super::super::super::shape::{W16B6B_SHIELD_T128_H24, W16B6B_SHIELD_T128_H24_V2};
    let pick: fn(&Shape) -> Result<Shape, String> = match block_profile {
        W16B6B_SHIELD_T128_H24 => |seed| w16b6b_dev_seed_of(seed, W16B6B_SHIELD_T128_H24),
        W16B6B_SHIELD_T128_H24_V2 => |seed| w16b6b_dev_seed_of(seed, W16B6B_SHIELD_T128_H24_V2),
        _ => return Err("unknown compact classifier profile".into()),
    };
    ExportPublic::load_keeping_at(path, pick, w16r2_dev_run_profile_of, false).map(|(p,_)| p)
}

fn w16b6b_dev_seed_of(seed: &Shape, block_profile: &'static str) -> Result<Shape, String> {
        if seed.profile != R13_SHIELD_T128_H24 {
            return Err("B6b classifier only admits the pinned Shieldstral T128 export".into());
        }
        let compare = w16r2_dev_seed_of(seed)?;
        let sh = Shape::accuracy_trained(block_profile,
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
}

/// whether a command's flags carry the switch
pub(crate) fn wants_w16r2(f: &[(String, String)]) -> bool {
    flag(f, DEV_W16R2_SWITCH).is_some()
}

/// whether `run_profile` is a W16R2 development classifier run profile
pub(crate) fn is_dev(run_profile: &str) -> bool {
    super::super::super::run::is_w16r2_dev_classify_run_profile(run_profile)
}

#[cfg(test)]
#[test]
fn compact_revision_selectors_never_alias() {
    let f = |names: &[&str]| names.iter().map(|n| ((*n).to_owned(), "true".to_owned())).collect::<Vec<_>>();
    assert_eq!(selected_w16b6b_block(&f(&[])).unwrap(), None);
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16R2_SWITCH])).unwrap(), None);
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16B6B_SWITCH])).unwrap(), Some(super::super::super::shape::W16B6B_SHIELD_T128_H24));
    assert_eq!(selected_w16b6b_block(&f(&[DEV_W16B6B_V2_SWITCH])).unwrap(), Some(super::super::super::shape::W16B6B_SHIELD_T128_H24_V2));
    for pair in [[DEV_W16B6B_SWITCH, DEV_W16B6B_V2_SWITCH], [DEV_W16R2_SWITCH, DEV_W16B6B_SWITCH],
                 [DEV_W16R2_SWITCH, DEV_W16B6B_V2_SWITCH]] {
        assert!(selected_w16b6b_block(&f(&pair)).is_err());
    }
    let missing = Path::new("not-an-export");
    assert!(load_export_w16b6b(missing, super::super::super::shape::W16B6B_SHIELD_T128_H24).is_err());
    assert!(load_export_w16b6b(missing, super::super::super::shape::W16B6B_SHIELD_T128_H24_V2).is_err());
}

// [A25] the W16R2 development profile's tests (test code only)
#[cfg(test)]
#[path = "classify_w16r2_tests.rs"]
mod tests;

#[cfg(test)]
#[test]
fn joint_profile_uses_its_own_run_selector_and_the_revision_two_block() {
    use super::super::super::{run, shape};
    let flags = [DEV_W16R2_SWITCH, DEV_W16B6B_SWITCH, DEV_W16B6B_V2_SWITCH, DEV_W16B6J_SWITCH];
    for mask in 0u32..16 {
        let arguments: Vec<_> = flags.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, flag)| (flag.to_string(), "true".to_owned())).collect();
        let result = selected_w16b6b_block(&arguments);
        assert_eq!(result.is_err(), mask.count_ones() > 1);
        if mask == 8 {
            assert!(wants_joint(&arguments));
            assert_eq!(result.unwrap(), None);
        }
    }
    let joint = run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV;
    assert_ne!(joint, run::RUN_PROFILE_CLASSIFY_W16B6B_SHIELD_T128_DEV_V2);
    assert_eq!(run::w16r2_dev_classify_block(joint), Some(shape::W16B6B_SHIELD_T128_H24_V2));
    assert!(run::is_classify_run_profile(joint));
    assert_eq!(super::super::classify::chunk_overlap_of(joint).unwrap(), 8);
    let registry = super::super::classify::registered_classify_runs();
    let matches: Vec<_> = registry.iter().filter(|(profile, _)| *profile == joint).collect();
    assert_eq!(matches.len(), 1);
    assert_eq!(matches[0].1.profile, shape::W16B6B_SHIELD_T128_H24_V2);

    // D109: J v2 switch selects RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2 -> W16B6B_SHIELD_T128_H24_V3 (SaltedColumn)
    let v2_flags = vec![(DEV_W16B6J_V2_SWITCH.to_string(), "true".to_owned())];
    assert!(wants_joint_v2(&v2_flags));
    assert!(!wants_joint(&v2_flags));
    assert_eq!(selected_w16b6b_block(&v2_flags).unwrap(), None);
    let both_j = vec![
        (DEV_W16B6J_SWITCH.to_string(), "true".to_owned()),
        (DEV_W16B6J_V2_SWITCH.to_string(), "true".to_owned()),
    ];
    assert!(selected_w16b6b_block(&both_j).is_err());
    let joint_v2 = run::RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV_V2;
    assert_ne!(joint_v2, joint);
    assert_eq!(run::w16r2_dev_classify_block(joint_v2), Some(shape::W16B6B_SHIELD_T128_H24_V3));
    assert!(run::is_classify_run_profile(joint_v2));
    assert_eq!(super::super::classify::chunk_overlap_of(joint_v2).unwrap(), 8);
    let matches_v2: Vec<_> = registry.iter().filter(|(profile, _)| *profile == joint_v2).collect();
    assert_eq!(matches_v2.len(), 1);
    assert_eq!(matches_v2[0].1.profile, shape::W16B6B_SHIELD_T128_H24_V3);
    assert_eq!(matches_v2[0].1.hash_tag().leaf_rule(), zkp_core::hashtag::LeafRule::SaltedColumn);
}
