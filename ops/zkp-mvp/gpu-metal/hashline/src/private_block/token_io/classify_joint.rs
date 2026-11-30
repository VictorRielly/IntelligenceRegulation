//! Statement geometry and conservative accounting for the joint classifier.
use super::run::WholeRun;
use crate::field::P;
use crate::private_block::joint_boundary::{installed_tower, BLOCKS, PLANES, SITES};
use std::fmt::Write;

/// Canonical words for the common prover and guest statement renderer.
pub(super) const ACCOUNTING_WORDS: &str = "whole-run-floor-97-bits-60-openings-column-plus-logup-derived-plus-pcs-field-and-sumcheck-plus-one-b6b-attached-tower-per-block-delta-half-bound-with-27-boundary-openings-at-the-unique-decoding-radius-d59-charged-though-replaced-plus-one-joint-boundary-tower-delta-half-bound-padded-dimension-33-openings-on-wire";

pub(super) fn geometry_words() -> Result<String, String> {
    let wire = installed_tower()?.wire_shapes();
    let mut words = format!(
        "joint-boundaries-{PLANES}-planes-{SITES}-sites-one-root-before-IN-C-one-opening-at-OUT-C"
    );
    for (name, shape) in [
        ("J", wire.source),
        ("W2", wire.w2),
        ("W3", wire.w3),
        ("W4", wire.w4),
    ] {
        write!(
            words,
            "/{name}-widthlog{}-depth{}-pad{}-queries{}-rows{}-lanes{}",
            shape.width().ilog2(),
            shape.depth(),
            shape.pads(),
            shape.checks(),
            shape.logical_rows(),
            shape.physical_lanes()
        )
        .expect("write to string");
    }
    Ok(words)
}

fn joint_error() -> Result<f64, String> {
    let wire = installed_tower()?.wire_shapes();
    let shapes = [wire.source, wire.w2, wire.w3, wire.w4];
    let [j, w2, w3] = wire.fold_rounds;
    let rounds = [j, w2, w3, 1];
    let weights = [2.0, 2.0, 2.0, 1.0];
    let field = (P as f64).powi(2);
    let mut error = 4096.0 / field;
    for ((shape, rounds), weight) in shapes.into_iter().zip(rounds).zip(weights) {
        let n = 1u64 << shape.depth();
        let k = (shape.width() + shape.pads()) as u64;
        let e = n
            .checked_sub(k)
            .ok_or("joint classifier: padded dimension exceeds the domain")?
            / 2;
        let miss = (1.0 - ((e + 1) as f64) / (n as f64)).powi(shape.checks() as i32);
        error += weight * miss + (rounds as f64) * (n as f64) / field;
    }
    Ok(error)
}

pub(super) fn account(run: &mut WholeRun, blocks: usize) -> Result<(), String> {
    if blocks != BLOCKS
        || run.openings != 7 + blocks + PLANES
        || run.block_regime_openings != PLANES
    {
        return Err("joint classifier: unexpected revision 2 accounting inputs".into());
    }
    // The charged scalar count includes every replaced sequential boundary.
    let extra = joint_error()?;
    run.omitted_log2 = (run.omitted_log2.exp2() + extra).log2();
    run.total_log2 = (run.total_log2.exp2() + extra).log2();
    run.floor_bits = (-run.total_log2).floor() as u32;
    if run.floor_bits != 97 || run.openings - PLANES != 33 {
        return Err(
            "joint classifier: derived floor or wire census differs from the registered words"
                .into(),
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn geometry_and_joint_allowance_match_the_independent_model() {
        let expected = concat!(
            "joint-boundaries-27-planes-54-sites-one-root-before-IN-C-one-opening-at-OUT-C",
            "/J-widthlog19-depth20-pad275-queries275-rows28-lanes30",
            "/W2-widthlog14-depth18-pad120-queries120-rows33-lanes68",
            "/W3-widthlog10-depth14-pad120-queries120-rows17-lanes36",
            "/W4-widthlog11-depth15-pad120-queries120-rows1-lanes2"
        );
        assert_eq!(geometry_words().unwrap(), expected);
        assert!((-joint_error().unwrap().log2() - 104.75215246052774).abs() < 1e-9);
    }
}
