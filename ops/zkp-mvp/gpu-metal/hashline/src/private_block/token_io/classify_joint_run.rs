//! Joint classifier run on the existing trained block circuit. The common
//! entry point has already checked the policy, public tables and block identities.
use super::super::super::joint_boundary::{self, Stage, VerifierRun};
use super::*;
use astra_column_multiproof::wide::JointWire;

fn trailer(tr: &Transcript, expected: Digest, index: usize) -> Result<(), String> {
    if position_tag(tr) != expected {
        return Err(format!(
            "joint classifier stage {index}: transcript trailer mismatch"
        ));
    }
    Ok(())
}

pub(super) fn verify(
    st: &ClassifyRunStatement,
    blocks: &mut dyn TokenBlocks,
    tables: &ClassifierTables,
    segments: &[Vec<u8>],
    passed: &[Option<VerifyPassed>],
    ntt: &NttTables,
    tr: &mut Transcript,
    binding: &Digest,
) -> Result<(), String> {
    use wire::joint::{BlockFrame, OUT_INDEX, TOTAL};
    if !st.is_joint() || segments.len() != TOTAL || st.l() != joint_boundary::BLOCKS {
        return Err("joint classifier run geometry".into());
    }
    let cp = &st.cp;
    let sh = st.sh();
    let tag = sh.hash_tag();
    let input = super::super::stage_in_c::layout(sh, cp);
    let b0 = st.boundary_spec(0)?;
    let (segment, root, end) = st.joint_in_geom(&input).decode_joint_in(
        sh,
        &segments[0],
        &st.in_root(),
        binding,
        &position_tag(tr),
    )?;
    let joint_cfg = joint_boundary::JointConfig::SHIELD_3B.with_leaf_rule(tag.leaf_rule());
    let mut run = VerifierRun::begin_with(joint_cfg, root, tr, binding, b0.scale())?;
    super::super::stage_in_c::verify_joint(
        &input,
        cp,
        tables,
        &segment,
        &b0,
        &st.in_spec,
        &st.in_root(),
        ntt,
        tr,
        &tag,
        &mut run.stage(Stage::InC),
    )?;
    trailer(tr, end, 0)?;

    let empty = pcs::OpeningZk::default();
    for (k, raw) in segments[1..OUT_INDEX].iter().enumerate() {
        let index = k + 1;
        let block = blocks.block(k)?;
        // [A26, D96] the pre-header pass taken only for this very (pinned) object at an equal shape
        verify_stage_block(st, k, &block, &st.stage_shape(k)?, passed[k].as_ref())?;
        let lay = st.block_layout(k)?;
        let (frame, end) = BlockFrame::decode(raw, &lay, index, binding, &position_tag(tr))?;
        tr.absorb_u64(b"pb-run-stage", index as u64);
        tr.absorb(b"pb-run-block", &st.block_digests[k]);
        let mut phases = timing::Phases::start();
        protocol::verify_core_joint(
            &st.stage_shape(k)?,
            &lay,
            &block,
            frame.view(&empty),
            ntt,
            tr,
            &mut phases,
            &mut run.stage(Stage::Block(k)),
        )?;
        trailer(tr, end, index)?;
        phases.report("verify", st.profile());
    }

    let output = super::super::stage_out_c::layout(sh, cp);
    let wire = JointWire::new(&joint_boundary::installed_tower_for(joint_cfg)?).map_err(str::to_owned)?;
    let (segment, proof, end) = st.joint_out_geom(&output).decode_joint_out(
        sh,
        &segments[OUT_INDEX],
        &wire,
        binding,
        &position_tag(tr),
    )?;
    super::super::stage_out_c::verify_joint(
        &output,
        cp,
        tables,
        st.verdict(),
        &segment,
        &st.boundary_spec(st.l())?,
        &mut run.stage(Stage::OutC),
        OUT_INDEX as u64,
        ntt,
        tr,
        &tag,
    )?;
    run.finish(tr, ntt, &proof)?;
    trailer(tr, end, OUT_INDEX)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prove(
    st: &ClassifyRunStatement,
    blocks: &mut dyn TokenBlocks,
    kept: Option<&[std::sync::Arc<super::super::super::run::fork::KeptBlock>]>,
    tables: &ClassifierTables,
    src: &mut dyn ClassifyRunSource,
    owner: CommittedZk,
    win: StageInWitness,
    first: Vec<i16>,
    outputs: Vec<Vec<i16>>,
    wout: StageOutCWitness,
    out_lay: StageLayout,
    cheating: bool,
    ntt: &NttTables,
    rng: &mut ZkRng,
    tr: &mut Transcript,
    tag: &zkp_core::hashtag::HashTag,
    binding: &Digest,
    dispatcher: &mut SegmentDispatcher<'_>,
    sink: &mut dyn FnMut(usize, Vec<u8>) -> Result<(), String>,
) -> Result<(ClassifyRunStats, Decommitment), String> {
    use std::time::Instant;
    use wire::joint::{BlockFrame, OUT_INDEX};
    let mut stats = ClassifyRunStats::default();
    let cp = &st.cp;
    let sh = st.sh();
    let timer = Instant::now();
    let b0 = st.boundary_spec(0)?;
    let planes: Vec<&[i16]> = std::iter::once(first.as_slice())
        .chain(outputs.iter().map(Vec::as_slice))
        .collect();
    let start = position_tag(tr);
    let joint_cfg = joint_boundary::JointConfig::SHIELD_3B.with_leaf_rule(tag.leaf_rule());
    let owner_j = joint_boundary::UnboundProver::prepare_runtime_with(joint_cfg, &planes, ntt)?;
    let (root, mut run) = owner_j.begin(tr, binding, b0.scale())?;
    let input = super::super::stage_in_c::layout(sh, cp);
    let (segment, decommitment) = super::super::stage_in_c::prove_joint(
        &input,
        cp,
        tables,
        win,
        &b0,
        &first,
        owner,
        ntt,
        rng,
        tr,
        tag,
        &mut run.stage(Stage::InC),
    )?;
    let raw = st.joint_in_geom(&input).encode_joint_in(
        sh,
        &segment,
        &root,
        binding,
        &start,
        &position_tag(tr),
    )?;
    dispatcher.send_raw(0, raw, &mut stats, sink)?;
    stats.prove_s.push(timer.elapsed().as_secs_f64());

    fn words(plane: &[i16]) -> Vec<Fp> {
        plane.iter().map(|x| Fp::from_i64(i64::from(*x))).collect()
    }
    let mut incoming = words(&first);
    for (k, output) in outputs.into_iter().enumerate() {
        let started = Instant::now();
        let mut ph = timing::Phases::start();
        let mut phases = Vec::new();
        let mut tick = Instant::now();
        let index = k + 1;
        let start = position_tag(tr);
        tr.absorb_u64(b"pb-run-stage", index as u64);
        tr.absorb(b"pb-run-block", &st.block_digests[k]);
        let block = blocks.block(k)?;
        let kept_block = kept
            .filter(|_| a26_kept_on())
            .and_then(|items| items.get(k))
            .map(|item| &**item);
        let checked = stage_block_kept(st, k, &block, !cheating, kept_block)?;
        let hints = protocol::CoreHints {
            checked: Some(&checked).filter(|_| a26_run_record_on()),
        };
        let lay = st.block_layout(k)?;
        let shape = st.stage_shape(k)?;
        let witness = src.witness_sealed(k, &block, &shape)?;
        let outgoing = words(&output);
        let core = protocol::prove_core_sealed_joint(
            &shape,
            &lay,
            &block,
            witness,
            [&incoming, &outgoing],
            ntt,
            rng,
            tr,
            &mut ph,
            &mut phases,
            &mut tick,
            hints,
            &mut run.stage(Stage::Block(k)),
        )?;
        let raw =
            BlockFrame::from_core(core)?.encode(&lay, index, binding, &start, &position_tag(tr))?;
        dispatcher.send_raw(index, raw, &mut stats, sink)?;
        incoming = outgoing;
        ph.report("prove", st.profile());
        stats.prove_s.push(started.elapsed().as_secs_f64());
    }
    let started = Instant::now();
    let start = position_tag(tr);
    let output = super::super::stage_out_c::prove_joint(
        &out_lay,
        cp,
        tables,
        wout,
        st.verdict(),
        &st.boundary_spec(st.l())?,
        &incoming,
        &mut run.stage(Stage::OutC),
        OUT_INDEX as u64,
        ntt,
        rng,
        tr,
        tag,
    )?;
    let proof = run.finish(tr, ntt)?;
    let wire = JointWire::new(&joint_boundary::installed_tower_for(joint_cfg)?).map_err(str::to_owned)?;
    let raw = st.joint_out_geom(&out_lay).encode_joint_out(
        sh,
        &output.seg,
        &wire,
        &proof,
        binding,
        &start,
        &position_tag(tr),
    )?;
    dispatcher.send_raw(OUT_INDEX, raw, &mut stats, sink)?;
    stats.prove_s.push(started.elapsed().as_secs_f64());
    Ok((stats, decommitment))
}
