import TowerBaseVerifyModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open ZK60.Exec (HIn Dig MTag)
open ZK60.B6b.TowerExec (Role)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 verifyBaseR)

theorem verify_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (dataKeys maskKeys : base_check.Keys) (shape : base_check.Shape)
    (dataLeaf : (tags (roleOf shape.role)).leaf = some (toExecDig dataKeys.leaf))
    (dataNode : (tags (roleOf shape.role)).node = dataKeys.node.map toExecDig)
    (maskLeaf : (tags .baseMask).leaf = some (toExecDig maskKeys.leaf))
    (maskNode : (tags .baseMask).node = maskKeys.node.map toExecDig)
    (root : RustDigest) (batch : base_check.Batch) (proof : base_check.Proof)
    (bits : System.Platform.numBits = 64) (supported : shape.code_log.val ≤ 32)
    (width : shape.width.val ≤ 2^32) (padWidth : shape.pads.val ≤ 2^32)
    (room : batch.transcript.counter.val + 1 + (shape.checks.val + 3) / 4 ≤ U64.max) : ∃ out,
      base_check.verify step hash dataKeys maskKeys shape root batch proof = ok out ∧
      observe modelTr out = verifyBaseR lrV2 H tags (shapeOf shape) (toExecDig root)
        (batchOf batch) (proofOf proof) := by
  obtain ⟨started, startRun, startView⟩ := start_refines step hash H agrees shape batch root
    proof.mask_root proof.mask_target (by omega)
  rw [verify_normalized]
  cases started with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_⟩
    · simp only [verifyNative, startRun, bind_ok, thenResult]
    · rw [verify_base_split]
      simp only [proofOf, ← startView, observe, Bind.bind, Option.bind]
  | Ok pair =>
    rcases pair with ⟨t, lambda⟩
    have accepted : startModel H (shapeOf shape) (batchOf batch) (toExecDig root)
        (toExecDig proof.mask_root) (toWord proof.mask_target) = some (modelTr t, toWord lambda) :=
      startView.symm
    have startFacts := startModel_accepted H (shapeOf shape) (batchOf batch) (toExecDig root)
      (toExecDig proof.mask_root) (toWord proof.mask_target) (modelTr t) (toWord lambda) accepted
    have count := startModel_counter H (shapeOf shape) (batchOf batch) (toExecDig root)
      (toExecDig proof.mask_root) (toWord proof.mask_target) (modelTr t) (toWord lambda) (by
        change batch.transcript.counter.val < U64.max; omega) accepted
    have tCount : t.counter.val = batch.transcript.counter.val + 1 := count
    obtain ⟨positions, ending, positionsRun, positionsView, positionsCount⟩ := positions_refines
      step hash H agrees shape t proof.message.deref proof.pads.deref bits supported width padWidth (by omega)
    simp only [MaskDirect.deref_values] at positionsView
    cases positions with
    | Err reason =>
      refine ⟨.Err reason, ?_, ?_⟩
      · simp only [verifyNative, startRun, bind_ok, thenResult, positionsRun, uncurry_apply_pair]
      · rw [verify_base_split]
        simp only [proofOf, ← startView, observe, Bind.bind, Option.bind]
        rw [← positionsView]
        simp only [observe]
    | Ok indices =>
      obtain ⟨out, finishRun, finishView⟩ := finish_refines step hash H agrees tags dataKeys maskKeys
        shape dataLeaf dataNode maskLeaf maskNode startFacts.1 startFacts.2.1 root batch proof lambda
        indices ending bits supported
      refine ⟨out, ?_, ?_⟩
      · simp only [verifyNative, startRun, bind_ok, thenResult, positionsRun, uncurry_apply_pair, finishRun]
      · rw [verify_base_split]
        simp only [proofOf, ← startView, observe, Bind.bind, Option.bind]
        rw [← positionsView]
        simp only [observe]
        exact finishView.trans (finish_model_eq_raw H tags shape root batch proof lambda indices ending)

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.verify_refines
