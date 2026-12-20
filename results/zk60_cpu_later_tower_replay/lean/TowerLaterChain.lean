import TowerLaterReplay

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 210000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr MTag)
open ZK60.B6b.TowerExec (Role LaterTail BaseP)
open ZK60.J.Blk (laterV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR laterChainR)
open SlotVerify (HashAgrees)
open CpuMerkleAuthenticate (RustDigest)

def runLaterChain {Backend Merkle : Type} (step : StepHash Backend) (hash : Backend)
    (impl : cpu_merkle_authenticate.MerkleHash Merkle) (merkle : Merkle)
    (wireW2 wireW3 : later_rung.Transition) (w2Root : RustDigest) (w2 : first_bat.OutgoingBatch)
    (w2Proof w3Proof : later_rung.DecodedLater)
    (base : first_bat.OutgoingBatch → RustDigest → Result (Option Tr)) : Result (Option Tr) := do
  let middle ← later_rung.replay_later step impl hash merkle wireW2 w2Root w2 w2Proof
  match middle with
  | .Err _ => ok none
  | .Ok w3 =>
    let last ← later_rung.replay_later step impl hash merkle wireW3 w2Proof.next_root w3 w3Proof
    match last with
    | .Err _ => ok none
    | .Ok w4 => base w4 w3Proof.next_root

private theorem w2_draws (tags : Role → MTag) (wire : later_rung.Transition)
    (shape : LaterShapeAgrees tags ⟨laterV2.w2, laterV2.w3⟩ 21 wire) :
    laterDraws wire = 319 := by
  obtain ⟨_, _, _, checks, _, _, _⟩ :=
    later_shape_fields tags ⟨laterV2.w2, laterV2.w3⟩ 21 wire shape
  rw [laterDraws, checks, shape.rowVars]
  decide +kernel

private theorem w3_draws (tags : Role → MTag) (wire : later_rung.Transition)
    (shape : LaterShapeAgrees tags ⟨laterV2.w3, laterV2.w4⟩ 21 wire) :
    laterDraws wire = 278 := by
  obtain ⟨_, _, _, checks, _, _, _⟩ :=
    later_shape_fields tags ⟨laterV2.w3, laterV2.w4⟩ 21 wire shape
  rw [laterDraws, checks, shape.rowVars]
  decide +kernel

/-- The first transition's bound gives room for W2, W3, and the final BASE call. -/
theorem installed_later_chain_refines {Backend Merkle : Type}
    (step : StepHash Backend) (hash : Backend) (impl : cpu_merkle_authenticate.MerkleHash Merkle) (merkle : Merkle)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (merkleAgrees : CpuMerkleAuthenticate.HashAgrees impl merkle H)
    (tags : Role → MTag) (wireW2 wireW3 : later_rung.Transition)
    (shapeW2 : LaterShapeAgrees tags ⟨laterV2.w2, laterV2.w3⟩ 21 wireW2)
    (shapeW3 : LaterShapeAgrees tags ⟨laterV2.w3, laterV2.w4⟩ 21 wireW3)
    (w2Root : RustDigest) (w2 : first_bat.OutgoingBatch) (firstCount : w2.tr.counter.val ≤ 628)
    (w2Proof w3Proof : later_rung.DecodedLater) (baseProof : BaseP)
    (base : first_bat.OutgoingBatch → RustDigest → Result (Option Tr))
    (baseRefines : ∀ batch root, batch.tr.counter.val + 31 ≤ U64.max →
      base batch root = ok (verifyBaseR lrV2 H tags laterV2.w4 (toExecDig root) (readBatch batch) baseProof)) :
    runLaterChain step hash impl merkle wireW2 wireW3 w2Root w2 w2Proof w3Proof base =
    ok (laterChainR lrV2 H tags 21 laterV2 (toExecDig w2Root) (readBatch w2)
      (⟨readLaterProof w2Proof, readLaterProof w3Proof, baseProof⟩ : LaterTail)) := by
  have costW2 := w2_draws tags wireW2 shapeW2
  have costW3 := w3_draws tags wireW3 shapeW3
  have roomW2 : w2.tr.counter.val + laterDraws wireW2 ≤ U64.max := by rw [costW2]; scalar_tac
  obtain ⟨mid, firstRuns, firstView, midCount⟩ :=
    replay_later_refines step hash impl merkle H agrees merkleAgrees tags _ 21 wireW2 shapeW2
      w2Root w2 w2Proof roomW2
  rw [laterChainR]
  simp only [runLaterChain, firstRuns, bind_ok, ← firstView]
  cases mid with
  | Err _ => rfl
  | Ok w3 =>
    have countW3 : w3.tr.counter.val ≤ 947 := by
      have count := (midCount w3 rfl).1
      rw [costW2] at count
      omega
    have roomW3 : w3.tr.counter.val + laterDraws wireW3 ≤ U64.max := by rw [costW3]; scalar_tac
    obtain ⟨last, secondRuns, secondView, lastCount⟩ :=
      replay_later_refines step hash impl merkle H agrees merkleAgrees tags _ 21 wireW3 shapeW3
        w2Proof.next_root w3 w3Proof roomW3
    simp only [secondRuns, bind_ok, transitionResult, Option.bind_eq_bind, Option.bind_some]
    change _ = ok ((replayR lrV2 H tags 21 ⟨laterV2.w3, laterV2.w4⟩
      (toExecDig w2Proof.next_root) (readBatch w3) (readLaterProof w3Proof)).bind
      (fun b4 => verifyBaseR lrV2 H tags laterV2.w4 (toExecDig w3Proof.next_root) b4 baseProof))
    rw [← secondView]
    cases last with
    | Err _ => rfl
    | Ok w4 =>
      have countW4 : w4.tr.counter.val ≤ 1225 := by
        have count := (lastCount w4 rfl).1
        rw [costW3] at count
        omega
      have baseRoom : w4.tr.counter.val + 31 ≤ U64.max := by scalar_tac
      simpa only [transitionResult, Option.bind_eq_bind, Option.bind_some, readLaterProof] using
        baseRefines w4 w3Proof.next_root baseRoom

#print axioms installed_later_chain_refines

end TowerLater
