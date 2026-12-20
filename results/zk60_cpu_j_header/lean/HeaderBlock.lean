import HeaderDraws

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Header

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block (Core labM)
open ZK60.J.Blk (JParams jPreA jBga jHdr)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)

/-- Exact header output and state consumed by jBlockSlots, at the supplied checked geometry. -/
theorem header_for_block {Backend SrcC FP : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (J : JParams SrcC FP) (core : Core)
    (aRoot mRoot hRoot : Array U8 32#usize) (aShape hShape : header.SourceShape)
    (aRep : toExecDig aRoot = core.aRoot) (mRep : toExecDig mRoot = core.maskRoot)
    (hRep : toExecDig hRoot = core.hRoot)
    (aGeom : shapeOf aShape = J.srcA) (hGeom : shapeOf hShape = J.srcH)
    (room : t.counter.val + 3 ≤ U64.max) :
    header.begin step hash t aRoot mRoot hRoot aShape hShape =
      ok (nativeChallenges (jBga H J core (modelTr t)).1, nativeTr (jHdr H J core (modelTr t))) := by
  let ta := ZK60.J.Blk.absorbSource H (modelTr t) ZK60.Exec.Block.labA core.aRoot J.srcA
  let tm := jPreA H J core (modelTr t)
  let label := (Array.make 1#usize [77#u8]).to_slice
  have labelEq : toExecBytes label.val = labM := by decide
  have ar := source_refines step hash H agrees t false aRoot aShape
  simp only [Bool.false_eq_true, ite_false, aRep, aGeom] at ar
  have mr := absorb_small step hash H agrees (nativeTr ta) label mRoot.to_slice (by simp [label]) (by simp)
  simp only [modelTr_nativeTr, labelEq, Array.val_to_slice, ← toExecDig_toList, mRep] at mr
  have roomM : (nativeTr tm).counter.val + 3 ≤ U64.max := by
    simpa only [native_counter, tm, jPreA, Tr.absorb, source_counter, model_counter] using room
  have dr := draws_refines step hash H agrees (nativeTr tm) roomM
  simp only [modelTr_nativeTr] at dr
  change Transcript.absorb step (nativeTr ta) hash label mRoot.to_slice = ok (nativeTr tm) at mr
  change header.draws step hash (nativeTr tm) =
    ok (nativeChallenges (jBga H J core (modelTr t)).1, nativeTr (jBga H J core (modelTr t)).2) at dr
  have hr := source_refines step hash H agrees (nativeTr (jBga H J core (modelTr t)).2) true hRoot hShape
  simp only [ite_true, modelTr_nativeTr, hRep, hGeom] at hr
  unfold header.begin
  simp only [lift, bind_ok, ar]
  rw [mr, bind_ok, dr, bind_ok]
  change Std.bind (header.source step hash (nativeTr (jBga H J core (modelTr t)).2) true hRoot hShape)
    (fun final => ok (nativeChallenges (jBga H J core (modelTr t)).1, final)) = _
  rw [hr, bind_ok]
  rfl

/-- Canonical field values, complete transcript state, and an exact three-step counter advance. -/
theorem header_result {Backend SrcC FP : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (J : JParams SrcC FP) (core : Core)
    (aRoot mRoot hRoot : Array U8 32#usize) (aShape hShape : header.SourceShape)
    (aRep : toExecDig aRoot = core.aRoot) (mRep : toExecDig mRoot = core.maskRoot)
    (hRep : toExecDig hRoot = core.hRoot)
    (aGeom : shapeOf aShape = J.srcA) (hGeom : shapeOf hShape = J.srcH)
    (room : t.counter.val + 3 ≤ U64.max) :
    ∃ challenges final,
      header.begin step hash t aRoot mRoot hRoot aShape hShape = ok (challenges, final) ∧
      modelChallenges challenges = (jBga H J core (modelTr t)).1 ∧
      modelTr final = jHdr H J core (modelTr t) ∧ final.counter.val = t.counter.val + 3 := by
  refine ⟨_, _, header_for_block step hash H agrees t J core aRoot mRoot hRoot aShape hShape
    aRep mRep hRep aGeom hGeom room, model_native_challenges _, modelTr_nativeTr _, ?_⟩
  have roomM : (jPreA H J core (modelTr t)).counter.toNat + 3 ≤ U64.max := by
    simpa only [jPreA, Tr.absorb, source_counter, model_counter] using room
  have counted := three_counter H (jPreA H J core (modelTr t)) roomM
  simpa only [native_counter, jHdr, source_counter, jBga, three, jPreA, Tr.absorb,
    model_counter] using counted

end SlotVerify.Header

#print axioms SlotVerify.Header.header_for_block
#print axioms SlotVerify.Header.header_result
