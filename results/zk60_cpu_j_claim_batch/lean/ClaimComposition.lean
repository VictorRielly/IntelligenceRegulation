import ClaimAnchor
import ClaimDraws
import ClaimBatchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

namespace ClaimBind

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (bindBlock drawFields drawField)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord)
open D102.TranscriptBridge (toExecBytes toExecDig_toList toExecDig_ofExecDig)
open alloc.vec (Vec)

private abbrev DigestArray := Array U8 32#usize

private def labelARoot : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8, 45#u8, 98#u8, 97#u8, 116#u8, 45#u8, 97#u8, 45#u8, 114#u8, 111#u8, 111#u8, 116#u8]

private def labelHRoot : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8, 45#u8, 98#u8, 97#u8, 116#u8, 45#u8, 104#u8, 45#u8, 114#u8, 111#u8, 111#u8, 116#u8]

private def labelAValues : Array U8 23#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8, 45#u8, 98#u8, 97#u8, 116#u8, 45#u8, 97#u8, 45#u8, 118#u8, 97#u8, 108#u8, 117#u8, 101#u8, 115#u8]

private def labelHValues : Array U8 23#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8, 45#u8, 98#u8, 97#u8, 116#u8, 45#u8, 104#u8, 45#u8, 118#u8, 97#u8, 108#u8, 117#u8, 101#u8, 115#u8]

private theorem vector_data {T : Type} (v : Vec T) : v.deref.val = v.val := by simp [Vec.deref]

private theorem vector_extent {T : Type} (v : Vec T) : v.deref.length = v.length := by
  simp [Slice.length, Vec.length]

private theorem draws_allow_zero (H : HIn → Dig) (n : Nat) (t : Tr) :
    ∃ ws finish, drawFields H t n true = some (ws, finish) := by
  induction n generalizing t with
  | zero => exact ⟨[], t, rfl⟩
  | succ n ih =>
    let d := t.challengeFp2 H
    obtain ⟨ws, finish, ran⟩ := ih d.2
    have head : drawField H t true = some d := rfl
    exact ⟨d.1 :: ws, finish, by simp only [drawFields, head, ran, Option.map_some]⟩

abbrev ObservedBind := Tr × Dig × (Nat × Nat × Nat) × Fp2 × List WeightedTerm

def observeNativeBind
    (r : core.result.Result (Transcript × DigestArray × batch_claims.ClaimBatch) batch_claims.ClaimRefusal) :
    Option ObservedBind :=
  match r with
  | .Err _ => none
  | .Ok (t, parent, batch) => some (modelTr t, toExecDig parent,
      (batch.extent.val, batch.width.val, batch.rounds.val), toWord batch.target, batch.terms.val.map nativeTermValue)

def modelInstalledBind (H : HIn → Dig) (openingKey : Dig) (outer : Tr) (aRoot hRoot : Dig)
    (a h : Slice batch_claims.SourceClaim) : Option ObservedBind := do
  let src := preparedSource a h
  let (t, parent, ws) ← bindBlock H openingKey outer aRoot hRoot (src.a.map Prod.snd) (src.h.map Prod.snd) true
  let (target, terms) ← modelBatch a h true ws
  some (t, parent, (128, 1048576, 7), target, terms)

theorem native_installed_claim_bind_from_batch {E : Type} (ops : StepHash E) (hash : E) (H : HIn → Dig)
    (agrees : HashAgrees ops hash H) (outer : Transcript) (openingKey aRoot hRoot : DigestArray)
    (a h : Slice batch_claims.SourceClaim) (placed : InstalledClaimInputs a h)
    (room : outer.counter.val + 156 ≤ U64.max)
    (batchExact : ∀ (aDraws hDraws : Slice field.Fp2), a.length = aDraws.length → h.length = hDraws.length →
      ∃ r, batch_claims.from_weighted shieldALayout shieldHLayout a h aDraws hDraws true = ok r ∧
        (∀ batch, r = .Ok batch → batchShape batch = (128#usize, 1048576#usize, 7#usize, true)) ∧
        batchObservation r = modelBatch a h true (aDraws.val.map toWord ++ hDraws.val.map toWord)) :
    (do let r ← batch_claims.bind_claims ops hash outer openingKey aRoot hRoot shieldALayout shieldHLayout a h true
        ok (observeNativeBind r)) =
      ok (modelInstalledBind H (toExecDig openingKey) (modelTr outer) (toExecDig aRoot) (toExecDig hRoot) a h) := by
  cases key : outer.key with
  | none =>
    have keyView : (modelTr outer).key = none := by simp [modelTr, key]
    simp [batch_claims.bind_claims, key, observeNativeBind, modelInstalledBind, bindBlock, keyView,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some profile =>
    obtain ⟨aValues, aRead, aData⟩ := native_claim_values a
    obtain ⟨hValues, hRead, hData⟩ := native_claim_values h
    let aModel := (preparedSource a h).a.map Prod.snd
    let hModel := (preparedSource a h).h.map Prod.snd
    have aExact : aValues.deref.val.map toWord = aModel := by
      simp [aModel, preparedSource, aData, evaluateClaim, List.map_map, Function.comp_def]
    have hExact : hValues.deref.val.map toWord = hModel := by
      simp [hModel, preparedSource, hData, evaluateClaim, List.map_map, Function.comp_def]
    have aCount : aValues.deref.length = 111 := by
      rw [vector_extent]
      change aValues.val.length = _
      rw [aData, List.length_map]
      exact placed.aCount
    have hCount : hValues.deref.length = 45 := by
      rw [vector_extent]
      change hValues.val.length = _
      rw [hData, List.length_map]
      exact placed.hCount
    have aModelCount : aModel.length = a.length := by
      rw [← aExact, List.length_map]
      change aValues.deref.length = a.length
      rw [aCount, placed.aCount]
    have hModelCount : hModel.length = h.length := by
      rw [← hExact, List.length_map]
      change hValues.deref.length = h.length
      rw [hCount, placed.hCount]
    let afterA := (modelTr outer).absorb H (ascii "b6b-source-bat-a-root") (toExecDig aRoot).toList
    let afterH := afterA.absorb H (ascii "b6b-source-bat-h-root") (toExecDig hRoot).toList
    let afterAValues := afterH.absorbFp2 H (ascii "b6b-source-bat-a-values") aModel
    let beforeDraws := afterAValues.absorbFp2 H (ascii "b6b-source-bat-h-values") hModel
    have labelA : toExecBytes labelARoot.val = ascii "b6b-source-bat-a-root" := by decide +kernel
    have labelH : toExecBytes labelHRoot.val = ascii "b6b-source-bat-h-root" := by decide +kernel
    have labelVA : toExecBytes labelAValues.val = ascii "b6b-source-bat-a-values" := by decide +kernel
    have labelVH : toExecBytes labelHValues.val = ascii "b6b-source-bat-h-values" := by decide +kernel
    have rootA : Transcript.absorb ops outer hash labelARoot.to_slice aRoot.to_slice = ok (nativeTr afterA) := by
      simpa only [afterA, Array.val_to_slice, labelA, toExecDig_toList] using
        SlotVerify.absorb_refines ops hash H agrees outer labelARoot.to_slice aRoot.to_slice (by simp; scalar_tac)
    have rootH : Transcript.absorb ops (nativeTr afterA) hash labelHRoot.to_slice hRoot.to_slice = ok (nativeTr afterH) := by
      simpa only [afterH, SlotVerify.modelTr_nativeTr, Array.val_to_slice, labelH, toExecDig_toList] using
        SlotVerify.absorb_refines ops hash H agrees (nativeTr afterA) labelHRoot.to_slice hRoot.to_slice (by simp; scalar_tac)
    have valuesA : Transcript.absorb_fp2 ops (nativeTr afterH) hash labelAValues.to_slice aValues.deref =
        ok (nativeTr afterAValues) := by
      simpa only [afterAValues, SlotVerify.modelTr_nativeTr, Array.val_to_slice, labelVA, aExact] using
        SlotVerify.absorb_fp2_refines ops hash H agrees (nativeTr afterH) labelAValues.to_slice aValues.deref
          (by rw [aCount]; simp; scalar_tac)
    have valuesH : Transcript.absorb_fp2 ops (nativeTr afterAValues) hash labelHValues.to_slice hValues.deref =
        ok (nativeTr beforeDraws) := by
      simpa only [beforeDraws, SlotVerify.modelTr_nativeTr, Array.val_to_slice, labelVH, hExact] using
        SlotVerify.absorb_fp2_refines ops hash H agrees (nativeTr afterAValues) labelHValues.to_slice hValues.deref
          (by rw [hCount]; simp; scalar_tac)
    have beforeCounter : (nativeTr beforeDraws).counter.val = outer.counter.val := by
      change (nativeTr (modelTr outer)).counter.val = outer.counter.val
      rw [SlotVerify.nativeTr_modelTr]
    have aRoom : (nativeTr beforeDraws).counter.val + a.len.val ≤ U64.max := by
      rw [beforeCounter, Slice.len_val, placed.aCount]
      omega
    obtain ⟨aDraw, first, aRan, firstBound, av⟩ := native_draw_weights ops hash H agrees (nativeTr beforeDraws) a.len true aRoom
    rw [SlotVerify.modelTr_nativeTr, Slice.len_val] at av
    have hRoom : first.counter.val + h.len.val ≤ U64.max := by
      rw [beforeCounter, Slice.len_val, placed.aCount] at firstBound
      rw [Slice.len_val, placed.hCount]
      omega
    obtain ⟨hDraw, final, hRan, _, hv⟩ := native_draw_weights ops hash H agrees first h.len true hRoom
    rw [Slice.len_val] at hv
    cases aDraw with
    | Err e =>
      obtain ⟨ws, t, good⟩ := draws_allow_zero H a.length beforeDraws
      rw [good] at av
      cases av
    | Ok az =>
      cases hDraw with
      | Err e =>
        obtain ⟨ws, t, good⟩ := draws_allow_zero H h.length (modelTr first)
        rw [good] at hv
        cases hv
      | Ok hz =>
        have aExactLength : az.deref.length = a.length := by
          have length := accepted_draws_length H a.length true beforeDraws (modelTr first) _ av.symm
          simpa [drawView, vector_extent, Vec.length] using length
        have hExactLength : hz.deref.length = h.length := by
          have length := accepted_draws_length H h.length true (modelTr first) (modelTr final) _ hv.symm
          simpa [drawView, vector_extent, Vec.length] using length
        obtain ⟨r, batched, shapePreserved, batchView⟩ := batchExact az.deref hz.deref
          aExactLength.symm hExactLength.symm
        have keyModel : (modelTr outer).key = some (toExecDig profile) := by simp [modelTr, key]
        have beforeView : sourcePrefix H (modelTr outer) (toExecDig aRoot) (toExecDig hRoot) aModel hModel =
            beforeDraws := rfl
        let anchor := sourceAnchor H (toExecDig openingKey) (toExecDig profile) (modelTr final)
        have modelBind : bindBlock H (toExecDig openingKey) (modelTr outer) (toExecDig aRoot) (toExecDig hRoot)
            aModel hModel true =
              some (modelTr final, anchor, az.deref.val.map toWord ++ hz.deref.val.map toWord) := by
          rw [bind_ordered_publications, keyModel, beforeView, aModelCount, hModelCount]
          simp [← av, ← hv, drawView, anchor, Option.bind_eq_bind]
        have anchorRun : batch_claims.source_anchor ops hash openingKey profile final = ok (ofExecDig anchor) :=
          native_source_anchor ops hash H agrees openingKey profile final
        simp only [labelARoot, labelHRoot, labelAValues, labelHValues] at rootA rootH valuesA valuesH
        have reduceModel : modelInstalledBind H (toExecDig openingKey) (modelTr outer) (toExecDig aRoot)
            (toExecDig hRoot) a h =
              (batchObservation r).map (fun (tg, terms) => (modelTr final, anchor, (128, 1048576, 7), tg, terms)) := by
          unfold modelInstalledBind
          change (do
            let (t, parent, ws) ← bindBlock H (toExecDig openingKey) (modelTr outer) (toExecDig aRoot)
              (toExecDig hRoot) aModel hModel true
            let (target, terms) ← modelBatch a h true ws
            some (t, parent, (128, 1048576, 7), target, terms)) = _
          rw [modelBind]
          simp only [Option.bind_eq_bind, Option.bind_some, ← batchView]
          cases batchObservation r with
          | none => rfl
          | some pair => cases pair; rfl
        rw [reduceModel]
        cases r with
        | Err e =>
          simp [batch_claims.bind_claims, key, lift, bind_ok, bind_tc_ok, rootA, rootH, aRead, hRead, valuesA, valuesH, aRan, hRan, batched,
            observeNativeBind, batchObservation, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok b =>
          have shape := shapePreserved b rfl
          have ext : b.extent.val = 128 := by
            have equal := congrArg (fun t => t.1.val) shape
            simpa [batchShape] using equal
          have wide : b.width.val = 1048576 := by
            have equal := congrArg (fun t => t.2.1.val) shape
            simpa [batchShape] using equal
          have rounds : b.rounds.val = 7 := by
            have equal := congrArg (fun t => t.2.2.1.val) shape
            simpa [batchShape] using equal
          simp [batch_claims.bind_claims, key, lift, bind_ok, rootA, rootH, aRead, hRead, valuesA, valuesH, aRan, hRan,
            batched, anchorRun, observeNativeBind, batchObservation, toExecDig_ofExecDig, ext, wide, rounds,
            core.result.Result.Insts.CoreOpsTry.branch]

end ClaimBind

#print axioms ClaimBind.native_installed_claim_bind_from_batch
