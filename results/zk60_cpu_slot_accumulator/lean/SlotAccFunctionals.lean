import SlotAccEval

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec
open ZK60.Exec.Block (BlockParams MaskFunctional slotShape)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read mul_run)

private abbrev Weights := Vec (Std.Usize × Vec field.Fp2)

private def modelWeights (v : Weights) : List (Nat × List Fp2) :=
  v.val.map fun (i, row) => (i.val, row.val.map toWord)

private theorem neg_run (x : field.Fp2) (canonical : (toWord x).Canon) :
    field.Fp2.neg x = ok (fromWord (toWord x).neg) := by
  have fpNeg (v : field.Fp) : field.Fp.neg v = field_spike.field.Fp.neg v := by
    simp only [field.Fp.neg, field_spike.field.Fp.neg, show field.P = field_spike.field.P by rw [field.P, field_spike.field.P]]
  have low : (D102.FieldBridge.toExecFp x.c0).Canon := canonical.1
  have high : (D102.FieldBridge.toExecFp x.c1).Canon := canonical.2
  unfold field.Fp2.neg Fp2.neg
  simp only [fpNeg, D102.FieldBridge.Fp.neg_eq _ low, D102.FieldBridge.Fp.neg_eq _ high, bind_ok]
  rfl

theorem evaluation_refines (slot : Std.Usize) (full : Slice field.Fp2) (degree : Std.Usize) (mask : field.Fp2)
    (fits : full.length * degree.val + 2 ≤ Usize.max) :
    ∃ out, accumulator.evaluation slot full degree mask = ok out ∧
      modelFunctional out = ⟨[(slot.val, Cfs.evalWeights (values full) degree.val)], toWord mask⟩ := by
  obtain ⟨values, calcRun, content⟩ := eval_weights_refines full degree fits
  let empty : Weights := alloc.vec.Vec.new _
  obtain ⟨next, weightsRun, weightsContent⟩ := push empty (slot, values) (by change 0 < Usize.max; scalar_tac)
  refine ⟨⟨next, mask⟩, ?_, ?_⟩
  · simp only [accumulator.evaluation, calcRun, bind_ok]
    change (do let row ← alloc.vec.Vec.push empty (slot, values); ok ({ weights := row, value := mask } : accumulator.Functional)) = _
    simp only [weightsRun, bind_tc_ok]
  · simp [modelFunctional, weightsContent, empty, content]

def sumAt (P : BlockParams) (i : Nat) (scale : Fp2) : List Fp2 :=
  let shape := slotShape P i
  (Cfs.sumWeights (shape.1 + shape.2.1) shape.2.2).map (·.mul scale)

def hostTerm (P : BlockParams) (challenges : List Fp2) (entry : Nat × Fp2) : Nat × List Fp2 :=
  (entry.1, sumAt P entry.1 (entry.2.mul (challenges.getD entry.1 Fp2.zero)).neg)

structure ScheduleFits (P : BlockParams) (schedule : accumulator.Schedule) : Prop where
  shape : ∀ (i : Nat) (h : i < schedule.shape.length), modelShape schedule.shape.val[i] = slotShape P i
  sums : ∀ t ∈ schedule.shape.val, WeightBounds t

structure FunctionalFits (P : BlockParams) (schedule : accumulator.Schedule) (acc : accumulator.Accumulator)
    (slot : Std.Usize) (hosted : Slice (Std.Usize × field.Fp2)) (full : Slice field.Fp2) : Prop where
  scheduleFit : ScheduleFits P schedule
  slotBound : slot.val < schedule.shape.length
  hostedIndex : ∀ h ∈ hosted.val, h.1.val < schedule.shape.length ∧ h.1.val < acc.challenges.length
  hostedCount : hosted.length + 1 ≤ Usize.max
  evaluation : full.length * (slotShape P slot.val).2.2 + 2 ≤ Usize.max
  regularSpace : acc.functionals.length + 2 ≤ Usize.max
  hostSpace : acc.host_functionals.length + 1 ≤ Usize.max

private theorem hosted_weight_loop (P : BlockParams) (schedule : accumulator.Schedule) (acc : accumulator.Accumulator)
    (hosted : Slice (Std.Usize × field.Fp2)) (scheduleFit : ScheduleFits P schedule)
    (hostedFit : ∀ h ∈ hosted.val, h.1.val < schedule.shape.length ∧ h.1.val < acc.challenges.length) :
    ∀ (left : Nat) (i : Std.Usize) (weights : Weights), i.val + left = hosted.length →
      weights.length + left ≤ Usize.max →
      ∃ out, accumulator.append_functionals_loop acc schedule.shape hosted weights i = ok (acc, out) ∧
        modelWeights out = modelWeights weights ++ ((modelHosted hosted).drop i.val).map
          (hostTerm P (acc.challenges.val.map toWord)) := by
  intro left
  induction left with
  | zero =>
    intro i weights endAt _
    have stop : ¬i < hosted.len := by change ¬i.val < hosted.length; omega
    have noMore : (modelHosted hosted).drop i.val = [] := List.drop_eq_nil_of_le (by
      simpa [modelHosted] using endAt.ge)
    refine ⟨weights, ?_, by simp [noMore]⟩
    unfold accumulator.append_functionals_loop
    rw [loop]
    simp only [accumulator.append_functionals_loop.body, stop, ↓reduceIte, bind_ok]
  | succ left ih =>
    intro i weights active room
    have hi : i.val < hosted.length := by omega
    let entry := hosted.val[i.val]
    obtain ⟨hs, hc⟩ := hostedFit entry (List.getElem_mem hi)
    let old := acc.challenges.val[entry.1.val]
    let sum := (toWord entry.2).mul (toWord old)
    let scale := fromWord sum.neg
    have canonical : (toWord (fromWord sum)).Canon := by rw [toWord_fromWord]; exact Fp2.canon_mul _ _
    have scaleRun : field.Fp2.neg (fromWord sum) = ok scale := by
      simpa only [scale, toWord_fromWord] using neg_run _ canonical
    let shape := schedule.shape.val[entry.1.val]
    have shapeFit : WeightBounds shape := scheduleFit.sums shape (List.getElem_mem hs)
    have shapeExact := scheduleFit.shape entry.1.val hs
    obtain ⟨value, valueRun, valueExact⟩ := scaled_sum_weights_refines shape scale shapeFit
    obtain ⟨next, pushRun, nextVal⟩ := push weights (entry.1, value) (by omega)
    obtain ⟨j, indexRun, indexValue⟩ := next_index i hosted.length hi hosted.length_ineq
    have newSize : next.length = weights.length + 1 := by simp [alloc.vec.Vec.length, nextVal]
    obtain ⟨out, rest, eq⟩ := ih j next (by omega) (by omega)
    have advance : accumulator.append_functionals_loop.body acc schedule.shape hosted weights i = ok (cont (next, j)) := by
      have more : i < hosted.len := hi
      simp only [accumulator.append_functionals_loop.body, more, ↓reduceIte, slice_read hosted i hi, bind_ok]
      have call : (do
        let prev ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp2) acc.challenges entry.1
        let combined ← field.Fp2.mul entry.2 prev
        let scaled ← field.Fp2.neg combined
        let shape' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice accumulator.SlotShape) schedule.shape entry.1
        let v ← accumulator.scaled_sum_weights shape' scaled
        let weights' ← alloc.vec.Vec.push weights (entry.1, v)
        let cursor ← i + 1#usize
        ok (cont (weights', cursor) : ControlFlow (Weights × Std.Usize) (accumulator.Accumulator × Weights))) =
          ok (cont (next, j)) := by
        simp only [vec_read acc.challenges entry.1 hc, vec_read schedule.shape entry.1 hs, mul_run, bind_ok]
        change (do let s ← field.Fp2.neg (fromWord sum); let v ← accumulator.scaled_sum_weights shape s
                   let w ← alloc.vec.Vec.push weights (entry.1, v); let k ← i + 1#usize
                   ok (cont (w, k))) = _
        simp only [scaleRun, valueRun, pushRun, indexRun, bind_tc_ok]
      exact call
    refine ⟨out, ?_, ?_⟩
    · unfold accumulator.append_functionals_loop
      rw [loop]
      simp only [advance, bind_ok]
      exact rest
    · have peel : hosted.val.drop i.val = entry :: hosted.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
      have challenge : (acc.challenges.val.map toWord).getD entry.1.val Fp2.zero = toWord old := by
        rw [List.getD_eq_getElem, List.getElem_map]
        simpa only [List.length_map] using hc
      have scaled : value.val.map toWord = sumAt P entry.1.val sum.neg := by
        have shapeRelation : modelShape shape = slotShape P entry.1.val := shapeExact
        simpa only [sumAt, ← shapeRelation, modelShape, scale, toWord_fromWord] using valueExact
      rw [eq]
      simp only [indexValue, modelHosted, ← List.map_drop, peel, List.map_cons, modelWeights,
        nextVal, List.map_append, hostTerm, challenge, scaled, sum, List.append_assoc]
      rfl

def updatedFunctionals (P : BlockParams) (s : Nat) (kind : ZK60.Exec.Block.SlotKind)
    (hosted : List (Nat × Fp2)) (c scalar : Fp2) (full : List Fp2) (mask : Fp2) (acc : ZK60.Exec.Block.Acc) :
    ZK60.Exec.Block.Acc :=
  let own := (s, sumAt P s c)
  let eval := ⟨[(s, Cfs.evalWeights full (slotShape P s).2.2)], mask⟩
  let ordinary := match kind with
    | .standalone => acc.fs ++ [⟨[own], scalar⟩]
    | _ => acc.fs
  let host := match kind with
    | .host => acc.hostFs ++ [⟨own :: hosted.map (hostTerm P acc.cs), scalar⟩]
    | _ => acc.hostFs
  { acc with fs := ordinary ++ [eval], hostFs := host }

theorem append_functionals_refines (P : BlockParams) (schedule : accumulator.Schedule) (acc : accumulator.Accumulator)
    (slot : Std.Usize) (kind : accumulator.Kind) (hosted : Slice (Std.Usize × field.Fp2))
    (c scalar : field.Fp2) (full : Slice field.Fp2) (mask : field.Fp2)
    (fits : FunctionalFits P schedule acc slot hosted full) :
    ∃ out, accumulator.append_functionals acc schedule slot kind hosted c scalar full mask = ok out ∧
      modelAcc out = updatedFunctionals P slot.val (modelKind kind) (modelHosted hosted)
        (toWord c) (toWord scalar) (values full) (toWord mask) (modelAcc acc) := by
  let shape := schedule.shape.val[slot.val]'fits.slotBound
  have shapeExact : modelShape shape = slotShape P slot.val := fits.scheduleFit.shape slot.val fits.slotBound
  have degreeExact : shape.degree.val = (slotShape P slot.val).2.2 := congrArg (·.2.2) shapeExact
  have shapeFit : WeightBounds shape := fits.scheduleFit.sums _ (List.getElem_mem fits.slotBound)
  obtain ⟨eval, evalRun, evalModel⟩ := evaluation_refines slot full shape.degree mask (by
    rw [degreeExact]
    exact fits.evaluation)
  obtain ⟨own, ownRun, ownModel⟩ := scaled_sum_weights_refines shape c shapeFit
  have ownExact : own.val.map toWord = sumAt P slot.val (toWord c) := by
    simpa only [sumAt, ← shapeExact, modelShape] using ownModel
  let empty : Weights := alloc.vec.Vec.new _
  obtain ⟨first, firstRun, firstValue⟩ := push empty (slot, own) (by change 0 < Usize.max; scalar_tac)
  have firstModel : modelWeights first = [(slot.val, sumAt P slot.val (toWord c))] := by
    simp [modelWeights, firstValue, empty, ownExact]
  have firstLength : first.length = 1 := by simp [alloc.vec.Vec.length, firstValue, empty]
  have regular := fits.regularSpace
  have hosts := fits.hostSpace
  cases kind with
  | Private =>
    obtain ⟨fs, pushRun, fsValue⟩ := push acc.functionals eval (by omega)
    refine ⟨{ acc with functionals := fs }, ?_, ?_⟩
    · simp only [accumulator.append_functionals, vec_read schedule.shape slot fits.slotBound, bind_ok]
      have evalRun' : accumulator.evaluation slot full (schedule.shape.val[slot.val]'fits.slotBound).degree mask = ok eval := evalRun
      simp only [evalRun', pushRun, bind_ok]
    · simp [modelAcc, updatedFunctionals, modelKind, fsValue, evalModel, degreeExact]
  | Standalone =>
    let sum : accumulator.Functional := ⟨first, scalar⟩
    obtain ⟨started, sumRun, sumValue⟩ := push acc.functionals sum (by omega)
    have startedLen : started.length = acc.functionals.length + 1 := by simp [alloc.vec.Vec.length, sumValue]
    obtain ⟨fs, evalPush, fsValue⟩ := push started eval (by omega)
    refine ⟨{ acc with functionals := fs }, ?_, ?_⟩
    · simp only [accumulator.append_functionals, vec_read schedule.shape slot fits.slotBound, bind_ok]
      have ownRun' : accumulator.scaled_sum_weights (schedule.shape.val[slot.val]'fits.slotBound) c = ok own := ownRun
      have evalRun' : accumulator.evaluation slot full (schedule.shape.val[slot.val]'fits.slotBound).degree mask = ok eval := evalRun
      simp only [sum] at sumRun
      simp only [empty] at firstRun
      simp only [ownRun', firstRun, sumRun, evalRun', evalPush, bind_ok]
    · have sumModel : modelFunctional sum = ⟨modelWeights first, toWord scalar⟩ := rfl
      simp [modelAcc, updatedFunctionals, modelKind, fsValue, sumValue, evalModel, degreeExact, sumModel, firstModel]
  | Host =>
    obtain ⟨hostWeights, hostRun, hostValue⟩ := hosted_weight_loop P schedule acc hosted fits.scheduleFit fits.hostedIndex
      hosted.length 0#usize first (by simp) (by rw [firstLength, Nat.add_comm]; exact fits.hostedCount)
    let host : accumulator.Functional := ⟨hostWeights, scalar⟩
    obtain ⟨hfs, hostPush, hostResult⟩ := push acc.host_functionals host (by omega)
    obtain ⟨fs, evalPush, fsValue⟩ := push acc.functionals eval (by omega)
    refine ⟨{ acc with functionals := fs, host_functionals := hfs }, ?_, ?_⟩
    · simp only [accumulator.append_functionals, vec_read schedule.shape slot fits.slotBound, bind_ok]
      have ownRun' : accumulator.scaled_sum_weights (schedule.shape.val[slot.val]'fits.slotBound) c = ok own := ownRun
      have evalRun' : accumulator.evaluation slot full (schedule.shape.val[slot.val]'fits.slotBound).degree mask = ok eval := evalRun
      simp only [empty] at firstRun
      simp only [ownRun', firstRun, hostRun, bind_ok]
      exact (show (do
        let hfs' ← alloc.vec.Vec.push acc.host_functionals host
        let ev ← accumulator.evaluation slot full shape.degree mask
        let fs' ← alloc.vec.Vec.push acc.functionals ev
        ok { acc with functionals := fs', host_functionals := hfs' }) = _ by
          simp only [hostPush, evalRun, evalPush, bind_tc_ok])
    · have hostModel : modelFunctional host = ⟨modelWeights hostWeights, toWord scalar⟩ := rfl
      simp [modelAcc, updatedFunctionals, modelKind, fsValue, hostResult, evalModel, degreeExact, hostModel,
        hostValue, firstModel]

end SlotVerify.Accumulate
