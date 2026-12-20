import TowerWeightPositions
import SlotVerifyField
import ZK60Formal.BatKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace TowerWeights

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.Circuit (GF)
open SlotIrEval (toWord next_index slice_read)
open SlotVerify (spec_success)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open alloc.vec (Vec)
open private sameAdd from SlotIrEval.Loop

private theorem native_add (a b : field.Fp) :
    field.Fp.add a b = ok (ofExecFp ((toExecFp a).add (toExecFp b))) := by
  rw [sameAdd, D102.FieldBridge.Fp.add_eq]

def laneAt (v : Vec field.Fp) (i : Nat) : GF :=
  (toExecFp (v.val.getD i field.Fp.ZERO)).toGF

def laneCanon (v : Vec field.Fp) : Prop :=
  ∀ w ∈ v.val, (toExecFp w).Canon

def laneWeight (img : Bool) (w : field.Fp2) : field.Fp := if img then w.c1 else w.c0

def laneStep (img : Bool) (acc : Nat → GF) (sample : WeightedSample) (i : Nat) : GF :=
  if i = sample.1.val then acc i + (toExecFp (laneWeight img sample.2.1)).toGF else acc i

private theorem laneAt_set (v : Vec field.Fp) (pos : Usize) (word : field.Fp)
    (fit : pos.val < v.length) :
    laneAt (v.set pos word) =
      fun i => if i = pos.val then (toExecFp word).toGF else laneAt v i := by
  funext i
  simp only [laneAt, Vec.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases hit : i = pos.val
  · subst i
    simp [List.getElem?_set_self fit]
  · rw [List.getElem?_set_ne (Ne.symm hit)]
    simp [hit]

private theorem lane_increment (v : Vec field.Fp) (pos : Usize)
    (weight : field.Fp) (fit : pos.val < v.length)
    (canonical : laneCanon v) (weightCanon : (toExecFp weight).Canon) :
    ∃ old next,
      v.index_usize pos = ok old ∧ v.index_mut_usize pos = ok (old, v.set pos) ∧
      field.Fp.add old weight = ok next ∧
      laneCanon (v.set pos next) ∧
      laneAt (v.set pos next) =
        fun i => if i = pos.val then laneAt v i + (toExecFp weight).toGF else laneAt v i := by
  let old := v.val[pos.val]
  let next := ofExecFp ((toExecFp old).add (toExecFp weight))
  obtain ⟨found, read, value⟩ := spec_success (Vec.index_usize_spec v pos fit)
  have equal : found = old := value
  subst found
  have write : v.index_mut_usize pos = ok (old, v.set pos) := by
    simp [Vec.index_mut_usize, read, old]
  have priorCanon : (toExecFp old).Canon := canonical old (List.getElem_mem _)
  refine ⟨old, next, read, write, native_add _ _, ?_, ?_⟩
  · intro word member
    rw [Vec.set_val_eq] at member
    rcases List.mem_or_eq_of_mem_set member with prior | recent
    · exact canonical word prior
    · subst word
      simp only [next, toExecFp_ofExecFp]
      exact Fp.add_canon _ _
  · have prior : laneAt v pos.val = (toExecFp old).toGF := by
      simp [laneAt, old, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem fit]
    rw [laneAt_set v pos next fit]
    funext i
    by_cases hit : i = pos.val
    · simp [hit, prior, next, toExecFp_ofExecFp, Fp.toGF_add _ _ priorCanon weightCanon]
    · simp [hit]

def samplePair (p : WeightedSample) : Nat × (GF × GF) :=
  (p.1.val, (toExecFp p.2.1.c0).toGF, (toExecFp p.2.1.c1).toGF)

private theorem lane_fold (img : Bool) (input : List WeightedSample) (start : Nat → GF) :
    input.foldl (laneStep img) start =
      (input.map samplePair).foldl (fun acc p i =>
        if i = p.1 then acc i + (if (if img then 1 else 0 : Nat) = 0 then p.2.1 else p.2.2) else acc i) start := by
  rw [List.foldl_map]
  cases img <;> rfl

/-- The native scatter preserves canonicality and every ordered contribution in each bin. -/
theorem scatter_weights_refines (pairs : Slice WeightedSample) (domain : Usize)
    (fits : pairs.val.all (positionFits domain) = true)
    (weightCanon : ∀ p ∈ pairs.val, (toWord p.2.1).Canon) :
    ∃ lanes, generator_message.scatter_weights pairs domain = ok (.Ok lanes) ∧
      lanes.real.length = domain.val ∧ lanes.imaginary.length = domain.val ∧
      laneCanon lanes.real ∧ laneCanon lanes.imaginary ∧
      laneAt lanes.real = ZK60.Kernel.Bat.laneAccum (pairs.val.map samplePair) 0 ∧
      laneAt lanes.imaginary = ZK60.Kernel.Bat.laneAccum (pairs.val.map samplePair) 1 := by
  have scatter (remaining : Nat) : ∀ (i : Usize) (real imag : Vec field.Fp),
      i.val + remaining = pairs.length → real.length = domain.val → imag.length = domain.val →
      laneCanon real → laneCanon imag →
      ∃ outR outI, generator_message.scatter_weights_loop pairs real imag i = ok (outR, outI) ∧
        outR.length = domain.val ∧ outI.length = domain.val ∧ laneCanon outR ∧ laneCanon outI ∧
        laneAt outR = (pairs.val.drop i.val).foldl (laneStep false) (laneAt real) ∧
        laneAt outI = (pairs.val.drop i.val).foldl (laneStep true) (laneAt imag) := by
    induction remaining with
    | zero =>
      intro i real imag count sizeR sizeI canonR canonI
      have stop : ¬ i < pairs.len := by
        change ¬ i.val < pairs.length
        omega
      have empty : pairs.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using count.ge)
      refine ⟨real, imag, ?_, sizeR, sizeI, canonR, canonI, by simp [empty], by simp [empty]⟩
      unfold generator_message.scatter_weights_loop
      rw [loop]
      simp [generator_message.scatter_weights_loop.body, stop]
    | succ remaining ih =>
      intro i real imag count sizeR sizeI canonR canonI
      have active : i.val < pairs.length := by omega
      have live : i < pairs.len := active
      let item := pairs.val[i.val]
      have read : Slice.index_usize pairs i = ok item := slice_read pairs i active
      have member : item ∈ pairs.val := List.getElem_mem _
      have bound : item.1.val < domain.val := of_decide_eq_true (List.all_eq_true.mp fits item member)
      have term := weightCanon item member
      have canonA : (toExecFp item.2.1.c0).Canon := term.1
      have canonB : (toExecFp item.2.1.c1).Canon := term.2
      obtain ⟨oldR, sumR, readR, setR, addR, goodR, evalR⟩ :=
        lane_increment real item.1 item.2.1.c0 (by omega) canonR canonA
      obtain ⟨oldI, sumI, readI, setI, addI, goodI, evalI⟩ :=
        lane_increment imag item.1 item.2.1.c1 (by omega) canonI canonB
      let nextR := real.set item.1 sumR
      let nextI := imag.set item.1 sumI
      obtain ⟨j, inc, jView⟩ := next_index i pairs.length active pairs.length_ineq
      obtain ⟨outR, outI, continued, newR, newI, goodOutR, goodOutI, valueR, valueI⟩ :=
        ih j nextR nextI (by omega) (by simp [nextR, sizeR]) (by simp [nextI, sizeI]) goodR goodI
      have peel : pairs.val.drop i.val = item :: pairs.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      refine ⟨outR, outI, ?_, newR, newI, goodOutR, goodOutI, ?_, ?_⟩
      · have step : generator_message.scatter_weights_loop.body pairs real imag i = ok (cont (nextR, nextI, j)) := by
          dsimp only [nextR, nextI]
          generalize item = sample at read readR setR addR readI setI addI ⊢
          obtain ⟨pos, a, u⟩ := sample
          simp [generator_message.scatter_weights_loop.body, live, read, readR, setR, addR, readI, setI, addI, inc]
        unfold generator_message.scatter_weights_loop
        rw [loop]
        simp only [step, bind_ok]
        exact continued
      · rw [valueR, peel, jView, List.foldl_cons, show laneAt nextR = laneStep false (laneAt real) item from evalR]
      · rw [valueI, peel, jView, List.foldl_cons, show laneAt nextI = laneStep true (laneAt imag) item from evalI]
  obtain ⟨zero, init, zeroContent, zeroLength⟩ :=
    spec_success (alloc.vec.from_elem_global_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO domain rfl)
  have zeroView : toExecFp field.Fp.ZERO = Fp.zero := by rw [field.Fp.ZERO]; rfl
  have canonical : laneCanon zero := by
    intro word member
    rw [zeroContent] at member
    rw [List.eq_of_mem_replicate member, zeroView]
    decide
  have zeroAt : laneAt zero = fun _ => 0 := by
    funext i
    unfold laneAt
    rw [zeroContent, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp [zeroView, Fp.toGF, Fp.zero]
  obtain ⟨outR, outI, run, lengthR, lengthI, canonR, canonI, binR, binI⟩ :=
    scatter pairs.length 0#usize zero zero (by simp) zeroLength zeroLength canonical canonical
  refine ⟨⟨outR, outI⟩, ?_, lengthR, lengthI, canonR, canonI, ?_, ?_⟩
  · simp [generator_message.scatter_weights, positions_fit_refines, fits, init, run]
  · simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, zeroAt, lane_fold,
      ZK60.Kernel.Bat.laneAccum, Bool.false_eq_true, ↓reduceIte] using binR
  · simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, zeroAt, lane_fold,
      ZK60.Kernel.Bat.laneAccum, ↓reduceIte] using binI

#print axioms scatter_weights_refines

end TowerWeights
