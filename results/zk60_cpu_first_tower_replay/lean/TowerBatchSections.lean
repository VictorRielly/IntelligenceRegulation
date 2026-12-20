import TowerBatchPowers
import TowerBatchDraw
import CpuNttTwiddlesBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace TowerBatch

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (evalPt cosetGen twoAdicRoot powSeq vadd)
open D102.FieldBridge (toExecFp ofExecFp toExecFp_ofExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord next_index slice_read)
open SlotVerify (spec_success)
open alloc.vec (Vec)
open private cast_usize from SlotVerifyBytes

namespace RootWord

open private samePow from CpuNttTwiddlesBridge

theorem pow_eq (a : field.Fp) (e : U64) :
    cpu_ntt_twiddles.Fp.pow a e = field_spike.field.Fp.pow a e := samePow a e

end RootWord

open private samePow sameSub from SlotVerifyField

structure ModelSections where
  sourcePad : List Fp2
  maskWords : List Fp2
  maskPad : List Fp2

def modelSections (d : first_batch.DirectSections) : ModelSections :=
  ⟨d.source_pad.val.map toWord, d.mask_words.val.map toWord, d.mask_pad.val.map toWord⟩

def addSectionSample (log width : Nat) (state : ModelSections) (p : Draw) : ModelSections :=
  let z := evalPt log p.1
  let v := (z.pow (UInt64.ofNat width)).sub Fp.one
  ⟨vadd state.sourcePad (powSeq (p.2.1.mulBase v) z state.sourcePad.length),
   vadd state.maskWords (powSeq p.2.2 z state.maskWords.length),
   vadd state.maskPad (powSeq (p.2.2.mulBase v) z state.maskPad.length)⟩

private theorem native_root (code : U32) (fits : code.val ≤ 32) :
    field.Fp.two_adic_root code = ok (ofExecFp (twoAdicRoot code.val)) := by
  have modulusEq : field.P = cpu_ntt_twiddles.P := by rw [field.P, cpu_ntt_twiddles.P]
  have genEq : field.GENERATOR = cpu_ntt_twiddles.GENERATOR := by
    rw [field.GENERATOR, cpu_ntt_twiddles.GENERATOR]
  have adicEq : field.TWO_ADICITY = cpu_ntt_twiddles.TWO_ADICITY := by
    rw [field.TWO_ADICITY, cpu_ntt_twiddles.TWO_ADICITY]
  have powEq (a : field.Fp) (e : U64) : field.Fp.pow a e = cpu_ntt_twiddles.Fp.pow a e := by
    rw [samePow, RootWord.pow_eq]
  have same : field.Fp.two_adic_root code = cpu_ntt_twiddles.Fp.two_adic_root code := by
    simp only [field.Fp.two_adic_root, cpu_ntt_twiddles.Fp.two_adic_root, modulusEq, genEq, adicEq, powEq]
  exact same.trans (CpuNttTwiddles.two_adic_root_refines code fits)

private theorem native_column_point (log : Nat) (pos : Usize) (omega : field.Fp)
    (root : toExecFp omega = twoAdicRoot log) :
    (do
      let g ← field.Fp.new field.GENERATOR
      let w ← field.Fp.pow omega (UScalar.cast .U64 pos)
      field.Fp.mul g w) = ok (ofExecFp (evalPt log pos.val)) := by
  have generator : field.Fp.new field.GENERATOR = ok (ofExecFp cosetGen) := by
    rw [SlotVerify.fp_new, field.GENERATOR]
    rfl
  simp only [generator, samePow, D102.FieldBridge.Fp.pow_eq, bind_ok,
    SlotVerify.fp_mul, toExecFp_ofExecFp, root, cast_usize, evalPt]

private theorem native_vanishing (z : Fp) (width : Usize) :
    (do let y ← field.Fp.pow (ofExecFp z) (UScalar.cast .U64 width)
        field.Fp.sub y field.Fp.ONE) =
      ok (ofExecFp ((z.pow (UInt64.ofNat width.val)).sub Fp.one)) := by
  have identity : toExecFp field.Fp.ONE = Fp.one := by rw [field.Fp.ONE]; rfl
  simp only [samePow, D102.FieldBridge.Fp.pow_eq, bind_ok, sameSub, D102.FieldBridge.Fp.sub_eq,
    toExecFp_ofExecFp, identity, cast_usize]

theorem add_sample_refines (s : first_batch.DirectSections) (omega : field.Fp)
    (log : Nat) (width : Usize) (p : NativeDraw)
    (root : toExecFp omega = twoAdicRoot log) :
    ∃ out, first_batch.add_sample s omega width p.1 p.2.1 p.2.2 = ok out ∧
      modelSections out = addSectionSample log width.val (modelSections s) (modelDraw p) := by
  let z := evalPt log p.1.val
  let v := (z.pow (UInt64.ofNat width.val)).sub Fp.one
  let src := fromWord ((toWord p.2.1).mulBase v)
  let mask := fromWord ((toWord p.2.2).mulBase v)
  obtain ⟨sourcePad, runSrc, _, viewSrc⟩ :=
    add_powers_refines s.source_pad.slice (ofExecFp z) src
  obtain ⟨maskWords, runMask, _, viewMask⟩ :=
    add_powers_refines s.mask_words.slice (ofExecFp z) p.2.2
  obtain ⟨maskPad, runPad, _, viewPad⟩ :=
    add_powers_refines s.mask_pad.slice (ofExecFp z) mask
  let out : first_batch.DirectSections := ⟨⟨sourcePad⟩, ⟨maskWords⟩, ⟨maskPad⟩⟩
  refine ⟨out, ?_, ?_⟩
  · have flat : first_batch.add_sample s omega width p.1 p.2.1 p.2.2 = (do
      let z' ← (do
        let g ← field.Fp.new field.GENERATOR
        let w ← field.Fp.pow omega (UScalar.cast .U64 p.1)
        field.Fp.mul g w)
      let v' ← (do
        let y ← field.Fp.pow z' (UScalar.cast .U64 width)
        field.Fp.sub y field.Fp.ONE)
      let src' ← field.Fp2.mul_base p.2.1 v'
      let r ← first_batch.add_powers s.source_pad.slice z' src'
      let u ← first_batch.add_powers s.mask_words.slice z' p.2.2
      let mask' ← field.Fp2.mul_base p.2.2 v'
      let q ← first_batch.add_powers s.mask_pad.slice z' mask'
      ok (⟨⟨r⟩, ⟨u⟩, ⟨q⟩⟩ : first_batch.DirectSections)) := by
      simp only [first_batch.add_sample, lift, bind_ok, Vec.deref_mut, Std.bind_assoc] <;> rfl
    rw [flat]
    have selected : _ = ok (ofExecFp z) := native_column_point log p.1 omega root
    have divisor : _ = ok (ofExecFp v) := native_vanishing z width
    simp only [selected, divisor, bind_ok, SlotVerify.mul_base_run, toExecFp_ofExecFp,
      ← show src = fromWord ((toWord p.2.1).mulBase v) from rfl,
      ← show mask = fromWord ((toWord p.2.2).mulBase v) from rfl,
      runSrc, runMask, runPad, out]
  · change (⟨sourcePad.val.map toWord, maskWords.val.map toWord, maskPad.val.map toWord⟩ : ModelSections) = _
    simp only [viewSrc, viewMask, viewPad, addSectionSample, modelSections, modelDraw, z, v, src, mask,
      toExecFp_ofExecFp, toWord_fromWord, List.length_map, Slice.length, Vec.val]

def zeroSections (pad maskWords : Nat) : ModelSections :=
  ⟨List.replicate pad Fp2.zero, List.replicate maskWords Fp2.zero, List.replicate pad Fp2.zero⟩

/-- The native pad and U sections are exactly the corresponding ordered power accumulations. -/
theorem direct_sections_refines (samples : Slice NativeDraw) (width pad maskWords : Usize)
    (code maxLog : U32) (supported : code.val ≤ maxLog.val) (fits : code.val ≤ 32) :
    ∃ out, first_batch.direct_sections samples width pad maskWords code maxLog = ok (.Ok out) ∧
      modelSections out = (samples.val.map modelDraw).foldl (addSectionSample code.val width.val)
        (zeroSections pad.val maskWords.val) := by
  let omega := ofExecFp (twoAdicRoot code.val)
  have rootRun : field.Fp.two_adic_root code = ok omega := native_root code fits
  have root : toExecFp omega = twoAdicRoot code.val := toExecFp_ofExecFp _
  have go (remaining : Nat) : ∀ (s : first_batch.DirectSections) (i : Usize),
      i.val + remaining = samples.length →
      ∃ out, first_batch.direct_sections_loop samples width s omega i = ok out ∧
        modelSections out = ((samples.val.drop i.val).map modelDraw).foldl
          (addSectionSample code.val width.val) (modelSections s) := by
    induction remaining with
    | zero =>
      intro s i count
      have stop : ¬ i < samples.len := by
        change ¬ i.val < samples.length
        omega
      have empty : samples.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using count.ge)
      refine ⟨s, ?_, by simp [empty]⟩
      unfold first_batch.direct_sections_loop
      rw [loop]
      simp [first_batch.direct_sections_loop.body, stop]
    | succ remaining ih =>
      intro s i count
      have active : i.val < samples.length := by omega
      have live : i < samples.len := active
      let sample := samples.val[i.val]
      have read : Slice.index_usize samples i = ok sample := slice_read samples i active
      have peel : samples.val.drop i.val = sample :: samples.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons active
      obtain ⟨next, step, modelStep⟩ := add_sample_refines s omega code.val width sample root
      obtain ⟨j, inc, jVal⟩ := next_index i samples.length active samples.length_ineq
      obtain ⟨out, tailRun, modeled⟩ := ih next j (by omega)
      refine ⟨out, ?_, ?_⟩
      · have body : first_batch.direct_sections_loop.body samples width omega s i = ok (cont (next, j)) := by
          generalize sample = item at read step
          obtain ⟨pos, a, u⟩ := item
          simp [first_batch.direct_sections_loop.body, live, read, step, inc]
        unfold first_batch.direct_sections_loop
        rw [loop]
        simp only [body, bind_ok]
        exact tailRun
      · rw [modeled, jVal, peel, List.map_cons, List.foldl_cons, modelStep]
  obtain ⟨zeroPad, padRan, padView, _⟩ :=
    spec_success (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO pad rfl)
  obtain ⟨zeroMask, maskRan, maskView, _⟩ :=
    spec_success (alloc.vec.from_elem_global_spec field.Fp2.Insts.CoreCloneClone field.Fp2.ZERO maskWords rfl)
  let initial : first_batch.DirectSections := ⟨zeroPad, zeroMask, zeroPad⟩
  obtain ⟨out, run, modeled⟩ := go samples.length initial 0#usize (by simp)
  refine ⟨out, ?_, ?_⟩
  · have tooLarge : ¬ maxLog.val < code.val := by omega
    have outOfRange : ¬ (32 : Nat) < code.val := by omega
    simp [first_batch.direct_sections, tooLarge, outOfRange, padRan, maskRan, rootRun,
      ← show initial = ⟨zeroPad, zeroMask, zeroPad⟩ from rfl, run]
  · simpa only [modelSections, initial, padView, maskView, List.map_replicate, SlotIrEval.toWord_zero,
      show (0#usize).val = 0 from rfl, List.drop_zero, zeroSections] using modeled

#print axioms add_sample_refines
#print axioms direct_sections_refines

end TowerBatch
