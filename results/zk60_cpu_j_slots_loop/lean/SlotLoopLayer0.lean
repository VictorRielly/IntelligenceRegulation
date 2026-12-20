import SlotLoopCaptured

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag Tr)
open ZK60.Exec.Block
open ZK60.J (blocks)
open ZK60.J.Blk (jSlotsLoop)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (jPkR lrV2)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Whole (InstalledNumbers installedNumbers_jPkR captureSchedule proofOf)
open SlotVerify.Routed (CaptureOnDraws capturedParams installedRoutesMatch RoutesMatch)
open SlotVerify.Capture
open private captureSchedule_fits from SlotWholeExamples
open private jPkR_routed from SlotRoutedCaptured

structure SlotCertificate (slot : Nat) where
  geometry : Geometry
  claims : List ClaimExtent
  shape : W16R2.shieldSlots.getD slot (0, 0, 0) = (geometry.main, geometry.extension, geometry.degree)
  terms : W16R2.shieldTerms.getD slot 0 = privateCount geometry
  shift : geometry.main < 32
  valid : geometry.valid slot
  accum : AccBounds geometry claims 14 12

def layer0 (i : Fin 23) : SlotCertificate i.val := by
  obtain ⟨slot, hslot⟩ := i
  interval_cases slot
  · exact ⟨layer_0_slot_0, layer_0_slot_0_claims, layer_0_slot_0_shape, layer_0_slot_0_terms,
      by decide +kernel, layer_0_slot_0_valid, layer_0_slot_0_acc⟩
  · exact ⟨layer_0_slot_1, layer_0_slot_1_claims, layer_0_slot_1_shape, layer_0_slot_1_terms,
      by decide +kernel, layer_0_slot_1_valid, layer_0_slot_1_acc⟩
  · exact ⟨layer_0_slot_2, layer_0_slot_2_claims, layer_0_slot_2_shape, layer_0_slot_2_terms,
      by decide +kernel, layer_0_slot_2_valid, layer_0_slot_2_acc⟩
  · exact ⟨layer_0_slot_3, layer_0_slot_3_claims, layer_0_slot_3_shape, layer_0_slot_3_terms,
      by decide +kernel, layer_0_slot_3_valid, layer_0_slot_3_acc⟩
  · exact ⟨layer_0_slot_4, layer_0_slot_4_claims, layer_0_slot_4_shape, layer_0_slot_4_terms,
      by decide +kernel, layer_0_slot_4_valid, layer_0_slot_4_acc⟩
  · exact ⟨layer_0_slot_5, layer_0_slot_5_claims, layer_0_slot_5_shape, layer_0_slot_5_terms,
      by decide +kernel, layer_0_slot_5_valid, layer_0_slot_5_acc⟩
  · exact ⟨layer_0_slot_6, layer_0_slot_6_claims, layer_0_slot_6_shape, layer_0_slot_6_terms,
      by decide +kernel, layer_0_slot_6_valid, layer_0_slot_6_acc⟩
  · exact ⟨layer_0_slot_7, layer_0_slot_7_claims, layer_0_slot_7_shape, layer_0_slot_7_terms,
      by decide +kernel, layer_0_slot_7_valid, layer_0_slot_7_acc⟩
  · exact ⟨layer_0_slot_8, layer_0_slot_8_claims, layer_0_slot_8_shape, layer_0_slot_8_terms,
      by decide +kernel, layer_0_slot_8_valid, layer_0_slot_8_acc⟩
  · exact ⟨layer_0_slot_9, layer_0_slot_9_claims, layer_0_slot_9_shape, layer_0_slot_9_terms,
      by decide +kernel, layer_0_slot_9_valid, layer_0_slot_9_acc⟩
  · exact ⟨layer_0_slot_10, layer_0_slot_10_claims, layer_0_slot_10_shape, layer_0_slot_10_terms,
      by decide +kernel, layer_0_slot_10_valid, layer_0_slot_10_acc⟩
  · exact ⟨layer_0_slot_11, layer_0_slot_11_claims, layer_0_slot_11_shape, layer_0_slot_11_terms,
      by decide +kernel, layer_0_slot_11_valid, layer_0_slot_11_acc⟩
  · exact ⟨layer_0_slot_12, layer_0_slot_12_claims, layer_0_slot_12_shape, layer_0_slot_12_terms,
      by decide +kernel, layer_0_slot_12_valid, layer_0_slot_12_acc⟩
  · exact ⟨layer_0_slot_13, layer_0_slot_13_claims, layer_0_slot_13_shape, layer_0_slot_13_terms,
      by decide +kernel, layer_0_slot_13_valid, layer_0_slot_13_acc⟩
  · exact ⟨layer_0_slot_14, layer_0_slot_14_claims, layer_0_slot_14_shape, layer_0_slot_14_terms,
      by decide +kernel, layer_0_slot_14_valid, layer_0_slot_14_acc⟩
  · exact ⟨layer_0_slot_15, layer_0_slot_15_claims, layer_0_slot_15_shape, layer_0_slot_15_terms,
      by decide +kernel, layer_0_slot_15_valid, layer_0_slot_15_acc⟩
  · exact ⟨layer_0_slot_16, layer_0_slot_16_claims, layer_0_slot_16_shape, layer_0_slot_16_terms,
      by decide +kernel, layer_0_slot_16_valid, layer_0_slot_16_acc⟩
  · exact ⟨layer_0_slot_17, layer_0_slot_17_claims, layer_0_slot_17_shape, layer_0_slot_17_terms,
      by decide +kernel, layer_0_slot_17_valid, layer_0_slot_17_acc⟩
  · exact ⟨layer_0_slot_18, layer_0_slot_18_claims, layer_0_slot_18_shape, layer_0_slot_18_terms,
      by decide +kernel, layer_0_slot_18_valid, layer_0_slot_18_acc⟩
  · exact ⟨layer_0_slot_19, layer_0_slot_19_claims, layer_0_slot_19_shape, layer_0_slot_19_terms,
      by decide +kernel, layer_0_slot_19_valid, layer_0_slot_19_acc⟩
  · exact ⟨layer_0_slot_20, layer_0_slot_20_claims, layer_0_slot_20_shape, layer_0_slot_20_terms,
      by decide +kernel, layer_0_slot_20_valid, layer_0_slot_20_acc⟩
  · exact ⟨layer_0_slot_21, layer_0_slot_21_claims, layer_0_slot_21_shape, layer_0_slot_21_terms,
      by decide +kernel, layer_0_slot_21_valid, layer_0_slot_21_acc⟩
  · exact ⟨layer_0_slot_22, layer_0_slot_22_claims, layer_0_slot_22_shape, layer_0_slot_22_terms,
      by decide +kernel, layer_0_slot_22_valid, layer_0_slot_22_acc⟩

/-- For each actually reached slot, its builder agrees and returns the captured
projection. The verifier run supplies the remaining counter room. -/
def RecordedRun {Backend Builder : Type} (program : Program Backend Builder) (P : BlockParams)
    (names : U32 → String) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History) : Prop :=
  ∀ (i : Usize) (now : Transcript) (current : accumulator.Accumulator) (past : slots_loop.History)
    (completed : Completed) (within : i.val < program.entries.length) (scheduled : i.val < 23),
    Reached program t acc history i now current past completed →
    let c := layer0 ⟨i.val, scheduled⟩
    CaptureOnDraws program.hashFn program.hash
      (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
      ⟨program.builder, past⟩ names P program.entries.val[i.val] (modelHistory past) now c.geometry c.claims ∧
    now.counter.val + program.entries.val[i.val].draw_count.val + 1 + (c.geometry.main + c.geometry.extension) ≤ U64.max

theorem run_layer0 {Backend Builder : Type} (program : Program Backend Builder)
    (H : HIn → Dig) (agrees : HashAgrees program.hashFn program.hash H) (names : U32 → String)
    (tag : MTag) (ioIn ioOut : Nat) (co : (HIn → Dig) → Cm → List ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (block : Fin blocks)
    (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (entries : program.entries.val = shieldEntries) (proofs : program.proofs.length = 23)
    (schedule : program.schedule = captureSchedule) (routes : program.routes = ⟨true, true⟩)
    (noClaims : modelAcc acc = {}) (noHistory : history.draws.val = [])
    (recorded : RecordedRun program (capturedParams (jPkR lrV2 tag ioIn ioOut co Rp block.val)) names t acc history) :
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc history = ok out ∧
      modelRun (jPkR lrV2 tag ioIn ioOut co Rp block.val) names program.proofs out =
        jSlotsLoop H (jPkR lrV2 tag ioIn ioOut co Rp block.val) block.val (toWord history.beta)
          (toWord history.gamma) (toWord history.alpha) [] 0 (program.proofs.val.map proofOf)
          (modelAcc acc) [] (modelTr t) := by
  let installed := jPkR lrV2 tag ioIn ioOut co Rp block.val
  let P := capturedParams installed
  let original := installedNumbers_jPkR lrV2 tag ioIn ioOut co Rp block.val
  have nums : InstalledNumbers P := ⟨original.shapes, original.terms, original.draws, original.columns⟩
  have limits := shieldLimits program P nums entries proofs
  have follows : CallsReady program H P block.val names t acc history := by
    intro i now state past completed hproof inside live space
    have scheduled : i.val < 23 := proofs ▸ hproof
    let certificate := layer0 ⟨i.val, scheduled⟩
    let entry := program.entries.val[i.val]
    have index : entry.slot.val = i.val := limits.ordinal i.val inside
    have inSchedule : i.val < shieldEntries.length := by simpa only [← entries] using inside
    obtain ⟨_, usedDraws, usedTerms⟩ := shieldEntry_numbers P nums i.val inSchedule
    have same : entry = shieldEntries[i.val] := by simp only [entry, entries]
    obtain ⟨provided, counter⟩ := recorded i now state past completed inside scheduled live
    have geometry : CapturedBounds P program.schedule entry certificate.geometry certificate.claims := by
      refine ⟨?_, certificate.shift, ?_, certificate.accum, ?_, ?_, ?_, ?_, ?_, ?_, nums.columns, rfl⟩
      · rw [index]
        unfold slotShape
        rw [nums.shapes]
        exact certificate.shape
      · rw [index]
        exact certificate.valid
      · rw [index, nums.terms]
        exact certificate.terms.symm
      · rw [index]
        exact limits.terms i.val hproof
      · rw [schedule]
        exact captureSchedule_fits P nums.shapes
      · rw [schedule, index]
        exact scheduled
      · rw [schedule]
        rfl
      · rw [schedule]
        rfl
    have flags : RoutesMatch program.routes block.val := routes ▸ installedRoutesMatch block
    have draws : entry.draw_count.val = P.draws entry.slot.val := by rw [index, same]; exact usedDraws
    have terms : entry.expected_terms.val = slotTerms P entry.slot.val := by rw [index, same]; exact usedTerms
    rw [← index] at space
    exact captured_inputs program H agrees P block.val names now state past entry program.proofs.val[i.val]
      certificate.geometry certificate.claims geometry flags draws terms provided space counter
  obtain ⟨out, executed, matched⟩ :=
    run_refines program H agrees P block.val names t acc history limits noClaims noHistory follows
  exact ⟨out, executed, installed_loop_output H installed block.val names program.proofs t acc history out
    (jPkR_routed lrV2 tag ioIn ioOut co Rp block) matched⟩

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.run_layer0
