import SlotLoopRefinement
import SlotRoutedCaptured

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Tr MTag)
open ZK60.Exec.Block
open ZK60.J (Lane blocks)
open ZK60.J.Blk (jSlotsLoop selected)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Whole (InstalledNumbers proofOf)
open SlotVerify.Routed (compactEndpoint capturedParams)
open SlotVerify.Endpoint (routesEveryDefinition loop_project)

def shieldEntries : List slot_step.Entry :=
  [⟨0#usize, 7#usize, 1#usize⟩, ⟨1#usize, 7#usize, 1#usize⟩, ⟨2#usize, 15#usize, 22#usize⟩,
   ⟨3#usize, 16#usize, 3#usize⟩, ⟨4#usize, 13#usize, 2#usize⟩, ⟨5#usize, 19#usize, 1#usize⟩,
   ⟨6#usize, 10#usize, 1#usize⟩, ⟨7#usize, 10#usize, 1#usize⟩, ⟨8#usize, 19#usize, 2#usize⟩,
   ⟨9#usize, 19#usize, 2#usize⟩, ⟨10#usize, 19#usize, 1#usize⟩, ⟨11#usize, 21#usize, 1#usize⟩,
   ⟨12#usize, 14#usize, 1#usize⟩, ⟨13#usize, 19#usize, 1#usize⟩, ⟨14#usize, 39#usize, 31#usize⟩,
   ⟨15#usize, 25#usize, 10#usize⟩, ⟨16#usize, 23#usize, 10#usize⟩, ⟨17#usize, 30#usize, 15#usize⟩,
   ⟨18#usize, 31#usize, 14#usize⟩, ⟨19#usize, 32#usize, 32#usize⟩, ⟨20#usize, 0#usize, 1#usize⟩,
   ⟨21#usize, 19#usize, 2#usize⟩, ⟨22#usize, 19#usize, 2#usize⟩]

private theorem entryAfterOrder (i : Nat) (h : i < shieldEntries.length) :
    shieldEntries[i].slot.val = i := by
  have agreement : shieldEntries.map (fun e => e.slot.val) = List.range 23 := by decide +kernel
  have loc : i < (shieldEntries.map (fun e => e.slot.val)).length := by simpa only [List.length_map] using h
  have right : i < (List.range 23).length := by rwa [← agreement]
  have eq : (shieldEntries.map (fun e => e.slot.val))[i]'loc = (List.range 23)[i]'right := by simp only [agreement]
  simpa only [List.getElem_map, List.getElem_range] using eq

theorem shieldEntry_numbers (P : BlockParams) (numbers : InstalledNumbers P)
    (i : Nat) (h : i < shieldEntries.length) :
    shieldEntries[i].slot.val = i ∧ shieldEntries[i].draw_count.val = P.draws i ∧
      shieldEntries[i].expected_terms.val = slotTerms P i := by
  have draws : shieldEntries.map (fun e => e.draw_count.val) = W16R2.shieldDrawList := by decide +kernel
  have terms : shieldEntries.map (fun e => e.expected_terms.val) = W16R2.shieldTerms := by decide +kernel
  refine ⟨entryAfterOrder i h, ?_, ?_⟩
  · rw [numbers.draws, W16R2.shieldDraws, ← draws, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h]
    rfl
  · rw [numbers.terms, ← terms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    rfl

theorem shieldLimits {Backend Builder : Type} (program : Program Backend Builder) (P : BlockParams)
    (numbers : InstalledNumbers P) (entries : program.entries.val = shieldEntries)
    (proofs : program.proofs.length = 23) : ScheduleLimits program P := by
  have size : program.entries.length = 23 := by
    change program.entries.val.length = 23
    rw [entries]
    rfl
  refine ⟨size.trans proofs.symm, proofs.le, ?_, ?_⟩
  · intro i ih
    have h : i < shieldEntries.length := by simpa only [← entries] using ih
    simpa only [entries] using entryAfterOrder i h
  · intro i ih
    rw [proofs] at ih
    rw [numbers.terms]
    have top : ∀ j : Fin 23, W16R2.shieldTerms.getD j.val 0 ≤ 32 := by decide +kernel
    exact top ⟨i, ih⟩

private theorem fixed_selection (block : Fin blocks) (slot : Nat) :
    selected block.val slot = if slot = 21 then some .input else if slot = 22 then some .output else none := by
  by_cases first : slot = 21
  · subst slot
    simpa only [↓reduceIte] using ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_sel21 block
  by_cases last : slot = 22
  · subst slot
    simpa only [first, ↓reduceIte] using ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ.blk_sel22 block
  · simp [selected, ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, first, last]

theorem shield_lane_order (block : Fin blocks) :
    (List.range 23).flatMap (fun i => (selected block.val i).toList) = [.input, .output] := by
  simp only [fixed_selection]
  decide +kernel

private theorem view_width (P : BlockParams) (i : Nat) (ps : List Proof) (entries : List slots_loop.CompletedSlot) :
    slotsView P i ps entries = slotsView (capturedParams P) i ps entries := by
  induction ps generalizing i entries with
  | nil => rfl
  | cons p ps ih =>
    cases entries with
    | nil => rfl
    | cons entry rest =>
      simp only [slotsView, ih]
      rfl

theorem modelRun_width (P : BlockParams) (names : U32 → String) (proofs : Slice Proof)
    (result : core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History) :
    modelRun P names proofs result = modelRun (capturedParams P) names proofs result := by
  rcases result with ⟨outcome, t, acc, history⟩
  cases outcome with
  | Ok done => simp only [modelRun, view_width P]
  | Err first =>
    cases first with
    | mk slot why =>
      cases why with
      | TerminalLayout | TerminalRecord => rfl
      | Step reason => cases reason <;> rfl

/-- An exact native loop at the compact width also refines the installed block
loop whenever the program routes every endpoint definition. -/
theorem installed_loop_output (H : HIn → Dig) (P : BlockParams) (k : Nat) (names : U32 → String)
    (proofs : Slice Proof) (t : Transcript) (acc : accumulator.Accumulator) (history : slots_loop.History)
    (result : core.result.Result Completed slots_loop.LoopRefusal × Transcript × accumulator.Accumulator × slots_loop.History)
    (routing : routesEveryDefinition P k)
    (exactRun : modelRun (capturedParams P) names proofs result =
      jSlotsLoop H (capturedParams P) k (toWord history.beta) (toWord history.gamma) (toWord history.alpha)
        [] 0 (proofs.val.map proofOf) (modelAcc acc) [] (modelTr t)) :
    modelRun P names proofs result =
      jSlotsLoop H P k (toWord history.beta) (toWord history.gamma) (toWord history.alpha)
        [] 0 (proofs.val.map proofOf) (modelAcc acc) [] (modelTr t) := by
  rw [modelRun_width, exactRun]
  exact loop_project H P compactEndpoint 128 128 k routing _ _ _ [] 0 _ _ [] _

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.shieldLimits
#print axioms SlotVerify.Ordered.shield_lane_order
#print axioms SlotVerify.Ordered.installed_loop_output
