import SlotRoutedStep
import ZK60Formal.CoverW16Unmask

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Fp2 Tr)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotStep jSlotStep_ok)
open SlotIrEval (toWord values)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Routed (modelRecords modelRoutedResult)
open SlotVerify.Whole (proofOf checkReason coreError)

abbrev Completed := alloc.vec.Vec slots_loop.CompletedSlot

def modelHistory (history : slots_loop.History) : Hist :=
  ⟨toWord history.beta, toWord history.gamma, toWord history.alpha,
    history.draws.val.map (fun row => row.val.map toWord)⟩

def slotRecord (P : BlockParams) (s : Nat) (proof : Proof) (accepted : slot_step.Accepted) : SlotRec :=
  let v := modelOut accepted.verified
  let main := (slotShape P s).1
  ⟨accepted.draws.val.map toWord, v.c, toWord proof.scalar, v.claimed, v.rhoFull.take main,
    v.rhoFull.drop main, (modelProof proof).terms, v.fin⟩

def refusalText (P : BlockParams) (names : U32 → String) (s : Nat) : routed_step.RoutedRefusal → String
  | .TerminalLayout => "joint boundary: unexpected block terminal layout"
  | .TerminalRecord => "joint boundary: terminal record"
  | .Step (.Definition reason) => names reason
  | .Step (.Verification reason) => coreError s (P.name s) (modelSlotRefusal reason)
  | .Step other => checkReason s other

theorem accepted_view (P : BlockParams) (s : Nat) (names : U32 → String) (p : Proof)
    (accepted : slot_step.Accepted) (records : SlotVerify.Routed.Records)
    (t : Transcript) (acc : accumulator.Accumulator) :
    modelRoutedResult P s names p (.Ok (accepted, records), t, acc) =
      .ok (slotRecord P s p accepted, modelAcc acc, modelRecords records, modelTr t) := rfl

theorem refused_view (P : BlockParams) (s : Nat) (names : U32 → String) (p : Proof)
    (cause : routed_step.RoutedRefusal) (t : Transcript) (acc : accumulator.Accumulator) :
    modelRoutedResult P s names p (.Err cause, t, acc) = .error (refusalText P names s cause) := by
  cases cause with
  | TerminalLayout | TerminalRecord => rfl
  | Step reason => cases reason <;> rfl

def slotsView (P : BlockParams) : Nat → List Proof → List slots_loop.CompletedSlot → List SlotRec
  | i, p :: ps, entry :: entries => slotRecord P i p entry.accepted :: slotsView P (i + 1) ps entries
  | _, _, _ => []

def censusView (completed : List slots_loop.CompletedSlot) : List (Lane × TermClaim) :=
  completed.flatMap (fun slot => modelRecords slot.records)

theorem view_size (P : BlockParams) (i : Nat) (ps : List Proof) (entries : List slots_loop.CompletedSlot)
    (length : ps.length = entries.length) : (slotsView P i ps entries).length = entries.length := by
  induction entries generalizing i ps with
  | nil => simp [slotsView]
  | cons entry tail ih =>
    cases ps with
    | nil => simp at length
    | cons p ps =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at length
      simp only [slotsView, List.length_cons, ih _ _ length]

theorem view_snoc (P : BlockParams) (i : Nat) (ps : List Proof) (entries : List slots_loop.CompletedSlot)
    (length : ps.length = entries.length) (p : Proof) (next : slots_loop.CompletedSlot) :
    slotsView P i (ps ++ [p]) (entries ++ [next]) =
      slotsView P i ps entries ++ [slotRecord P (i + entries.length) p next.accepted] := by
  induction entries generalizing i ps with
  | nil => cases ps <;> simp_all [slotsView]
  | cons entry rest ih =>
    cases ps with
    | nil => simp at length
    | cons head tail =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at length
      simp only [List.cons_append, slotsView, ih _ _ length, List.length_cons]
      have pos : i + 1 + rest.length = i + (rest.length + 1) := by omega
      rw [pos]

theorem census_snoc (previous : List slots_loop.CompletedSlot) (current : slots_loop.CompletedSlot) :
    censusView (previous ++ [current]) = censusView previous ++ modelRecords current.records := by
  simp [censusView]

theorem accepted_lengths (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist) (p : Proof)
    (t : Transcript) (before after : accumulator.Accumulator) (last : slots_loop.CompletedSlot) (ending : Transcript)
    (accepted : jSlotStep H P k s hist (proofOf p) (modelAcc before) (modelTr t) =
      .ok (slotRecord P s p last.accepted, modelAcc after, modelRecords last.records, modelTr ending)) :
    after.challenges.length = before.challenges.length + 1 ∧ after.scalars.length = before.scalars.length + 1 ∧
      after.functionals.length ≤ before.functionals.length + 2 ∧
      after.host_functionals.length ≤ before.host_functionals.length + 1 := by
  obtain ⟨_, a, _, claims, raw, _, _, update⟩ := jSlotStep_ok H P k s hist (proofOf p) _ _
    _ _ _ _ accepted
  obtain ⟨df, mask, rho, _, _, _, _, ordinary⟩ := slotStep_ok_fns H P s hist (proofOf p)
    (modelAcc before) (modelTr t) (slotRecord P s p last.accepted) a (modelTr ending) raw
  have chals := congrArg (fun a : Acc => a.cs.length) update
  have scas := congrArg (fun a : Acc => a.scalars.length) update
  have fs := congrArg (fun a : Acc => a.fs.length) update
  have host := congrArg (fun a : Acc => a.hostFs.length) update
  rw [ordinary] at chals scas fs host
  simp only [modelAcc, slotAcc, List.length_map, List.length_append, List.length_singleton] at chals scas fs host
  refine ⟨chals, scas, ?_, ?_⟩
  · cases h : P.kind s <;> simp only [h, List.length_map, List.length_append, List.length_singleton] at fs <;>
      change after.functionals.val.length ≤ before.functionals.val.length + 2 <;> omega
  · cases h : P.kind s <;> simp only [h, List.length_map, List.length_append, List.length_singleton] at host <;>
      change after.host_functionals.val.length ≤ before.host_functionals.val.length + 1 <;> omega

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.accepted_lengths
