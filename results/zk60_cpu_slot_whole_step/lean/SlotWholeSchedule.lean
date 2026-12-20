import SlotWholeChecks

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec.Block (slotShape slotTerms slotDefChecks SlotDef Tab Priv SlotKind BlockParams)
open ZK60.Exec.Slot (TabV)
open SlotVerify.Accumulate (modelPrivate privateTables modelAcc modelKind)
open private private_ok public_ok usize_eq from SlotWholeChecks

def checkReason (s : Nat) (e : slot_step.StepRefusal) : String :=
  match e with
  | .Schedule => s!"private block: slot {s} differs from the declared schedule"
  | .PrivateShape => s!"private block: slot {s} table shape"
  | .PublicLength => s!"private block: slot {s} public table length"
  | _ => "private block: definition check"

private def private_bad (e : Nat) : Tab → Bool
  | .priv p => decide (e ≤ p.extRound) || decide (p.coords.length ≠ p.log)
  | _ => false

private def public_bad (n : Nat) : Tab → Bool
  | .pub words => decide (words.length ≠ 2 ^ n)
  | _ => false

private theorem private_count_native (ts : List Tab) :
    (privateTables ts).length = (ts.filter Tab.isPriv).length := by
  induction ts with
  | nil => rfl
  | cons t tail ih =>
    cases t with
    | eq point start => exact ih
    | pub words => exact ih
    | priv table =>
      change (privateTables tail).length + 1 = (tail.filter Tab.isPriv).length + 1
      rw [ih]

private theorem check_private_list (e : Nat) (tabs : List Tab) :
    (privateTables tabs).all (fun p => decide (p.extRound < e) && decide (p.coords.length = p.log)) =
      !(tabs.any (private_bad e)) := by
  induction tabs with
  | nil => rfl
  | cons tab tail ih =>
    cases tab with
    | eq point start => exact ih
    | pub words => exact ih
    | priv p =>
      change ((decide (p.extRound < e) && decide (p.coords.length = p.log)) &&
          (privateTables tail).all _) =
        !(private_bad e (.priv p) || tail.any (private_bad e))
      rw [ih]
      by_cases h₁ : p.extRound < e
      · have h : ¬ e ≤ p.extRound := Nat.not_le.mpr h₁
        by_cases h₂ : p.coords.length = p.log <;> simp [private_bad, h, h₁, h₂]
      · have h : e ≤ p.extRound := Nat.le_of_not_gt h₁
        simp [private_bad, h, h₁]

private def public_good (n : Nat) : TabV → Bool
  | .pub words => decide (words.length = 2 ^ n)
  | _ => true

private theorem check_public_list (n : Nat) (tabs : List Tab) :
    (tabs.map forgetClaim).all (public_good n) = !(tabs.any (public_bad n)) := by
  induction tabs with
  | nil => rfl
  | cons tab tail ih =>
    cases tab with
    | eq point start => exact ih
    | priv p => exact ih
    | pub words =>
      change (decide (words.length = 2 ^ n) && (tail.map forgetClaim).all _) =
        !(public_bad n (.pub words) || tail.any (public_bad n))
      rw [ih]
      by_cases h : words.length = 2 ^ n <;> simp [public_bad, h]

private theorem shape_checks_match (P : BlockParams) (s : Nat) (df : SlotDef) (data : DefinitionData)
    (relation : DefinitionDataMatches P s data df) :
    data.private_tables.val.all (private_ok data.core.extension_rounds) =
      !(df.tabs.any (private_bad (slotShape P s).2.1)) := by
  let good := fun p : Priv => decide (p.extRound < (slotShape P s).2.1) && decide (p.coords.length = p.log)
  have h := congrArg (fun tables : List Priv => tables.all good) relation.claimTables
  have ext : data.core.extension_rounds.val = (slotShape P s).2.1 := relation.extension
  have read : good ∘ modelPrivate = private_ok data.core.extension_rounds := by
    funext p
    simp only [Function.comp_apply, good, modelPrivate, List.length_map, private_ok, ext]
    rfl
  simp only [List.all_map, read] at h
  exact h.trans (check_private_list _ _)

private theorem public_checks_match (P : BlockParams) (s : Nat) (df : SlotDef) (data : DefinitionData)
    (relation : DefinitionDataMatches P s data df) :
    data.core.tables.val.all (public_ok data.core.main_rounds) = !(df.tabs.any (public_bad (slotShape P s).1)) := by
  have h := congrArg (fun tables : List TabV => tables.all (public_good (slotShape P s).1)) relation.terminalTables
  change (data.core.tables.val.map modelTable).all _ = _ at h
  simp only [List.all_map] at h
  have main : data.core.main_rounds.val = (slotShape P s).1 := relation.main
  have reads : public_good (slotShape P s).1 ∘ modelTable = public_ok data.core.main_rounds := by
    funext tab
    cases tab <;> simp only [Function.comp_apply, modelTable, public_good, public_ok, List.length_map, main]
  rw [reads] at h
  exact h.trans (by simpa only [List.all_map] using check_public_list (slotShape P s).1 df.tabs)

private theorem usize_widen (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  change System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> omega

def ValidationOnly (out : core.result.Result Unit slot_step.StepRefusal) : Prop :=
  match out with
  | .Err (.Definition _) | .Err (.Verification _) => False
  | _ => True

private theorem inequalityFlag (a b : Usize) : (a != b) = decide (a.val ≠ b.val) := by
  by_cases equal : a = b
  · subst b
    simp
  · have neq := mt (usize_eq a b).mpr equal
    have flag : (a == b) = false := Bool.eq_false_iff.mpr (fun h => equal (beq_iff_eq.mp h))
    change (!(a == b)) = _
    rw [flag, decide_eq_true neq]
    rfl

private theorem ok_if {α : Type} (p : Prop) [Decidable p] (x y : α) :
    ok (if p then x else y) = if p then ok x else ok y := by split <;> rfl

private def checked (position count host empty privateShape publicLength : Bool) :
    core.result.Result Unit slot_step.StepRefusal :=
  if position then .Err .Schedule
  else if count then .Err .Schedule
  else if host = empty then .Err .Schedule
  else if !privateShape then
    if !publicLength then .Ok () else .Err .PublicLength
  else .Err .PrivateShape

private theorem checked_model (s : Nat) (position count host empty privateShape publicLength : Bool) :
    (match checked position count host empty privateShape publicLength with
     | .Ok _ => Except.ok ()
     | .Err failure => Except.error (checkReason s failure)) =
      (if position || count || (host == empty) then Except.error (checkReason s .Schedule)
       else if privateShape then Except.error (checkReason s .PrivateShape)
       else if publicLength then Except.error (checkReason s .PublicLength)
       else Except.ok ()) ∧ ValidationOnly (checked position count host empty privateShape publicLength) := by
  cases position <;> cases count <;> cases host <;> cases empty <;>
    cases privateShape <;> cases publicLength <;> exact ⟨rfl, trivial⟩

set_option maxHeartbeats 30000 in
theorem entry_checks_refine (P : BlockParams) (e : slot_step.Entry) (df : SlotDef) (data : DefinitionData)
    (acc : accumulator.Accumulator) (relation : DefinitionDataMatches P e.slot.val data df)
    (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (shift : data.core.main_rounds.val < UScalarTy.Usize.numBits) :
    ∃ out, slot_step.entry_checks e acc data = ok out ∧
      (match out with | .Ok _ => Except.ok () | .Err failure => Except.error (checkReason e.slot.val failure)) =
        slotDefChecks P e.slot.val (modelAcc acc) df ∧ ValidationOnly out := by
  have ordinal : data.core.ordinal = UScalar.cast .U64 e.slot := by
    have word : data.core.ordinal.val = e.slot.val := relation.ordinal
    rw [← usize_widen e.slot] at word
    exact (by apply UScalar.eq_of_val_eq; exact word)
  have priorLen : acc.challenges.len.val = (modelAcc acc).cs.length := by simp [modelAcc, alloc.vec.Vec.len]
  have privateLen : data.private_tables.len.val = (df.tabs.filter Tab.isPriv).length := by
    have h := congrArg List.length relation.claimTables
    simp only [List.length_map] at h
    exact h.trans (private_count_native df.tabs)
  have hosts : data.core.hosted.val.isEmpty = df.hosted.isEmpty := by
    have h := congrArg List.isEmpty relation.hosted
    change (data.core.hosted.val.map _).isEmpty = df.hosted.isEmpty at h
    simpa only [List.isEmpty_map] using h
  have privates := private_shape_refines data.private_tables.deref data.core.extension_rounds
  have publics := public_lengths_refine data.core.tables.deref data.core.main_rounds shift
  have pShape := shape_checks_match P e.slot.val df data relation
  have pLengths := public_checks_match P e.slot.val df data relation
  have copy1 : data.private_tables.deref.val.all (private_ok data.core.extension_rounds) =
      !(df.tabs.any (private_bad (slotShape P e.slot.val).2.1)) := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using pShape
  have copy2 : data.core.tables.deref.val.all (public_ok data.core.main_rounds) =
      !(df.tabs.any (public_bad (slotShape P e.slot.val).1)) := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using pLengths
  have prev : (e.slot != acc.challenges.len) = decide (e.slot.val ≠ (modelAcc acc).cs.length) := by
    rw [inequalityFlag, priorLen]
  have terms : (data.private_tables.len != e.expected_terms) =
      decide ((df.tabs.filter Tab.isPriv).length ≠ slotTerms P e.slot.val) := by
    rw [inequalityFlag, privateLen, expected]
  have empty : decide (data.core.hosted.length = 0) = df.hosted.isEmpty := by
    rw [← hosts]
    change decide (data.core.hosted.val.length = 0) = data.core.hosted.val.isEmpty
    cases data.core.hosted.val <;> rfl
  let position := decide (e.slot.val ≠ (modelAcc acc).cs.length)
  let count := decide ((df.tabs.filter Tab.isPriv).length ≠ slotTerms P e.slot.val)
  let host := decide (P.kind e.slot.val = SlotKind.host)
  let badShape := df.tabs.any (private_bad (slotShape P e.slot.val).2.1)
  let badLength := df.tabs.any (public_bad (slotShape P e.slot.val).1)
  refine ⟨checked position count host df.hosted.isEmpty badShape badLength, ?_, ?_⟩
  · unfold slot_step.entry_checks
    cases hk : data.kind <;>
      simp only [hk, lift, bind_ok, ordinal, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        prev, terms, privates, publics, copy1, copy2, alloc.vec.Vec.is_empty, empty,
        checked, position, count, host, ← relation.kind, modelKind, badShape, badLength, ok_if,
        show decide (SlotKind.priv = SlotKind.host) = false from by decide,
        show decide (SlotKind.standalone = SlotKind.host) = false from by decide, decide_true]
  · exact checked_model e.slot.val position count host df.hosted.isEmpty badShape badLength

end SlotVerify.Whole

#print axioms SlotVerify.Whole.entry_checks_refine
