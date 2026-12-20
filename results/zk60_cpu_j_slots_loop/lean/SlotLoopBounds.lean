import SlotLoopModel

set_option autoImplicit false

namespace SlotVerify.Ordered

open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Fp2 Tr)
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotStep jSlotStep_ok jSlotClaims ioLane recordOf)
open SlotVerify.Accumulate (modelAcc modelClaims ClaimCapacity)
open SlotVerify.Routed (modelRecords)
open SlotVerify.Whole (proofOf)

private def Grows (before after : Claims4) (allowance : Nat) : Prop :=
  after.a.length ≤ before.a.length + allowance ∧ after.h.length ≤ before.h.length + allowance ∧
  after.inp.length ≤ before.inp.length + allowance ∧ after.out.length ≤ before.out.length + allowance

private theorem grows_push (before after : Claims4) (cm : Cm) (claim : ZClaim) (n : Nat)
    (h : Grows (before.push cm claim) after n) : Grows before after (n + 1) := by
  unfold Grows at h ⊢
  cases cm <;> simp only [Claims4.push, List.length_append, List.length_singleton] at h <;> omega

private theorem grows_more (before after : Claims4) (n : Nat)
    (h : Grows before after n) : Grows before after (n + 1) := by
  unfold Grows at h ⊢
  omega

private theorem claims_length (P : BlockParams) (lane : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (pos : Nat) (before after : Claims4) (rs rs' : List (Lane × TermClaim)),
      jSlotClaims P lane rho es terms tabs pos before rs = .ok (after, rs') →
      Grows before after ((tabs.filter Tab.isPriv).length) := by
  intro tabs
  induction tabs with
  | nil =>
    intro pos before after rs rs' accepted
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
    simp [Grows]
  | cons table rest ih =>
    intro pos before after rs rs' accepted
    cases table with
    | eq | pub =>
      simpa only [List.filter_cons, Tab.isPriv, Bool.false_eq_true, ↓reduceIte] using ih _ _ _ _ _ accepted
    | priv p =>
      simp only [List.filter_cons, Tab.isPriv, ↓reduceIte, List.length_cons]
      cases lane with
      | none =>
        simp only [jSlotClaims] at accepted
        exact grows_push _ _ _ _ _ (ih _ _ _ _ _ accepted)
      | some chosen =>
        by_cases routed : ioLane p.cm = some chosen
        · simp only [jSlotClaims, routed, ↓reduceIte] at accepted
          cases record : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
              (terms.getD pos Fp2.zero) with
          | none => rw [record] at accepted; cases accepted
          | some term =>
            rw [record] at accepted
            exact grows_more _ _ _ (ih _ _ _ _ _ accepted)
        · simp only [jSlotClaims, routed, ↓reduceIte] at accepted
          exact grows_push _ _ _ _ _ (ih _ _ _ _ _ accepted)

private theorem count_on_pass (P : BlockParams) (s : Nat) (acc : Acc) (df : SlotDef)
    (passed : slotDefChecks P s acc df = .ok ()) :
    (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
  unfold slotDefChecks at passed
  dsimp only at passed
  split at passed
  · cases passed
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at valid
    exact not_not.mp valid.1.2

theorem accepted_claims (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist) (p : Proof)
    (t : Transcript) (before after : accumulator.Accumulator) (last : slots_loop.CompletedSlot) (ending : Transcript)
    (accepted : jSlotStep H P k s hist (proofOf p) (modelAcc before) (modelTr t) =
      .ok (slotRecord P s p last.accepted, modelAcc after, modelRecords last.records, modelTr ending))
    (bound : slotTerms P s ≤ 32) :
    after.claims.a.length ≤ before.claims.a.length + 32 ∧ after.claims.h.length ≤ before.claims.h.length + 32 ∧
      after.claims.input.length ≤ before.claims.input.length + 32 ∧
      after.claims.output.length ≤ before.claims.output.length + 32 := by
  obtain ⟨_, a, df, cl, raw, defined, claimed, update⟩ := jSlotStep_ok H P k s hist (proofOf p) _ _
    _ _ _ _ accepted
  obtain ⟨df', _, _, defined', passed, _, _, _⟩ := slotStep_ok_fns H P s hist (proofOf p)
    (modelAcc before) (modelTr t) (slotRecord P s p last.accepted) a (modelTr ending) raw
  have same : df = df' := Except.ok.inj (defined.symm.trans defined')
  subst df'
  have growth := claims_length P (ZK60.J.Blk.selected k s) _ _ _ df.tabs 0 (modelAcc before).claims cl
    [] (modelRecords last.records) claimed
  have afterClaims : (modelAcc after).claims = cl := congrArg Acc.claims update
  rw [count_on_pass P s (modelAcc before) df passed, ← afterClaims] at growth
  unfold Grows at growth
  simp only [modelAcc, modelClaims, List.length_map] at growth
  change after.claims.a.val.length ≤ before.claims.a.val.length + 32 ∧
    after.claims.h.val.length ≤ before.claims.h.val.length + 32 ∧
    after.claims.input.val.length ≤ before.claims.input.val.length + 32 ∧
    after.claims.output.val.length ≤ before.claims.output.val.length + 32
  omega

/-- Array space carried by a prefix with this many slots left. Each slot appends
at most two regular functionals, one host functional, and 32 claims. -/
structure Room (acc : accumulator.Accumulator) (left : Nat) : Prop where
  ordinary : acc.functionals.length + 2 * left ≤ Usize.max
  host : acc.host_functionals.length + left ≤ Usize.max
  claim : ClaimCapacity acc.claims (32 * left)

theorem room_after (H : HIn → Dig) (P : BlockParams) (k s : Nat) (hist : Hist) (p : Proof)
    (t : Transcript) (before after : accumulator.Accumulator) (last : slots_loop.CompletedSlot) (ending : Transcript)
    (accepted : jSlotStep H P k s hist (proofOf p) (modelAcc before) (modelTr t) =
      .ok (slotRecord P s p last.accepted, modelAcc after, modelRecords last.records, modelTr ending))
    (bound : slotTerms P s ≤ 32) (left : Nat) (room : Room before (left + 1)) : Room after left := by
  obtain ⟨_, _, regular, hosted⟩ := accepted_lengths H P k s hist p t before after last ending accepted
  obtain ⟨a, h, input, output⟩ := accepted_claims H P k s hist p t before after last ending accepted bound
  obtain ⟨ordinarySpace, hostSpace, aSpace, hSpace, inputSpace, outputSpace⟩ := room
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.accepted_claims
#print axioms SlotVerify.Ordered.room_after
