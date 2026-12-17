/-
The slot proofs an accepting J slot loop consumed have the wire shape of the stage geometry.

Route (b), the slot half of the writer's own shape check (`InWire.validateStageWireShape`): the honest producer's
slot proofs are consumed by the installed slot verifier inside the producer (`OwnedEndpoints.inc` runs `jIncSlots` on
them before opening), so the shape the writer checks follows from that acceptance, not from an assumption about every
slot proof.

1. `scLoop_lengths`, `scVerify_lengths`: an accepting sumcheck verifier read `nRounds` rounds of `degree + 1` words.
2. `slotStep_shape`: an accepting slot step read `n + e` rounds of `d + 1` words (`slotShape`) and `slotTerms` terms
   (the slot's own definition check fixes its private-table count to `slotTerms`, the terminal guard fixes the terms
   to that count).
3. `jStSlotsLoop_shape`: every slot proof an accepting J stage slot loop read, at its index, has the shape of the
   stage geometry's slot and term count at that index (`atLog` changes only the IO row width).
4. Non-vacuity: an accepting one-round sumcheck read one round of `degree + 1` words; failure fixture: a sumcheck with a round
   of the wrong length is refused (`scLoop_bad_round`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestGroups
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.SlotWireShape

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run

variable (H : HIn → Dig)

/-! ## 1. The sumcheck verifier's round lengths -/

theorem scLoop_lengths (degree : ℕ) : ∀ (ss : List (List Fp2)) (j : ℕ) (claim : Fp2) (chs : List Fp2) (t : Tr)
    (x : Fp2 × List Fp2), (scLoop H degree j claim chs ss t).1 = .ok x → ∀ r ∈ ss, r.length = degree + 1
  | [], _, _, _, _, _, _ => fun r hr => by cases hr
  | s :: ss, j, claim, chs, t, x, h => by
    by_cases hl : s.length = degree + 1
    · simp only [scLoop, hl, ne_eq, not_true_eq_false, ↓reduceIte] at h
      split at h
      · split at h
        · cases h
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hl
          · exact scLoop_lengths degree ss _ _ _ _ x h r hr
      · cases h
    · rw [scLoop, ite_eq_left hl] at h
      cases h

theorem scVerify_lengths (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr)
    (x : Fp2 × List Fp2) (h : (scVerify H claimed degree nRounds rounds t).1 = .ok x) :
    rounds.length = nRounds ∧ ∀ r ∈ rounds, r.length = degree + 1 := by
  unfold scVerify at h
  by_cases hn : rounds.length = nRounds
  · rw [ite_eq_right (not_not.mpr hn)] at h
    exact ⟨hn, scLoop_lengths H degree rounds 0 claimed [] t x h⟩
  · rw [ite_eq_left hn] at h
    cases h

/-! ## 2. One accepting slot step -/

private theorem exGuard_ok {b : Bool} {msg : String} {u : Unit} (h : exGuard b msg = .ok u) : b = false := by
  unfold exGuard at h
  cases b
  · rfl
  · cases h

private theorem slotDefChecks_terms (P : BlockParams) (s : ℕ) (acc : Acc) (df : SlotDef) (u : Unit)
    (h : slotDefChecks P s acc df = .ok u) : (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
  unfold slotDefChecks at h
  dsimp only at h
  by_cases hc : (decide (s ≠ acc.cs.length) || decide ((df.tabs.filter Tab.isPriv).length ≠ slotTerms P s)
      || (decide (P.kind s = SlotKind.host) == df.hosted.isEmpty)) = true
  · rw [ite_eq_left hc] at h
    cases h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    exact not_not.mp hc.1.2

/-- **An accepting slot step read a proof of the slot's shape**: `n + e` rounds of `d + 1` words and `slotTerms`
terms. -/
theorem slotStep_shape (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (r : SlotRec)
    (acc' : Acc) (t' : Tr) (h : slotStep H P s hist sp acc t = .ok (r, acc', t')) :
    sp.rounds.length = (slotShape P s).1 + (slotShape P s).2.1 ∧
      (∀ rd ∈ sp.rounds, rd.length = (slotShape P s).2.2 + 1) ∧ sp.terms.length = slotTerms P s := by
  unfold slotStep at h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨u1, hchk, h⟩ := ex_bind_ok h
  obtain ⟨u2, -, h⟩ := ex_bind_ok h
  obtain ⟨u3, hterm, h⟩ := ex_bind_ok h
  obtain ⟨claimed, -, h⟩ := ex_bind_ok h
  obtain ⟨fr, hfr, -⟩ := ex_bind_ok h
  have hsv := scCheck_ok hfr
  obtain ⟨hlen, hrd⟩ := scVerify_lengths H _ _ _ _ _ fr hsv
  have ht := exGuard_ok hterm
  simp only [decide_eq_false_iff_not, not_not] at ht
  exact ⟨hlen, hrd, ht.trans (slotDefChecks_terms P s acc df u1 hchk)⟩

/-! ## 3. The J stage slot loop -/

/-- **Every slot proof an accepting J stage slot loop read has the stage geometry's shape at its index.** -/
theorem jStSlotsLoop_shape (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (s : ℕ) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (x : List SlotRec × Acc × List (Lane × TermClaim) × Tr),
      jStSlotsLoop H P elog selOf b g a recs s sps acc ios t = .ok x →
      ∀ (i : ℕ) (p : SlotProof), sps[i]? = some p →
        p.rounds.length = (slotShape P (s + i)).1 + (slotShape P (s + i)).2.1 ∧
          (∀ rd ∈ p.rounds, rd.length = (slotShape P (s + i)).2.2 + 1) ∧ p.terms.length = slotTerms P (s + i)
  | [], _, _, _, _, _, _, _ => fun i p hp => by simp at hp
  | sp :: sps, recs, s, acc, ios, t, x, h => by
    unfold jStSlotsLoop at h
    split at h
    · cases h
    · rename_i r acc' new t' hstep
      intro i p hp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        obtain ⟨-, a1, -, -, hsl, -⟩ := jStSlotStep_ok H _ _ _ _ _ _ _ _ _ _ _ hstep
        exact slotStep_shape H (atLog P (elog s)) s _ sp acc t r a1 t' hsl
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp
        have ih := jStSlotsLoop_shape P elog selOf b g a sps _ (s + 1) acc' (ios ++ new) t' x h i p hp
        rw [show s + 1 + i = s + (i + 1) by omega] at ih
        exact ih

/-! ## 4. Non-vacuity and failure fixture -/

private def fxH (_ : HIn) : Dig := ⟨List.replicate 32 0, by simp⟩

/-- Failure fixture: a sumcheck round of the wrong length is refused. -/
theorem scLoop_bad_round :
    (scLoop fxH 1 0 Fp2.zero [] [[Fp2.zero]] (Tr.new fxH [])).1 = .error (.len 0 1 1) := rfl

/-- Non-vacuity: a one-round degree-`1` sumcheck whose round sums to the claim is accepted (premise), and the verifier
read one round of two words. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (List Fp2)
  premises rounds := ∃ x, (scVerify fxH Fp2.zero 1 1 rounds (Tr.new fxH [])).1 = .ok x
  honestAccepts rounds := rounds.length = 1 ∧ ∀ r ∈ rounds, r.length = 1 + 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hacc : ∃ x, (scVerify fxH Fp2.zero 1 1 [[Fp2.zero, Fp2.zero]] (Tr.new fxH [])).1 = .ok x := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := hacc
  exact ⟨[[Fp2.zero, Fp2.zero]], ⟨x, hx⟩, scVerify_lengths fxH Fp2.zero 1 1 _ _ x hx⟩

end ZK60.Lib.SegmentRun.JHonest.SlotWireShape
