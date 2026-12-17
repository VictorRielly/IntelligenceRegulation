/-
Item 4 of the J8 lane record, block `openingInput`, part 2a: J's honest slot loop at the installed slot data pushes
only claims whose value is the field word `ofK` of their reader's value, so every pushed claim's value is canonical
(the `oneSite` value guard of the block source map).

* **`jSlotClaims_ofK`**: `ClaimTrueJ.jSlotClaims_true` with the stronger hypothesis form `v = ofK (reader)`.
* **`loop_ofK`**: `ClaimTrueJ.loop_true` in that form; **`loop_valCanon`**: every claim's value is canonical.

Non-vacuity: `ofK` of `0` is canonical (`Fp2.zero`); failure control: a word with a limb `≥ p` is not canonical.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimTrueJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ValCanonJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ
open ZK60.J.Blk (ioLane jSlotClaims recordOf)

/-- **J's claims loop keeps `AllQ Q`** when `Q` holds of every claim valued at `ofK` of its reader. -/
theorem jSlotClaims_ofK (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (Q : Cm → Block.ZClaim → Prop)
    (hQ : ∀ (cm : Cm) (ps : List Block.ZPart) (v : Fp2), v = ofK shdP_U shdP_hbij (cs cm ⟨ps, Fp2.zero⟩) →
      Q cm ⟨ps, v⟩)
    (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4)
      (rs' : List (Lane × TermClaim)),
      (∀ j, ¬ RecAt sel tabs j →
        terms.getD (k + j) Fp2.zero = (stgPrivVals shdP_U shdP_hbij P cs rho es tabs).getD j Fp2.zero) →
      AllQ Q cl → jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl', rs') → AllQ Q cl'
  | [], k, cl, rs, cl', rs', _, hq, h => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hq
  | .eq _ _ :: ts, k, cl, rs, cl', rs', ht, hq, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_ofK P cs Q hQ sel rho es terms ts k cl rs cl' rs' (fun j hj => ht j hj) hq h
  | .pub _ :: ts, k, cl, rs, cl', rs', ht, hq, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_ofK P cs Q hQ sel rho es terms ts k cl rs cl' rs' (fun j hj => ht j hj) hq h
  | .priv p :: ts, k, cl, rs, cl', rs', ht, hq, h => by
    have ht' : ∀ j, ¬ RecAt sel ts j →
        terms.getD (k + 1 + j) Fp2.zero = (stgPrivVals shdP_U shdP_hbij P cs rho es ts).getD j Fp2.zero := by
      intro j hj
      have e := ht (j + 1) hj
      rw [show k + (j + 1) = k + 1 + j by omega] at e
      exact e
    have hpush : ∀ cl'' rs'', jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs = .ok (cl'', rs'') → recB sel p = false → AllQ Q cl'' := by
      intro cl'' rs'' h' hrec
      have ht0 : terms.getD k Fp2.zero = ofK shdP_U shdP_hbij
          (cs p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero)) := by
        have e := ht 0 (by show ¬ (recB sel p = true); rw [hrec]; exact Bool.false_ne_true)
        rw [Nat.add_zero] at e
        exact e
      have hnew : Q p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero)) := by
        unfold buildClaim
        apply hQ
        rw [ht0]
        rfl
      exact jSlotClaims_ofK P cs Q hQ sel rho es terms ts (k + 1) _ rs cl'' rs'' ht'
        (allQ_push Q cl p.cm _ hq hnew) h'
    cases hsel : sel with
    | none =>
      subst hsel
      simp only [jSlotClaims] at h
      exact hpush cl' rs' h rfl
    | some ln =>
      subst hsel
      by_cases hio : ioLane p.cm = some ln
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        cases hrc : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
        | none => rw [hrc] at h; cases h
        | some tc =>
          rw [hrc] at h
          exact jSlotClaims_ofK P cs Q hQ (some ln) rho es terms ts (k + 1) cl _ cl' rs' ht' hq h
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        exact hpush cl' rs' h (by simp [recB, hio])

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (assign : Hist → Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp) (M : MTable)
  (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)

/-- **Through the loop, `AllQ Q` is kept** for any `Q` holding of claims valued at `ofK` of the reader. -/
theorem loop_ofK (Q : Cm → Block.ZClaim → Prop)
    (hQ : ∀ (recs : List SlotRec) (cm : Cm) (ps : List Block.ZPart) (v : Fp2),
      v = ofK shdP_U shdP_hbij (assign (histOf beta gamma alpha recs) cm ⟨ps, Fp2.zero⟩) → Q cm ⟨ps, v⟩) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof), AllQ Q cur.acc.claims →
      proveLoop H P elog sel (csD P elog sel assign plane M) prepared stage beta gamma alpha n s cur =
        .ok (slots, cur1) → AllQ Q cur1.acc.claims
  | 0, s, cur, cur1, slots, hq, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hq
  | n + 1, s, cur, cur1, slots, hq, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨r, df, full, c, D', ⟨new, hcl⟩, hrho, hes, hterms, hD'⟩ :=
      advance_terms H P elog sel (csD P elog sel assign plane M) prepared stage beta gamma alpha s cur next sp hf
    have hok : TermsOk (atLog P (elog s)) (assign (histOf beta gamma alpha cur.recs)) (sel s) r.rho r.es r.terms
        df.tabs := by
      rw [hrho, hes, hterms]
      rcases hD' with rfl | ⟨lane, pl, pair, hsl, rfl⟩
      · exact csD_termsOk P elog sel assign plane M s _ _ _ _ _ _
      · have hbase := csD_termsOk P elog sel assign plane M s pair (histOf beta gamma alpha cur.recs) cur.acc df c
          full
        rw [hsl] at hbase ⊢
        rcases own_terms_cases (atLog P (elog s)) (csD P elog sel assign plane M s) lane pl pair s
            (histOf beta gamma alpha cur.recs) cur.acc df c full with e | ⟨idx, q, v, hsp, e⟩
        · rw [e]
          exact hbase
        · rw [e]
          exact set_termsOk _ _ lane _ _ _ df.tabs idx q v hsp hbase
    have hq' := jSlotClaims_ofK (atLog P (elog s)) (assign (histOf beta gamma alpha cur.recs)) Q (hQ cur.recs)
      (sel s) r.rho r.es r.terms df.tabs 0 cur.acc.claims [] next.acc.claims new
      (fun j hj => by rw [Nat.zero_add]; exact hok j hj) hq hcl
    exact loop_ofK Q hQ n (s + 1) next last tail hq' hr

/-- **Every claim of the loop has a canonical value** (from an empty start). -/
theorem loop_valCanon (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof) (h0 : cur.acc.claims = {})
    (h : proveLoop H P elog sel (csD P elog sel assign plane M) prepared stage beta gamma alpha n s cur =
        .ok (slots, cur1)) :
    AllQ (fun _ z => z.value.Canon) cur1.acc.claims :=
  loop_ofK H P elog sel assign plane M prepared stage beta gamma alpha (fun _ z => z.value.Canon)
    (fun _ _ _ v hv => by rw [hv]; exact ofK_canon shdP_U shdP_hbij _) n s cur cur1 slots
    (by rw [h0]; exact allQ_empty _) h

end Loop

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the zero word, canonical (the value of a claim whose reader reads `0`). Failure control: a
word with a real limb equal to the modulus is not canonical, so the guard is load-bearing. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises x := x = Fp2.zero
  honestAccepts x := x.Canon ∧ ¬ (⟨⟨ZK60.Exec.P64⟩, ⟨0⟩⟩ : Fp2).Canon

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨_, rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.ValCanonJ
