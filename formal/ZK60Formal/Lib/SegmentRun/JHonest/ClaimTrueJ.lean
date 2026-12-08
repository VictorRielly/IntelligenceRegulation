/-
Item 4 of the J8 lane record, the truth of the pushed claims, generic part: J's honest slot loop at the installed slot
data (`ConcreteSlots.slotData`) pushes only claims whose value is their claim reader's value (the J twin of the legacy
`HonestShield.slotClaims_claimTrue` / `IncAccInv` claims clause).

* `AllQ`: a predicate on every claim of the four commitments; `allQ_push`.
* `RecAt sel tabs j`: the `j`-th private table of `tabs` is the selected lane's (recorded, not pushed).
  `selectedPrivate_recAt`: `OwnedSlot.selectedPrivate` finds a recorded table.
* `TermsOk`: the terminal words agree with `stgPrivVals` (the reader's words) off the recorded tables;
  **`set_termsOk`**, **`patch_termsOk`** (the selected-terminal patch and the owned slot's write change only the
  recorded word).
* **`jSlotClaims_true`**: J's claims loop keeps `AllQ Q` when every pushed table's word is its reader's value.
* `jStSlotProve_terms`, **`advance_terms`**: one step of J's loop runs the claims loop on the words of the slot data it
  used (the stage's, or the owned slot's write over them).
* **`loop_true`**: through the loop at `ConcreteSlots.slotData`, `AllQ Q` is kept, for any `Q` the reader's values
  satisfy.

Non-vacuity: a one-table list whose private table is the selected lane's has its word recorded (`RecAt` at `0`);
failure control: with no selection it is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.SelCheckJ
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB jStSlotProve_claims)
open ZK60.J.Blk (ioLane jSlotClaims recordOf)

/-! ## 1. Claims of all four commitments -/

/-- `Q` holds of every claim, commitment by commitment. -/
def AllQ (Q : Cm → Block.ZClaim → Prop) (cl : Claims4) : Prop :=
  (∀ c ∈ cl.a, Q .a c) ∧ (∀ c ∈ cl.h, Q .h c) ∧ (∀ c ∈ cl.inp, Q .inp c) ∧ (∀ c ∈ cl.out, Q .out c)

theorem allQ_empty (Q : Cm → Block.ZClaim → Prop) : AllQ Q {} := by
  unfold AllQ
  simp

theorem allQ_push (Q : Cm → Block.ZClaim → Prop) (cl : Claims4) (cm : Cm) (z : Block.ZClaim) (hq : AllQ Q cl)
    (hz : Q cm z) : AllQ Q (cl.push cm z) := by
  obtain ⟨ha, hh, hi, ho⟩ := hq
  cases cm with
  | a =>
    refine ⟨fun c hc => ?_, hh, hi, ho⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with h1 | rfl
    · exact ha c h1
    · exact hz
  | h =>
    refine ⟨ha, fun c hc => ?_, hi, ho⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with h1 | rfl
    · exact hh c h1
    · exact hz
  | inp =>
    refine ⟨ha, hh, fun c hc => ?_, ho⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with h1 | rfl
    · exact hi c h1
    · exact hz
  | out =>
    refine ⟨ha, hh, hi, fun c hc => ?_⟩
    simp only [Claims4.push, List.mem_append, List.mem_singleton] at hc
    rcases hc with h1 | rfl
    · exact ho c h1
    · exact hz

/-! ## 2. Recorded tables and the terminal words -/

/-- **The `j`-th private table of `tabs` is recorded** under the selection `sel`. -/
def RecAt (sel : Option Lane) : List Tab → ℕ → Prop
  | [], _ => False
  | .priv p :: _, 0 => recB sel p = true
  | .priv _ :: ts, j + 1 => RecAt sel ts j
  | .eq _ _ :: ts, j => RecAt sel ts j
  | .pub _ :: ts, j => RecAt sel ts j

/-- `selectedPrivate` finds a recorded table, at its private ordinal. -/
theorem selectedPrivate_recAt (lane : Lane) :
    ∀ (tabs : List Tab) (i idx : ℕ) (q : Priv), OwnedSlot.selectedPrivate lane i tabs = some (idx, q) →
      i ≤ idx ∧ RecAt (some lane) tabs (idx - i)
  | [], i, idx, q, h => by cases h
  | .priv p :: rest, i, idx, q, h => by
    simp only [OwnedSlot.selectedPrivate] at h
    by_cases hio : ioLane p.cm = some lane
    · rw [ite_eq_left hio] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨le_rfl, ?_⟩
      rw [Nat.sub_self]
      show recB (some lane) p = true
      simp [recB, hio]
    · rw [ite_eq_right hio] at h
      obtain ⟨h1, h2⟩ := selectedPrivate_recAt lane rest (i + 1) idx q h
      refine ⟨by omega, ?_⟩
      rw [show idx - i = (idx - (i + 1)) + 1 by omega]
      exact h2
  | .eq _ _ :: rest, i, idx, q, h => by
    simp only [OwnedSlot.selectedPrivate] at h
    exact selectedPrivate_recAt lane rest i idx q h
  | .pub _ :: rest, i, idx, q, h => by
    simp only [OwnedSlot.selectedPrivate] at h
    exact selectedPrivate_recAt lane rest i idx q h

/-- **The words agree with the reader's words off the recorded tables.** -/
def TermsOk (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (sel : Option Lane) (rho es words : List Fp2)
    (tabs : List Tab) : Prop :=
  ∀ j, ¬ RecAt sel tabs j →
    words.getD j Fp2.zero = (stgPrivVals shdP_U shdP_hbij P cs rho es tabs).getD j Fp2.zero

/-- **Writing the selected table's word keeps `TermsOk`.** -/
theorem set_termsOk (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (lane : Lane) (rho es words : List Fp2)
    (tabs : List Tab) (idx : ℕ) (q : Priv) (v : Fp2) (hsel : OwnedSlot.selectedPrivate lane 0 tabs = some (idx, q))
    (h : TermsOk P cs (some lane) rho es words tabs) : TermsOk P cs (some lane) rho es (words.set idx v) tabs := by
  intro j hj
  have hrec := (selectedPrivate_recAt lane tabs 0 idx q hsel).2
  rw [Nat.sub_zero] at hrec
  have hne : idx ≠ j := fun e => hj (e ▸ hrec)
  rw [← h j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- **The selected-terminal patch keeps `TermsOk`** of the reader's words. -/
theorem patch_termsOk (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (sel : Option Lane) (plane : Lane → List Fp)
    (pair : Fp2) (tabs : List Tab) (rho es : List Fp2) :
    TermsOk P cs sel rho es
      (ConcreteSlots.patchSelected sel plane pair tabs rho es (stgPrivVals shdP_U shdP_hbij P cs rho es tabs)) tabs := by
  have h0 : ∀ sl, TermsOk P cs sl rho es (stgPrivVals shdP_U shdP_hbij P cs rho es tabs) tabs := fun _ _ _ => rfl
  unfold ConcreteSlots.patchSelected
  cases sel with
  | none => exact h0 none
  | some lane =>
    dsimp only
    cases h1 : OwnedSlot.selectedPrivate lane 0 tabs with
    | none => exact h0 _
    | some x =>
      obtain ⟨idx, q⟩ := x
      dsimp only
      cases h2 : OwnedSlot.terminalFor (plane lane) q rho es with
      | none => exact h0 _
      | some t => exact set_termsOk P cs lane rho es _ tabs idx q _ h1 (h0 _)

/-- The owned slot's words are the stage's, or the stage's with the selected word written. -/
theorem own_terms_cases (P : BlockParams) (D : Fp2 → SlotData P) (lane : Lane) (plane : List Fp) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (full : List Fp2) :
    (OwnedSlot.ownSlotData P D lane plane pair).terms s hist acc df c full = (D pair).terms s hist acc df c full ∨
      ∃ idx q v, OwnedSlot.selectedPrivate lane 0 df.tabs = some (idx, q) ∧
        (OwnedSlot.ownSlotData P D lane plane pair).terms s hist acc df c full =
          ((D pair).terms s hist acc df c full).set idx v := by
  simp only [OwnedSlot.ownSlotData]
  cases h1 : OwnedSlot.selectedPrivate lane 0 df.tabs with
  | none => exact Or.inl rfl
  | some x =>
    obtain ⟨idx, q⟩ := x
    cases h2 : OwnedSlot.terminalFor plane q (full.take (slotShape P s).1) (full.drop (slotShape P s).1) with
    | none => exact Or.inl (by simp only [h2])
    | some t => exact Or.inr ⟨idx, q, t.value pair, rfl, by simp only [h2]⟩

/-! ## 3. The claims loop -/

/-- **J's claims loop keeps `AllQ Q`** when every pushed table's word is its reader's value. -/
theorem jSlotClaims_true (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (Q : Cm → Block.ZClaim → Prop)
    (hQ : ∀ (cm : Cm) (ps : List Block.ZPart) (v : Fp2), v.toK shdP_U = cs cm ⟨ps, Fp2.zero⟩ → Q cm ⟨ps, v⟩)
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
    exact jSlotClaims_true P cs Q hQ sel rho es terms ts k cl rs cl' rs' (fun j hj => ht j hj) hq h
  | .pub _ :: ts, k, cl, rs, cl', rs', ht, hq, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_true P cs Q hQ sel rho es terms ts k cl rs cl' rs' (fun j hj => ht j hj) hq h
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
        rw [ht0, toK_ofK shdP_U shdP_hbij]
        rfl
      exact jSlotClaims_true P cs Q hQ sel rho es terms ts (k + 1) _ rs cl'' rs'' ht'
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
          exact jSlotClaims_true P cs Q hQ (some ln) rho es terms ts (k + 1) cl _ cl' rs' ht' hq h
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        exact hpush cl' rs' h (by simp [recB, hio])

/-! ## 4. One step of the loop, with the words used -/

/-- J's routed slot runs the claims loop on the words of its slot data. -/
theorem jStSlotProve_terms (H : HIn → Dig) (P' : BlockParams) (D' : SlotData P') (sl : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P' D' sl s hist acc t = .ok out) :
    ∃ (df : SlotDef) (full : List Fp2),
      (∃ new, jSlotClaims P' sl out.2.1.rho out.2.1.es out.2.1.terms df.tabs 0 acc.claims [] =
        .ok (out.2.2.1.claims, new)) ∧
      out.2.1.rho = full.take (slotShape P' s).1 ∧ out.2.1.es = full.drop (slotShape P' s).1 ∧
      out.2.1.terms = D'.terms s hist acc df (slotC H P' s t) full := by
  obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H P' D' sl s hist acc t out h
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      obtain ⟨df₀, hdf₀, hsp, hterms, hrho, hes, -⟩ := SelCheckJ.slotProve_out H P' D' s hist acc t sp₁ r₁ a₁ t₁ hslot
      rw [hdf] at hdf₀
      have e : df = df₀ := Except.ok.inj hdf₀
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          refine ⟨df₀, slotRho H P' D' s hist acc t df₀, ⟨new, by rw [← e]; exact hcl⟩, hrho, hes, ?_⟩
          exact hterms.trans (by rw [hsp]; rfl)

section Step

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **One step of the loop**: the claims loop runs on the words of the slot data used (the stage's at pair `0`, or the
owned slot's write over the stage's at the taken pair). -/
theorem advance_terms (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ (r : SlotRec) (df : SlotDef) (full : List Fp2) (c : Fp2) (D' : SlotData (atLog P (elog s))),
      (∃ new, jSlotClaims (atLog P (elog s)) (sel s) r.rho r.es r.terms df.tabs 0 before.acc.claims [] =
        .ok (next.acc.claims, new)) ∧
      r.rho = full.take (slotShape (atLog P (elog s)) s).1 ∧ r.es = full.drop (slotShape (atLog P (elog s)) s).1 ∧
      r.terms = D'.terms s (histOf beta gamma alpha before.recs) before.acc df c full ∧
      (D' = D s Fp2.zero ∨ ∃ lane plane pair, sel s = some lane ∧
        D' = OwnedSlot.ownSlotData (atLog P (elog s)) (D s) lane plane pair) := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, full, ⟨new, hcl⟩, hrho, hes, hterms⟩ := jStSlotProve_terms H _ _ none s _ _ _ r hr
    refine ⟨r.2.1, df, full, _, D s Fp2.zero, ⟨new, ?_⟩, hrho, hes, hterms, Or.inl rfl⟩
    rw [hn]
    exact hcl
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, full, ⟨new, hcl⟩, hrho, hes, hterms⟩ := jStSlotProve_terms H _ _ (some lane) s _ _ _ _ hj
    refine ⟨z.slot.2.1, df, full, _, _, ⟨new, ?_⟩, hrho, hes, hterms,
      Or.inr ⟨lane, _, pair, rfl, rfl⟩⟩
    rw [hn]
    exact hcl

end Step

/-! ## 5. Through the loop at the installed slot data -/

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (assign : Hist → Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp) (M : MTable)
  (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)

/-- The installed stage slot data (`NativeWiring.algorithms`' form, any mask table). -/
noncomputable abbrev csD : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)) := fun s pair =>
  ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel plane M pair

/-- The installed slot data's words are `TermsOk` of the reader at the slot's history. -/
theorem csD_termsOk (s : ℕ) (pair : Fp2) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (full : List Fp2) :
    TermsOk (atLog P (elog s)) (assign hist) (sel s) (full.take (slotShape (atLog P (elog s)) s).1)
      (full.drop (slotShape (atLog P (elog s)) s).1)
      ((csD P elog sel assign plane M s pair).terms s hist acc df c full) df.tabs :=
  patch_termsOk _ _ _ _ _ _ _ _

/-- **Through the loop, `AllQ Q` is kept** for any `Q` the reader's values satisfy. -/
theorem loop_true (Q : Cm → Block.ZClaim → Prop)
    (hQ : ∀ (recs : List SlotRec) (cm : Cm) (ps : List Block.ZPart) (v : Fp2),
      v.toK shdP_U = assign (histOf beta gamma alpha recs) cm ⟨ps, Fp2.zero⟩ → Q cm ⟨ps, v⟩) :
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
    have hq' := jSlotClaims_true (atLog P (elog s)) (assign (histOf beta gamma alpha cur.recs)) Q (hQ cur.recs)
      (sel s) r.rho r.es r.terms df.tabs 0 cur.acc.claims [] next.acc.claims new
      (fun j hj => by rw [Nat.zero_add]; exact hok j hj) hq hcl
    exact loop_true Q hQ n (s + 1) next last tail hq' hr

end Loop

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: one private table of the `inp` commitment, selected as the input lane: its word is
recorded (`RecAt` at `0`), so `TermsOk` asks nothing of it. Failure control: with no selection it is not recorded. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Priv
  premises p := p = ⟨.inp, [(0, Fp2.one)], 8, [], 0, 0⟩
  honestAccepts p := RecAt (some .input) [.priv p] 0 ∧ ¬ RecAt none [.priv p] 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · show recB (some .input) _ = true
    decide
  · show ¬ (recB none _ = true)
    decide

end ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ
