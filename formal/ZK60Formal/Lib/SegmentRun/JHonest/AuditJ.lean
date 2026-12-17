/-
Item 4 of the J8 lane record, the opening audit, generic part: the claims an honest stage loop pushes pass
`ExecOpeningBlock.auditClaims` (`HonestShield.auditClaims_ok_of_surviving`, per-slot mask rows).

* `pushedPrivs`: the private tables a slot's claims loop pushes to one commitment, in order (the selected lane's IO
  table is recorded, not pushed); `Built`: a claim is `buildClaim` of its table at the record's `ρ`, `e`.
  **`jSlotClaims_built`**: J's claims loop appends exactly the built claims of the pushed tables.
* **`advance_audit`**: one step of J's loop appends one record `r`, runs the claims loop at `r.ρ`, `r.e` on the slot's
  accepted definition, and `r.e` is canonical, off `0` and `1` (the degenerate-extension refusal), of the schedule's
  extension length.
* `privAudB`, `slotAudB`: per pushed table, the facts `HonestShield.buildClaim_survivingAuditClaim` reads (a positive
  log, the point length, extension round `0`, data rows below the mask base), and per slot the mask rows of its pushed
  tables are its consecutive reserved pairs from the schedule prefix. Both are closed evaluations at a stage's
  literal layout.
* `AudInv`: the claims so far touch exactly the first reserved pairs, in order, and each survives the audit.
  **`audInv_step`**, **`loop_audInv`** (both commitments at once), **`audit_final`**, **`audit_final_sum`** (with the
  LogUp sum claim appended).

Non-vacuity: a one-slice table of log `12` passes `privAudB` at mask base `1`; failure control: at mask base `0` its
data row is not below the base.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimKeyJ
import ZK60Formal.HonestShieldRunProg
import ZK60Formal.HonestShieldSegRefusal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.AuditJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotProve)
open ZK60.HonestShield (SurvivingAuditClaim partSiteRows auditClaims_ok_of_surviving
  buildClaim_survivingAuditClaim countNat_range'_of_mem slotProve_ok_struct flatMap_pairs_eq_range')
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB push_a push_h claimPoint_eq jStSlotProve_claims)
open ZK60.J.Blk (ioLane jSlotClaims recordOf)

/-! ## 1. The built claims of a slot -/

/-- **The private tables a slot's claims loop pushes to `cm`**, in order. -/
def pushedPrivs (sel : Option Lane) (cm : Cm) : List Tab → List Priv
  | [] => []
  | .eq _ _ :: ts => pushedPrivs sel cm ts
  | .pub _ :: ts => pushedPrivs sel cm ts
  | .priv p :: ts => (if !recB sel p && decide (p.cm = cm) then [p] else []) ++ pushedPrivs sel cm ts

theorem pushedPrivs_cm (sel : Option Lane) (cm : Cm) :
    ∀ (ts : List Tab) (p : Priv), p ∈ pushedPrivs sel cm ts → p.cm = cm
  | [], _, h => by cases h
  | .eq _ _ :: ts, p, h => pushedPrivs_cm sel cm ts p h
  | .pub _ :: ts, p, h => pushedPrivs_cm sel cm ts p h
  | .priv q :: ts, p, h => by
    simp only [pushedPrivs, List.mem_append] at h
    rcases h with h | h
    · by_cases hb : (!recB sel q && decide (q.cm = cm)) = true
      · rw [ite_eq_left hb, List.mem_singleton] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.2
      · rw [ite_eq_right hb] at h
        cases h
    · exact pushedPrivs_cm sel cm ts p h

/-- `c` is the claim `buildClaim` makes from `p` at `ρ`, `e` (any value). -/
def Built (P : BlockParams) (rho es : List Fp2) (p : Priv) (c : Block.ZClaim) : Prop :=
  ∃ v, c = buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v

/-- **J's claims loop appends exactly the built claims of the pushed tables.** -/
theorem jSlotClaims_built (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4)
      (rs' : List (Lane × TermClaim)),
      jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl', rs') →
      ∃ La Lh, cl'.a = cl.a ++ La ∧ cl'.h = cl.h ++ Lh ∧
        List.Forall₂ (Built P rho es) (pushedPrivs sel .a tabs) La ∧
        List.Forall₂ (Built P rho es) (pushedPrivs sel .h tabs) Lh
  | [], k, cl, rs, cl', rs', h => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], by simp, by simp, List.Forall₂.nil, List.Forall₂.nil⟩
  | .eq _ _ :: ts, k, cl, rs, cl', rs', h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_built P sel rho es terms ts k cl rs cl' rs' h
  | .pub _ :: ts, k, cl, rs, cl', rs', h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_built P sel rho es terms ts k cl rs cl' rs' h
  | .priv p :: ts, k, cl, rs, cl', rs', h => by
    have hpush : ∀ cl'' rs'', jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs = .ok (cl'', rs'') → recB sel p = false →
        ∃ La Lh, cl''.a = cl.a ++ La ∧ cl''.h = cl.h ++ Lh ∧
          List.Forall₂ (Built P rho es) (pushedPrivs sel .a (.priv p :: ts)) La ∧
          List.Forall₂ (Built P rho es) (pushedPrivs sel .h (.priv p :: ts)) Lh := by
      intro cl'' rs'' h' hrec
      obtain ⟨La, Lh, ha, hh, hsa, hsh⟩ := jSlotClaims_built P sel rho es terms ts (k + 1) _ rs cl'' rs'' h'
      let z := buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero)
      have hz : Built P rho es p z := ⟨_, rfl⟩
      refine ⟨(if p.cm = .a then [z] else []) ++ La, (if p.cm = .h then [z] else []) ++ Lh, ?_, ?_, ?_, ?_⟩
      · rw [ha, push_a, List.append_assoc]
      · rw [hh, push_h, List.append_assoc]
      · simp only [pushedPrivs, hrec, Bool.not_false, Bool.true_and]
        by_cases hc : p.cm = .a
        · simp only [hc, ↓reduceIte, decide_true, List.singleton_append]
          exact List.Forall₂.cons hz hsa
        · simp only [hc, ↓reduceIte, decide_false, List.nil_append]
          exact hsa
      · simp only [pushedPrivs, hrec, Bool.not_false, Bool.true_and]
        by_cases hc : p.cm = .h
        · simp only [hc, ↓reduceIte, decide_true, List.singleton_append]
          exact List.Forall₂.cons hz hsh
        · simp only [hc, ↓reduceIte, decide_false, List.nil_append]
          exact hsh
    cases hsel : sel with
    | none =>
      rw [hsel] at h hpush
      simp only [jSlotClaims] at h
      exact hpush cl' rs' h rfl
    | some ln =>
      rw [hsel] at h hpush
      by_cases hio : ioLane p.cm = some ln
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        have hna : p.cm ≠ .a := fun hc => by rw [hc] at hio; cases hio
        have hnh : p.cm ≠ .h := fun hc => by rw [hc] at hio; cases hio
        cases hrc : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
        | none => rw [hrc] at h; cases h
        | some tc =>
          rw [hrc] at h
          obtain ⟨La, Lh, ha, hh, hsa, hsh⟩ := jSlotClaims_built P (some ln) rho es terms ts (k + 1) cl _ cl' rs' h
          refine ⟨La, Lh, ha, hh, ?_, ?_⟩
          · simpa [pushedPrivs, recB, hio, hna] using hsa
          · simpa [pushedPrivs, recB, hio, hnh] using hsh
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        exact hpush cl' rs' h (by simp [recB, hio])

/-! ## 2. One step of the loop, with the extension challenges -/

section Step

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- J's routed slot's record carries the honest slot's extension challenges: canonical, off `0` and `1`, of the
schedule's extension length. -/
theorem jStSlotProve_es (P' : BlockParams) (D' : SlotData P') (sl : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P' D' sl s hist acc t = .ok out) :
    (∀ e ∈ out.2.1.es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) ∧ out.2.1.es.length = (slotShape P' s).2.1 := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      obtain ⟨_, _, _, _, _, he, heL, _⟩ := slotProve_ok_struct H P' D' s hist acc t sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨he, heL⟩

/-- **One step of the loop**: one record `r`, the claims loop at `r.ρ`, `r.e` on the accepted definition, and the
extension challenges' facts. -/
theorem advance_audit (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ (r : SlotRec) (df : SlotDef), next.recs = before.recs ++ [r] ∧
      (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df ∧
      (∃ new, jSlotClaims (atLog P (elog s)) (sel s) r.rho r.es r.terms df.tabs 0 before.acc.claims [] =
        .ok (next.acc.claims, new)) ∧
      (∀ e ∈ r.es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) ∧
      r.es.length = (slotShape (atLog P (elog s)) s).2.1 := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ none s _ _ _ r hr
    obtain ⟨he, heL⟩ := jStSlotProve_es H _ _ none s _ _ _ r hr
    refine ⟨r.2.1, df, by rw [hn]; rfl, hdf, ⟨new, ?_⟩, he, heL⟩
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
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ (some lane) s _ _ _ _ hj
    obtain ⟨he, heL⟩ := jStSlotProve_es H _ _ (some lane) s _ _ _ _ hj
    refine ⟨z.slot.2.1, df, by rw [hn]; rfl, hdf, ⟨new, ?_⟩, he, heL⟩
    rw [hn]
    exact hcl

end Step

/-! ## 3. The audit invariant -/

/-- **The audit facts of one pushed table** at row log `N` and mask base `mb`. -/
def privAudB (N mb : ℕ) (p : Priv) : Bool :=
  decide (0 < p.log) && decide (p.coords.length = p.log) && decide (p.extRound = 0) &&
    p.slices.all (fun sc => decide (sc.1 / 2 ^ N + (2 ^ p.log + 2 ^ N - 1) / 2 ^ N ≤ mb))

/-- **A slot's audit facts on one commitment**: its pushed tables' mask rows are the `c` consecutive reserved pairs
from the prefix `pre`, and each table passes `privAudB`. -/
def slotAudB (N mb pre c : ℕ) (sel : Option Lane) (cm : Cm) (tabs : List Tab) : Bool :=
  decide ((pushedPrivs sel cm tabs).map Priv.maskRow = (List.range c).map (fun j => mb + 2 * (pre + j))) &&
    (pushedPrivs sel cm tabs).all (privAudB N mb)

/-- Keep only the private tables of commitment `cm`; `slotAudB` on `cm` reads nothing else. A stage's definition
outputs are normalized with it before the closed evaluation (its other tables carry free data). -/
def normC (cm : Cm) : Tab → Tab
  | .priv p => if p.cm = cm then .priv p else .pub []
  | .eq _ _ => .pub []
  | .pub _ => .pub []

theorem pushedPrivs_normC (sel : Option Lane) (cm : Cm) :
    ∀ ts : List Tab, pushedPrivs sel cm (ts.map (normC cm)) = pushedPrivs sel cm ts
  | [] => rfl
  | .eq _ _ :: ts => pushedPrivs_normC sel cm ts
  | .pub _ :: ts => pushedPrivs_normC sel cm ts
  | .priv p :: ts => by
    by_cases hc : p.cm = cm
    · have e : normC cm (.priv p) = .priv p := by simp [normC, hc]
      rw [List.map_cons, e]
      simp only [pushedPrivs]
      rw [pushedPrivs_normC sel cm ts]
    · have e : normC cm (.priv p) = .pub [] := by simp [normC, hc]
      rw [List.map_cons, e]
      simp only [pushedPrivs, hc, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact pushedPrivs_normC sel cm ts

theorem slotAudB_normC (N mb pre c : ℕ) (sel : Option Lane) (cm : Cm) (ts : List Tab) :
    slotAudB N mb pre c sel cm (ts.map (normC cm)) = slotAudB N mb pre c sel cm ts := by
  unfold slotAudB
  rw [pushedPrivs_normC]

/-- The reserved rows a claim touches. -/
def touched (N mb prox : ℕ) (c : Block.ZClaim) : List ℕ :=
  c.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb)))

/-- **The audit invariant**: the claims so far touch exactly the first reserved pairs, in order, and each survives. -/
def AudInv (N mb prox : ℕ) (sumRows : Option (ℕ × ℕ)) (cl : List Block.ZClaim) : Prop :=
  cl.flatMap (touched N mb prox) = List.range' mb (2 * cl.length) ∧
    ∀ c ∈ cl, ∀ nCl ci, SurvivingAuditClaim N prox (List.range' mb (prox - mb)) sumRows nCl ci c

theorem audInv_nil (N mb prox : ℕ) (sumRows : Option (ℕ × ℕ)) : AudInv N mb prox sumRows [] :=
  ⟨rfl, fun _ h => by cases h⟩

/-- The built claims of audited tables touch their own pairs and survive. -/
theorem built_audit (P : BlockParams) (cm : Cm) (N mb prox : ℕ) (sumRows : Option (ℕ × ℕ)) (rho es : List Fp2)
    (hN : rowLog P cm = N) (hN0 : 0 < N)
    (hesC : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) (hes0 : 0 < es.length)
    (ps : List Priv) (L : List Block.ZClaim) (hb : List.Forall₂ (Built P rho es) ps L)
    (hps : ∀ p ∈ ps, p.cm = cm ∧ privAudB N mb p = true ∧ mb ≤ p.maskRow ∧ p.maskRow + 2 ≤ prox ∧
        (p.maskRow - mb) % 2 = 0) :
    L.flatMap (touched N mb prox) = ps.flatMap (fun p => [p.maskRow, p.maskRow + 1]) ∧
      ∀ c ∈ L, ∀ nCl ci, SurvivingAuditClaim N prox (List.range' mb (prox - mb)) sumRows nCl ci c := by
  revert hps
  induction hb with
  | nil => intro _; exact ⟨rfl, fun _ h => by cases h⟩
  | @cons p c ps L hpc hrest ih =>
    intro hps
    obtain ⟨v, rfl⟩ := hpc
    obtain ⟨hcm, hb, hmb, hmp, hev⟩ := hps p List.mem_cons_self
    simp only [privAudB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    obtain ⟨⟨⟨hlog, hco⟩, hext⟩, hdat⟩ := hb
    have hrl : rowLog P p.cm = N := by rw [hcm]; exact hN
    have hs : ∀ nCl ci,
        (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v).parts.flatMap
            (partSiteRows (2 ^ N) (List.range' mb (prox - mb))) = [p.maskRow, p.maskRow + 1] ∧
          SurvivingAuditClaim N prox (List.range' mb (prox - mb)) sumRows nCl ci
            (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v) := fun nCl ci => by
      have h' := buildClaim_survivingAuditClaim P p (claimPoint p rho) es v mb prox nCl ci sumRows
        (by rw [hrl]; exact hN0) hlog (by rw [claimPoint_eq, List.length_map]; exact hco)
        (by rw [hrl]; exact hdat) hmb hmp hev (fun e he => (hesC e he).1) (fun e he => (hesC e he).2)
        (by rw [hext]; exact hes0)
      dsimp only at h'
      rw [hrl] at h'
      exact h'
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, fun c' hc' => ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, ih1]
      have e : touched N mb prox (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v) =
          [p.maskRow, p.maskRow + 1] := (hs 0 0).1
      rw [e]
    · rcases List.mem_cons.mp hc' with rfl | h
      · exact fun nCl ci => (hs nCl ci).2
      · exact ih2 c' h

theorem map_pairs (mb pre c : ℕ) :
    ((List.range c).map (fun j => mb + 2 * (pre + j))).flatMap (fun m => [m, m + 1]) =
      List.range' (mb + 2 * pre) (2 * c) := by
  rw [← flatMap_pairs_eq_range' (mb + 2 * pre) c]
  congr 1
  exact List.map_congr_left (fun j _ => by omega)

/-- **One slot keeps the audit invariant.** -/
theorem audInv_step (P : BlockParams) (cm : Cm) (N mb prox npre : ℕ) (sumRows : Option (ℕ × ℕ))
    (rho es : List Fp2) (hN : rowLog P cm = N) (hN0 : 0 < N)
    (hesC : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) (hes0 : 0 < es.length)
    (cl L : List Block.ZClaim) (ps : List Priv) (pre c : ℕ)
    (hinv : AudInv N mb prox sumRows cl) (hlen : cl.length = pre) (hprox : prox = mb + 2 * npre)
    (hle : pre + c ≤ npre) (hbuilt : List.Forall₂ (Built P rho es) ps L) (hcm : ∀ p ∈ ps, p.cm = cm)
    (hrows : ps.map Priv.maskRow = (List.range c).map (fun j => mb + 2 * (pre + j)))
    (haud : ∀ p ∈ ps, privAudB N mb p = true) :
    AudInv N mb prox sumRows (cl ++ L) ∧ (cl ++ L).length = pre + c := by
  have hrowFacts : ∀ p ∈ ps, mb ≤ p.maskRow ∧ p.maskRow + 2 ≤ prox ∧ (p.maskRow - mb) % 2 = 0 := by
    intro p hp
    have hm : p.maskRow ∈ (List.range c).map (fun j => mb + 2 * (pre + j)) := by
      rw [← hrows]; exact List.mem_map_of_mem hp
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hj
    rw [← hjeq]
    refine ⟨by omega, by omega, by omega⟩
  obtain ⟨h1, h2⟩ := built_audit P cm N mb prox sumRows rho es hN hN0 hesC hes0 ps L hbuilt
    (fun p hp => ⟨hcm p hp, haud p hp, hrowFacts p hp⟩)
  have hLlen : L.length = c := by
    rw [← hbuilt.length_eq]
    have := congrArg List.length hrows
    simpa using this
  refine ⟨⟨?_, fun c' hc' => ?_⟩, by rw [List.length_append, hlen, hLlen]⟩
  · rw [List.flatMap_append, hinv.1, h1, List.length_append, hlen, hLlen]
    have hps : ps.flatMap (fun p => [p.maskRow, p.maskRow + 1]) =
        (ps.map Priv.maskRow).flatMap (fun m => [m, m + 1]) := by
      rw [List.flatMap_map]
    rw [hps, hrows, map_pairs, show 2 * (pre + c) = 2 * pre + 2 * c by omega, ← List.range'_append_1]
  · rcases List.mem_append.mp hc' with h | h
    · exact hinv.2 c' h
    · exact h2 c' h

/-! ## 4. Through the loop -/

/-- **A slot's audit facts**: wherever its definition accepts at drawn challenges, both commitments' pushed tables pass
`slotAudB` from their prefixes, and the slot has an extension challenge. -/
def SlotAudOk (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (N mbA mbH : ℕ) (preA preH : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ (hist : Hist) (t : Tr) (df : SlotDef),
    (atLog P (elog s)).define s hist (t.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
    slotAudB N mbA (preA s) (preA (s + 1) - preA s) (sel s) .a df.tabs = true ∧
      slotAudB N mbH (preH s) (preH (s + 1) - preH s) (sel s) .h df.tabs = true ∧
      0 < (slotShape (atLog P (elog s)) s).2.1

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **The audit invariant through the loop**, both commitments. -/
theorem loop_audInv (N mbA mbH proxA proxH npA npH : ℕ) (sumA sumH : Option (ℕ × ℕ)) (preA preH : ℕ → ℕ)
    (hA : ∀ s, rowLog (atLog P (elog s)) .a = N) (hH : ∀ s, rowLog (atLog P (elog s)) .h = N) (hN0 : 0 < N)
    (hpA : proxA = mbA + 2 * npA) (hpH : proxH = mbH + 2 * npH)
    (hmA : ∀ s, preA s ≤ preA (s + 1) ∧ preA (s + 1) ≤ npA) (hmH : ∀ s, preH s ≤ preH (s + 1) ∧ preH (s + 1) ≤ npH)
    (hslot : ∀ s, SlotAudOk H P elog sel N mbA mbH preA preH s) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof),
      AudInv N mbA proxA sumA cur.acc.claims.a → cur.acc.claims.a.length = preA s →
      AudInv N mbH proxH sumH cur.acc.claims.h → cur.acc.claims.h.length = preH s →
      proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
      AudInv N mbA proxA sumA cur1.acc.claims.a ∧ cur1.acc.claims.a.length = preA (s + n) ∧
        AudInv N mbH proxH sumH cur1.acc.claims.h ∧ cur1.acc.claims.h.length = preH (s + n)
  | 0, s, cur, cur1, slots, ia, la, ih, lh, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨ia, la, ih, lh⟩
  | n + 1, s, cur, cur1, slots, ia, la, ih, lh, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨r, df, -, hdf, ⟨new, hcl⟩, hesC, hesL⟩ :=
      advance_audit H P elog sel D prepared stage beta gamma alpha s cur next sp hf
    obtain ⟨hbA, hbH, hext⟩ := hslot s _ _ df hdf
    have hes0 : 0 < r.es.length := by rw [hesL]; exact hext
    obtain ⟨La, Lh, hLa, hLh, hsa, hsh⟩ := jSlotClaims_built (atLog P (elog s)) (sel s) r.rho r.es r.terms
      df.tabs 0 cur.acc.claims [] next.acc.claims new hcl
    simp only [slotAudB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbA hbH
    obtain ⟨iA, lA⟩ := audInv_step (atLog P (elog s)) .a N mbA proxA npA sumA r.rho r.es (hA s) hN0 hesC hes0
      cur.acc.claims.a La _ (preA s) (preA (s + 1) - preA s) ia la hpA (by have := hmA s; omega) hsa
      (pushedPrivs_cm _ _ _) hbA.1 hbA.2
    obtain ⟨iH, lH⟩ := audInv_step (atLog P (elog s)) .h N mbH proxH npH sumH r.rho r.es (hH s) hN0 hesC hes0
      cur.acc.claims.h Lh _ (preH s) (preH (s + 1) - preH s) ih lh hpH (by have := hmH s; omega) hsh
      (pushedPrivs_cm _ _ _) hbH.1 hbH.2
    have lA' : next.acc.claims.a.length = preA (s + 1) := by rw [hLa, lA]; have := hmA s; omega
    have lH' : next.acc.claims.h.length = preH (s + 1) := by rw [hLh, lH]; have := hmH s; omega
    rw [← hLa] at iA
    rw [← hLh] at iH
    obtain ⟨r1, r2, r3, r4⟩ := loop_audInv N mbA mbH proxA proxH npA npH sumA sumH preA preH hA hH hN0 hpA hpH
      hmA hmH hslot n (s + 1) next last tail iA lA' iH lH' hr
    rw [show s + (n + 1) = s + 1 + n by omega]
    exact ⟨r1, r2, r3, r4⟩

end Loop

/-! ## 5. The audit -/

/-- **The audit of the claims after the loop.** -/
theorem audit_final (N mb prox rows npre : ℕ) (sumRows : Option (ℕ × ℕ)) (cl : List Block.ZClaim)
    (hinv : AudInv N mb prox sumRows cl) (hlen : cl.length = npre) (hprox : prox = mb + 2 * npre)
    (hrows : prox + 2 = rows) :
    auditClaims cl (2 ^ N) rows (List.range' mb (prox - mb)) sumRows prox = .ok () := by
  refine auditClaims_ok_of_surviving cl N rows _ sumRows prox hrows (by rw [List.length_range']; omega)
    (fun r hr => by rw [List.mem_range'_1] at hr; omega)
    (fun i hi => hinv.2 _ (List.getElem_mem hi) _ _) (fun r hr => ?_)
  have h1 : cl.flatMap (fun c => c.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb)))) =
      List.range' mb (prox - mb) := by
    have e : cl.flatMap (fun c => c.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb)))) =
        List.range' mb (2 * cl.length) := hinv.1
    rw [e, show 2 * cl.length = prox - mb by omega]
  rw [h1]
  exact countNat_range'_of_mem _ _ r hr

/-- **The audit with the LogUp sum claim appended** (it touches no reserved row and survives as the last claim). -/
theorem audit_final_sum (N mb prox rows npre : ℕ) (sumRows : Option (ℕ × ℕ)) (cl : List Block.ZClaim)
    (sc : Block.ZClaim) (hinv : AudInv N mb prox sumRows cl) (hlen : cl.length = npre) (hprox : prox = mb + 2 * npre)
    (hrows : prox + 2 = rows) (hsc0 : touched N mb prox sc = [])
    (hsc : SurvivingAuditClaim N prox (List.range' mb (prox - mb)) sumRows (cl.length + 1) cl.length sc) :
    auditClaims (cl ++ [sc]) (2 ^ N) rows (List.range' mb (prox - mb)) sumRows prox = .ok () := by
  refine auditClaims_ok_of_surviving (cl ++ [sc]) N rows _ sumRows prox hrows (by rw [List.length_range']; omega)
    (fun r hr => by rw [List.mem_range'_1] at hr; omega) (fun i hi => ?_) (fun r hr => ?_)
  · have hi2 : i < cl.length + 1 := by simpa using hi
    rw [show (cl ++ [sc]).length = cl.length + 1 by simp]
    by_cases hlt : i < cl.length
    · rw [List.getElem_append_left hlt]
      exact hinv.2 _ (List.getElem_mem hlt) _ _
    · have hi' : i = cl.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using hsc
  · have h1 : (cl ++ [sc]).flatMap (fun c => c.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb)))) =
        List.range' mb (prox - mb) := by
      have e1 : cl.flatMap (fun c => c.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb)))) =
          List.range' mb (2 * cl.length) := hinv.1
      have e2 : sc.parts.flatMap (partSiteRows (2 ^ N) (List.range' mb (prox - mb))) = [] := hsc0
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e1, e2, List.append_nil, show 2 * cl.length = prox - mb by omega]
    rw [h1]
    exact countNat_range'_of_mem _ _ r hr

/-! ## Non-vacuity -/

/-- A one-slice `A` table of log `12` on `ρ_0 .. ρ_11` at row `0`. -/
def toyAud : Priv := ⟨.a, [(0, Fp2.one)], 12, (List.range' 0 12).map Coord.rho, 1, 0⟩

/-- Non-vacuity. Fixture: the toy table; it passes `privAudB` at row log `12` and mask base `1` (its one data row is
row `0`). Failure control: at mask base `0` its data row is not below the base. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Priv
  premises p := p = toyAud
  honestAccepts p := privAudB 12 1 p = true ∧ privAudB 12 0 p = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AuditJ
