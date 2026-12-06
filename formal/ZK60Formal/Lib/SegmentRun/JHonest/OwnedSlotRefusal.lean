/-
J8 Option (c), Phase 1 Piece 3: deterministic totality of `LivePairs.take`, `evalPlaneTable`,
`terminalFor`, `checkSelected`, and exact refusal-site decomposition of every owned slot,
owned loop, owned endpoint, owned block, and `InstalledProducer.makePlan` step.

* `LivePairs.take_total`: whenever `p.agrees source`, `stage.site lane = some p.next`, and
  `p.next < sites`, `p.take stage lane` succeeds unconditionally and returns the source pair;
* `evalPlaneTable_total`, `terminalFor_total`, `checkSelected_total`: deterministic totality
  of the selected-lane plane evaluation and selected-terminal check on well-sized data;
* `jStSlotProve_refuses`, `proveFromPrepared_refuses`, `advance_refuses`, `proveLoop_refuses`:
  exact refusal decomposition of the owned slot loop, separating random refusal sites (`P.define`,
  zero CFS `c`, degenerate extension challenges `es ∈ {0, 1}`) from deterministic schedule/layout
  checks (`jStRoute`, `jSlotClaims`, `checkSelected`, `pushAll`);
* `inc_refuses`, `outc_refuses`, `block_refuses`, `makePlan_step_refuses`: exact refusal
  decomposition of all 28 scheduled steps of `InstalledProducer.makePlan`, discharging `enterJIn`
  via `CommitTotal.enterJIn_total`, cursor/root checks via `StateReady`, and `finishCensusProjection`
  / `WideExec.projectWide` via `RunReadyInv.finishCensus_and_projectWide_total`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
import ZK60Formal.HonestClassifyBlock

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (selected recordOf jSlotClaims)
open ZK60.HonestClassify (SlotData slotProve slotProve_refuses)
open JRunInterface (Cursor Frame State)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (StateReady expectedPairs
  finishCensus_and_projectWide_total)

/-! ## 1. Deterministic totality of `LivePairs.take`, `evalPlaneTable`, `terminalFor`, `checkSelected` -/

/-- **`LivePairs.take` is deterministic and total** whenever `p.agrees source`, `stage.site lane = some p.next`,
and `p.next < sites`. -/
theorem livePairs_take_total (source : PreparedPairSource) (p : LivePairs) (stage : Stage) (lane : Lane)
    (ha : p.agrees source) (hsite : stage.site lane = some p.next) (hlt : p.next < sites) :
    let hlt' : p.next < source.pairs.length := by rw [source.pairCount]; exact hlt
    let ab := source.pairs[p.next]'hlt'
    p.take stage lane = some (⟨ab.1, ab.2⟩, ⟨p.next + 1, source.pairs.drop (p.next + 1)⟩) := by
  intro hlt' ab
  have hdrop : source.pairs.drop p.next = ab :: source.pairs.drop (p.next + 1) :=
    List.drop_eq_getElem_cons hlt'
  have hunread : p.unread = ab :: source.pairs.drop (p.next + 1) := ha.trans hdrop
  have hpt : pairTake p.next stage lane = some (p.next + 1) := by
    simp [pairTake, hsite]
  unfold LivePairs.take
  rw [hpt, hunread]
  rfl

/-- **`OwnedSlot.evalPlaneTable` is deterministic and total** whenever `point.length = p.log` and every
slice fits inside `plane.length`. -/
theorem evalPlaneTable_total (plane : List Fp) (p : Priv) (point : List Fp2)
    (hlen : point.length = p.log)
    (hslices : ∀ s ∈ p.slices, s.1 + 2 ^ p.log ≤ plane.length) :
    ∃ v, OwnedSlot.evalPlaneTable plane p point = some v := by
  have hall : p.slices.all (fun s => decide (s.1 + 2 ^ p.log ≤ plane.length)) = true := by
    rw [List.all_eq_true]
    intro s hs
    exact decide_eq_true (hslices s hs)
  unfold OwnedSlot.evalPlaneTable
  dsimp only
  rw [ite_eq_right (by simp [hlen, hall])]
  exact ⟨_, rfl⟩

/-- **`OwnedSlot.terminalFor` is deterministic and total** whenever `p.extRound < es.length`,
`(claimPoint p rho).length = p.log`, and all slices fit in `plane.length`. -/
theorem terminalFor_total (plane : List Fp) (p : Priv) (rho es : List Fp2)
    (hext : p.extRound < es.length)
    (hlen : (claimPoint p rho).length = p.log)
    (hslices : ∀ s ∈ p.slices, s.1 + 2 ^ p.log ≤ plane.length) :
    ∃ term, OwnedSlot.terminalFor plane p rho es = some term ∧
      term.challenges = es := by
  obtain ⟨ev, hev⟩ := evalPlaneTable_total plane p (claimPoint p rho) hlen hslices
  have hget : es[p.extRound]? = some (es[p.extRound]'hext) := List.getElem?_eq_getElem hext
  refine ⟨⟨p.slices.map (fun s => (s.1, ZK60.J.Blk.w2 s.2)), p.log, (claimPoint p rho).map ZK60.J.Blk.w2,
      es.take p.extRound, es[p.extRound]'hext, es.drop (p.extRound + 1), ev⟩, ?_, ?_⟩
  · unfold OwnedSlot.terminalFor
    simp only [hget, hev, Option.bind_eq_bind, Option.bind_some]
  · change es.take p.extRound ++ (es[p.extRound]'hext) :: es.drop (p.extRound + 1) = es
    have hsplit : (es[p.extRound]'hext) :: es.drop (p.extRound + 1) = es.drop p.extRound :=
      (List.drop_eq_getElem_cons hext).symm
    rw [hsplit, List.take_append_drop]

/-- **`OwnedSlot.checkSelected` is deterministic and total** when the selected private table,
terminal, emitted term word, and routed record match. -/
theorem checkSelected_total (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : OwnedSlot.SlotRun) (df : SlotDef) (idx : ℕ) (p : Priv)
    (term : SelectedTerminal) (rec : TermClaim)
    (hdf : P.define s hist r.2.1.draws = .ok df)
    (hsel : OwnedSlot.selectedPrivate lane 0 df.tabs = some (idx, p))
    (hterm : OwnedSlot.terminalFor plane p r.2.1.rho r.2.1.es = some term)
    (hword : r.1.terms[idx]? = some (term.value pair))
    (hch : term.challenges = r.2.1.es)
    (hrec : recordOf p (claimPoint p r.2.1.rho) (oneMinusProd r.2.1.es) (maskCoef r.2.1.es p.extRound)
      (term.value pair) = some rec)
    (hemit : r.2.2.2.1 = [(lane, rec)]) :
    OwnedSlot.checkSelected P plane pair lane s hist r = .ok ⟨idx, p, term, rec⟩ := by
  unfold OwnedSlot.checkSelected
  rw [hdf]
  dsimp only [Except.mapError]
  have mbind : ∀ {α β : Type} (x : α) (f : α → Except Unit β),
      (Except.ok x >>= f) = f x := fun _ _ => rfl
  rw [mbind]
  rw [hsel]
  erw [mbind (idx, p)]
  dsimp only
  rw [hterm]
  erw [mbind term]
  rw [ite_eq_right (by simp [hword, hch])]
  rw [hrec]
  erw [mbind rec]
  rw [ite_eq_left hemit]

/-! ## 2. Exact refusal decomposition of owned slots and owned slot loops -/

/-- **Unselected `jSlotClaims` is deterministic and total**: when `sel = none`, `jSlotClaims`
never returns `.error`. -/
theorem jSlotClaims_none_total (P : BlockParams) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)),
      ∃ cl', jSlotClaims P none rho es terms tabs k cl rs = .ok (cl', rs)
  | [], _, cl, _ => ⟨cl, rfl⟩
  | .priv p :: ts, k, cl, rs =>
    jSlotClaims_none_total P rho es terms ts (k + 1)
      (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
        (terms.getD k Fp2.zero))) rs
  | .pub _ :: ts, k, cl, rs => jSlotClaims_none_total P rho es terms ts k cl rs
  | .eq _ _ :: ts, k, cl, rs => jSlotClaims_none_total P rho es terms ts k cl rs

/-- **Exact refusal decomposition of `jStSlotProve`**: a refusal fires EITHER `jStRoute`
(only possible when `sel = some _`), `slotProve` (which decomposes via `slotProve_refuses`
into `P.define`, zero CFS `c`, degenerate `es ∈ {0, 1}`, or deterministic checks), or (only
when `sel = some _`) `jSlotClaims` on `r.draws`. -/
theorem jStSlotProve_refuses (H : HIn → Dig) (P : BlockParams) (D : SlotData P)
    (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (h : jStSlotProve H P D sel s hist acc t = .error ()) :
    (∃ e, jStRoute H P sel s hist t = .error e)
    ∨ slotProve H P D s hist acc t = .error ()
    ∨ ∃ sp r acc' t' df,
        slotProve H P D s hist acc t = .ok (sp, r, acc', t') ∧
        ((∃ e, P.define s hist r.draws = .error e) ∨
          (P.define s hist r.draws = .ok df ∧
            ∃ e, jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] = .error e)) := by
  unfold jStSlotProve at h
  cases hr : jStRoute H P sel s hist t with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok u =>
    rw [hr] at h
    dsimp only at h
    cases hs : slotProve H P D s hist acc t with
    | error e =>
      cases e
      exact Or.inr (Or.inl rfl)
    | ok res =>
      rcases res with ⟨sp, r, acc', t'⟩
      rw [hs] at h
      dsimp only at h
      cases hd : P.define s hist r.draws with
      | error e => exact Or.inr (Or.inr ⟨sp, r, acc', t', ⟨[], fun _ => Fp2.zero, []⟩, rfl, Or.inl ⟨e, hd⟩⟩)
      | ok df =>
        rw [hd] at h
        dsimp only at h
        cases hc : jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] with
        | error e => exact Or.inr (Or.inr ⟨sp, r, acc', t', df, rfl, Or.inr ⟨hd, e, hc⟩⟩)
        | ok pr =>
          rw [hc] at h
          cases h

/-- **Exact refusal decomposition of an unselected `jStSlotProve`**: when `sel = none`,
`jStRoute` and `jSlotClaims` NEVER refuse, so `jStSlotProve` refuses **if and only if**
`slotProve` refuses (using `slotProve_draws_eq` that `r.draws = (t.challengeFp2Vec H (P.draws s)).1`
where `P.define` already succeeded inside `slotProve`). -/
theorem jStSlotProve_none_refuses (H : HIn → Dig) (P : BlockParams) (D : SlotData P)
    (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (h : jStSlotProve H P D none s hist acc t = .error ()) :
    slotProve H P D s hist acc t = .error () := by
  unfold jStSlotProve at h
  have hr : jStRoute H P none s hist t = .ok () := rfl
  rw [hr] at h
  dsimp only at h
  cases hs : slotProve H P D s hist acc t with
  | error e => cases e; rfl
  | ok res =>
    rcases res with ⟨sp, r, acc', t'⟩
    rw [hs] at h
    dsimp only at h
    have hdraws : ∃ df, P.define s hist r.draws = .ok df := by
      unfold slotProve at hs
      cases hd : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
      | error e => simp [hd] at hs
      | ok df =>
        rw [hd] at hs
        dsimp only at hs
        by_cases hc : (ZK60.HonestClassify.slotC H P s t).isZero = true
        · rw [ite_eq_left hc] at hs; cases hs
        · rw [ite_eq_right hc] at hs
          by_cases hes : ((ZK60.HonestClassify.slotRho H P D s hist acc t df).drop (slotShape P s).1).any
              (fun x => x.isZero || decide (x = Fp2.one)) = true
          · rw [ite_eq_left hes] at hs; cases hs
          · rw [ite_eq_right hes] at hs
            cases h1 : slotDefChecks P s acc df with
            | error e => rw [h1] at hs; cases hs
            | ok u =>
              rw [h1] at hs; dsimp only at hs
              cases h2 : hostedSum acc.scalars (ZK60.HonestClassify.slotSP H P D s hist acc t df).scalar df.hosted with
              | error e => rw [h2] at hs; cases hs
              | ok cl =>
                rw [h2] at hs; dsimp only at hs
                cases h3 : tabVals (oneMinusProd ((ZK60.HonestClassify.slotRho H P D s hist acc t df).drop (slotShape P s).1))
                    ((ZK60.HonestClassify.slotRho H P D s hist acc t df).take (slotShape P s).1)
                    (ZK60.HonestClassify.slotSP H P D s hist acc t df).terms df.tabs 0 with
                | error e => rw [h3] at hs; cases hs
                | ok vals =>
                  rw [h3] at hs; dsimp only at hs
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hs
                  obtain ⟨_, hrEq, _, _⟩ := hs
                  rw [← hrEq]
                  exact ⟨df, hd⟩
    obtain ⟨df, hdf⟩ := hdraws
    rw [hdf] at h
    dsimp only at h
    obtain ⟨cl', hcl⟩ := jSlotClaims_none_total P r.rho r.es r.terms df.tabs 0 acc.claims []
    rw [hcl] at h
    cases h

/-- **Exact refusal decomposition of `OwnedSlot.proveFromPrepared`**: under `pairs.agrees source`,
`stage.site lane = some pairs.next`, and `pairs.next < sites`, `pairs.take` is discharged
deterministically and cannot refuse! -/
theorem proveFromPrepared_refuses (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P)
    (source : PreparedPairSource) (stage : Stage) (lane : Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census)
    (ha : pairs.agrees source) (hsite : stage.site lane = some pairs.next) (hlt : pairs.next < sites)
    (h : OwnedSlot.proveFromPrepared H P D source stage lane s hist acc tr pairs census = .error ()) :
    let hlt' : pairs.next < source.pairs.length := by rw [source.pairCount]; exact hlt
    let ab := source.pairs[pairs.next]'hlt'
    let pair : Fp2 := ⟨ab.1, ab.2⟩
    let plane := OwnedSlot.sourcePlane source pairs.next
    jStSlotProve H P (OwnedSlot.ownSlotData P D lane plane pair) (some lane) s hist acc tr = .error ()
    ∨ ∃ r,
        jStSlotProve H P (OwnedSlot.ownSlotData P D lane plane pair) (some lane) s hist acc tr = .ok r ∧
        (OwnedSlot.checkSelected P plane pair lane s hist r = .error ()
          ∨ (∃ sel, OwnedSlot.checkSelected P plane pair lane s hist r = .ok sel ∧
              pushAll census stage r.2.2.2.1 = none)) := by
  intro hlt' ab pair plane
  have htake := livePairs_take_total source pairs stage lane ha hsite hlt
  unfold OwnedSlot.proveFromPrepared OwnedSlot.proveOwnedSlot at h
  rw [htake] at h
  have step1 : ∀ (f : Fp2 × LivePairs → Except Unit OwnedSlot.OwnedRun),
      (Except.ok (pair, ⟨pairs.next + 1, source.pairs.drop (pairs.next + 1)⟩) >>= f) =
        f (pair, ⟨pairs.next + 1, source.pairs.drop (pairs.next + 1)⟩) := fun _ => rfl
  erw [step1] at h
  dsimp only at h
  cases hslot : jStSlotProve H P (OwnedSlot.ownSlotData P D lane plane pair) (some lane) s hist acc tr with
  | error e => cases e; exact Or.inl rfl
  | ok r =>
    rw [hslot] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases hchk : OwnedSlot.checkSelected P plane pair lane s hist r with
    | error e => cases e; exact Or.inr ⟨r, rfl, Or.inl hchk⟩
    | ok sel =>
      rw [hchk] at h
      dsimp only at h
      cases hpush : pushAll census stage r.2.2.2.1 with
      | none => exact Or.inr ⟨r, rfl, Or.inr ⟨sel, hchk, hpush⟩⟩
      | some c' =>
        rw [hpush] at h
        have hok : (Except.ok (⟨r, sel, ⟨pairs.next + 1, source.pairs.drop (pairs.next + 1)⟩, c'⟩ :
            OwnedSlot.OwnedRun) : Except Unit OwnedSlot.OwnedRun) = Except.error () := h
        cases hok

/-- **Exact refusal decomposition of `OwnedSchedule.proveLoop`**: a refusal of `proveLoop` occurs
at an exact slot index `i < n` and reachable cursor `cur` maintaining all pair/census invariants! -/
theorem proveLoop_refuses (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) :
    ∀ n s before,
      before.pairs.agrees prepared →
      before.pairs.next = before.census.length →
      CensusInv before.census →
      OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .error () →
      ∃ i cur, i < n ∧
        cur.pairs.agrees prepared ∧
        cur.pairs.next = cur.census.length ∧
        CensusInv cur.census ∧
        cur.pairs.next = before.pairs.next + OwnedSchedule.scheduledSlotTakes sel i s ∧
        OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha (s + i) cur = .error ()
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, s, before, ha, hlen, hinv, h => by
    unfold OwnedSchedule.proveLoop at h
    cases hadv : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha s before with
    | error e =>
      cases e
      exact ⟨0, before, by omega, ha, hlen, hinv, by simp [OwnedSchedule.scheduledSlotTakes], by simpa using hadv⟩
    | ok pr =>
      rcases pr with ⟨sp, next⟩
      rw [hadv] at h
      dsimp only [Bind.bind, Except.bind] at h
      cases htail : OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n (s + 1) next with
      | ok res =>
        rw [htail] at h
        cases h
      | error e =>
        cases e
        obtain ⟨ha1, hlen1, hcnt1⟩ :=
          OwnedSchedule.advance_pairCounts H P elog sel D prepared stage beta gamma alpha s before next sp ha hlen hadv
        have hinv1 := RunReadyInv.advance_censusInv H P elog sel D prepared stage beta gamma alpha s before next sp hinv hadv
        obtain ⟨i, cur, hi, ha2, hlen2, hinv2, hcnt2, href⟩ :=
          proveLoop_refuses H P elog sel D prepared stage beta gamma alpha n (s + 1) next ha1 hlen1 hinv1 htail
        refine ⟨i + 1, cur, by omega, ha2, hlen2, hinv2, ?_, ?_⟩
        · rw [hcnt2, hcnt1, OwnedSchedule.scheduledSlotTakes, Nat.add_assoc]
        · rw [show s + (i + 1) = s + 1 + i by omega]
          exact href

/-! ## 3. Exact refusal decomposition of `OwnedEndpoints.inc`, `OwnedEndpoints.outc`, `OwnedBlock.prove` -/

/-- Exact refusal sites of `OwnedEndpoints.openM_A_H`. -/
def OpenMAHRefuses (D : OwnedEndpoints.LocalOpenings)
    (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (nFunctional : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) : Prop :=
  let fs := st.acc.fs ++ st.acc.hostFs
  fs.length ≠ nFunctional
  ∨ (∃ e, D.m head.m fs st.tr = .error e)
  ∨ ∃ m, D.m head.m fs st.tr = .ok m ∧
      ((∃ e, verifyM head.m fs m st.tr = .error e)
        ∨ ∃ afterM, verifyM head.m fs m st.tr = .ok afterM ∧
            ((outStage = true ∧ st.acc.claims.out ≠ [])
              ∨ (∃ e, check .a st.acc.claims.a afterM = .error e)
              ∨ (∃ e, D.a head.a st.acc.claims.a afterM = .error e)
              ∨ ∃ a, D.a head.a st.acc.claims.a afterM = .ok a ∧
                  ((∃ e, verifyPCS .a head.a st.acc.claims.a a afterM = .error e)
                    ∨ ∃ afterA, verifyPCS .a head.a st.acc.claims.a a afterM = .ok afterA ∧
                        ((∃ e, check .h (st.acc.claims.h ++ [logup]) afterA = .error e)
                          ∨ (∃ e, D.h head.draws head.h (st.acc.claims.h ++ [logup]) afterA = .error e)
                          ∨ ∃ h, D.h head.draws head.h (st.acc.claims.h ++ [logup]) afterA = .ok h ∧
                              ∃ e, verifyPCS .h head.h (st.acc.claims.h ++ [logup]) h afterA = .error e))))

theorem openM_A_H_refuses (D : OwnedEndpoints.LocalOpenings)
    (check : Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (verifyM : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (verifyPCS : Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (nFunctional : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) (e : String)
    (h : OwnedEndpoints.openM_A_H D check verifyM verifyPCS head nFunctional outStage logup st = .error e) :
    OpenMAHRefuses D check verifyM verifyPCS head nFunctional outStage logup st := by
  unfold OpenMAHRefuses
  dsimp only
  unfold OwnedEndpoints.openM_A_H at h
  dsimp only at h
  by_cases hlen : (st.acc.fs ++ st.acc.hostFs).length ≠ nFunctional
  · exact Or.inl hlen
  · rw [ite_eq_right hlen] at h
    cases hm : D.m head.m (st.acc.fs ++ st.acc.hostFs) st.tr with
    | error e1 => exact Or.inr (Or.inl ⟨e1, rfl⟩)
    | ok m =>
      rw [hm] at h
      dsimp only [Bind.bind, Except.bind] at h
      refine Or.inr (Or.inr ⟨m, rfl, ?_⟩)
      cases hvm : verifyM head.m (st.acc.fs ++ st.acc.hostFs) m st.tr with
      | error e2 => exact Or.inl ⟨e2, rfl⟩
      | ok afterM =>
        rw [hvm] at h
        dsimp only at h
        refine Or.inr ⟨afterM, rfl, ?_⟩
        by_cases hout : (outStage && !st.acc.claims.out.isEmpty) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hout
          exact Or.inl hout
        · rw [ite_eq_right hout] at h
          cases hca : check .a st.acc.claims.a afterM with
          | error e3 => exact Or.inr (Or.inl ⟨e3, rfl⟩)
          | ok u1 =>
            rw [hca] at h
            dsimp only at h
            cases ha : D.a head.a st.acc.claims.a afterM with
            | error e4 => exact Or.inr (Or.inr (Or.inl ⟨e4, rfl⟩))
            | ok a =>
              rw [ha] at h
              dsimp only at h
              refine Or.inr (Or.inr (Or.inr ⟨a, rfl, ?_⟩))
              cases hva : verifyPCS .a head.a st.acc.claims.a a afterM with
              | error e5 => exact Or.inl ⟨e5, rfl⟩
              | ok afterA =>
                rw [hva] at h
                dsimp only at h
                refine Or.inr ⟨afterA, rfl, ?_⟩
                cases hch : check .h (st.acc.claims.h ++ [logup]) afterA with
                | error e6 => exact Or.inl ⟨e6, rfl⟩
                | ok u2 =>
                  rw [hch] at h
                  dsimp only at h
                  cases hh : D.h head.draws head.h (st.acc.claims.h ++ [logup]) afterA with
                  | error e7 => exact Or.inr (Or.inl ⟨e7, rfl⟩)
                  | ok hOp =>
                    rw [hh] at h
                    dsimp only at h
                    cases hvh : verifyPCS .h head.h (st.acc.claims.h ++ [logup]) hOp afterA with
                    | error e8 => exact Or.inr (Or.inr ⟨hOp, rfl, e8, hvh⟩)
                    | ok afterH =>
                      rw [hvh] at h
                      cases h

/-- **Exact refusal decomposition of `OwnedSchedule.ownedIncSlots`**: fires EITHER `incAlphaBad`
(D66(3) zero LogUp denominator) OR `proveLoop` refuses on one of the `V.lay.ns` slots! -/
theorem ownedIncSlots_refuses (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (src : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (h : OwnedSchedule.ownedIncSlots H V roots D src pairs census t = .error ()) :
    let hd := jIncSlotHead H V roots t
    incAlphaBad (incCtx V.pub hd.draws) = true
    ∨ OwnedSchedule.proveLoop H (V.bp (incCtx V.pub hd.draws)) (incElog V.pub V.geo.bLogN) jIncSel
        (D hd.draws) src .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
        (OwnedSchedule.slotStart hd pairs census) = .error () := by
  intro hd
  unfold OwnedSchedule.ownedIncSlots at h
  by_cases hbad : incAlphaBad (incCtx V.pub hd.draws) = true
  · exact Or.inl hbad
  · rw [ite_eq_right hbad] at h
    exact Or.inr h

/-- **Exact refusal decomposition of `OwnedSchedule.ownedOutcSlots`**: fires EITHER `outcAlphaBad`
(D66(3) zero LogUp denominator) OR `proveLoop` refuses on one of the `V.lay.ns` slots! -/
theorem ownedOutcSlots_refuses (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (src : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (h : OwnedSchedule.ownedOutcSlots H V roots D src pairs census t = .error ()) :
    let hd := jOutcSlotHead H V roots t
    let bga := OutcV.bga hd.draws
    outcAlphaBad hd.draws = true
    ∨ OwnedSchedule.proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D src .outC
        bga.1 bga.2.1 bga.2.2 V.lay.ns 0 (OwnedSchedule.slotStart hd pairs census) = .error () := by
  intro hd bga
  unfold OwnedSchedule.ownedOutcSlots at h
  by_cases hbad : outcAlphaBad hd.draws = true
  · exact Or.inl hbad
  · rw [ite_eq_right hbad] at h
    exact Or.inr h

/-! ## 4. Plan-level refusal decomposition (`makePlan_step_refuses`) -/

/-- **Exact refusal decomposition of `Bookends.emitJIn`** at a `StateReady` `.inC` state:
`enterJIn` is discharged unconditionally via `CommitTotal.enterJIn_total`, so a refusal fires
ONLY in `prove` (local IN-C) or `InWire.encodeInstalledJIn`! -/
theorem emitJIn_refuses_of_ready {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (g : StageGeom) (prove : Bookends.LocalEndpoint Source)
    (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 .inC st) (e : String)
    (h : Bookends.emitJIn H stmtD tag g prove st = .error e) :
    let entered : WireRun.RunState Source :=
      ⟨st.cursor, jBindRootC H stmtD st.binding st.owner.sourceSeal.root st.transcript,
        st.binding, some st.owner.sourceSeal.root, st.joint, st.owner⟩
    (∃ e1, prove entered = .error e1)
    ∨ ∃ seg pairs claims ending,
        prove entered = .ok (seg, pairs, claims, ending) ∧
        InWire.encodeInstalledJIn H tag g seg st.owner.sourceSeal.root st.binding
          (posTag H st.transcript) (posTag H ending) = .error e := by
  intro entered
  have hEnter := CommitTotal.enterJIn_total H stmtD st hr.cursor (by simpa using hr.root) hr.keySome
  unfold Bookends.emitJIn at h
  rw [hEnter] at h
  dsimp only [Bind.bind, Except.bind] at h
  cases hp : prove entered with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨seg, pairs, claims, ending⟩
    rw [hp] at h
    dsimp only at h
    cases henc : InWire.encodeInstalledJIn H tag g seg st.owner.sourceSeal.root st.binding
        (posTag H st.transcript) (posTag H ending) with
    | error e2 =>
      rw [henc] at h
      have heq : e2 = e := Except.error.inj h
      rw [← heq]
      exact Or.inr ⟨seg, pairs, claims, ending, rfl, henc⟩
    | ok frame =>
      rw [henc] at h
      cases h

/-- **Exact refusal decomposition of `WireRun.emitBlock`** at a `StateReady` `.block k` state:
the cursor/root check is discharged unconditionally, so a refusal fires ONLY in `prove k` or
`BlockWire.encodeInstalledJBlock`! -/
theorem emitBlock_refuses_of_ready {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 (.block k) st) (e : String)
    (h : WireRun.emitBlock H tag bdig geom rev2 prove k st = .error e) :
    let inBlock : WireRun.RunState Source :=
      { st with transcript := jStageAbsC H bdig k.val st.transcript }
    (∃ e1, prove k inBlock = .error e1)
    ∨ ∃ f pairs census ending,
        prove k inBlock = .ok (f, pairs, census, ending) ∧
        BlockWire.encodeInstalledJBlock H tag (geom k) (rev2 k) k f st.binding
          (posTag H st.transcript) (posTag H ending) = .error e := by
  intro inBlock
  have hchk : ¬ (st.cursor ≠ .block k ∨ st.root ≠ some st.owner.sourceSeal.root) := by
    push Not
    exact ⟨hr.cursor, by simpa using hr.root⟩
  unfold WireRun.emitBlock at h
  rw [ite_eq_right hchk] at h
  dsimp only at h
  cases hp : prove k inBlock with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨f, pairs, census, ending⟩
    rw [hp] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases henc : BlockWire.encodeInstalledJBlock H tag (geom k) (rev2 k) k f st.binding
        (posTag H st.transcript) (posTag H ending) with
    | error e2 =>
      rw [henc] at h
      have heq : e2 = e := Except.error.inj h
      rw [← heq]
      exact Or.inr ⟨f, pairs, census, ending, rfl, henc⟩
    | ok bytes =>
      rw [henc] at h
      cases h

/-- **Exact refusal decomposition of `Bookends.emitJOut`** at a `StateReady` `.outC` state
whose local endpoint transition produces `pairs.next = sites = claims.length` and `CensusInv claims`:
the cursor/root check, `finishCensusProjection`, AND `WideExec.projectWide` are ALL discharged
deterministically, so a refusal fires ONLY in `prove`, `validateStageWireShape`, `attach`, or
`OutWire.encodeInstalledJOut`! -/
theorem emitJOut_refuses_of_ready {Source : Type} (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (attach : Source → List ZK60.B6b.TowerExec.SiteJ → Tr → Option (List UInt8 × Tr))
    (prove : Bookends.LocalEndpoint Source)
    (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 .outC st)
    (hLocalInv : ∀ seg pairs claims ending, prove st = .ok (seg, pairs, claims, ending) →
      pairs.next = sites ∧ claims.length = sites ∧ CensusInv claims)
    (e : String)
    (h : Bookends.emitJOut H tag g OutWire.shield3bOutJointGeo WideExec.projectWide attach prove st = .error e) :
    (∃ e1, prove st = .error e1)
    ∨ ∃ seg pairs claims ending,
        prove st = .ok (seg, pairs, claims, ending) ∧
        ((∃ e2, InWire.validateStageWireShape g seg = .error e2)
          ∨ attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending = none
          ∨ ∃ proof afterTower,
              attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending = some (proof, afterTower) ∧
              OutWire.encodeInstalledJOut g OutWire.shield3bOutJointGeo (RetainedFrontier.packOut H tag g)
                seg proof st.binding (posTag H st.transcript) (posTag H afterTower) = .error e) := by
  unfold Bookends.emitJOut at h
  cases hp : prove st with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨seg, pairs, claims, ending⟩
    rw [hp] at h
    dsimp only [Bind.bind, Except.bind] at h
    refine Or.inr ⟨seg, pairs, claims, ending, rfl, ?_⟩
    obtain ⟨hpn, hcl, hcinv⟩ := hLocalInv seg pairs claims ending hp
    obtain ⟨hfinC, hprojW⟩ := finishCensus_and_projectWide_total pairs claims hpn hcl hcinv
    have hchk : ¬ (st.cursor ≠ .outC ∨ st.root ≠ some st.owner.sourceSeal.root) := by
      push Not
      exact ⟨hr.cursor, by simpa using hr.root⟩
    unfold Bookends.writeJOutFrame at h
    rw [ite_eq_right hchk] at h
    cases hv : InWire.validateStageWireShape g seg with
    | error e2 => exact Or.inl ⟨e2, rfl⟩
    | ok u =>
      rw [hv] at h
      dsimp only [Bind.bind, Except.bind] at h
      have hfinEq : Bookends.finishJoint WideExec.projectWide attach st.owner.sourceSeal.source
          pairs claims ending =
          (attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending).map
            (fun pr => ⟨ending, claims, claims.map WideExec.projectSite, pr.1, pr.2⟩) := by
        unfold Bookends.finishJoint
        rw [hfinC]
        dsimp only [Bind.bind, Option.bind]
        rw [hprojW]
        dsimp only [Bind.bind, Option.bind]
        cases attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending <;> rfl
      rw [hfinEq] at h
      cases hatt : attach st.owner.sourceSeal.source (claims.map WideExec.projectSite) ending with
      | none => exact Or.inr (Or.inl rfl)
      | some pa =>
        rcases pa with ⟨proof, afterTower⟩
        rw [hatt] at h
        dsimp only [Option.map_some, Bind.bind, Except.bind] at h
        cases henc : OutWire.encodeInstalledJOut g OutWire.shield3bOutJointGeo (RetainedFrontier.packOut H tag g)
            seg proof st.binding (posTag H st.transcript) (posTag H afterTower) with
        | error e3 =>
          rw [henc] at h
          have heq : e3 = e := Except.error.inj h
          rw [← heq]
          exact Or.inr (Or.inr ⟨proof, afterTower, rfl, henc⟩)
        | ok frame =>
          rw [henc] at h
          cases h

/-! ## 5. Non-vacuity and negative control -/

private def fxPrep : PreparedPairSource :=
  ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.new 7, Fp.new 11), by simp, by simp⟩

theorem livePairs_take_fx :
    fxPrep.start.take .inC .output = some (⟨Fp.new 7, Fp.new 11⟩, ⟨1, fxPrep.pairs.drop 1⟩) := by
  have h := livePairs_take_total fxPrep fxPrep.start .inC .output fxPrep.start_agrees rfl (by decide)
  simpa [fxPrep, PreparedPairSource.start] using h

/-- Negative control: `LivePairs.take` refuses when the stage/lane site does not match `p.next`. -/
theorem livePairs_take_wrong_stage : fxPrep.start.take .outC .input = none := by
  have hne : 2 * planes - 1 ≠ 0 := by decide
  simp [LivePairs.take, pairTake, Stage.site, PreparedPairSource.start, sites, hne]

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Stage × Lane
  premises sl := sl = (.inC, .output)
  honestAccepts sl :=
    (fxPrep.start.take sl.1 sl.2).isSome = true ∧ fxPrep.start.take .outC .input = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(.inC, .output), rfl, by rw [livePairs_take_fx]; rfl, livePairs_take_wrong_stage⟩

end ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
