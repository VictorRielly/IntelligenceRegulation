/-
Opening-site anchors: accepted slots bound the number of accumulated A/H claims
by the declared private-table counts. The bounds hold on the actual routed slot
prover and every accepted prefix of its owned cursor loop.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteOutCurJ
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimKeyJ
import ZK60Formal.BlockInstRead

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.AstOpenClaims

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (proveSlotCursor)
open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- Every claim for a fixed commitment comes from a private table. -/
theorem cmCount_le_priv (cm : Cm) : ∀ ts : List Tab,
    cmCount cm ts ≤ (ts.filter Tab.isPriv).length
  | [] => by simp [cmCount]
  | .priv p :: ts => by
    have h := cmCount_le_priv cm ts
    simp only [cmCount, List.filter_cons, Tab.isPriv, ite_true, List.length_cons]
    split_ifs <;> omega
  | .eq p s :: ts => by simpa [cmCount, Tab.isPriv] using cmCount_le_priv cm ts
  | .pub v :: ts => by simpa [cmCount, Tab.isPriv] using cmCount_le_priv cm ts

/-- An accepted schedule check pins the private-table count. -/
theorem slotDefChecks_priv (P : BlockParams) (s : ℕ) (acc : Acc) (df : SlotDef)
    (h : slotDefChecks P s acc df = .ok ()) :
    (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
  by_contra hn
  simp [slotDefChecks, hn] at h

/-- The honest prover ran that same schedule check on its accepted definition. -/
theorem slotProve_priv (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × Tr)
    (df : SlotDef) (h : slotProve H P D s hist acc t = .ok out)
    (hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df) :
    (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
  unfold slotProve at h
  rw [hdf] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i u hu
        cases u
        exact slotDefChecks_priv P s acc df hu

/-- Routing an input/output table leaves the A/H claim counts unchanged. -/
theorem routed_claims_length (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2)
    (cm : Cm) (hcm : ioLane cm = none) (tabs : List Tab) (k : ℕ) (cl cl' : Claims4)
    (rs rs' : List (Lane × TermClaim))
    (h : jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl', rs')) :
    (cl'.get cm).length = (cl.get cm).length + cmCount cm tabs := by
  cases sel with
  | none =>
    rw [jSlotClaims_none] at h
    have hc := (Prod.mk.inj (Except.ok.inj h)).1
    rw [← hc, slotClaims_length]
  | some lane =>
    have hc := jSlotClaims_get P lane rho es terms cm (by rw [hcm]; simp)
      tabs k cl cl rs cl' rs' h rfl
    rw [hc, slotClaims_length]

/-- One accepted routed slot adds at most its declared private-table count. -/
theorem jStSlotProve_claim_bound (H : HIn → Dig) (P : BlockParams) (D : SlotData P)
    (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok out) (cm : Cm) (hcm : ioLane cm = none) :
    (out.2.2.1.claims.get cm).length ≤ (acc.claims.get cm).length + slotTerms P s := by
  obtain ⟨df, hdf, new, hcl⟩ := ClaimKeyJ.jStSlotProve_claims H P D sel s hist acc t out h
  obtain ⟨sp, acc', t', hp⟩ := BlkHostJ.jStSlotProve_rec H P D sel s hist acc t out h
  have hn := slotProve_priv H P D s hist acc t (sp, out.2.1, acc', t') df hp hdf
  rw [routed_claims_length P sel _ _ _ cm hcm _ _ _ _ _ _ hcl]
  exact Nat.add_le_add_left ((cmCount_le_priv cm df.tabs).trans_eq hn) _

section Cursor

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
  (stage : Stage) (beta gamma alpha : Fp2)

/-- The accepted owned transition has the same claim bound, including selected slots. -/
theorem advance_claim_bound (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next))
    (cm : Cm) (hcm : ioLane cm = none) :
    (next.acc.claims.get cm).length ≤ (before.acc.claims.get cm).length + slotTerms P s := by
  cases hs : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hs h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    exact jStSlotProve_claim_bound H (atLog P (elog s)) (D s Fp2.zero) none s
      (histOf beta gamma alpha before.recs) before.acc before.tr r hr cm hcm
  | some lane =>
    obtain ⟨r, hr, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp hs h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census r hr
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    exact jStSlotProve_claim_bound H (atLog P (elog s)) _ (some lane) s
      (histOf beta gamma alpha before.recs) before.acc before.tr r.slot hj cm hcm

/-- Every accepted cursor prefix obeys the sum of the declared per-slot counts. -/
theorem cursor_claim_bound (cm : Cm) (hcm : ioLane cm = none) :
    ∀ (i s : ℕ) (before next : SlotCursor),
      proveSlotCursor H P elog sel D prepared stage beta gamma alpha i s before = some next →
      (next.acc.claims.get cm).length ≤
        (before.acc.claims.get cm).length + sumFrom (slotTerms P) s i
  | 0, s, before, next, h => by
    have he : before = next := Option.some.inj h
    subst next
    exact Nat.le_refl _
  | i + 1, s, before, next, h => by
    rw [proveSlotCursor] at h
    cases ha : advance H P elog sel D prepared stage beta gamma alpha s before with
    | error e => rw [ha] at h; cases h
    | ok pn =>
      rw [ha] at h
      have h1 := advance_claim_bound H P elog sel D prepared stage beta gamma alpha s before pn.2 pn.1 ha cm hcm
      have h2 := cursor_claim_bound cm hcm i (s + 1) pn.2 next h
      rw [sumFrom]
      omega

end Cursor

/-- The first `i` schedule counts are bounded by the first `n` counts. -/
theorem sumFrom_mono (f : ℕ → ℕ) : ∀ (i n s : ℕ), i ≤ n → sumFrom f s i ≤ sumFrom f s n
  | 0, _, _, _ => Nat.zero_le _
  | i + 1, 0, _, h => absurd h (by omega)
  | i + 1, n + 1, s, h => by
    rw [sumFrom, sumFrom]
    exact Nat.add_le_add_left (sumFrom_mono f i n (s + 1) (by omega)) _

/-- IN-C declares eight private tables over its four slots. -/
theorem inc_terms_total (V : IncV) (cx : IncCtx) : sumFrom (slotTerms (V.bp cx)) 0 4 = 8 := rfl

/-- OUT-C declares thirty-nine private tables over its eight slots. -/
theorem outc_terms_total (V : OutcV) : sumFrom (slotTerms V.bp) 0 8 = 39 := rfl

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (inInstanceVR outInstanceVR cfgAlgsRC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

/-- The actual IN-C cursor's A/H lists have at most eight claims, at every accepted prefix. -/
theorem inCurAt_claim_bound (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) (hi : i ≤ 4) (cur : SlotCursor) (h : SiteInCurJ.inCurAt P s st i = some cur)
    (cm : Cm) (hcm : ioLane cm = none) : (cur.acc.claims.get cm).length ≤ 8 := by
  unfold SiteInCurJ.inCurAt at h
  have hc := cursor_claim_bound P.H _ _ _ _ _ _ _ _ _ cm hcm i 0 _ cur h
  have hm := sumFrom_mono
    (slotTerms ((inInstanceVR lrV2 P).bp (incCtx (inInstanceVR lrV2 P).pub (SiteInCurJ.inHeadAt P s st).draws)))
    i 4 0 hi
  rw [inc_terms_total] at hm
  have hz : (({} : Claims4).get cm).length = 0 := by cases cm <;> rfl
  change (cur.acc.claims.get cm).length ≤ (({} : Claims4).get cm).length + _ at hc
  rw [hz] at hc
  omega

/-- The actual OUT-C cursor's A/H lists have at most thirty-nine claims. -/
theorem outCurAt_claim_bound (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (i : ℕ) (hi : i ≤ 8) (cur : SlotCursor) (h : SiteOutCurJ.outCurAt P s st i = some cur)
    (cm : Cm) (hcm : ioLane cm = none) : (cur.acc.claims.get cm).length ≤ 39 := by
  unfold SiteOutCurJ.outCurAt at h
  have hc := cursor_claim_bound P.H _ _ _ _ _ _ _ _ _ cm hcm i 0 _ cur h
  have hm := sumFrom_mono (slotTerms (outInstanceVR lrV2 P).bp) i 8 0 hi
  rw [outc_terms_total] at hm
  have hz : (({} : Claims4).get cm).length = 0 := by cases cm <;> rfl
  change (cur.acc.claims.get cm).length ≤ (({} : Claims4).get cm).length + _ at hc
  rw [hz] at hc
  omega

/-- Both lists needed by IN-C opening anchors, including H's extra LogUp claim. -/
theorem inCurAt_open_counts (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (h : SiteInCurJ.inCurAt P s st 4 = some cur) (z : Block.ZClaim) :
    cur.acc.claims.a.length ≤ 8 ∧ (cur.acc.claims.h ++ [z]).length ≤ 9 := by
  have ha := inCurAt_claim_bound P s st 4 (by omega) cur h .a rfl
  have hh := inCurAt_claim_bound P s st 4 (by omega) cur h .h rfl
  change cur.acc.claims.a.length ≤ 8 at ha
  change cur.acc.claims.h.length ≤ 8 at hh
  exact ⟨ha, by simp only [List.length_append, List.length_singleton]; omega⟩

/-- Both lists needed by OUT-C opening anchors, including H's extra LogUp claim. -/
theorem outCurAt_open_counts (P : ShieldInstance) (s : NativeSample) (st : WireRun.RunState Committed)
    (cur : SlotCursor) (h : SiteOutCurJ.outCurAt P s st 8 = some cur) (z : Block.ZClaim) :
    cur.acc.claims.a.length ≤ 39 ∧ (cur.acc.claims.h ++ [z]).length ≤ 40 := by
  have ha := outCurAt_claim_bound P s st 8 (by omega) cur h .a rfl
  have hh := outCurAt_claim_bound P s st 8 (by omega) cur h .h rfl
  change cur.acc.claims.a.length ≤ 39 at ha
  change cur.acc.claims.h.length ≤ 39 at hh
  exact ⟨ha, by simp only [List.length_append, List.length_singleton]; omega⟩

open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-- A one-table fixture; the declared count is varied for the failure control. -/
def fixtureParams (n : ℕ) : BlockParams :=
  { StageSlot.fixtureParams with
    geom := { StageSlot.fixtureParams.geom with terms := [n] }
    define := fun _ _ _ => .ok ⟨[.priv ⟨.a, [(0, Fp2.one)], 0, [], 0, 0⟩], fun _ => Fp2.zero, []⟩ }

private def fixtureRounds : (n : ℕ) → WProver n
  | 0 => PUnit.unit
  | n + 1 => ([Fp2.zero, Fp2.zero], fun _ => fixtureRounds n)

def fixtureData (n : ℕ) : SlotData (fixtureParams n) where
  scalar _ _ _ _ _ := Fp2.zero
  strat s _ _ _ _ := fixtureRounds (slotN (fixtureParams n) s)
  terms _ _ _ _ _ _ := [Fp2.zero]

def fixtureRead (n : ℕ) : Option ℕ :=
  match jStSlotProve StageSlot.fixtureHash (fixtureParams n) (fixtureData n) none 0
      (histOf Fp2.zero Fp2.zero Fp2.zero []) {} StageSlot.fixtureStart with
  | .error _ => none
  | .ok r => some r.2.2.1.claims.a.length

set_option maxRecDepth 4096 in
theorem fixture_read_one : fixtureRead 1 = some 1 := by decide

set_option maxRecDepth 4096 in
theorem fixture_read_zero : fixtureRead 0 = none := by decide

/-- A real accepted routed slot adds one A claim; lowering its declared count refuses. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := fixtureRead n = some n ∧ fixtureRead 0 = none ∧ ¬ n ≤ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fixture_read_one, fixture_read_zero, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.AstOpenClaims

