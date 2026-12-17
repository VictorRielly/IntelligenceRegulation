/-
Item 4 of the J8 lane record, the IO claim lists after the loop: J's honest IN-C loop leaves no `out` claim (slot 1's
output table is the selected lane's, recorded and not pushed), and J's honest OUT-C loop leaves no `inp` claim (slot
0's input table is recorded) and no `out` claim.

* `jSlotClaims_keep`: a claims loop that pushes no table to `cm` keeps that commitment's claim list.
* `NoPushOk`, **`loop_keep`**: through the loop, from slot-wise facts.
* **`inc_out_nil`**, **`inc_out_nil_J`**; **`outc_io_nil`**, **`outc_io_nil_J`** (no premise beyond an empty start).

Non-vacuity: IN-C slot 1's output table is recorded (so not pushed) under J's selection; failure control: with no
selection it would be pushed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutAuditJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IoClaimsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (incDefQZC_eq_of_ok incDefTZC_eq_of_ok outcDefTZC_eq_of_ok outcDefLZC_eq_of_ok
  outcDefDZC_eq_of_ok outcDefTAB_eq_of_ok chalVec_canon)
open ZK60.HonestOpen (chalVec_length)
open ZK60.ProtocolClassify (incDefIO_ok incDefZS_ok outcDefIO_ok outcDefSS_ok outcDefPD_ok outcDefZS_ok
  shdP_incPub_logs shdP_outcPub_logs)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB advance_claims)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs)
open ZK60.J.Blk (ioLane jSlotClaims recordOf)

/-! ## 1. A slot that pushes nothing to `cm` -/

theorem push_out_of_ne (c : Claims4) (cm : Cm) (z : Block.ZClaim) (h : cm ≠ .out) : (c.push cm z).out = c.out := by
  cases cm <;> first | rfl | exact absurd rfl h

theorem push_inp_of_ne (c : Claims4) (cm : Cm) (z : Block.ZClaim) (h : cm ≠ .inp) : (c.push cm z).inp = c.inp := by
  cases cm <;> first | rfl | exact absurd rfl h

/-- **A claims loop that pushes no table to `cm` keeps that commitment's list** (`get` reads it). -/
theorem jSlotClaims_keep (P : BlockParams) (rho es terms : List Fp2) (cm : Cm) (get : Claims4 → List Block.ZClaim)
    (hget : ∀ (c : Claims4) (cm' : Cm) (z : Block.ZClaim), cm' ≠ cm → get (c.push cm' z) = get c) :
    ∀ (sel : Option Lane) (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)) (cl' : Claims4)
      (rs' : List (Lane × TermClaim)),
      pushedPrivs sel cm tabs = [] →
      jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl', rs') → get cl' = get cl
  | _, [], k, cl, rs, cl', rs', _, h => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | sel, .eq _ _ :: ts, k, cl, rs, cl', rs', hp, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_keep P rho es terms cm get hget sel ts k cl rs cl' rs' hp h
  | sel, .pub _ :: ts, k, cl, rs, cl', rs', hp, h => by
    simp only [jSlotClaims] at h
    exact jSlotClaims_keep P rho es terms cm get hget sel ts k cl rs cl' rs' hp h
  | sel, .priv p :: ts, k, cl, rs, cl', rs', hp, h => by
    simp only [pushedPrivs, List.append_eq_nil_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hpush : ∀ cl'' rs'', jSlotClaims P sel rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs = .ok (cl'', rs'') → recB sel p = false → get cl'' = get cl := by
      intro cl'' rs'' h' hrec
      have hne : p.cm ≠ cm := by
        intro hc
        rw [hrec, hc] at hp1
        simp at hp1
      rw [jSlotClaims_keep P rho es terms cm get hget sel ts (k + 1) _ rs cl'' rs'' hp2 h', hget cl p.cm _ hne]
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
          exact jSlotClaims_keep P rho es terms cm get hget (some ln) ts (k + 1) cl _ cl' rs' hp2 h
      · simp only [jSlotClaims, hio, ↓reduceIte] at h
        exact hpush cl' rs' h (by simp [recB, hio])

/-! ## 2. Through the loop -/

/-- **No slot pushes a table to `cm`**, wherever its definition accepts at drawn challenges. -/
def NoPushOk (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (cm : Cm) (s : ℕ) : Prop :=
  ∀ (hist : Hist) (t : Tr) (df : SlotDef),
    (atLog P (elog s)).define s hist (t.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
    pushedPrivs (sel s) cm df.tabs = []

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **The loop keeps `cm`'s list.** -/
theorem loop_keep (cm : Cm) (get : Claims4 → List Block.ZClaim)
    (hget : ∀ (c : Claims4) (cm' : Cm) (z : Block.ZClaim), cm' ≠ cm → get (c.push cm' z) = get c)
    (hslot : ∀ s, NoPushOk H P elog sel cm s) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof),
      proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
      get cur1.acc.claims = get cur.acc.claims
  | 0, s, cur, cur1, slots, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | n + 1, s, cur, cur1, slots, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨r, df, -, hdf, new, hcl⟩ := advance_claims H P elog sel D prepared stage beta gamma alpha s cur next sp hf
    have h1 := jSlotClaims_keep (atLog P (elog s)) r.rho r.es r.terms cm get hget (sel s) df.tabs 0 cur.acc.claims []
      next.acc.claims new (hslot s _ _ df hdf) hcl
    rw [loop_keep cm get hget hslot n (s + 1) next last tail hr, h1]

end Loop

/-! ## 3. At the stages -/

theorem inc0_noOut (I : IncPub) (G : IncGeo) (dr : List Fp2) (df : SlotDef) (hdf : incDefIO I G dr = .ok df) :
    pushedPrivs (jIncSel 0) .out df.tabs = [] := by
  have h := incDefIO_ok I G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rfl

theorem inc3_noOut (I : IncPub) (G : IncGeo) (df : SlotDef) (hdf : incDefZS I G = .ok df) :
    pushedPrivs (jIncSel 3) .out df.tabs = [] := by
  have h := incDefZS_ok I G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rfl

theorem outc0_noIO (O : OutcPub) (G : OutcGeo) (dr : List Fp2) (df : SlotDef) (hdf : outcDefIO O G dr = .ok df)
    (cm : Cm) (hcm : cm = .inp ∨ cm = .out) : pushedPrivs (jOutcSel 0) cm df.tabs = [] := by
  have h := outcDefIO_ok O G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rcases hcm with rfl | rfl <;> rfl

theorem outc1_noIO (O : OutcPub) (G : OutcGeo) (df : SlotDef) (hdf : outcDefSS O G = .ok df)
    (cm : Cm) (hcm : cm = .inp ∨ cm = .out) : pushedPrivs (jOutcSel 1) cm df.tabs = [] := by
  have h := outcDefSS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rcases hcm with rfl | rfl <;> rfl

theorem outc3_noIO (O : OutcPub) (G : OutcGeo) (df : SlotDef) (hdf : outcDefPD O G = .ok df)
    (cm : Cm) (hcm : cm = .inp ∨ cm = .out) : pushedPrivs (jOutcSel 3) cm df.tabs = [] := by
  have h := outcDefPD_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rcases hcm with rfl | rfl <;> rfl

theorem outc7_noIO (O : OutcPub) (G : OutcGeo) (df : SlotDef) (hdf : outcDefZS O G = .ok df)
    (cm : Cm) (hcm : cm = .inp ∨ cm = .out) : pushedPrivs (jOutcSel 7) cm df.tabs = [] := by
  have h := outcDefZS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rcases hcm with rfl | rfl <;> rfl

/-- **IN-C pushes no `out` table.** -/
theorem inc_noOut (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (s : ℕ) : NoPushOk H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel .out s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  have hlen := chalVec_length H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  change incDefine V.pub V.geo cx s hist _ = .ok df at hdf
  change _ = incDraws V.pub s at hlen
  match s, hdf, hlen with
  | 0, hdf, _ => exact inc0_noOut V.pub V.geo _ df hdf
  | 1, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 1)).draws 1)).1.length = 17 := by
      rw [hlen]
      show V.pub.tiLog + 4 + 1 = 17
      rw [hti]
    have h := incDefQZC_eq_of_ok V.pub V.geo cx hti _ hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 2, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 2)).draws 2)).1.length = 20 := by
      rw [hlen]
      show V.pub.vocLog + 2 + 1 = 20
      rw [hvoc]
    have h := incDefTZC_eq_of_ok V.pub V.geo cx hvoc _ hl hcan df hdf
    dsimp only at h
    subst h
    rfl
  | 3, hdf, _ => exact inc3_noOut V.pub V.geo df hdf
  | k + 4, hdf, _ => cases hdf

/-- The `inp` / `out` readers keep their lists under pushes to other commitments. -/
theorem get_out (c : Claims4) (cm' : Cm) (z : Block.ZClaim) (h : cm' ≠ .out) : (c.push cm' z).out = c.out :=
  push_out_of_ne c cm' z h

/-- **After the honest IN-C loop, no `out` claim.** -/
theorem inc_out_nil (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hO0 : cur0.acc.claims.out = [])
    (hl : proveLoop H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 =
      .ok (slots, cur1)) :
    cur1.acc.claims.out = [] := by
  rw [loop_keep H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a .out Claims4.out get_out
    (inc_noOut H V cx hti hvoc) 4 0 cur0 cur1 slots hl, hO0]

/-- At J's IN-C instance. -/
theorem inc_out_nil_J (P : NativeWiring.ShieldInstance) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub
      (inInstanceV P).geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hO0 : cur0.acc.claims.out = [])
    (hl : proveLoop P.H ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel D
      prepared .inC b g a 4 0 cur0 = .ok (slots, cur1)) :
    cur1.acc.claims.out = [] := by
  obtain ⟨hti, hvoc, -, -, -⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
  exact inc_out_nil P.H (inInstanceV P) cx hti hvoc D prepared b g a cur0 cur1 slots hO0 hl

/-- **OUT-C pushes no `inp` and no `out` table.** -/
theorem outc_noIO (H : HIn → Dig) (V : OutcV) (hllo : V.pub.llo = 12) (hldo : V.pub.ldo = 12)
    (hltab : V.pub.ltab = 12) (cm : Cm) (hcm : cm = .inp ∨ cm = .out) (s : ℕ) :
    NoPushOk H V.bp (fun _ => V.bp.endpointLogN) jOutcSel cm s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog V.bp V.bp.endpointLogN).draws s) t
  have hlen := chalVec_length H ((atLog V.bp V.bp.endpointLogN).draws s) t
  change outcDefine V.pub V.geo s hist _ = .ok df at hdf
  change _ = outcDraws V.pub s at hlen
  match s, hdf, hlen with
  | 0, hdf, _ => exact outc0_noIO V.pub V.geo _ df hdf cm hcm
  | 1, hdf, _ => exact outc1_noIO V.pub V.geo df hdf cm hcm
  | 2, hdf, hlen =>
    have h := outcDefTZC_eq_of_ok V.pub V.geo _ hlen hcan df hdf
    dsimp only at h
    subst h
    rcases hcm with rfl | rfl <;> rfl
  | 3, hdf, _ => exact outc3_noIO V.pub V.geo df hdf cm hcm
  | 4, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog V.bp V.bp.endpointLogN).draws 4)).1.length = 15 := by
      rw [hlen]
      show V.pub.llo + 2 + 1 = 15
      rw [hllo]
    have h := outcDefLZC_eq_of_ok V.pub V.geo hist hllo _ hl hcan df hdf
    dsimp only at h
    subst h
    rcases hcm with rfl | rfl <;> rfl
  | 5, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog V.bp V.bp.endpointLogN).draws 5)).1.length = 23 := by
      rw [hlen]
      show V.pub.ldo + 10 + 1 = 23
      rw [hldo]
    have h := outcDefDZC_eq_of_ok V.pub V.geo hist hldo _ hl hcan df hdf
    dsimp only at h
    subst h
    rcases hcm with rfl | rfl <;> rfl
  | 6, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog V.bp V.bp.endpointLogN).draws 6)).1.length = 15 := by
      rw [hlen]
      show V.pub.ltab + 2 + 1 = 15
      rw [hltab]
    have h := outcDefTAB_eq_of_ok V.pub V.geo hist hltab _ hl hcan df hdf
    dsimp only at h
    subst h
    rcases hcm with rfl | rfl <;> rfl
  | 7, hdf, _ => exact outc7_noIO V.pub V.geo df hdf cm hcm
  | k + 8, hdf, _ => cases hdf

theorem get_inp (c : Claims4) (cm' : Cm) (z : Block.ZClaim) (h : cm' ≠ .inp) : (c.push cm' z).inp = c.inp :=
  push_inp_of_ne c cm' z h

/-- **After the honest OUT-C loop, no `inp` and no `out` claim.** -/
theorem outc_io_nil (H : HIn → Dig) (V : OutcV) (hllo : V.pub.llo = 12) (hldo : V.pub.ldo = 12)
    (hltab : V.pub.ltab = 12) (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hI0 : cur0.acc.claims.inp = []) (hO0 : cur0.acc.claims.out = [])
    (hl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 8 0 cur0 =
      .ok (slots, cur1)) :
    cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] := by
  refine ⟨?_, ?_⟩
  · rw [loop_keep H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a .inp Claims4.inp get_inp
      (outc_noIO H V hllo hldo hltab .inp (Or.inl rfl)) 8 0 cur0 cur1 slots hl, hI0]
  · rw [loop_keep H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a .out Claims4.out get_out
      (outc_noIO H V hllo hldo hltab .out (Or.inr rfl)) 8 0 cur0 cur1 slots hl, hO0]

/-- At J's OUT-C instance. -/
theorem outc_io_nil_J (P : NativeWiring.ShieldInstance)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hI0 : cur0.acc.claims.inp = []) (hO0 : cur0.acc.claims.out = [])
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel D prepared .outC
      b g a 8 0 cur0 = .ok (slots, cur1)) :
    cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] := by
  obtain ⟨hllo, hldo, hltab, -⟩ := shdP_outcPub_logs P.statement P.weightsDigest
  exact outc_io_nil P.H (outInstanceV P) hllo hldo hltab D prepared b g a cur0 cur1 slots hI0 hO0 hl

/-! ## Non-vacuity -/

/-- IN-C slot 1's output table (shape only). -/
def toyOut : Priv := ⟨.out, [(0, Fp2.one)], 19, [], 0, 0⟩

/-- Non-vacuity. Fixture: the output table; under J's IN-C selection at slot 1 it is recorded, so no `out` table is
pushed. Failure control: with no selection it is pushed. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Priv
  premises p := p = toyOut
  honestAccepts p := pushedPrivs (jIncSel 1) .out [.priv p] = [] ∧ pushedPrivs none .out [.priv p] = [p]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.IoClaimsJ
