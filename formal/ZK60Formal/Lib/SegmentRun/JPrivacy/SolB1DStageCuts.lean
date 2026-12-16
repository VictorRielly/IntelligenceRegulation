/-
Direct fixed-answer cuts of the original endpoint stages and their closing
programs. Acceptance supplies slot and opening results at these cuts.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DRunCuts
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV
open ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij)
open ZK60.B6b.TowerExec (SiteJ)
open ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor slotStart)
open ProverTower (Committed)
open NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt (jointTowerFixedProg jointTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (StageValue)
open private jIncOpenEndProg_res_eq jOutcOpenEndProg_res_eq
  jIncFixedProgGen_res_eq jOutcFixedProgGen_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The exact fallback cursor used by both unchanged closing programs. -/
def cursorOf (before : WireRun.RunState Committed) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (tr : Tr) : SlotCursor :=
  match slots with
  | some (_, cur) => cur
  | none => { slotStart head before.owner.pairs before.joint.census with tr := tr }

theorem cursorOf_some (before : WireRun.RunState Committed) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (tr : Tr) (sps : List SlotProof) (cur : SlotCursor)
    (hs : slots = some (sps, cur)) : cursorOf before head slots tr = cur := by
  unfold cursorOf
  rw [hs]

/-- Successful original assembly cannot hide an absent input. -/
theorem inc_assemble_inputs (C : NativeConfig) (before : WireRun.RunState Committed) (tBind : Tr)
    (wireStart endTag : Dig) (head : EndpointSlotHead) (slots : Option (List SlotProof × SlotCursor))
    (mah : Option OwnedEndpoints.Opened) (token : Option Block.OpeningZk) (ending : Tr)
    (hok : (jIncAssemble C before tBind wireStart endTag head slots mah token ending).1.isSome = true) :
    slots.isSome = true ∧ mah.isSome = true ∧ token.isSome = true := by
  cases slots with
  | none => cases hok
  | some p =>
    cases mah with
    | none => cases hok
    | some o =>
      cases token with
      | none => cases hok
      | some te => exact ⟨rfl, rfl, rfl⟩

theorem out_assemble_inputs (C : NativeConfig) (before : WireRun.RunState Committed)
    (wireStart endTag : Dig) (head : EndpointSlotHead) (slots : Option (List SlotProof × SlotCursor))
    (mah : Option OwnedEndpoints.Opened) (tower : List UInt8) (ending : Tr)
    (hok : (jOutcAssemble C before wireStart endTag head slots mah tower ending).1.isSome = true) :
    slots.isSome = true ∧ mah.isSome = true := by
  cases slots with
  | none => cases hok
  | some p =>
    cases mah with
    | none => cases hok
    | some o => exact ⟨rfl, rfl⟩

/-- Computed values only; acceptance is not a field. -/
structure InEndCuts where
  cur : SlotCursor
  mah : Option OwnedEndpoints.Opened × Tr
  token : Option Block.OpeningZk × Tr
  tag : Dig

structure OutEndCuts where
  cur : SlotCursor
  claims : List SiteJ
  mah : Option OwnedEndpoints.Opened × Tr
  tower : List UInt8 × Tr
  tag : Dig

attribute [local irreducible] openMAHFixedProg openingAuditFixedProg jointTowerFixedProg posTagKeyed

noncomputable def incEndAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (tok : MerkleLevels 11)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) : InEndCuts :=
  let cur := cursorOf before head slots trSl
  let mah := (openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h ch)
    m a h C.input.lay.nFunctionals false C.input.lay.logupSumClaim slots.isSome cur).res H v base
  let token := (openingAuditFixedProg L hL JTrTag.stage.key shdP_epPrm 11 1 6 1 shdP_epOpenGeom
    s.token tok (slots.isSome && mah.1.isSome) (tokenEpHdrOk cur.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN)
    cur.acc.claims.inp mah.2).res H v (base + 338)
  ⟨cur, mah, token, (posTagKeyed L (by omega) JTrTag.stage.key token.2).res H v (base + 338 + 73)⟩

noncomputable def outEndAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) : OutEndCuts :=
  let cur := cursorOf before head slots trSl
  let claims := (match finishCensusProjection ⟨cur.pairs.next, cur.census⟩ with
    | some c => WideExec.projectWide c | none => none).getD []
  let mah := (openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h ch)
    m a h C.output.lay.nFunctionals true C.output.lay.logupSumClaim slots.isSome cur).res H v base
  let tower := (jointTowerFixedProg L hL cs before.owner.sourceSeal.source claims mah.2 s.joint.switch).res H v (base + 389)
  ⟨cur, claims, mah, tower, (posTagKeyed L (by omega) JTrTag.stage.key tower.2).res H v (base + 389 + jointTowerLen)⟩

/-- Exact original input end program, with every check retained. -/
theorem inc_end_value {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (tok : MerkleLevels 11)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ws : Dig) (tb : Tr) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let c := incEndAt hL C s before tok a h m ch head slots trSl H v base
    (jIncOpenEndProg L hL C s before tok a h m ws tb ch head slots trSl).res H v base =
      jIncAssemble C before tb ws c.tag head slots c.mah.1 c.token.1 c.token.2 := by
  intro c
  exact jIncOpenEndProg_res_eq hL C s before tok a h m ws tb ch head slots trSl H v base
    c.cur rfl c.mah rfl c.token rfl c.tag rfl

theorem out_end_value {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ws : Dig) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    let c := outEndAt hL cs C s before a h m ch head slots trSl H v base
    (jOutcOpenEndProg L hL cs C s before a h m ws ch head slots trSl).res H v base =
      jOutcAssemble C before ws c.tag head slots c.mah.1 c.tower.1 c.tower.2 := by
  intro c
  exact jOutcOpenEndProg_res_eq hL cs C s before a h m ws ch head slots trSl H v base
    c.cur rfl c.claims rfl c.mah rfl c.tower rfl c.tag rfl

theorem inc_end_success {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (tok : MerkleLevels 11)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ws : Dig) (tb : Tr) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (hok : ((jIncOpenEndProg L hL C s before tok a h m ws tb ch head slots trSl).res H v base).1.isSome = true) :
    let c := incEndAt hL C s before tok a h m ch head slots trSl H v base
    slots.isSome = true ∧ c.mah.1.isSome = true ∧ c.token.1.isSome = true := by
  intro c
  rw [inc_end_value] at hok
  exact inc_assemble_inputs C before tb ws c.tag head slots c.mah.1 c.token.1 c.token.2 hok

theorem out_end_success {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ws : Dig) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (trSl : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (hok : ((jOutcOpenEndProg L hL cs C s before a h m ws ch head slots trSl).res H v base).1.isSome = true) :
    let c := outEndAt hL cs C s before a h m ch head slots trSl H v base
    slots.isSome = true ∧ c.mah.1.isSome = true := by
  intro c
  rw [out_end_value] at hok
  exact out_assemble_inputs C before ws c.tag head slots c.mah.1 c.tower.1 c.tower.2 hok

abbrev AMResult := MerkleLevels 14 × MerkleLevels 12 × List Fp2 × Tr
abbrev SlotsResult := MerkleLevels 14 × EndpointSlotHead × Option (List SlotProof × SlotCursor) × Tr

structure InStageCuts where
  bind : Dig × Tr
  am : AMResult
  slots : SlotsResult

structure OutStageCuts where
  am : AMResult
  slots : SlotsResult

def inputAMLen : ℕ := jIncAMHeadLen (.inl .inA) (.inl (.segM ⟨0, by decide⟩))
def inputSlotLen : ℕ := jIncSlotsLen (.inl .inH)
def inputEndBase (base : ℕ) : ℕ := base + 4 + inputAMLen + inputSlotLen

def outputAMLen : ℕ := jOutcHeadLen (.inl .outA) (.inl (.segM ⟨27, by decide⟩))
def outputSlotLen : ℕ := jOutcSlotsLen (.inl .outH)
def outputEndBase (base : ℕ) : ℕ := base + outputAMLen + outputSlotLen

/-- The local positions are the existing global opening bases. -/
theorem inputEndBase_global :
    inputEndBase B1RunProg.jInBase = B1ShapeIndep.jInOpenBase := rfl

theorem outputEndBase_global :
    outputEndBase B1RunProg.jOutBase = B1ShapeIndep.jOutOpenBase := rfl

attribute [local irreducible] jIncBindProg jIncAMHeadProg jIncSlotsProg jIncOpenEndProg
  jOutcHeadProg jOutcSlotsProg jOutcOpenEndProg jIncFixedProgGen jOutcFixedProgGen

/-- Exact operational equations of the three original input prefix calls. -/
def InPrefixOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts) : Prop :=
  c.bind = (jIncBindProg L hL C before).res H v base ∧
  c.am = (jIncAMHeadProg L hL cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s c.bind.2).res H v (base + 4) ∧
  c.slots = (jIncSlotsProg L hL cs (.inl .inH) C s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub c.am.2.2.1))
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2).res H v (base + 4 + inputAMLen)

def OutPrefixOk {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : OutStageCuts) : Prop :=
  c.am = (jOutcHeadProg L hL cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C s before).res H v base ∧
  c.slots = (jOutcSlotsProg L hL cs (.inl .outH) C s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad c.am.2.2.1)
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2).res H v (base + outputAMLen)

private theorem some_exists {α : Type} (x : Option α) (h : x.isSome = true) : ∃ y, x = some y := by
  cases x with
  | none => cases h
  | some y => exact ⟨y, rfl⟩

theorem cursorOf_witness (before : WireRun.RunState Committed) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (tr : Tr) (hs : slots.isSome = true) :
    ∃ sps, slots = some (sps, cursorOf before head slots tr) := by
  cases slots with
  | none => cases hs
  | some p => exact ⟨p.1, rfl⟩

/-- Actual accepted IN-C yields its real prefix, cursor and MAH/token
openings, without a separately supplied component-acceptance premise. -/
theorem inc_stage_witnesses {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (hok : ((jIncFixedProg L hL cs C s tok active before).res H v base).1.isSome = true) :
    ∃ c : InStageCuts, InPrefixOk hL cs C s active before H v base c ∧
      let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
        c.slots.2.2.1 c.slots.2.2.2 H v (inputEndBase base)
      ∃ sps o te, c.slots.2.2.1 = some (sps, e.cur) ∧ e.mah.1 = some o ∧ e.token.1 = some te := by
  obtain ⟨rb, hb⟩ : ∃ rb, rb = (jIncBindProg L hL C before).res H v base := ⟨_, rfl⟩
  obtain ⟨ra, ha⟩ : ∃ ra, ra = (jIncAMHeadProg L hL cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) C s rb.2).res H v (base + 4) := ⟨_, rfl⟩
  obtain ⟨rs, hr⟩ : ∃ rs, rs = (jIncSlotsProg L hL cs (.inl .inH) C s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub ra.2.2.1))
    ra.1.getRoot ra.2.1.getRoot ra.2.2.1 ra.2.2.2).res H v (base + 4 + inputAMLen) := ⟨_, rfl⟩
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H v base rb hb ra ha rs hr
  change (jIncFixedProg L hL cs C s tok active before).res H v base = _ at hv
  rw [hv] at hok
  let e := incEndAt hL C s before tok ra.1 rs.1 ra.2.1 ra.2.2.1 rs.2.1 rs.2.2.1 rs.2.2.2 H v (inputEndBase base)
  have hs : rs.2.2.1.isSome = true ∧ e.mah.1.isSome = true ∧ e.token.1.isSome = true :=
    inc_end_success hL C s before tok ra.1 rs.1 ra.2.1 rb.1 rb.2 ra.2.2.1 rs.2.1 rs.2.2.1 rs.2.2.2 H v (inputEndBase base) hok
  obtain ⟨sps, hp⟩ := cursorOf_witness before rs.2.1 rs.2.2.1 rs.2.2.2 hs.1
  obtain ⟨o, ho⟩ := some_exists e.mah.1 hs.2.1
  obtain ⟨te, ht⟩ := some_exists e.token.1 hs.2.2
  exact ⟨⟨rb, ra, rs⟩, ⟨hb, ha, hr⟩, sps, o, te, hp, ho, ht⟩

theorem out_stage_witnesses {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : StgSame C.output.bp ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (hok : ((jOutcFixedProg L hL cs C s active before ws).res H v base).1.isSome = true) :
    ∃ c : OutStageCuts, OutPrefixOk hL cs C s active before H v base c ∧
      let e := outEndAt hL cs C s before c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
        c.slots.2.2.1 c.slots.2.2.2 H v (outputEndBase base)
      ∃ sps o, c.slots.2.2.1 = some (sps, e.cur) ∧ e.mah.1 = some o := by
  obtain ⟨ra, ha⟩ : ∃ ra, ra = (jOutcHeadProg L hL cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) C s before).res H v base := ⟨_, rfl⟩
  obtain ⟨rs, hr⟩ : ∃ rs, rs = (jOutcSlotsProg L hL cs (.inl .outH) C s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad ra.2.2.1)
    ra.1.getRoot ra.2.1.getRoot ra.2.2.1 ra.2.2.2).res H v (base + outputAMLen) := ⟨_, rfl⟩
  have hv := jOutcFixedProgGen_res_eq hL cs (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH)
    rfl rfl rfl C hStg s active before ws H v base ra ha rs hr
  change (jOutcFixedProg L hL cs C s active before ws).res H v base = _ at hv
  rw [hv] at hok
  let e := outEndAt hL cs C s before ra.1 rs.1 ra.2.1 ra.2.2.1 rs.2.1 rs.2.2.1 rs.2.2.2 H v (outputEndBase base)
  have hs : rs.2.2.1.isSome = true ∧ e.mah.1.isSome = true :=
    out_end_success hL cs C s before ra.1 rs.1 ra.2.1 ws ra.2.2.1 rs.2.1 rs.2.2.1 rs.2.2.2 H v (outputEndBase base) hok
  obtain ⟨sps, hp⟩ := cursorOf_witness before rs.2.1 rs.2.2.1 rs.2.2.2 hs.1
  obtain ⟨o, ho⟩ := some_exists e.mah.1 hs.2
  exact ⟨⟨ra, rs⟩, ⟨ha, hr⟩, sps, o, hp, ho⟩

attribute [local irreducible] jIncFixedProg jOutcFixedProg B1RunProg.jRunFixedProg

/-- Whole-run acceptance yields both endpoint phases at the global cuts.
Every prefix and component-acceptance equation is proved internally. -/
theorem global_openings {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (hR : ZK60.RunShape.ShieldU1.ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : DeployedV2.JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + ZK60.ProtocolClassify.abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : B1RunProg.JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((B1RunProg.jRunFixedProg L hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    let s := B1RunProg.dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
    let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (B1RunProg.verdictOf x) H v
    let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x))
    let st := B1RunProg.mkStartState s h.header h.source
    ∃ i : StageValue, ∃ b : SolB1DRunCuts.ChainValue, ∃ o : StageValue,
      ((jIncFixedProg L hL cs C s h.token true st).res H v B1RunProg.jInBase).1 = some i ∧
      ((jBlkChainFixedProg L hL cs C (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x)))
        s 0 blocks (by decide) true i.1 i.2.2).res H v B1RunProg.jBlkBase).1 = some b ∧
      ((jOutcFixedProg L hL cs C s true b.1 b.2.2).res H v B1RunProg.jOutBase).1 = some o ∧
      ∃ ci : InStageCuts, ∃ co : OutStageCuts,
        InPrefixOk hL cs C s true st H v B1RunProg.jInBase ci ∧
        OutPrefixOk hL cs C s true b.1 H v B1RunProg.jOutBase co ∧
        let ei := incEndAt hL C s st h.token ci.am.1 ci.slots.1 ci.am.2.1 ci.am.2.2.1 ci.slots.2.1
          ci.slots.2.2.1 ci.slots.2.2.2 H v B1ShapeIndep.jInOpenBase
        let eo := outEndAt hL cs C s b.1 co.am.1 co.slots.1 co.am.2.1 co.am.2.2.1 co.slots.2.1
          co.slots.2.2.1 co.slots.2.2.2 H v B1ShapeIndep.jOutOpenBase
        ∃ spsi oi ti spso oo,
          ci.slots.2.2.1 = some (spsi, ei.cur) ∧ ei.mah.1 = some oi ∧ ei.token.1 = some ti ∧
          co.slots.2.2.1 = some (spso, eo.cur) ∧ eo.mah.1 = some oo := by
  intro s h C st
  obtain ⟨i, b, o, hi, hb, ho, _⟩ := SolB1DRunCuts.run_success hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs H v hok
  have his : ((jIncFixedProg L hL cs C s h.token true st).res H v B1RunProg.jInBase).1.isSome = true := by
    rw [hi]
    rfl
  have hos : ((jOutcFixedProg L hL cs C s true b.1 b.2.2).res H v B1RunProg.jOutBase).1.isSome = true := by
    rw [ho]
    rfl
  obtain ⟨ci, hpi, spsi, oi, ti, hsi, hoi, hti⟩ := inc_stage_witnesses hL cs C
    (B1StageRunIn.shieldConfigR_inc_stgSame (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x)))
    s h.token true st H v B1RunProg.jInBase his
  obtain ⟨co, hpo, spso, oo, hso, hoo⟩ := out_stage_witnesses hL cs C
    (B1StageRunIn.shieldConfigR_outc_stgSame (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x)))
    s true b.1 b.2.2 H v B1RunProg.jOutBase hos
  exact ⟨i, b, o, hi, hb, ho, ci, co, hpi, hpo, spsi, oi, ti, spso, oo, hsi, hoi, hti, hso, hoo⟩

def fixtureHead : EndpointSlotHead :=
  ⟨zeroDig, zeroDig, zeroDig, [], SolB1DFixedDraws.fixtureTr⟩

def fixtureCursor : SlotCursor :=
  { SolB1DOpenProg.fixtureCursor with tr := ⟨zeroDig, 31, none⟩ }

def fixtureSlots : Option (List SlotProof × SlotCursor) := some ([], fixtureCursor)
def fixtureEnd : Tr := ⟨zeroDig, 77, none⟩
def fixtureOpened : OwnedEndpoints.Opened := SolB1DOpenProg.fixtureOpened (fun _ => zeroDig) 0

def fixtureSelected (accept : Bool) : SlotCursor :=
  cursorOf SolB1DRunCuts.fixtureState fixtureHead (if accept then fixtureSlots else none) fixtureEnd

theorem fixture_cursor : (fixtureSelected true).tr.counter = 31 ∧ (fixtureSelected false).tr.counter = 77 :=
  ⟨rfl, rfl⟩

/-- The unchanged assemblers reject each absent required input before
trying to encode a frame. -/
theorem fixture_refusals (C : NativeConfig) :
    (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead none
      (some fixtureOpened) (some ⟨[], [], []⟩) fixtureEnd).1 = none ∧
    (jOutcAssemble C SolB1DRunCuts.fixtureState zeroDig zeroDig fixtureHead none
      (some fixtureOpened) [] fixtureEnd).1 = none ∧
    (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead fixtureSlots
      none (some ⟨[], [], []⟩) fixtureEnd).1 = none ∧
    (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead fixtureSlots
      (some fixtureOpened) none fixtureEnd).1 = none ∧
    (jOutcAssemble C SolB1DRunCuts.fixtureState zeroDig zeroDig fixtureHead fixtureSlots
      none [] fixtureEnd).1 = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises accept := accept = true
  honestAccepts accept := (fixtureSelected accept).tr.counter = 31 ∧
    (fixtureSelected false).tr.counter = 77 ∧
    (∀ C : NativeConfig,
      (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead none
        (some fixtureOpened) (some ⟨[], [], []⟩) fixtureEnd).1 = none ∧
      (jOutcAssemble C SolB1DRunCuts.fixtureState zeroDig zeroDig fixtureHead none
        (some fixtureOpened) [] fixtureEnd).1 = none ∧
      (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead fixtureSlots
        none (some ⟨[], [], []⟩) fixtureEnd).1 = none ∧
      (jIncAssemble C SolB1DRunCuts.fixtureState fixtureEnd zeroDig zeroDig fixtureHead fixtureSlots
        (some fixtureOpened) none fixtureEnd).1 = none ∧
      (jOutcAssemble C SolB1DRunCuts.fixtureState zeroDig zeroDig fixtureHead fixtureSlots
        none [] fixtureEnd).1 = none) ∧
    inputEndBase B1RunProg.jInBase = B1ShapeIndep.jInOpenBase ∧
    outputEndBase B1RunProg.jOutBase = B1ShapeIndep.jOutOpenBase

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fixture_cursor.1, fixture_cursor.2, fixture_refusals, inputEndBase_global, outputEndBase_global⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := by
  intro h
  have hn : (77 : UInt64) ≠ 31 := by decide
  exact hn h.1

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts
