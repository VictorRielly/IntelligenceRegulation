/-
Global accepted executions supply the actual endpoint and reference cursors.
Incoming state relations are derived from the original fixed-answer run.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts

open scoped BigOperators

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J (blocks)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ClsStmt abLabShape shdP_U shdP_hbij shdP_K)
open ZK60.HonestShieldU1
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed)
open ProverCommit (OracleData)
open NativeWiring (NativeConfig NativeSample)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (jHdrFixedProg jHdrTailOps)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (trAbsOpsFixedProg_res)
open private output_params_refl from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (StageValue ChainValue headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCursorParts (ClaimPartsEq claimParts_of_cursor)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The header metadata needed by the initial-state relation. -/
theorem header_meta {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (root : Dig) (verdict : ℕ) (H : QB L → Dig) (v : ℕ → Dig) :
    ((jHdrFixedProg L hL cfg.domain (cfg.hw cfg.hdr) hdom hsh root verdict).res H v jHdrBase).counter = 0 ∧
    ((jHdrFixedProg L hL cfg.domain (cfg.hw cfg.hdr) hdom hsh root verdict).res H v jHdrBase).key = JTrTag.stage.key := by
  unfold jHdrFixedProg
  dsimp only [PProg.res]
  rw [trAbsOpsFixedProg_res]
  have hne : jHdrTailOps (cfg.hw cfg.hdr) root verdict ≠ [] := by simp [jHdrTailOps]
  simp only [hne, ↓reduceIte, and_self]

/-- Different source messages, roots and salts are permitted. -/
theorem start_shape (s₁ s₂ : NativeSample) (t₁ t₂ : Tr) (od₁ od₂ : OracleData)
    (ht : t₁.counter = t₂.counter ∧ t₁.key = JTrTag.stage.key ∧ t₂.key = JTrTag.stage.key) :
    RunStateShapeEq (mkStartState s₁ t₁ od₁) (mkStartState s₂ t₂ od₂) :=
  ⟨rfl, ht.1, ht.2.1.trans ht.2.2.symm, rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩,
    rfl, .nil, ⟨rfl, s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩,
    s₁.prepared.messageLength.trans s₂.prepared.messageLength.symm,
    s₁.prepared.pairCount.trans s₂.prepared.pairCount.symm⟩

theorem head_start_shape {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample) (vr₁ vr₂ : ℕ)
    (H : QB L → Dig) (v : ℕ → Dig) :
    let h₁ := headAt hL cfg hdom hsh cs₁ s₁ vr₁ H v
    let h₂ := headAt hL cfg hdom hsh cs₂ s₂ vr₂ H v
    RunStateShapeEq (mkStartState s₁ h₁.header h₁.source) (mkStartState s₂ h₂.header h₂.source) := by
  intro h₁ h₂
  have hm₁ := header_meta hL cfg hdom hsh (levelsOfV v 11 0).getRoot vr₁ H v
  have hm₂ := header_meta hL cfg hdom hsh (levelsOfV v 11 0).getRoot vr₂ H v
  exact start_shape s₁ s₂ h₁.header h₂.header h₁.source h₂.source
    ⟨hm₁.1.trans hm₂.1.symm, hm₁.2, hm₂.2⟩

/-- Original accepted stage values; execution equations are proved separately. -/
structure Stages where
  input : StageValue
  block : ChainValue
  output : StageValue

def StagesOk {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (d : Stages) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
  let st := mkStartState s h.header h.source
  ((jIncFixedProg L hL cs C s h.token true st).res H v jInBase).1 = some d.input ∧
  ((jBlkChainFixedProg L hL cs C (shieldBad (dInstStatic cfg (verdictOf x))) s
    0 blocks (by decide) true d.input.1 d.input.2.2).res H v jBlkBase).1 = some d.block ∧
  ((jOutcFixedProg L hL cs C s true d.block.1 d.block.2.2).res H v jOutBase).1 = some d.output

/-- Coupling follows at the actual IN and block-chain outputs, before any
endpoint claim equality is used. No caller state invariant. -/
theorem stages_shape {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig)
    (d₁ d₂ : Stages)
    (hk₁ : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v d₁)
    (hk₂ : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v d₂) :
    RunStateShapeEq d₁.input.1 d₂.input.1 ∧ RunStateShapeEq d₁.block.1 d₂.block.1 := by
  rcases d₁ with ⟨i₁, b₁, o₁⟩
  rcases d₂ with ⟨i₂, b₂, o₂⟩
  rcases hk₁ with ⟨hi₁, hb₁, ho₁⟩
  rcases hk₂ with ⟨hi₂, hb₂, ho₂⟩
  let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
  let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
  let h₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
  let h₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
  let C₁ := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁))
  let C₂ := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₂))
  have hs₁ := dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase x₁ cs₁
  have hs₂ := dSampleStatic_invariants L hL R hR hW hIn hOut cfg dBase x₂ cs₂
  have hstart := head_start_shape hL cfg hdom hsh cs₁ cs₂ s₁ s₂ (verdictOf x₁) (verdictOf x₂) H v
  have hi := jIncFixedProg_res_shape_indep hL cfg (verdictOf x₁) (verdictOf x₂) cs₁ cs₂
    hs₁ hs₂ h₁.token h₂.token true hstart H v jInBase
  have hiShape : RunStateShapeEq i₁.1 i₂.1 :=
    (hi.2.2.2.2 i₁.1 i₁.2.1 i₁.2.2 i₂.1 i₂.2.1 i₂.2.2 hi₁ hi₂).1
  have hbad : shieldBad (dInstStatic cfg (verdictOf x₁)) = shieldBad (dInstStatic cfg (verdictOf x₂)) :=
    congrArg (fun vr => shieldBad (dInstStatic cfg vr)) hv
  have hb₂' : ((jBlkChainFixedProg L hL cs₂ C₂ (shieldBad (dInstStatic cfg (verdictOf x₁))) s₂
      0 blocks (by decide) true i₂.1 i₂.2.2).res H v jBlkBase).1 = some b₂ :=
    (congrArg (fun bad => ((jBlkChainFixedProg L hL cs₂ C₂ bad s₂
      0 blocks (by decide) true i₂.1 i₂.2.2).res H v jBlkBase).1) hbad).trans hb₂
  have hb := jBlkChainFixedProg_res_shape_indep hL cfg (verdictOf x₁) (verdictOf x₂) cs₁ cs₂ hs₁ hs₂
    H v blocks 0 (by decide) true hiShape i₁.2.2 i₂.2.2 jBlkBase
  have hbShape : RunStateShapeEq b₁.1 b₂.1 :=
    (hb.2.2.2 b₁.1 b₁.2.1 b₁.2.2 b₂.1 b₂.2.1 b₂.2.2 hb₁ hb₂').1
  exact ⟨hiShape, hbShape⟩

/-- Coupling follows at the actual IN and block-chain outputs, before any
endpoint claim equality is used. No caller state invariant. -/
theorem accepted_stages_pair {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig)
    (hok₁ : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁).res H v 0).2.isOk = true)
    (hok₂ : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂).res H v 0).2.isOk = true) :
    ∃ d₁ d₂ : Stages,
      StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v d₁ ∧
      StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v d₂ ∧
      RunStateShapeEq d₁.input.1 d₂.input.1 ∧ RunStateShapeEq d₁.block.1 d₂.block.1 := by
  obtain ⟨i₁, b₁, o₁, hi₁, hb₁, ho₁, -⟩ :=
    SolB1DRunCuts.run_success hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v hok₁
  obtain ⟨i₂, b₂, o₂, hi₂, hb₂, ho₂, -⟩ :=
    SolB1DRunCuts.run_success hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v hok₂
  have hk₁ : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v ⟨i₁,b₁,o₁⟩ := ⟨hi₁,hb₁,ho₁⟩
  have hk₂ : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v ⟨i₂,b₂,o₂⟩ := ⟨hi₂,hb₂,ho₂⟩
  exact ⟨_, _, hk₁, hk₂, stages_shape hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv
    cs₁ cs₂ H v _ _ hk₁ hk₂⟩

/-- Data only, from the two actual endpoint closing programs. -/
structure Ends where
  stages : Stages
  input : InStageCuts
  output : OutStageCuts
  inOpen : OwnedEndpoints.Opened
  token : Block.OpeningZk
  outOpen : OwnedEndpoints.Opened

def EndsOk {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (d : Ends) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
  let st := mkStartState s h.header h.source
  let ei := incEndAt hL C s st h.token d.input.am.1 d.input.slots.1 d.input.am.2.1 d.input.am.2.2.1
    d.input.slots.2.1 d.input.slots.2.2.1 d.input.slots.2.2.2 H v jInOpenBase
  let eo := outEndAt hL cs C s d.stages.block.1 d.output.am.1 d.output.slots.1 d.output.am.2.1 d.output.am.2.2.1
    d.output.slots.2.1 d.output.slots.2.2.1 d.output.slots.2.2.2 H v jOutOpenBase
  StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v d.stages ∧
  InPrefixOk hL cs C s true st H v jInBase d.input ∧
  OutPrefixOk hL cs C s true d.stages.block.1 H v jOutBase d.output ∧
  (∃ sps, d.input.slots.2.2.1 = some (sps, ei.cur)) ∧ ei.mah.1 = some d.inOpen ∧ ei.token.1 = some d.token ∧
  (∃ sps, d.output.slots.2.2.1 = some (sps, eo.cur)) ∧ eo.mah.1 = some d.outOpen

theorem accepted_ends {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    ∃ d : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v d := by
  obtain ⟨i,b,o,hi,hb,ho,ci,co,hpi,hpo,spsi,oi,ti,spso,oo,hsi,hoi,hti,hso,hoo⟩ :=
    global_openings hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok
  exact ⟨⟨⟨i,b,o⟩,ci,co,oi,ti,oo⟩, ⟨⟨hi,hb,ho⟩,hpi,hpo,⟨spsi,hsi⟩,hoi,hti,⟨spso,hso⟩,hoo⟩⟩

private theorem input_config {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {C₁ C₂ : NativeConfig} (hC : C₁ = C₂) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C₂ s active before H v base c) :
    InPrefixOk hL cs C₁ s active before H v base c := by
  cases hC
  exact hp

private theorem output_config {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {C₁ C₂ : NativeConfig} (hC : C₁ = C₂) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C₂ s active before H v base c) :
    OutPrefixOk hL cs C₁ s active before H v base c := by
  cases hC
  exact hp

/-- Global acceptance now supplies the actual/reference endpoint cursor
relation, rather than asking the caller for any intermediate state fact. -/
theorem global_cursor_pair {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig)
    (hok₁ : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁).res H v 0).2.isOk = true)
    (hok₂ : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂).res H v 0).2.isOk = true) :
    let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let h₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
    let h₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₁ := mkStartState s₁ h₁.header h₁.source
    let st₂ := mkStartState s₂ h₂.header h₂.source
    ∃ d₁ d₂ : Ends,
      EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v d₁ ∧
      EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v d₂ ∧
      CursorShapeEq (cursorOf st₁ d₁.input.slots.2.1 d₁.input.slots.2.2.1 d₁.input.slots.2.2.2)
        (cursorOf st₂ d₂.input.slots.2.1 d₂.input.slots.2.2.1 d₂.input.slots.2.2.2) ∧
      CursorShapeEq (cursorOf d₁.stages.block.1 d₁.output.slots.2.1 d₁.output.slots.2.2.1 d₁.output.slots.2.2.2)
        (cursorOf d₂.stages.block.1 d₂.output.slots.2.1 d₂.output.slots.2.2.1 d₂.output.slots.2.2.2) := by
  intro s₁ s₂ h₁ h₂ st₁ st₂
  obtain ⟨d₁,hd₁⟩ := accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v hok₁
  obtain ⟨d₂,hd₂⟩ := accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v hok₂
  have hs := stages_shape hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v
    d₁.stages d₂.stages hd₁.1 hd₂.1
  have hstart := head_start_shape hL cfg hdom hsh cs₁ cs₂ s₁ s₂ (verdictOf x₁) (verdictOf x₂) H v
  have hC := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hi₂ := input_config hL hC cs₂ s₂ true st₂ H v jInBase d₂.input hd₂.2.1
  have ho₂ := output_config hL hC cs₂ s₂ true d₂.stages.block.1 H v jOutBase d₂.output hd₂.2.2.1
  have hi := SolB1DCursorParts.input_prefix_shape hL (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x₁)))
    cs₁ cs₂ s₁ s₂ true hstart H v jInBase d₁.input d₂.input hd₁.2.1 hi₂
  have ho := SolB1DCursorParts.output_prefix_shape hL
    (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁))) (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (output_params_refl _) cs₁ cs₂ s₁ s₂ true hs.2 H v jOutBase d₁.output d₂.output hd₁.2.2.1 ho₂
  exact ⟨d₁,d₂,hd₁,hd₂,hi.2.1,ho.2.1⟩

/-- A verdict-indexed admissible input has its fixed public verdict. -/
def asAdm {R : ClassifyRunPublicP shieldS0} {verdict : ℕ} (y : AdmissibleFor R verdict) : JAdmInput R :=
  ⟨y.val, by rw [y.property]; rfl⟩

theorem verdict_asAdm {R : ClassifyRunPublicP shieldS0} {verdict : ℕ} (y : AdmissibleFor R verdict) :
    verdictOf (asAdm y) = verdict :=
  Option.some.inj ((hvOf (asAdm y)).symm.trans y.property)

/-- Native A/H endpoint data at the original fixed counts. -/
structure NativeAH (R : ClassifyRunPublicP shieldS0) (verdict : ℕ) where
  input : PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256
  output : PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256

/-- A reference execution alone constructs both native A/H data objects.
No incoming-state, prefix, cursor, parts, geometry or component-success
premise is exposed to the caller. -/
noncomputable def nativeAH_of_accepted {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    NativeAH R (verdictOf x) := by
  classical
  let he := accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v hok
  let d := Classical.choose he
  have hd := Classical.choose_spec he
  let P := dInstStatic cfg (verdictOf x)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let st := mkStartState s h.header h.source
  let ci := cursorOf st d.input.slots.2.1 d.input.slots.2.2.1 d.input.slots.2.2.2
  let co := cursorOf d.stages.block.1 d.output.slots.2.1 d.output.slots.2.2.1 d.output.slots.2.2.2
  have hStmt : P.statement = R := cfg.hStmt₀
  let di := SolB1DEndpointGeom.inputDataDeployedPhase hL P s d.input.am.2.2.1 (hStmt.symm ▸ hV)
    (verdictOf x) d.input.am.2.1 d.input.am.1 d.input.slots.1 d.input.slots.2.2.1.isSome ci
    H v jInOpenBase d.inOpen ci.acc.claims.a ci.acc.claims.h rfl rfl hd.2.2.2.2.1
  let dout := SolB1DEndpointGeom.outputDataDeployedPhase hL P s d.output.am.2.2.1 (hStmt.symm ▸ hOut)
    (verdictOf x) d.output.am.2.1 d.output.am.1 d.output.slots.1 d.output.slots.2.2.1.isSome co
    H v jOutOpenBase d.outOpen co.acc.claims.a co.acc.claims.h rfl rfl hd.2.2.2.2.2.2.2
  have nd : NativeAH P.statement (verdictOf x) := ⟨di, dout⟩
  exact Eq.mp (congrArg (fun T : ClassifyRunPublicP shieldS0 => NativeAH T (verdictOf x)) hStmt) nd

/-- Serving is the existing input-independent predicate. The resulting data
construction depends only on this chosen reference input, reference coins
and fixed answers, never on another input being hidden. -/
noncomputable def nativeAH_of_serving {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (x : JAdmInput R)
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig)
    (hacc : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    NativeAH R (verdictOf x) :=
  nativeAH_of_accepted hL R hR hW hIn hOut hV cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v)
    ((jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x cs (fun _ => zeroDig) v).mp hacc)

/-- Both accepted executions and their endpoint metadata coupling follow
from serving. Fixed-verdict inputs remove the former verdict-equality input. -/
theorem serving_parts {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (verdict : ℕ)
    (y₁ y₂ : AdmissibleFor R verdict) (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : Fin Schedule.jZKShape.pts → Dig)
    (hacc : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    let x₁ := asAdm y₁
    let x₂ := asAdm y₂
    let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let h₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H (extend v)
    let h₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H (extend v)
    let st₁ := mkStartState s₁ h₁.header h₁.source
    let st₂ := mkStartState s₂ h₂.header h₂.source
    ∃ d₁ d₂ : Ends,
      EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H (extend v) d₁ ∧
      EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H (extend v) d₂ ∧
      ClaimPartsEq (cursorOf st₁ d₁.input.slots.2.1 d₁.input.slots.2.2.1 d₁.input.slots.2.2.2).acc.claims
        (cursorOf st₂ d₂.input.slots.2.1 d₂.input.slots.2.2.1 d₂.input.slots.2.2.2).acc.claims ∧
      ClaimPartsEq (cursorOf d₁.stages.block.1 d₁.output.slots.2.1 d₁.output.slots.2.2.1 d₁.output.slots.2.2.2).acc.claims
        (cursorOf d₂.stages.block.1 d₂.output.slots.2.1 d₂.output.slots.2.2.1 d₂.output.slots.2.2.2).acc.claims := by
  intro x₁ x₂ s₁ s₂ h₁ h₂ st₁ st₂
  have hv : verdictOf x₁ = verdictOf x₂ := (verdict_asAdm y₁).trans (verdict_asAdm y₂).symm
  have hok₁ := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x₁ cs₁ H v).mp hacc
  have hok₂ := (jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x₂ cs₂ H v).mp hacc
  obtain ⟨d₁,d₂,hd₁,hd₂,hi,ho⟩ := global_cursor_pair hL R hR hW hIn hOut cfg hdom hsh dBase
    x₁ x₂ hv cs₁ cs₂ H (extend v) hok₁ hok₂
  exact ⟨d₁,d₂,hd₁,hd₂,claimParts_of_cursor hi,claimParts_of_cursor ho⟩

/-- Domain substitution preserves all public matrices and hiding hypotheses. -/
def reindexPcs {F K D E : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {S : PcsAHSpec} {kA kH : ℕ} (d : PcsAHData F K D S kA kH) (f : E → D) :
    PcsAHData F K E S kA kH where
  EA := d.EA
  ωA := d.ωA
  habA := d.habA
  hpA := d.hpA
  hEA := d.hEA
  EH := d.EH
  Z := d.Z
  hZadd := d.hZadd
  hZ := d.hZ
  ωH := d.ωH
  hsH := d.hsH
  habH := d.habH
  hpH := d.hpH
  hEH := d.hEH
  dA e := d.dA (f e)
  dH e := d.dH (f e)
  hdH e := d.hdH (f e)

theorem reindexPcs_view {F K D E : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    {S : PcsAHSpec} {kA kH : ℕ} (d : PcsAHData F K D S kA kH) (f : E → D) (e : E) (c : PcsAHCoins F S) :
    (reindexPcs d f).view e c = d.view (f e) c := rfl

/-- Fully typed idle data, used only for refused vectors or empty verdict
classes. No claim about a serving execution is made for this branch. -/
noncomputable def idleAH (R : ClassifyRunPublicP shieldS0) (verdict : ℕ) : NativeAH R verdict :=
  ⟨reindexPcs SolB1DAHData.fixtureInputData (fun _ => SolB1DAHData.fixtureInput),
    reindexPcs SolB1DAHData.fixtureOutputData (fun _ => SolB1DAHData.fixtureInput)⟩

/-- All fixed answer vectors and verdicts have endpoint A/H data. At a
serving vector with a nonempty verdict class the reference belongs to that
class; all other branches use typed idle data. No new caller premise. -/
noncomputable def nativeAH_family {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ) : NativeAH R verdict := by
  classical
  exact if ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v then
    if he : Nonempty (AdmissibleFor R verdict) then
      Eq.mp (congrArg (NativeAH R) (verdict_asAdm (Classical.choice he)))
        (nativeAH_of_serving hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 (asAdm (Classical.choice he)) cs v ha)
    else idleAH R verdict
  else idleAH R verdict

/-- Refused vectors expose only idle endpoint data; build's corresponding
receipt equality is supplied by the already proved refusal theorem. -/
theorem nativeAH_family_refused {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R))
    (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ)
    (ha : ¬ jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) :
    nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0 cs v verdict = idleAH R verdict := by
  classical
  simp only [nativeAH_family, dite_eq_right ha]

/-- Total endpoint A/H family with only public premises and fixed256 counts.
The empty-run case needs no reference input or reference coin premise. -/
noncomputable def nativeAH_total {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (hV : R.inp.V = 131072) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (v : Fin Schedule.jZKShape.pts → Dig) (verdict : ℕ) : NativeAH R verdict := by
  classical
  exact if hx0 : Nonempty (JAdmInput R) then
    nativeAH_family hL R hR hW hIn hOut hV cfg hdom hsh dBase hx0
      (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) v verdict
  else idleAH R verdict

/-- The normalization fixture uses the actual deployed header and an
existing nonempty admitted domain, without claiming a serving full run. -/
@[irreducible] def fixtureCfg := DeployedV2Inst.jDeployedConfigS AdmTokSJ.admRunS

theorem fixture_dom : (startMsg fixtureCfg.domain).length ≤ 2 ^ 20 := by
  unfold fixtureCfg
  rw [(DeployedV2Inst.jDeployedConfigS_dom AdmTokSJ.admRunS).2.2]
  decide

theorem fixture_header_shape :
    48 + abLabShape.length + (fixtureCfg.hw fixtureCfg.hdr).shape.length ≤ 2 ^ 20 := by
  unfold fixtureCfg
  decide +kernel

noncomputable def fixtureHeader (H : QB (2 ^ 20) → Dig) (v : ℕ → Dig) (verdict : ℕ) : Tr :=
  (jHdrFixedProg (2 ^ 20) (by decide) fixtureCfg.domain (fixtureCfg.hw fixtureCfg.hdr)
    fixture_dom fixture_header_shape zeroDig verdict).res H v jHdrBase

theorem fixture_header (H : QB (2 ^ 20) → Dig) (v : ℕ → Dig) (verdict : ℕ) :
    (fixtureHeader H v verdict).counter = 0 ∧ (fixtureHeader H v verdict).key = JTrTag.stage.key :=
  header_meta (by decide) fixtureCfg fixture_dom fixture_header_shape zeroDig verdict H v

theorem fixture_counter_refuses (H : QB (2 ^ 20) → Dig) (v : ℕ → Dig) (verdict : ℕ) :
    (fixtureHeader H v verdict).counter ≠ 1 := by
  rw [(fixture_header H v verdict).1]
  decide

theorem fixture_adm : verdictOf (asAdm SolB1DAHData.fixtureInput) = 0 :=
  verdict_asAdm SolB1DAHData.fixtureInput

theorem fixture_idle_hsum :
    (∑ col, ∑ j, (idleAH AdmTokSJ.admRunS 0).input.ωH.sD j *
      algebraMap GF shdP_K ((idleAH AdmTokSJ.admRunS 0).input.dH SolB1DAHData.fixtureInput j col) = 0) ∧
    (∑ col, ∑ j, (idleAH AdmTokSJ.admRunS 0).output.ωH.sD j *
      algebraMap GF shdP_K ((idleAH AdmTokSJ.admRunS 0).output.dH SolB1DAHData.fixtureInput j col) = 0) :=
  ⟨(idleAH AdmTokSJ.admRunS 0).input.hdH SolB1DAHData.fixtureInput,
    (idleAH AdmTokSJ.admRunS 0).output.hdH SolB1DAHData.fixtureInput⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧
    (startMsg fixtureCfg.domain).length ≤ 2 ^ 20 ∧
    48 + abLabShape.length + (fixtureCfg.hw fixtureCfg.hdr).shape.length ≤ 2 ^ 20
  honestAccepts _ := verdictOf (asAdm SolB1DAHData.fixtureInput) = 0 ∧
    (∀ H v verdict, (fixtureHeader H v verdict).counter = 0 ∧
      (fixtureHeader H v verdict).key = JTrTag.stage.key) ∧
    (∀ H v verdict, (fixtureHeader H v verdict).counter ≠ 1) ∧
    (∑ col, ∑ j, (idleAH AdmTokSJ.admRunS 0).input.ωH.sD j *
      algebraMap GF shdP_K ((idleAH AdmTokSJ.admRunS 0).input.dH SolB1DAHData.fixtureInput j col) = 0) ∧
    (∑ col, ∑ j, (idleAH AdmTokSJ.admRunS 0).output.ωH.sD j *
      algebraMap GF shdP_K ((idleAH AdmTokSJ.admRunS 0).output.dH SolB1DAHData.fixtureInput j col) = 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨AdmTokSJ.admTokS_admissible, fixture_dom, fixture_header_shape⟩,
    fixture_adm, fixture_header, fixture_counter_refuses, fixture_idle_hsum⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts
