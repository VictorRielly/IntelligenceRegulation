/-
Accepted fixed-answer whole runs expose the actual three-stage programs
at their deployed static cuts, preserving the complete public receipt.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DOpenProg
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J (blocks)
open ZK60.ProtocolClassify (ClsStmt abLabShape StgSame)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ProverTower (Committed)
open ProverCommit (OracleData)
open NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
  (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (commitTableFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (commitTableFixedProg_res)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg jHdrFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (commitTowerTreeFixedProg_ptLen)
open private res_andThen3_eq_of commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

abbrev StageValue := WireRun.RunState Committed × Frame × Dig
abbrev ChainValue := WireRun.RunState Committed × List Frame × Dig

/-- Original stage programs only; no acceptance fields. -/
structure TailOps (L : ℕ) where
  input : PProg (QB L) Dig JStageOut
  block : Bool → WireRun.RunState Committed → Dig → PProg (QB L) Dig JBlkChainOut
  output : Bool → WireRun.RunState Committed → Dig → PProg (QB L) Dig JStageOut

structure TailCuts where
  input : JStageOut
  block : JBlkChainOut
  output : JStageOut

def blockAfter {L : ℕ} (p : TailOps L) (st : WireRun.RunState Committed) (ri : JStageOut) :
    PProg (QB L) Dig JBlkChainOut :=
  match ri.1 with
  | some (st1, _, tag1) => p.block true st1 tag1
  | none => p.block false { st with transcript := ri.2 } zeroDig

def outputAfter {L : ℕ} (p : TailOps L) (st : WireRun.RunState Committed)
    (ri : JStageOut) (rb : JBlkChainOut) : PProg (QB L) Dig JStageOut :=
  match ri.1, rb.1 with
  | some _, some (st1, _, tag1) => p.output true st1 tag1
  | _, _ => p.output false { st with transcript := rb.2 } zeroDig

def tailCuts {L : ℕ} (p : TailOps L) (st : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig) (base nI nB : ℕ) : TailCuts :=
  let ri := p.input.res H v base
  let rb := (blockAfter p st ri).res H v (base + nI)
  let ro := (outputAfter p st ri rb).res H v (base + nI + nB)
  ⟨ri, rb, ro⟩

def tailReceipt (c : TailCuts) : Except Unit JFrames :=
  match c.input.1, c.block.1, c.output.1 with
  | some (_, fi, _), some (_, fb, _), some (_, fo, _) => .ok (fi :: (fb ++ [fo]))
  | _, _, _ => .error ()

def tailForm {Hdr : Type} {L : ℕ} (p : TailOps L) (hdr : Hdr) (root : Dig)
    (verdict : ℕ) (st : WireRun.RunState Committed) :=
  jRunTailProgOf L p.input p.block p.output hdr root verdict st

theorem tail_res {Hdr : Type} {L : ℕ} (p : TailOps L) (hdr : Hdr) (root : Dig)
    (verdict : ℕ) (st : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig)
    (base nI nB nO : ℕ) (hI : p.input.PtLen nI)
    (hB : ∀ act s tag, (p.block act s tag).PtLen nB)
    (hO : ∀ act s tag, (p.output act s tag).PtLen nO) :
    (tailForm p hdr root verdict st).res H v base =
      (some ⟨hdr, root, verdict⟩, tailReceipt (tailCuts p st H v base nI nB)) := by
  have hb : ∀ ri, (blockAfter p st ri).PtLen nB := by
    intro ri
    unfold blockAfter
    cases ri.1 <;> exact hB _ _ _
  have ho : ∀ ri rb, (outputAfter p st ri rb).PtLen nO := by
    intro ri rb
    unfold outputAfter
    cases ri.1 <;> cases rb.1 <;> exact hO _ _ _
  change (p.input.andThen fun ri => (blockAfter p st ri).andThen fun rb =>
    (outputAfter p st ri rb).andThen fun ro =>
      .ret (some (⟨hdr, root, verdict⟩ : ClsStmt Hdr), tailReceipt ⟨ri, rb, ro⟩)).res H v base = _
  rw [PProg.res_andThen H v p.input _ nI base hI]
  rw [PProg.res_andThen H v _ _ nB (base + nI) (hb _)]
  rw [PProg.res_andThen H v _ _ nO (base + nI + nB) (ho _ _)]
  rfl

/-- Successful full receipts force all three original programs to succeed
on their active branch, with exact accepted frames. -/
theorem tail_success {Hdr : Type} {L : ℕ} (p : TailOps L) (hdr : Hdr) (root : Dig)
    (verdict : ℕ) (st : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig)
    (base nI nB nO : ℕ) (hI : p.input.PtLen nI)
    (hB : ∀ act s tag, (p.block act s tag).PtLen nB)
    (hO : ∀ act s tag, (p.output act s tag).PtLen nO)
    (hok : ((tailForm p hdr root verdict st).res H v base).2.isOk = true) :
    ∃ i : StageValue, ∃ b : ChainValue, ∃ o : StageValue,
      (p.input.res H v base).1 = some i ∧
      ((p.block true i.1 i.2.2).res H v (base + nI)).1 = some b ∧
      ((p.output true b.1 b.2.2).res H v (base + nI + nB)).1 = some o ∧
      (tailForm p hdr root verdict st).res H v base =
        (some ⟨hdr, root, verdict⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) := by
  have hr := tail_res p hdr root verdict st H v base nI nB nO hI hB hO
  rw [hr] at hok
  let c := tailCuts p st H v base nI nB
  change (tailReceipt c).isOk = true at hok
  obtain ⟨i, b, o, hi, hb, ho⟩ : ∃ i b o,
      c.input.1 = some i ∧ c.block.1 = some b ∧ c.output.1 = some o := by
    cases hi : c.input.1 with
    | none => simp only [tailReceipt, hi, Except.isOk] at hok; cases hok
    | some i =>
      cases hb : c.block.1 with
      | none => simp only [tailReceipt, hi, hb, Except.isOk] at hok; cases hok
      | some b =>
        cases ho : c.output.1 with
        | none => simp only [tailReceipt, hi, hb, ho, Except.isOk] at hok; cases hok
        | some o => exact ⟨i, b, o, rfl, rfl, rfl⟩
  have hbe : c.block = (p.block true i.1 i.2.2).res H v (base + nI) := by
    change (blockAfter p st c.input).res H v (base + nI) = _
    unfold blockAfter
    rw [hi]
  have hoe : c.output = (p.output true b.1 b.2.2).res H v (base + nI + nB) := by
    change (outputAfter p st c.input c.block).res H v (base + nI + nB) = _
    unfold outputAfter
    rw [hi, hb]
  refine ⟨i, b, o, hi, (congrArg Prod.fst hbe).symm.trans hb,
    (congrArg Prod.fst hoe).symm.trans ho, ?_⟩
  rw [hr]
  change (some (⟨hdr, root, verdict⟩ : ClsStmt Hdr), tailReceipt c) = _
  unfold tailReceipt
  rw [hi, hb, ho]

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

noncomputable def actualTailOps {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (treeTok : MerkleLevels 11) (st : WireRun.RunState Committed) : TailOps L where
  input := jIncFixedProg L hL cs C s treeTok true st
  block := jBlkChainFixedProg L hL cs C bad s 0 blocks (by decide)
  output := jOutcFixedProg L hL cs C s

/-- No stage-length premise is required at this actual tail boundary. -/
theorem actual_tail_success {Hdr : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hIn : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hBlk : ∀ k : Fin blocks, StgSame (C.middle k) ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cBlkP)
    (hOut : StgSame C.output.bp ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cCfg.output.bp)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (hdr : Hdr) (verdict : ℕ) (treeTok : MerkleLevels 11) (st : WireRun.RunState Committed)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunTailProg L hL cs C bad s hdr verdict treeTok st).res H v jInBase).2.isOk = true) :
    ∃ i : StageValue, ∃ b : ChainValue, ∃ o : StageValue,
      ((jIncFixedProg L hL cs C s treeTok true st).res H v jInBase).1 = some i ∧
      ((jBlkChainFixedProg L hL cs C bad s 0 blocks (by decide) true i.1 i.2.2).res H v jBlkBase).1 = some b ∧
      ((jOutcFixedProg L hL cs C s true b.1 b.2.2).res H v jOutBase).1 = some o ∧
      (jRunTailProg L hL cs C bad s hdr verdict treeTok st).res H v jInBase =
        (some ⟨hdr, treeTok.getRoot, verdict⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) := by
  have hi := (jIncSliceSpecJ hL (fun _ => ∅) cs C hIn s treeTok true st
    1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide)).hptLen
  exact tail_success (actualTailOps hL cs C bad s treeTok st) hdr treeTok.getRoot verdict st H v
    jInBase jIncLen (jBlkLen * blocks) jOutcLen hi
    (fun act st tag => (jBlkChainFixedProg_ptLen_resIndepH hL cs C hBlk bad s 0 blocks (by decide) act st tag).1)
    (fun act st tag => (jOutcFixedProg_ptLen_resIndepH hL cs C hOut s act st tag).1) hok

/-- Actual prefix values at the three cuts before IN-C. -/
structure HeadCuts where
  token : MerkleLevels 11
  header : Tr
  source : OracleData

noncomputable def headAt {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (verdict : ℕ)
    (H : QB L → Dig) (v : ℕ → Dig) : HeadCuts :=
  let tok := levelsOfV v 11 0
  ⟨tok, (jHdrFixedProg L hL cfg.domain (cfg.hw cfg.hdr) hdom hsh tok.getRoot verdict).res H v jHdrBase,
    (commitTowerTreeFixedProg L hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt).res H v jSrcBase⟩

attribute [local irreducible] jRunTailProg jHdrFixedProg commitTowerTreeFixedProg

/-- Exact fixed-answer prefix elimination in the ACTUAL global program. -/
theorem run_tail {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) :
    let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    (jRunFixedProg L hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H v 0 =
      (jRunTailProg L hL cs (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x)))
        (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr (verdictOf x) h.token
        (mkStartState s h.header h.source)).res H v jInBase := by
  intro s h
  dsimp only [h, headAt]
  unfold jRunFixedProg
  exact res_andThen3_eq_of H v 0 jTeLen 7 jSrcLen jHdrBase jSrcBase jInBase rfl rfl rfl
    (commitTableFixedProg L hL cs (.inl .te) s.token)
    (fun tt => jHdrFixedProg L hL cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x))
    (fun _ _ => commitTowerTreeFixedProg L hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords
      ⟨(s.prepared.filled s.unusedJoint).map Fp2.fromBase, s.joint.sourcePads.map Fp2.fromBase, s.joint.sourceU⟩
      s.joint.sourceSalt)
    (fun tt t0 od => jRunTailProg L hL cs (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x)))
      (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr (verdictOf x) tt (mkStartState s t0 od))
    (commitTableFixedProg_ptLen L hL cs (.inl .te) s.token)
    (fun tt => jHdrFixedProg_ptLen hL cfg.domain (cfg.hw cfg.hdr) hdom hsh tt.getRoot (verdictOf x))
    (fun _ _ => commitTowerTreeFixedProg_ptLen L hL cs (.inr .jointSrc) OutWire.shield3bOutJointGeo.src
      OutWire.shield3bOutJointGeo.src.maskWords _ s.joint.sourceSalt)
    (commitTableFixedProg_res L hL cs (.inl .te) s.token H v 0).symm rfl rfl

/-- Whole-run acceptance supplies the exact actual stages and frame bytes.
Every prefix value is extracted, rather than assumed correct. -/
theorem run_success {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig)
    (hok : ((jRunFixedProg L hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H v 0).2.isOk = true) :
    let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    let st := mkStartState s h.header h.source
    ∃ i : StageValue, ∃ b : ChainValue, ∃ o : StageValue,
      ((jIncFixedProg L hL cs C s h.token true st).res H v jInBase).1 = some i ∧
      ((jBlkChainFixedProg L hL cs C (shieldBad (dInstStatic cfg (verdictOf x))) s
        0 blocks (by decide) true i.1 i.2.2).res H v jBlkBase).1 = some b ∧
      ((jOutcFixedProg L hL cs C s true b.1 b.2.2).res H v jOutBase).1 = some o ∧
      (jRunFixedProg L hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H v 0 =
        (some ⟨cfg.hdr, h.token.getRoot, verdictOf x⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) := by
  intro s h C st
  have hr := run_tail hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs H v
  change (jRunFixedProg L hL R hR hWeights hIn hOut cfg hdom hsh dBase x cs).res H v 0 =
    (jRunTailProg L hL cs C (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr (verdictOf x)
      h.token st).res H v jInBase at hr
  have ht : ((jRunTailProg L hL cs C (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr
      (verdictOf x) h.token st).res H v jInBase).2.isOk = true := by
    rw [← hr]
    exact hok
  obtain ⟨i, b, o, hi, hb, ho, he⟩ := actual_tail_success hL cs C
    (shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x)))
    (shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x)))
    (shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x)))
    (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr (verdictOf x) h.token st H v ht
  exact ⟨i, b, o, hi, hb, ho, hr.trans he⟩

/-- A concrete owner payload for the composition fixture. It carries no
production acceptance claim. -/
def fixturePrepared : PreparedPairSource :=
  ⟨List.replicate (ZK60.J.planes * ZK60.J.width) Fp.zero,
    List.replicate ZK60.J.sites (Fp.zero, Fp.zero), by simp, by simp⟩

def fixtureSource : Committed :=
  ⟨⟨[], [], []⟩, ⟨OutWire.shield3bOutJointGeo.src, zeroDig, [], fun _ => zeroDig, []⟩⟩

def fixtureState : WireRun.RunState Committed :=
  Bookends.freshJState zeroDig ⟨zeroDig, 0, none⟩
    ⟨fixtureSource, zeroDig, fixturePrepared, fun _ => Fp.zero⟩

def fixtureQ (b : UInt8) : QB 1 := ⟨none, ⟨[b], by simp⟩⟩

/-- All three stages consume one fixed point, including inactive stages. -/
def fixtureOps (acceptI : Bool) : TailOps 1 where
  input := .pt (fixtureQ 0) fun d =>
    let t : Tr := ⟨d, 7, none⟩
    .ret (if acceptI then some ({ fixtureState with transcript := t }, [1], d) else none, t)
  block active st _ := .pt (fixtureQ 1) fun d =>
    let t : Tr := ⟨d, 9, none⟩
    .ret (if active then some ({ st with transcript := t }, [[2]], d) else none, t)
  output active st _ := .pt (fixtureQ 2) fun d =>
    let t : Tr := ⟨d, 11, none⟩
    .ret (if active then some ({ st with transcript := t }, [3], d) else none, t)

theorem fixture_lengths (acceptI : Bool) :
    (fixtureOps acceptI).input.PtLen 1 ∧
    (∀ active st tag, ((fixtureOps acceptI).block active st tag).PtLen 1) ∧
    (∀ active st tag, ((fixtureOps acceptI).output active st tag).PtLen 1) :=
  ⟨⟨0, rfl, fun _ => rfl⟩, fun _ _ _ => ⟨0, rfl, fun _ => rfl⟩,
    fun _ _ _ => ⟨0, rfl, fun _ => rfl⟩⟩

theorem fixture_fixed_length (acceptI : Bool) :
    (tailForm (fixtureOps acceptI) (42 : ℕ) zeroDig 9 fixtureState).PtLen 3 := by
  cases acceptI <;>
    exact ⟨2, rfl, fun _ => ⟨1, rfl, fun _ => ⟨0, rfl, fun _ => rfl⟩⟩⟩

theorem fixture_accepts (H : QB 1 → Dig) (v : ℕ → Dig) (base : ℕ) :
    (tailForm (fixtureOps true) (42 : ℕ) zeroDig 9 fixtureState).res H v base =
      (some ⟨42, zeroDig, 9⟩, .ok [[1], [2], [3]]) := rfl

/-- Refusal preserves the statement and consumes the remaining stages. -/
theorem fixture_refuses (H : QB 1 → Dig) (v : ℕ → Dig) (base : ℕ) :
    (tailForm (fixtureOps false) (42 : ℕ) zeroDig 9 fixtureState).res H v base =
      (some ⟨42, zeroDig, 9⟩, .error ()) := rfl

theorem fixture_refusal_tail (H : QB 1 → Dig) (v : ℕ → Dig) (base : ℕ) :
    (tailCuts (fixtureOps false) fixtureState H v base 1 1).output =
      (none, ⟨v (base + 1 + 1), 11, none⟩) := rfl

/-- The success extractor is instantiated on the concrete composition. -/
theorem fixture_extracts (H : QB 1 → Dig) (v : ℕ → Dig) (base : ℕ) :
    ∃ i : StageValue, ∃ b : ChainValue, ∃ o : StageValue,
      ((fixtureOps true).input.res H v base).1 = some i ∧
      (((fixtureOps true).block true i.1 i.2.2).res H v (base + 1)).1 = some b ∧
      (((fixtureOps true).output true b.1 b.2.2).res H v (base + 1 + 1)).1 = some o ∧
      (tailForm (fixtureOps true) (42 : ℕ) zeroDig 9 fixtureState).res H v base =
        (some ⟨42, zeroDig, 9⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) := by
  apply tail_success (fixtureOps true) (42 : ℕ) zeroDig 9 fixtureState H v base 1 1 1
    (fixture_lengths true).1 (fixture_lengths true).2.1 (fixture_lengths true).2.2
  rw [fixture_accepts]
  rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises acceptI := acceptI = true ∧
    (tailForm (fixtureOps acceptI) (42 : ℕ) zeroDig 9 fixtureState).PtLen 3
  honestAccepts acceptI :=
    (∀ H v base, (tailForm (fixtureOps acceptI) (42 : ℕ) zeroDig 9 fixtureState).res H v base =
      (some ⟨42, zeroDig, 9⟩, .ok [[1], [2], [3]])) ∧
    (∀ H v base, (tailForm (fixtureOps false) (42 : ℕ) zeroDig 9 fixtureState).res H v base =
      (some ⟨42, zeroDig, 9⟩, .error ())) ∧
    (∀ H v base, (tailCuts (fixtureOps false) fixtureState H v base 1 1).output =
      (none, ⟨v (base + 1 + 1), 11, none⟩))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, fixture_fixed_length true⟩, fixture_accepts, fixture_refuses, fixture_refusal_tail⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts false := by
  intro h
  have he := h.1 (fun _ => zeroDig) (fun _ => zeroDig) 0
  rw [fixture_refuses] at he
  cases he

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts
