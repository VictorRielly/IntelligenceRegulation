/-
Public frame context preserved by the original accepted stage executions.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DViewProofs

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.ProtocolClassify
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ProverCommit (OracleData)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotsFixedProg encodeInJPure encodeBlockJPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (mkStartState)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open private jIncFixedProgGen_res_eq jBlkFixedProgGen_res_eq jBlkEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep


/-- Both immutable digests encoded by the original stage writers. -/
def frameContext (st : WireRun.RunState Committed) : Dig × Dig :=
  (st.binding,st.owner.sourceSeal.root)

/-- A context predicate on an actual entered state, without private source data. -/
def contextAt (ctx : Dig × Dig) (st : WireRun.RunState Committed) : Prop := frameContext st = ctx

theorem input_assemble_context (C : NativeConfig) (before : WireRun.RunState Committed) (tb : Tr)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (mah : Option OwnedEndpoints.Opened) (tok : Option Block.OpeningZk) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jIncAssemble C before tb ws et head (some (sps,cur)) mah tok tr).1 = some p) :
    frameContext p.1 = frameContext before ∧ p.2.2 = et := by
  unfold jIncAssemble at h
  cases mah with
  | none => cases h
  | some opened =>
    cases tok with
    | none => cases h
    | some close =>
      dsimp only at h
      split_ifs at h
      · cases he : encodeInJPure (InWire.jInStageGeom C.input) ⟨none,opened.core head sps,[close]⟩
          before.owner.sourceSeal.root before.binding ws et with
        | error e => rw [he] at h; cases h
        | ok f => rw [he] at h; cases Option.some.inj h; exact ⟨rfl,rfl⟩

/-- Original block assembly preserves both immutable framing digests and its ending tag. -/
theorem block_assemble_context (C : NativeConfig) (k : Fin blocks) (active : Bool)
    (before : WireRun.RunState Committed) (ws et ar hr mr : Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tow : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jBlkAssemble C k active before ws et ar hr mr (some (sps,cur)) mo tow tr).1 = some p) :
    frameContext p.1 = frameContext before ∧ p.2.2 = et := by
  unfold jBlkAssemble at h
  dsimp only at h
  split_ifs at h
  · cases he : encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et with
    | error e => rw [he] at h; cases h
    | ok f => rw [he] at h; cases Option.some.inj h; exact ⟨rfl,rfl⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem input_stage_context {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p) :
    frameContext p.1 = frameContext before := by
  obtain ⟨c,hp,sps,o,te,hs,_,_⟩ := inc_stage_witnesses hL cs C hStg s tok active before H u base (by rw [h]; rfl)
  let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.token.1 e.token.2).1 = some p at h
  rw [hs] at h
  have ho := input_assemble_context C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps e.cur e.mah.1 e.token.1 e.token.2 p h
  exact ho.1

theorem block_gen_context {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    frameContext p.1 = frameContext before := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM
    tidH hdM C bad hStg s k active before ws H u base _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
  generalize hrB : (jBlkBodyProg L hL C s k before act rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = rBdy at h
  rw [jBlkEndProg_res_eq hL cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  rcases rBdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at h
    cases h
  · have ho := block_assemble_context C k _ before ws _ _ _ _ sps cur mo _ _ p h
    exact ho.1

/-- The ACTUAL original block family preserves binding and sealed root
without any source or reader equality premise. -/
theorem block_stage_context {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProg L hL cs C bad s k active before ws).res H u base).1 = some p) :
    frameContext p.1 = frameContext before := by
  exact block_gen_context hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) rfl
    C bad hStg s k active before ws H u base p h

theorem block_chain_context {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (ctx : Dig × Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (base : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      contextAt ctx before →
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u base).1 = some p →
      contextAt ctx p.1 ∧
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m →
        ∃ (act : Bool) (bf : WireRun.RunState Committed) (prev : Dig) (q : WireRun.RunState Committed × Frame × Dig),
          contextAt ctx bf ∧
          ((jBlkFixedProg L hL cs C bad s k act bf prev).res H u (base + jBlkLen * (k.val - start))).1 = some q ∧
          p.2.1[k.val - start]? = some q.2.1 := by
  induction m with
  | zero =>
    intro start hb active before ws base p hsrc h
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      refine ⟨hsrc,?_⟩
      intro k hlo hhi
      omega
  | succ m ih =>
    intro start hb active before ws base p hsrc h
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen base
      (B1StageRunIn.jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize hr : (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res H u base = r at h
    rcases r with ⟨_ | ⟨st',f,e⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' e).res H u
        (base + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,e''⟩,t'⟩
      · cases h
      · have hf : p.2.1 = f :: fs :=
          (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.2.1) (Option.some.inj h)).symm
        have hctx := block_stage_context hL cs C bad hStg s ⟨start,by omega⟩ active before ws H u base
          (st',f,e) (by rw [hr])
        have hcur : contextAt ctx st' := hctx.trans hsrc
        obtain ⟨hlast,hvisit⟩ := ih (start + 1) (by omega) true st' e (base + jBlkLen) (st'',fs,e'') hcur (by rw [hrest])
        refine ⟨?_,?_⟩
        · have hs : p.1 = st'' :=
            (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.1) (Option.some.inj h)).symm
          rw [hs]
          exact hlast
        · intro k hlo hhi
          by_cases hk0 : k.val = start
          · have hk : k = ⟨start,by omega⟩ := Fin.ext hk0
            refine ⟨active,before,ws,(st',f,e),hsrc,?_,?_⟩
            · rw [hk0,Nat.sub_self,Nat.mul_zero,Nat.add_zero,hk,hr]
            · rw [hf,hk0,Nat.sub_self]
              rfl
          · obtain ⟨act,bf,prev,q,hbf,hq,hframe⟩ := hvisit k (by omega) (by omega)
            refine ⟨act,bf,prev,q,hbf,?_,?_⟩
            · rw [show base + jBlkLen * (k.val - start) = base + jBlkLen + jBlkLen * (k.val - (start + 1)) by
                rw [show k.val - start = (k.val - (start + 1)) + 1 by omega,Nat.mul_succ]; omega]
              exact hq
            · rw [hf,show k.val - start = (k.val - (start + 1)) + 1 by omega]
              exact hframe

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jHdrBase jSrcBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (jHdrFixedProg_res commitTowerTreeFixedProg_res posTagKeyed_res)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt (jointTowerLen)
open ZK60.HonestShield (posTagKeyed_ptLen)
open private jBindOpsFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- The complete immutable frame context is a function of fixed answers only. -/
def publicContext (u : ℕ → Dig) : Dig × Dig :=
  (u (jHdrBase + 6),(levelsOfV u (jTreeDepth (.inr .jointSrc)) jSrcBase).getRoot)

/-- The original fresh-state constructor preserves these two explicit fields. -/
theorem start_frame_context (s : NativeSample) (t : Tr) (od : OracleData) :
    frameContext (mkStartState s t od) = (t.state,od.root) := rfl

/-- The ACTUAL fresh state has exactly this public context at every input and coin. -/
theorem head_public_context {Hdr PB Theta : Type} {L : ℕ} (hL : 2^20 ≤ L)
    {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (vd : ℕ)
    (H : QB L → Dig) (u : ℕ → Dig) :
    let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s vd H u
    frameContext (mkStartState s h.header h.source) = publicContext u := by
  intro h
  rw [start_frame_context]
  dsimp only [h,SolB1DRunCuts.headAt]
  rw [jHdrFixedProg_res,commitTowerTreeFixedProg_res]
  rfl

/-- The input frame's initial position tag uses its two actual public draws. -/
theorem input_bind_start {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((jIncBindProg L hL C before).res H u base).1 = posTagOfVJ u base := by
  unfold jIncBindProg
  rw [PProg.res_andThen H u _ _ 2 base (posTagKeyed_ptLen L (by omega) B1SliceCore.JTrTag.stage.key before.transcript)]
  rw [PProg.res_andThen H u _ _ 2 (base + 2) (jBindOpsFixedProg_ptLen L hL before.transcript _ _)]
  rw [B1PackRes.posTagKeyed_res]
  rfl

/-- The SAME original input end-cut tag is entirely answer-derived. -/
theorem input_end_tag {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig) (s : NativeSample)
    (before : WireRun.RunState Committed) (tok : MerkleLevels 11) (a h : MerkleLevels 14)
    (m : MerkleLevels 12) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (incEndAt hL C s before tok a h m ch head slots tr H u base).tag = posTagOfVJ u (base + 411) := by
  change (ZK60.HonestShield.posTagKeyed L (by omega) B1SliceCore.JTrTag.stage.key _).res H u (base + 338 + 73) = _
  rw [B1PackRes.posTagKeyed_res]

/-- The SAME original output end-cut tag is entirely answer-derived. -/
theorem output_end_tag {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (s : NativeSample) (before : WireRun.RunState Committed)
    (a h : MerkleLevels 14) (m : MerkleLevels 12) (ch : List Fp2) (head : EndpointSlotHead)
    (slots : Option (List SlotProof × SlotCursor)) (tr : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (outEndAt hL cs C s before a h m ch head slots tr H u base).tag =
      posTagOfVJ u (base + 389 + jointTowerLen) := by
  change (ZK60.HonestShield.posTagKeyed L (by omega) B1SliceCore.JTrTag.stage.key _).res H u (base + 389 + jointTowerLen) = _
  rw [B1PackRes.posTagKeyed_res]

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf jInBase jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk)

/-- ACTUAL original whole-stage success derives public binding and sealed
root at IN's output, OUT's input and EVERY entered block, preserving the
SAME original emitted frame and position. No caller state invariant. -/
theorem stages_public_context {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    contextAt (publicContext u) d.input.1 ∧ contextAt (publicContext u) d.block.1 ∧
      ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
        (q : WireRun.RunState Committed × Frame × Dig),
        contextAt (publicContext u) before ∧
        ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
          H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1 := by
  intro s C
  let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
  have hstart := head_public_context hL cfg hdom hsh cs s (verdictOf x) H u
  have hi0 := input_stage_context hL cs C
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x))) s h.token true
    (mkStartState s h.header h.source) H u jInBase d.input hd.1
  have hi : contextAt (publicContext u) d.input.1 := hi0.trans hstart
  have hc := block_chain_context hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x)))
    (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x))) s H u (publicContext u) blocks
    0 (by decide) true d.input.1 d.input.2.2 jBlkBase d.block hi hd.2.1
  refine ⟨hi,hc.1,?_⟩
  intro k
  obtain ⟨act,before,ws,q,hbf,hq,hframe⟩ := hc.2 k (Nat.zero_le _) k.isLt
  exact ⟨act,before,ws,q,hbf,by simpa only [Nat.sub_zero] using hq,by simpa only [Nat.sub_zero] using hframe⟩

open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jOutBase)
open ZK60.B6b (ChainAt)
open ZK60.Circuit (GF)

open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (commitTableFixedProg_res)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues (input_prefix_trees output_prefix_trees)
open private input_slots_res output_slots_res from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

/-- The roots actually read by the original endpoint core encoder, in A/H/M order. -/
def headRoots (head : EndpointSlotHead) : Dig × Dig × Dig := (head.a,head.h,head.m)

/-- Public IN roots, using the original table-tree starts. -/
def inputRoots (u : ℕ → Dig) (base : ℕ) : Dig × Dig × Dig :=
  ((levelsOfV u 14 (base + 4)).getRoot,
    (levelsOfV u 14 (base + 4 + inputAMLen)).getRoot,
    (levelsOfV u 12 (base + 4 + treePtLen (.inl .inA))).getRoot)

/-- Public OUT roots, using the original table-tree starts. -/
def outputRoots (u : ℕ → Dig) (base : ℕ) : Dig × Dig × Dig :=
  ((levelsOfV u 14 base).getRoot,
    (levelsOfV u 14 (base + outputAMLen)).getRoot,
    (levelsOfV u 12 (base + treePtLen (.inl .outA))).getRoot)

attribute [local irreducible] jIncSlotsProg jOutcSlotsProg

/-- The original IN slot writer returns the same supplied A/M roots and public H root. -/
theorem input_slots_roots {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    headRoots ((jIncSlotsProg L hL cs (.inl .inH) C s before active ar mr ch t).res H u base).2.1 =
      (ar,(levelsOfV u 14 base).getRoot,mr) := by
  have he := congrArg (fun q : SlotsResult => headRoots q.2.1) (input_slots_res hL (.inl .inH) C hStg H u base cs s before active ar mr ch t)
  have ht : (ar,((B1StageOps.commitTableFixedProg L hL cs (.inl .inH) (s.input.h ch)).res H u base).getRoot,mr) =
      (ar,(levelsOfV u 14 base).getRoot,mr) := by rw [commitTableFixedProg_res]; rfl
  dsimp only [headRoots] at he
  exact he.trans ht

/-- The original OUT slot writer returns the same supplied A/M roots and public H root. -/
theorem output_slots_roots {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp QLTopB.cCfg.output.bp) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    headRoots ((jOutcSlotsProg L hL cs (.inl .outH) C s before active ar mr ch t).res H u base).2.1 =
      (ar,(levelsOfV u 14 base).getRoot,mr) := by
  have he := congrArg (fun q : SlotsResult => headRoots q.2.1) (output_slots_res hL (.inl .outH) H u base cs C hStg s before active ar mr ch t)
  have ht : (ar,((B1StageOps.commitTableFixedProg L hL cs (.inl .outH) (s.output.h ch)).res H u base).getRoot,mr) =
      (ar,(levelsOfV u 14 base).getRoot,mr) := by rw [commitTableFixedProg_res]; rfl
  dsimp only [headRoots] at he
  exact he.trans ht

/-- Every successful original IN prefix determines ALL encoder roots from fixed answers. -/
theorem input_prefix_roots {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H u base c) :
    headRoots c.slots.2.1 = inputRoots u base := by
  have hs := congrArg (fun q : SlotsResult => headRoots q.2.1) hp.2.2
  have hg := input_slots_roots hL C hStg cs s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub c.am.2.2.1))
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2 H u (base + 4 + inputAMLen)
  have hh := hs.trans hg
  have ht := input_prefix_trees hL cs C hStg s active before H u base c hp
  rw [ht.1,ht.2.1] at hh
  exact hh

/-- Every successful original OUT prefix determines ALL encoder roots from fixed answers. -/
theorem output_prefix_roots {L : ℕ} (hL : 2^20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp QLTopB.cCfg.output.bp) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C s active before H u base c) :
    headRoots c.slots.2.1 = outputRoots u base := by
  have hs := congrArg (fun q : SlotsResult => headRoots q.2.1) hp.2
  have hg := output_slots_roots hL C hStg cs s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad c.am.2.2.1)
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2 H u (base + outputAMLen)
  have hh := hs.trans hg
  have ht := output_prefix_trees hL cs C hStg s active before H u base c hp
  rw [ht.1,ht.2.1] at hh
  exact hh

/-- Original endpoint core bytes use these three roots and the supplied
complete proof list; transcript metadata is absent from this wire record. -/
def coreWithRoots (roots : Dig × Dig × Dig) (opened : OwnedEndpoints.Opened) (sps : List SlotProof) : Core :=
  ⟨roots.1,roots.2.1,roots.2.2,sps,opened.maskProof,opened.aProof,opened.hProof⟩

/-- One-sided normal form of the ORIGINAL core constructor. -/
theorem opened_core_roots (opened : OwnedEndpoints.Opened) (head : EndpointSlotHead) (sps : List SlotProof) :
    opened.core head sps = coreWithRoots (headRoots head) opened sps := rfl

/-- The original input encoder with every framing digest supplied by public answers. -/
@[irreducible] def encodePublicInput (C : NativeConfig) (u : ℕ → Dig)
    (opened : OwnedEndpoints.Opened) (tok : Block.OpeningZk) (sps : List SlotProof) : Except String Frame :=
  encodeInJPure (InWire.jInStageGeom C.input) ⟨none,coreWithRoots (inputRoots u B1RunProg.jInBase) opened sps,[tok]⟩
    (publicContext u).2 (publicContext u).1 (posTagOfVJ u B1RunProg.jInBase)
    (posTagOfVJ u (B1ShapeIndep.jInOpenBase + 411))

/-- One-sided normal form at an abstract native configuration. -/
theorem encodePublicInput_eq (C : NativeConfig) (u : ℕ → Dig)
    (opened : OwnedEndpoints.Opened) (tok : Block.OpeningZk) (sps : List SlotProof) :
    encodePublicInput C u opened tok sps =
      encodeInJPure (InWire.jInStageGeom C.input) ⟨none,coreWithRoots (inputRoots u B1RunProg.jInBase) opened sps,[tok]⟩
        (publicContext u).2 (publicContext u).1 (posTagOfVJ u B1RunProg.jInBase)
        (posTagOfVJ u (B1ShapeIndep.jInOpenBase + 411)) := by
  unfold encodePublicInput
  rfl

/-- Rewrite only abstract encoder fields before instantiating the actual sample. -/
theorem input_encode_public_of (C : NativeConfig) (u : ℕ → Dig)
    (before : WireRun.RunState Committed) (head : EndpointSlotHead) (opened : OwnedEndpoints.Opened)
    (tok : Block.OpeningZk) (sps : List SlotProof) (ws et : Dig) (frame : Frame)
    (hc : frameContext before = publicContext u) (hr : headRoots head = inputRoots u B1RunProg.jInBase)
    (hw : ws = posTagOfVJ u B1RunProg.jInBase)
    (ht : et = posTagOfVJ u (B1ShapeIndep.jInOpenBase + 411))
    (he : encodeInJPure (InWire.jInStageGeom C.input) ⟨none,opened.core head sps,[tok]⟩
      before.owner.sourceSeal.root before.binding ws et = .ok frame) :
    encodePublicInput C u opened tok sps = .ok frame := by
  have hb : before.binding = (publicContext u).1 := congrArg Prod.fst hc
  have hs : before.owner.sourceSeal.root = (publicContext u).2 := congrArg Prod.snd hc
  have hcore := (opened_core_roots opened head sps).trans (congrArg (fun rs => coreWithRoots rs opened sps) hr)
  rw [hcore,hs,hb,hw,ht] at he
  rw [encodePublicInput_eq]
  exact he

attribute [local irreducible] SolB1DRunCuts.headAt mkStartState

open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins inputViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig)


variable (vd : ℕ) (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd)

include ha in
/-- The SAME accepted input frame uses its PURE retained proof list, all
three PUBLIC roots, binding, source root and both PUBLIC position tags.
Only original opening/token payloads remain to substitute. -/
theorem input_frame_public (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    ∃ sps : List SlotProof,
      sps = List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
        ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩))) ∧
      encodePublicInput (incCfg cfg vd) u e.inOpen e.token sps = .ok e.stages.input.2.1 := by
  intro u
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let hd := SolB1DRunCuts.headAt hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
  let st := mkStartState s hd.header hd.source
  let ei := incEndAt hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
    e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
  obtain ⟨sps,_,hvalue,hencode,_⟩ := SolB1DViewProofs.accepted_input_retained_proofs
    B hdom hsh hx0 hPins W v vd ha y cs e he
  have hp := he.2.1
  rw [verdict_asAdm y] at hp
  have hroots := input_prefix_roots hL C (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd))
    cs s true st (fun _ => zeroDig) u jInBase e.input hp
  have hc := head_public_context hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
  have hws := (congrArg Prod.fst hp.1).trans (input_bind_start hL C st (fun _ => zeroDig) u jInBase)
  have htag := input_end_tag hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
    e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
  refine ⟨sps,hvalue,?_⟩
  exact input_encode_public_of C u st e.input.slots.2.1 e.inOpen e.token sps e.input.bind.1 ei.tag
    e.stages.input.2.1 hc hroots hws htag hencode

/-- Each original generic block stage ends at its exact public position tag. -/
theorem block_gen_tag {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    p.2.2 = posTagOfVJ u (base + jBlkLenGen tidA tidM tidH k - 2) := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM
    tidH hdM C bad hStg s k active before ws H u base _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
  generalize hrB : (jBlkBodyProg L hL C s k before act rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = rBdy at h
  rw [jBlkEndProg_res_eq hL cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  rcases rBdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at h
    cases h
  · have ho := block_assemble_context C k _ before ws _ _ _ _ sps cur mo _ _ p h
    have ht := ho.2
    rw [B1PackRes.posTagKeyed_res] at ht
    have hi : base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH + 1373 + B1TowerBlk.blkTowerLen k =
        base + jBlkLenGen tidA tidM tidH k - 2 := by unfold jBlkLenGen; omega
    rw [hi] at ht
    exact ht


/-- The actual block family has the existing uniform per-block offset. -/
theorem block_stage_tag {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ k : Fin blocks, StgSame (C.middle k) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProg L hL cs C bad s k active before ws).res H u base).1 = some p) :
    p.2.2 = posTagOfVJ u (base + jBlkLen - 2) := by
  have ht := block_gen_tag hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) rfl
    C bad hStg s k active before ws H u base p h
  have hlen : jBlkLenGen (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) k = jBlkLen := jBlkLen_eq k
  rw [hlen] at ht
  exact ht

/-- The complete ORIGINAL block chain supplies the public final tag;
zero blocks preserve the caller's existing initial tag. -/
theorem block_chain_tag {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ k : Fin blocks, StgSame (C.middle k) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed)
      (ws : Dig) (base : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u base).1 = some p →
      p.2.2 = if m = 0 then ws else posTagOfVJ u (base + jBlkLen * m - 2) := by
  induction m with
  | zero =>
    intro start hb active before ws base p h
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      rfl
  | succ m ih =>
    intro start hb active before ws base p h
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen base
      (B1StageRunIn.jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize hr : (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res H u base = r at h
    rcases r with ⟨_ | ⟨st',f,e⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (base + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' e).res H u
        (base + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,e''⟩,t'⟩
      · cases h
      · have hcur := block_stage_tag hL cs C bad hStg s ⟨start,by omega⟩ active before ws H u base
          (st',f,e) (by rw [hr])
        have hlast := ih (start + 1) (by omega) true st' e (base + jBlkLen) (st'',fs,e'') (by rw [hrest])
        have heq : p.2.2 = e'' :=
          (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.2.2) (Option.some.inj h)).symm
        change e'' = if m = 0 then e else posTagOfVJ u (base + jBlkLen + jBlkLen * m - 2) at hlast
        change e = posTagOfVJ u (base + jBlkLen - 2) at hcur
        rw [heq,hlast,ite_eq_right (Nat.succ_ne_zero m)]
        by_cases hm : m = 0
        · subst m
          simpa only [Nat.zero_add,ite_true,Nat.mul_one] using hcur
        · rw [ite_eq_right hm]
          apply congrArg (posTagOfVJ u)
          rw [Nat.mul_succ]
          omega

open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (outputViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeJOutPure)

/-- The original OUT encoder with public A/H/M roots, binding and position tags. -/
@[irreducible] def encodePublicOutput (C : NativeConfig) (u : ℕ → Dig)
    (opened : OwnedEndpoints.Opened) (tower : List UInt8) (sps : List SlotProof) : Except String Frame :=
  encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
    ⟨none,coreWithRoots (outputRoots u jOutBase) opened sps,[]⟩ tower (publicContext u).1
    (posTagOfVJ u (jOutBase - 2)) (posTagOfVJ u (jOutOpenBase + 389 + jointTowerLen))

/-- Rewriting abstract OUT encoder fields avoids unfolding native geometries. -/
theorem output_encode_public_of (C : NativeConfig) (u : ℕ → Dig)
    (before : WireRun.RunState Committed) (head : EndpointSlotHead) (opened : OwnedEndpoints.Opened)
    (tower : List UInt8) (sps : List SlotProof) (ws et : Dig) (frame : Frame)
    (hc : frameContext before = publicContext u) (hr : headRoots head = outputRoots u jOutBase)
    (hw : ws = posTagOfVJ u (jOutBase - 2)) (ht : et = posTagOfVJ u (jOutOpenBase + 389 + jointTowerLen))
    (he : encodeJOutPure (OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk) OutWire.shield3bOutJointGeo
      ⟨none,opened.core head sps,[]⟩ tower before.binding ws et = .ok frame) :
    encodePublicOutput C u opened tower sps = .ok frame := by
  have hb : before.binding = (publicContext u).1 := congrArg Prod.fst hc
  have hcore := (opened_core_roots opened head sps).trans (congrArg (fun rs => coreWithRoots rs opened sps) hr)
  rw [hcore,hb,hw,ht] at he
  unfold encodePublicOutput
  exact he

include ha in
/-- The SAME accepted output frame has its PURE retained proof list and
all PUBLIC framing fields, including the ORIGINAL 26-block chain's final tag. -/
theorem output_frame_public (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let eo := outEndAt hL cs (incCfg cfg vd) s e.stages.block.1 e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    ∃ sps : List SlotProof,
      sps = List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd
        (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
        ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩))) ∧
      encodePublicOutput (incCfg cfg vd) u e.outOpen eo.tower.1 sps = .ok e.stages.output.2.1 := by
  intro u s eo
  let C := incCfg cfg vd
  obtain ⟨sps,_,hvalue,hencode,_⟩ := SolB1DViewProofs.accepted_output_retained_proofs
    B hdom hsh hx0 hPins W v vd ha y cs e he
  have hp := he.2.2.1
  rw [verdict_asAdm y] at hp
  have hroots := output_prefix_roots hL C (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg vd))
    cs s true e.stages.block.1 (fun _ => zeroDig) u jOutBase e.output hp
  have hc := (stages_public_context hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1).2.1
  have hStages := he.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hws := block_chain_tag hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
    (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)) s (fun _ => zeroDig) u blocks 0 (by decide)
    true e.stages.input.1 e.stages.input.2.2 jBlkBase e.stages.block hStages.2.1
  rw [ite_eq_right (by decide : blocks ≠ 0)] at hws
  have htag := output_end_tag hL cs C s e.stages.block.1 e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
  exact ⟨sps,hvalue,output_encode_public_of C u e.stages.block.1 e.output.slots.2.1 e.outOpen eo.tower.1 sps
    e.stages.block.2.2 eo.tag e.stages.output.2.1 hc hroots hws htag hencode⟩

/-- The SAME accepted original run supplies endpoint roots and immutable
framing context; the complete serving packet is obtained from acceptance. -/
theorem accepted_frame_metadata {Hdr PB Theta : Type} {L : ℕ} (hL : 2^20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs (fun _ => zeroDig) (extend v) e ∧
      contextAt (publicContext (extend v)) e.stages.block.1 ∧
      headRoots e.input.slots.2.1 = inputRoots (extend v) jInBase ∧
      headRoots e.output.slots.2.1 = outputRoots (extend v) jOutBase := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 x cs (fun _ => zeroDig) v).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase x cs
    (fun _ => zeroDig) (extend v) hok
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) (fun _ => zeroDig) (extend v)
  have hc := (stages_public_context hL R hR hW hIn hOut cfg hdom hsh dBase x cs
    (fun _ => zeroDig) (extend v) e.stages he.1).2.1
  have hi := input_prefix_roots hL C (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x)))
    cs s true (mkStartState s h.header h.source) (fun _ => zeroDig) (extend v) jInBase e.input he.2.1
  have ho := output_prefix_roots hL C (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x)))
    cs s true e.stages.block.1 (fun _ => zeroDig) (extend v) jOutBase e.output he.2.2.1
  exact ⟨e,he,hc,hi,ho⟩

/-- Altering a frame binding changes the actual immutable context. -/
theorem context_binding_changed (st : WireRun.RunState Committed) (b : Dig) (hb : b ≠ st.binding) :
    frameContext {st with binding := b} ≠ frameContext st := by
  intro h
  exact hb (congrArg Prod.fst h)

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admDom admSh admX)

/-- The delivered honest accepted vector realizes these frame metadata laws
at the ACTUAL admitted deployed configuration and every original coin. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain),
    ∃ v : Fin jZKShape.pts → Dig,
      jAccepts (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
        (jDeployedConfigS admRunS) admDom admSh dBase ⟨x⟩ rJ tJ rB tB v ∧
      ∀ cs : JFullSaltedCoins rJ tJ rB tB, ∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase x cs (fun _ => zeroDig) (extend v) e ∧
        contextAt (publicContext (extend v)) e.stages.block.1 ∧
        headRoots e.input.slots.2.1 = inputRoots (extend v) jInBase ∧
        headRoots e.output.slots.2.1 = outputRoots (extend v) jOutBase

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB
  obtain ⟨v,ha⟩ := ZkSNVAcc.exists_jAccepts_adm dBase rJ tJ rB tB ⟨admX⟩
  exact ⟨v,ha,fun cs => accepted_frame_metadata le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
    admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase ⟨admX⟩ v ha admX cs⟩

/-- A changed nonzero binding fails the ORIGINAL fresh-state context. -/
theorem nonVacuity_discriminates :
    frameContext {SolB1DRunCuts.fixtureState with binding := ZkSDTowAt.nvOnes} ≠
      frameContext SolB1DRunCuts.fixtureState := by
  apply context_binding_changed
  change ZkSDTowAt.nvOnes ≠ zeroDig
  decide

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic
