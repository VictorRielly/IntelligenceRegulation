/-
Sealed-source custody through the original fixed-answer stage programs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DProofValues

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun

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

/-- The original owner's immutable source and exact unread pair suffix. -/
def sourceCustody (source : PreparedPairSource) (st : WireRun.RunState Committed) : Prop :=
  st.owner.sourceSeal.prepared = source ∧ st.owner.pairs.agrees source

/-- The actual fresh run establishes custody without a caller invariant. -/
theorem start_source_custody (s : NativeSample) (t : Tr) (od : OracleData) :
    sourceCustody s.prepared (mkStartState s t od) :=
  ⟨rfl,s.prepared.start_agrees⟩

/-- The LAST cursor of a successful ORIGINAL loop retains the source suffix.
This is the same native step and recursion as the emitted proof list. -/
theorem original_loop_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) (H : QB L → Dig) (u : ℕ → Dig) :
    ∀ n s active cur base sps last,
      cur.pairs.agrees prepared →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H u base).1 =
        some (sps,last) → last.pairs.agrees prepared
  | 0,s,active,cur,base,sps,last,hsrc,h => by
    cases active
    · change none = some (sps,last) at h
      cases h
    · change some ([],cur) = some (sps,last) at h
      cases Option.some.inj h
      exact hsrc
  | n + 1,s,active,cur,base,sps,last,hsrc,h => by
    obtain ⟨sp,next,tail,hs,ht,_⟩ := SolB1DSlotScalar.scalar_loop_cons hL P elog sel D prepared stage
      beta gamma alpha n active s cur H u base sps last h
    obtain ⟨_,_,_,_,_,_,hnext⟩ := SolB1DStepWords.owned_step_original_raw hL P elog sel D prepared stage
      beta gamma alpha s active cur H u base (sp,next) hs
    exact original_loop_source hL P elog sel D prepared stage beta gamma alpha H u
      n (s + 1) true next (base + slotFixedLen P s) tail last (hnext hsrc) ht

/-- Successful original input assembly preserves the sealed source and
installs the EXACT returned cursor's pairs. -/
theorem input_assemble_owner (C : NativeConfig) (before : WireRun.RunState Committed) (tb : Tr)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (mah : Option OwnedEndpoints.Opened) (tok : Option Block.OpeningZk) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jIncAssemble C before tb ws et head (some (sps,cur)) mah tok tr).1 = some p) :
    p.1.owner.sourceSeal = before.owner.sourceSeal ∧ p.1.owner.pairs = cur.pairs := by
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

/-- Original block assembly has the same immutable source and exact pairs. -/
theorem block_assemble_owner (C : NativeConfig) (k : Fin blocks) (active : Bool)
    (before : WireRun.RunState Committed) (ws et ar hr mr : Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tow : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jBlkAssemble C k active before ws et ar hr mr (some (sps,cur)) mo tow tr).1 = some p) :
    p.1.owner.sourceSeal = before.owner.sourceSeal ∧ p.1.owner.pairs = cur.pairs := by
  unfold jBlkAssemble at h
  dsimp only at h
  split_ifs at h
  · cases he : encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et with
    | error e => rw [he] at h; cases h
    | ok f => rw [he] at h; cases Option.some.inj h; exact ⟨rfl,rfl⟩

/-- Reassemble custody using the original source/pair postconditions. -/
theorem custody_after_owner (source : PreparedPairSource) (before after : WireRun.RunState Committed)
    (pairs : LivePairs) (hb : sourceCustody source before) (hp : pairs.agrees source)
    (hs : after.owner.sourceSeal = before.owner.sourceSeal) (he : after.owner.pairs = pairs) :
    sourceCustody source after :=
  ⟨(congrArg (fun s => s.prepared) hs).trans hb.1,he.symm ▸ hp⟩

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Successful ORIGINAL input execution propagates real source custody.
All prefix/loop/end executions are derived from that SAME success. -/
theorem input_stage_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (hsrc : sourceCustody s.prepared before)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p) :
    sourceCustody s.prepared p.1 := by
  obtain ⟨c,hp,sps,o,te,hs,_,_⟩ := inc_stage_witnesses hL cs C hStg s tok active before H u base (by rw [h]; rfl)
  let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
  have hl := SolB1DMaskTerms.input_mask_loop hL C hStg cs s active before H u base c hp sps e.cur hs
  have hg : before.owner.pairs.agrees before.owner.sourceSeal.prepared := by rw [hsrc.1]; exact hsrc.2
  have hc := original_loop_source hL (C.input.bp (incCtx C.input.pub c.am.2.2.1))
    (incElog C.input.pub C.input.geo.bLogN) jIncSel _ before.owner.sourceSeal.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero H u 4 0 _ _ _ sps e.cur hg hl
  rw [hsrc.1] at hc
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.token.1 e.token.2).1 = some p at h
  rw [hs] at h
  have ho := input_assemble_owner C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps e.cur e.mah.1 e.token.1 e.token.2 p h
  exact custody_after_owner s.prepared before p.1 e.cur.pairs hsrc hc ho.1 ho.2

/-- The actual original block body returns its same successful slot loop. -/
theorem block_body_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (h : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    (SolB1DMidCode.midBodySlots hL C s k before active bga t H u base).1 = some (sps,cur) :=
  congrArg Prod.fst ((SolB1DMidCode.mid_body_res hL C hStg s k before active bga tree t H u base).symm.trans h)

/-- The original body retains exact pair agreement through its last cursor. -/
theorem block_body_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (before : WireRun.RunState Committed) (active : Bool) (bga : Fp2 × Fp2 × Fp2)
    (tree : MerkleLevels 12) (t : Tr) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
    (hsrc : sourceCustody s.prepared before)
    (h : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    cur.pairs.agrees s.prepared := by
  have hl := block_body_loop hL C hStg s k before active bga tree t H u base sps cur mo tr h
  have hg : before.owner.pairs.agrees before.owner.sourceSeal.prepared := by rw [hsrc.1]; exact hsrc.2
  have hc := original_loop_source hL (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
    _ before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 H u 23 0 active
    (SolB1DMidCode.midBodyStart before t) base sps cur hg hl
  rw [hsrc.1] at hc
  exact hc

/-- Source custody through the original generic block program, with its
actual tree-depth cast retained in the body execution. -/
theorem block_gen_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (hsrc : sourceCustody s.prepared before)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    sourceCustody s.prepared p.1 := by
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
  · have ho := block_assemble_owner C k _ before ws _ _ _ _ sps cur mo _ _ p h
    have hc := block_body_source hL C hStg s k before _ rH.1 (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2 H u _ sps cur mo tr hsrc hrB
    exact custody_after_owner s.prepared before p.1 cur.pairs hsrc hc ho.1 ho.2

/-- At the ACTUAL original block family, the same execution propagates
source custody; no ordinary trace or new source-equality input is needed. -/
theorem block_stage_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample) (k : Fin blocks)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (hsrc : sourceCustody s.prepared before)
    (h : ((jBlkFixedProg L hL cs C bad s k active before ws).res H u base).1 = some p) :
    sourceCustody s.prepared p.1 := by
  exact block_gen_source hL cs (.inr (.blkA k)) (.inl (.segM (ZkSD2BlkG.blkSeg k))) (.inr (.blkH k)) rfl
    C bad hStg s k active before ws H u base p hsrc h

/-- The ORIGINAL block chain retains custody at its final state AND at
every actual entered block, with the same emitted frame and list index. -/
theorem block_chain_source {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (base : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      sourceCustody s.prepared before →
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u base).1 = some p →
      sourceCustody s.prepared p.1 ∧
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m →
        ∃ (act : Bool) (bf : WireRun.RunState Committed) (prev : Dig) (q : WireRun.RunState Committed × Frame × Dig),
          sourceCustody s.prepared bf ∧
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
        have hcur := block_stage_source hL cs C bad hStg s ⟨start,by omega⟩ active before ws H u base
          (st',f,e) hsrc (by rw [hr])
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
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf jInBase jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk)

/-- At the ACTUAL deployed sample and original successful whole-stage
execution, custody is DERIVED at IN's output, OUT's input, and EVERY
entered block with its SAME original emitted frame and exact position.
No caller state/source/pair invariant is requested. -/
theorem stages_source_custody {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    sourceCustody s.prepared d.input.1 ∧ sourceCustody s.prepared d.block.1 ∧
      ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
        (q : WireRun.RunState Committed × Frame × Dig),
        sourceCustody s.prepared before ∧
        ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
          H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1 := by
  intro s C
  let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
  have hstart := start_source_custody s h.header h.source
  have hi := input_stage_source hL cs C
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x))) s h.token true
    (mkStartState s h.header h.source) H u jInBase d.input hstart hd.1
  have hc := block_chain_source hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x)))
    (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x))) s H u blocks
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

/-- Every ACTUAL accepted middle frame contains the complete existing
program-side proof list. Original parent source custody, body success,
frame encoding and exact list position are all DERIVED internally. -/
theorem accepted_middle_proofs {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    {rJ' : JJointFirstRung} {tJ' : JJointTailChain} {rB' : Fin blocks → JBlkFirstRung} {tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)
    (cRef : ShdL2Coins GF shdP_K shdP_L2Spec) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig) (extend v) e)
    (k : Fin blocks) :
    let u := extend v
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    ∃ (before : WireRun.RunState Committed) (ws : Dig) (frame : Frame) (act : Bool) (t : Tr)
      (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr)
      (ar hr mr : Dig) (tow : List UInt8) (et : Dig),
      sourceCustody s.prepared before ∧ e.stages.block.2.1[k.val]? = some frame ∧
      encodeBlockJPure ((incCfg cfg vd).middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et = .ok frame ∧
      (jBlkBodyProg L hL (incCfg cfg vd) s k before act (blkBgaU u k) (middleMaskTree u k) t).res
        (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) ∧
      sps = List.ofFn (SolB1DProofValues.blockProofValue (hR:=hR) (hW:=hW) (hIn:=hIn) (cfg:=cfg) (dBase:=dBase)
        (hJ:=hJ) (hB:=hB) (vd:=vd) (y:=y) (cs:=cs) (v:=v) cRef k) := by
  intro u s
  have hp := stages_source_custody hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1
  dsimp only at hp
  rw [verdict_asAdm y] at hp
  obtain ⟨act,before,ws,q,hsrc,hq,hframe⟩ := hp.2.2 k
  obtain ⟨aBody,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hbody,hencode⟩ :=
    SolB1DMidCode.mid_gen_body_cut hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl
      (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
      (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)) s k act before ws
      (fun _ => zeroDig) u (jBlkBase + jBlkLen * k.val) q hq
  have hb : (jBlkBodyProg L hL (incCfg cfg vd) s k before aBody (blkBgaU u k)
      (middleMaskTree u k) t).res (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) := hbody
  have hl := block_body_loop hL (incCfg cfg vd) (B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd))
    s k before aBody (blkBgaU u k) (middleMaskTree u k) t (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig,zeroDig,zeroDig,[],t⟩
  have hn : ((ownedSlotsFixedProg L hL ((incCfg cfg vd).middle k)
      (fun _ => ((incCfg cfg vd).middle k).endpointLogN) (Blk.selected k.val)
      ((LeafRuleRun.algorithmsR lrV2 (incCfg cfg vd) shdP_U shdP_hbij).blockSlot s k) s.prepared (.block k.val)
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (shdSegNS (blkSeg k)) aBody 0
      (OwnedSchedule.slotStart head before.owner.pairs before.joint.census)).res (fun _ => zeroDig) u (blkB0 k)).1 =
        some (sps,cur) := by
    rw [ZkSD2BlkG.segOf_ns]
    exact hl
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha
    cRef k head before.owner.pairs before.joint.census (fun _ => zeroDig) aBody sps cur hsrc.2 hn
  exact ⟨before,ws,q.2.1,aBody,t,sps,cur,mo,tr,ar,hr,mr,tow,et,hsrc,hframe,hencode,hb,hv⟩

/-- Actual nonzero first take from the prepared source used by the native
selected dispatch; the returned cursor retains its exact unread suffix. -/
def sourceRunTake : Option (Fp2 × LivePairs) := ZkSD2Pln.nvSrc.start.take .inC .output

/-- A stale suffix at the advanced count is the concrete failure control. -/
def sourceRunStale : LivePairs := ⟨1,ZkSD2Pln.nvSrc.pairs⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := ∃ p : LivePairs, sourceRunTake = some (Fp2.one,p) ∧ p.next = n ∧ p.agrees ZkSD2Pln.nvSrc

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : ℕ),rfl,?_⟩
  have he : sourceRunTake.map Prod.fst = some Fp2.one := by decide +kernel
  obtain ⟨⟨q,p⟩,hp,hq⟩ := Option.map_eq_some_iff.mp he
  change q = Fp2.one at hq
  subst q
  have hc := LivePairs.take_from_source ZkSD2Pln.nvSrc ZkSD2Pln.nvSrc.start p .inC .output Fp2.one
    ZkSD2Pln.nvSrc.start_agrees hp
  exact ⟨p,hp,hc.2.1,hc.2.2.1⟩

/-- Keeping the full unread source after advancing is rejected by the
exact custody invariant, even though the cursor count is the expected one. -/
theorem nonVacuity_discriminates : ¬ sourceRunStale.agrees ZkSD2Pln.nvSrc := by
  intro h
  change ZkSD2Pln.nvSrc.pairs = ZkSD2Pln.nvSrc.pairs.drop 1 at h
  have hl := congrArg List.length h
  rw [List.length_drop,ZkSD2Pln.nvSrc.pairCount] at hl
  have hpos : 0 < sites := by decide
  omega

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun
