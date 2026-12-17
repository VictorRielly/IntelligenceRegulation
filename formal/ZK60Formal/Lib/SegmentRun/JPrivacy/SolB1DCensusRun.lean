/-
The original run's joint census reconstructed from existing retained views.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCensus

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusRun

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.Circuit (GF)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic mkStartState jInBase jBlkBase jOutBase)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs
  (proofRetainedL1 proofCoins inputViewProof outputViewProof blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm verdict_asAdm StagesOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (incEndAt outEndAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incChU incB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outChU outB0)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensus (censusReadLoop)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkLen jBlkChainFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)

/-- IN's proof-only census update at the original public challenge positions. -/
noncomputable def censusInputWords (C : NativeConfig) (u : ℕ → Dig) (cs : Census) (sps : List SlotProof) : Option Census :=
  censusReadLoop (C.input.bp (incCtx C.input.pub (incChU u))) (incElog C.input.pub C.input.geo.bLogN)
    jIncSel .inC Fp2.zero Fp2.zero Fp2.zero u [] incB0 0 cs sps

/-- One block's proof-only census update; its beta/gamma/alpha are the original public readers. -/
noncomputable def censusBlockWords (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks)
    (cs : Census) (sps : List SlotProof) : Option Census :=
  censusReadLoop (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val) (.block k.val)
    (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 u [] (blkB0 k) 0 cs sps

/-- OUT's proof-only census update at its original public challenge positions. -/
noncomputable def censusOutputWords (C : NativeConfig) (u : ℕ → Dig) (cs : Census) (sps : List SlotProof) : Option Census :=
  censusReadLoop C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel .outC
    (OutcV.bga (outChU u)).1 (OutcV.bga (outChU u)).2.1 (OutcV.bga (outChU u)).2.2 u [] outB0 0 cs sps

/-- Ordered block updates with the original census checks; no private state is an input. -/
noncomputable def censusBlocks (C : NativeConfig) (u : ℕ → Dig) (proofs : Fin blocks → List SlotProof) :
    ℕ → ℕ → Census → Option Census
  | 0,_,cs => some cs
  | n + 1,start,cs => if hk : start < blocks then do
      let next ← censusBlockWords C u ⟨start,hk⟩ cs (proofs ⟨start,hk⟩)
      censusBlocks C u proofs n (start + 1) next
    else none

open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jOutcAssemble jOutcFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (OutStageCuts OutPrefixOk outputEndBase out_end_value)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open private jOutcFixedProgGen_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- Original accepted output assembly completes its SAME input census without changing any record. -/
theorem census_output_finish (C : NativeConfig) (before : WireRun.RunState Committed)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (mah : Option OwnedEndpoints.Opened) (tower : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jOutcAssemble C before ws et head (some (sps,cur)) mah tower tr).1 = some p) :
    finishCensusProjection ⟨cur.pairs.next,cur.census⟩ = some cur.census := by
  unfold jOutcAssemble at h
  cases mah with
  | none => cases h
  | some opened =>
    dsimp only at h
    generalize hg : OutWire.jOutStageGeom C.output.pub C.output.geo.bLogN C.output.blk = g at h
    split_ifs at h
    cases hv : InWire.validateStageWireShape g ⟨none,opened.core head sps,[]⟩ with
    | error e => rw [hv] at h; cases h
    | ok a =>
      cases a
      rw [hv] at h
      dsimp only at h
      cases hf : finishCensusProjection ⟨cur.pairs.next,cur.census⟩ with
      | none => rw [hf] at h; cases h
      | some finC =>
        have he : finC = cur.census := by
          unfold finishCensusProjection at hf
          split_ifs at hf
          exact (censusFinish_eq hf).1
        rw [← he]

/-- The original full output result supplies the census completion fact at its own exact slot cursor. -/
theorem census_output_stage_finish {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C s active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jOutcFixedProg L hL cs C s active before ws).res H u base).1 = some p)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    finishCensusProjection ⟨cur.pairs.next,cur.census⟩ = some cur.census := by
  let e := outEndAt hL cs C s before c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (outputEndBase base)
  have hv := jOutcFixedProgGen_res_eq hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) (.inl .outH)
    rfl rfl rfl C hStg s active before ws H u base c.am hp.1 c.slots hp.2
  change (jOutcFixedProg L hL cs C s active before ws).res H u base = _ at hv
  rw [hv,out_end_value] at h
  change (jOutcAssemble C before ws e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.tower.1 e.tower.2).1 = some p at h
  rw [hs] at h
  exact census_output_finish C before ws e.tag c.slots.2.1 sps cur e.mah.1 e.tower.1 e.tower.2 p h

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- The existing retained views supply all proof words needed by the census getter. -/
noncomputable def censusRetained (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s)) : Option Census := do
  let ci ← censusInputWords (incCfg cfg vd) (extend (vJ B W v)) []
    (List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨0,by decide⟩)))
  let cb ← censusBlocks (incCfg cfg vd) (extend (vJ B W v))
    (fun k => List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k (x2 (blkSeg k)))) blocks 0 ci
  censusOutputWords (incCfg cfg vd) (extend (vJ B W v)) cb
    (List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨27,by decide⟩)))

/-- Original wide joint claims, read from the existing retained-view census. -/
noncomputable def censusRetainedClaims (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s)) : List ZK60.B6b.TowerExec.SiteJ :=
  (WideExec.projectWide ((censusRetained B hdom hsh hx0 hPins W v vd x1 x2).getD [])).getD []

variable (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

include ha in
/-- At every SAME original accepted block, the exact outgoing census is its retained-view readback.
Source custody is only the intermediate invariant of the original parent run. -/
theorem census_block_at (k : Fin blocks) (before : WireRun.RunState Committed) (active : Bool) (ws : Dig)
    (q : WireRun.RunState Committed × Frame × Dig)
    (hsrc : sourceCustody (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared before)
    (hq : ((jBlkFixedProg L hL cs (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
      (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) k active before ws).res
      (fun _ => zeroDig) (extend (vJ B W v)) (jBlkBase + jBlkLen * k.val)).1 = some q) :
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
      (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k)))
    censusBlockWords (incCfg cfg vd) (extend (vJ B W v)) k before.joint.census
      (List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k x2)) = some q.1.joint.census := by
  intro x1 x2
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  obtain ⟨act,t,sps,cur,mo,tr,hbody,hafter⟩ := SolB1DCensus.census_block_stage_cut hL cs
    (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
    (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) hStg s k active before ws (fun _ => zeroDig) u
    (jBlkBase + jBlkLen * k.val) q hq
  have hb : (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res
      (fun _ => zeroDig) u (blkB0 k) = (some (sps,cur),mo,tr) := hbody
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before act (blkBgaU u k)
    (middleMaskTree u k) t (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb
  unfold SolB1DMidCode.midBodySlots at hl
  rw [hsrc.1] at hl
  let head : EndpointSlotHead := ⟨zeroDig,zeroDig,zeroDig,[],t⟩
  have hn : ((B1StageOps.ownedSlotsFixedProg L hL (C.middle k)
      (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val)
      ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k) s.prepared (.block k.val)
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 (shdSegNS (blkSeg k)) act 0
      (OwnedSchedule.slotStart head before.owner.pairs before.joint.census)).res (fun _ => zeroDig) u (blkB0 k)).1 =
      some (sps,cur) := by
    rw [ZkSD2BlkG.segOf_ns]
    exact hl
  have hv := SolB1DProofValues.block_loop_proofs hR hW hIn hOut cfg dBase
    (astJoint_coins_eq rJ (astJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      tJ (astJointTail ((towSideAt B hdom hsh hx0).jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (tB k) (astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    vd y cs hL hdom hsh hx0 (vJ B W v) ha l2Fix k head before.owner.pairs before.joint.census
    (fun _ => zeroDig) act sps cur hsrc.2 hn
  have hview := hv.trans (SolB1DViewProofs.block_list_view B hdom hsh hx0 hPins W v vd ha y cs k)
  have hc := SolB1DCensus.census_block_body hL C hStg s k before act (blkBgaU u k)
    (middleMaskTree u k) t (fun _ => zeroDig) u (blkB0 k) sps cur mo tr hb
  rw [hview,← hafter] at hc
  exact hc

include ha in
/-- The SAME accepted input stage reconstructs its outgoing census from existing retained views, starting empty. -/
theorem census_input_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := ((d2At B hdom hsh hx0 hPins W v vd ⟨0,by decide⟩).view y
      (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨0,by decide⟩))
    censusInputWords (incCfg cfg vd) (extend (vJ B W v)) []
      (List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 x2)) = some e.stages.input.1.joint.census := by
  intro x1 x2
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let hd := headAt hL cfg hdom hsh cs s vd (fun _ => zeroDig) u
  let st := mkStartState s hd.header hd.source
  let ei := incEndAt hL C s st hd.token e.input.am.1 e.input.slots.1 e.input.am.2.1 e.input.am.2.2.1
    e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2 (fun _ => zeroDig) u jInOpenBase
  obtain ⟨sps,hs,hview,_,_⟩ := SolB1DViewProofs.accepted_input_retained_proofs B hdom hsh hx0 hPins W v vd ha y cs e he
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  have hp := hE.2.1
  have hStages := hE.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hStg := B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg vd)
  have hh := (congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) hp.2.1).trans
    (ZkSD2Stg.jIncAMHeadProg_res_ch hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) C s e.input.bind.2
      (fun _ => zeroDig) u jInBase)
  have hc := SolB1DCensus.census_input_prefix hL C hStg cs s true st (fun _ => zeroDig) u jInBase e.input hp sps ei.cur hs
  have hi := SolB1DCensus.census_input_stage hL cs C hStg s hd.token true st (fun _ => zeroDig) u jInBase
    e.input hp sps ei.cur e.stages.input hStages.1 hs
  rw [hh,hview,← hi] at hc
  exact hc

include ha in
/-- The SAME output slot loop reconstructs the exact census used by its original joint tower. -/
theorem census_output_at (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
    let x2 := ((d2At B hdom hsh hx0 hPins W v vd ⟨27,by decide⟩).view y
      (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 ⟨27,by decide⟩))
    censusOutputWords C u before.joint.census
      (List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd x1 x2)) = some eo.cur.census := by
  intro u s C before eo x1 x2
  obtain ⟨sps,hs,hview,_,_⟩ := SolB1DViewProofs.accepted_output_retained_proofs B hdom hsh hx0 hPins W v vd ha y cs e he
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  have hp := hE.2.2.1
  have hStg := B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg vd)
  have hh := (congrArg (fun a : SolB1DStageCuts.AMResult => a.2.2.1) hp.1).trans
    (ZkSD2Stg.jOutcHeadProg_res_ch hL cs (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) C s before
      (fun _ => zeroDig) u jOutBase)
  have hc := SolB1DCensus.census_output_prefix hL C hStg cs s true before (fun _ => zeroDig) u jOutBase e.output hp sps eo.cur hs
  rw [hh,hview] at hc
  exact hc

include ha in
/-- The ORIGINAL ordered middle chain carries the same census through EVERY retained block list.
Its source readiness is the intermediate original parent invariant; no record or weight equation is a premise. -/
theorem census_blocks_at (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (p : WireRun.RunState Committed × List Frame × Dig),
      sourceCustody (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared before →
      ((jBlkChainFixedProg L hL cs (incCfg cfg vd) (LeafRuleRunC.shieldBad (dInstStatic cfg vd))
        (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) start m hb active before ws).res
        (fun _ => zeroDig) (extend (vJ B W v)) (jBlkBase + jBlkLen * start)).1 = some p →
      let x1 := (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      let x2 := fun k => ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y
        (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k)))
      censusBlocks (incCfg cfg vd) (extend (vJ B W v))
        (fun k => List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k (x2 k))) m start before.joint.census =
        some p.1.joint.census := by
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let bad := LeafRuleRunC.shieldBad (dInstStatic cfg vd)
  have hStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg vd)
  induction m with
  | zero =>
    intro start hb active before ws p hsrc h x1 x2
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      rfl
  | succ m ih =>
    intro start hb active before ws p hsrc h x1 x2
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen (fun _ => zeroDig) u _ _ jBlkLen (jBlkBase + jBlkLen * start)
      (B1StageRunIn.jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize hr : (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res
      (fun _ => zeroDig) u (jBlkBase + jBlkLen * start) = r at h
    rcases r with ⟨_ | ⟨st',f,et⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen (fun _ => zeroDig) u _ _ (jBlkLen * m) (jBlkBase + jBlkLen * start + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen (fun _ => zeroDig) u _ _ (jBlkLen * m) (jBlkBase + jBlkLen * start + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' et).1] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' et).res
        (fun _ => zeroDig) u (jBlkBase + jBlkLen * start + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,et'⟩,t'⟩
      · cases h
      · have hp1 : p.1 = st'' :=
          (congrArg (fun q : WireRun.RunState Committed × List Frame × Dig => q.1) (Option.some.inj h)).symm
        have hq : ((jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res
            (fun _ => zeroDig) u (jBlkBase + jBlkLen * start)).1 = some (st',f,et) := by rw [hr]
        have hc := census_block_at B hdom hsh hx0 hPins W v vd ha y cs ⟨start,by omega⟩ before active ws (st',f,et) hsrc hq
        have hcur := SolB1DSourceRun.block_stage_source hL cs C bad hStg s ⟨start,by omega⟩ active before ws
          (fun _ => zeroDig) u (jBlkBase + jBlkLen * start) (st',f,et) hsrc hq
        have ht : ((jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' et).res
            (fun _ => zeroDig) u (jBlkBase + jBlkLen * (start + 1))).1 = some (st'',fs,et') := by
          rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,hrest]
        have hi := ih (start + 1) (by omega) true st' et (st'',fs,et') hcur ht
        rw [censusBlocks,dite_eq_left (show start < blocks by omega),hc]
        change censusBlocks C u (fun k => List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k (x2 k)))
          m (start + 1) st'.joint.census = some p.1.joint.census
        rw [hp1]
        exact hi

include ha in
/-- The ENTIRE actual joint census, through IN, every block and OUT, is read back from the EXISTING views.
No original record, private callback, private plane, pair, stage-census equality or selected-table law is a caller premise. -/
theorem census_retained_eq (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    censusRetained B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y
        (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)) = some eo.cur.census := by
  intro u s C before eo
  have hi := census_input_at B hdom hsh hx0 hPins W v vd ha y cs e he
  have hsrc := (SolB1DSourceRun.stages_source_custody hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) u e.stages he.1).1
  have hStages := he.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hb := census_blocks_at B hdom hsh hx0 hPins W v vd ha y cs blocks 0 (by decide) true
    e.stages.input.1 e.stages.input.2.2 e.stages.block hsrc (by simpa only [Nat.mul_zero,Nat.add_zero] using hStages.2.1)
  have ho := census_output_at B hdom hsh hx0 hPins W v vd ha y cs e he
  unfold censusRetained
  rw [hi]
  dsimp only [Bind.bind,Option.bind]
  rw [hb]
  dsimp only [Bind.bind,Option.bind]
  exact ho

include ha in
/-- Every actual accepted branch has a successful view-only census getter, at ALL original installed coins.
The intermediate original stage executions are constructed internally. -/
theorem census_retained_some :
    (censusRetained B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y
        (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg))).isSome = true := by
  have hok := (B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg hdom hsh dBase hx0
    (asAdm y) cs (fun _ => zeroDig) (vJ B W v)).mp ha
  obtain ⟨e,he⟩ := SolB1DGlobalParts.accepted_ends hL R hR hW hIn hOut cfg hdom hsh dBase
    (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) hok
  rw [census_retained_eq B hdom hsh hx0 hPins W v vd ha y cs e he]
  rfl

include ha in
/-- The SAME original joint-tower input claims are the pure retained-view getter, including original finish/projection checks. -/
theorem census_retained_claims (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    let u := extend (vJ B W v)
    let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
    let C := incCfg cfg vd
    let before := e.stages.block.1
    let eo := outEndAt hL cs C s before e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
      e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u jOutOpenBase
    censusRetainedClaims B hdom hsh hx0 hPins W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs))
      (fun seg => (d2At B hdom hsh hx0 hPins W v vd seg).view y
        (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 seg)) = eo.claims := by
  intro u s C before eo
  obtain ⟨sps,hs,_,_,_⟩ := SolB1DViewProofs.accepted_output_retained_proofs B hdom hsh hx0 hPins W v vd ha y cs e he
  have hE := he
  unfold EndsOk at hE
  dsimp only at hE
  rw [verdict_asAdm y] at hE
  have hStages := hE.1
  unfold StagesOk at hStages
  dsimp only at hStages
  rw [verdict_asAdm y] at hStages
  have hf := census_output_stage_finish hL cs C (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg vd)) s true
    before e.stages.block.2.2 (fun _ => zeroDig) u jOutBase e.output hE.2.2.1 sps eo.cur e.stages.output hStages.2.2 hs
  unfold censusRetainedClaims
  rw [census_retained_eq B hdom hsh hx0 hPins W v vd ha y cs e he,Option.getD_some]
  change (WideExec.projectWide eo.cur.census).getD [] =
    (match finishCensusProjection ⟨eo.cur.pairs.next,eo.cur.census⟩ with
      | some cn => WideExec.projectWide cn | none => none).getD []
  rw [hf]

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- The completeness-based accepted deployed fixture realizes the ENTIRE retained census readback
for every admitted verdict/input and every original installed coin. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
        (censusRetained B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd
          (((towSideAt B admDom admSh ⟨x⟩).D1 (epTot B admDom admSh CompleteSVJ.jConfigPinsS_adm) W v vd).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs))
          (fun seg => (d2At B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd seg).view y
            (proofCoins B admDom admSh ⟨x⟩ W v cs) (cs.1.2 seg))).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => census_retained_some B admDom admSh ⟨admX⟩
    CompleteSVJ.jConfigPinsS_adm W v vd ha y cs⟩

/-- The SAME ordered getter refuses an attempted extra block past the installed block schedule. -/
theorem nonVacuity_discriminates (C : NativeConfig) (u : ℕ → Dig)
    (proofs : Fin blocks → List SlotProof) (cs : Census) : censusBlocks C u proofs 1 blocks cs = none := by
  rw [censusBlocks,dite_eq_right (Nat.lt_irrefl blocks)]

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusRun
