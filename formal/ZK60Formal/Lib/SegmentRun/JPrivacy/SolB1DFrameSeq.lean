/-
Ordered CURRENT frame receipt through the original complete endpoint and middle encoders.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFrameTower
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBO1
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDAsm
import ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameSeq
open ZK60 ZK60.Exec ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestShield ZK60.ZKHonest
open ZK60.Circuit (GF)
open ZK60.J (blocks)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTowerSaltCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameTower
  (frameTowerPublicMiddleGet frameTowerOutputGet frameTower_ready)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs)
open private list_mapM_ok from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-- Original receipt order: input, all middle frames, then output. -/
def frameSeqFrames (fi : Frame) (fm : List Frame) (fo : Frame) : JFrames := fi :: (fm ++ [fo])

/-- Assemble all original encoder results; any original error is preserved. -/
def frameSeqGetBy (fi : Except String Frame) (fm : Fin blocks → Except String Frame)
    (fo : Except String Frame) : Except String JFrames := do
  let i ← fi
  let m ← (List.finRange blocks).mapM fm
  let o ← fo
  pure (frameSeqFrames i m o)

/-- Pointwise original encoder successes give one ordered full receipt. -/
theorem frameSeq_by_ok (fi fo : Except String Frame) (fm : Fin blocks → Except String Frame)
    (i o : Frame) (m : Fin blocks → Frame)
    (hi : fi=.ok i) (hm : ∀ k,fm k=.ok (m k)) (ho : fo=.ok o) :
    frameSeqGetBy fi fm fo=.ok (frameSeqFrames i (List.ofFn m) o) := by
  unfold frameSeqGetBy
  rw [hi]
  dsimp only [Bind.bind,Except.bind]
  rw [list_mapM_ok fm m (List.finRange blocks) (fun k _ => hm k)]
  dsimp only [Bind.bind,Except.bind]
  rw [ho,←List.ofFn_eq_map]
  rfl

/-- Complete retained segment-view tuple, in the ORIGINAL 28-segment index space. -/
abbrev FrameSeqL2 := (s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks,b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (hc : Nonempty (AdmissibleFor R vd))

/-- Pure entire ordered receipt from CURRENT x1 / all28 CURRENT x2 views and canonical salt coins. -/
noncomputable def frameSeqGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (xs : FrameSeqL2)
    (salts : JTowerSaltCoins) : Except String JFrames :=
  frameSeqGetBy
    (SolB1DEndPayloads.inputFrameFromViews B hdom hsh hx0 hPins W v vd ha hc x1 (xs ⟨0,by decide⟩))
    (fun k => frameTowerPublicMiddleGet B hdom hsh hx0 W v vd x1 k (xs (blkSeg k)) salts)
    (frameTowerOutputGet B hdom hsh hx0 hPins W v vd ha hc x1 (xs ⟨27,by decide⟩) salts)

variable (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- Exact public-view image of the accepted original frame positions, prior to native length elimination. -/
theorem frameSeq_image :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧
      frameSeqGet B hdom hsh hx0 hPins W v vd ha hc
        (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs)
        (fun s => (d2At B hdom hsh hx0 hPins W v vd s).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 s)) cs.2 =
      .ok (frameSeqFrames e.stages.input.2.1
        (List.ofFn (fun k : Fin blocks => (e.stages.block.2.1[k.val]?).getD [])) e.stages.output.2.1) := by
  obtain ⟨e,he,hEnd,hMid⟩ := frameTower_ready B hdom hsh hx0 hPins W v vd ha y cs hc
  unfold SolB1DFrameTower.frameTowerEndpointsAt at hEnd
  dsimp only at hEnd
  refine ⟨e,he,?_⟩
  unfold frameSeqGet
  apply frameSeq_by_ok
  · exact hEnd.1
  · intro k
    have hp := (hMid k).2
    unfold SolB1DFrameTower.frameTowerPublicAt at hp
    obtain ⟨fr,hget,hfr,-⟩ := hp
    rw [hget,Option.getD_some]
    exact hfr
  · exact hEnd.2



/-- Exact original middle list: the native chain-length law excludes any extra frame. -/
theorem frameSeq_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧
      frameSeqGet B hdom hsh hx0 hPins W v vd ha hc
        (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs)
        (fun s => (d2At B hdom hsh hx0 hPins W v vd s).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 s)) cs.2 =
      .ok (frameSeqFrames e.stages.input.2.1 e.stages.block.2.1 e.stages.output.2.1) := by
  obtain ⟨e,he,himg⟩ := frameSeq_image B hdom hsh hx0 hPins W v vd ha hc y cs
  have hlen := ZkSDXBO1.bo_ends_length hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e he
  have hpos : ∀ k : Fin blocks,e.stages.block.2.1[k.val]? = some ((e.stages.block.2.1[k.val]?).getD []) := by
    intro k
    have hp := SolB1DFrameTower.frameTower_public_at B hdom hsh hx0 hPins W v vd ha y cs e he k
    unfold SolB1DFrameTower.frameTowerPublicAt at hp
    obtain ⟨fr,hget,-⟩ := hp
    rw [hget,Option.getD_some]
  have hlist := ZkSDXBO1.bo_ofFn e.stages.block.2.1 _ hlen hpos
  exact ⟨e,he,himg.trans (congrArg (fun m => Except.ok (frameSeqFrames e.stages.input.2.1 m e.stages.output.2.1)) hlist).symm⟩

/-- Preserve original receipt success and forget only the internal encoder error string. -/
def frameSeqUnit {α : Type} : Except String α → Except Unit α
  | .ok a => .ok a
  | .error _ => .error ()

/-- The total view-only receipt builder chooses ONLY public branch predicates and CURRENT views. -/
noncomputable def frameSeqBuild (verdict : ℕ)
    (z : (proofRetainedL1 B hdom hsh hx0 W v × FrameSeqL2) × JTowerSaltCoins) :
    Option (ClsStmt Hdr) × Except Unit JFrames := by
  classical
  exact (some (ZkSDXBO1.boStmt cfg (extend (vJ B W v)) verdict),
    if hg : goodAt B hdom hsh hx0 W v then
      if hv : Nonempty (AdmissibleFor R verdict) then
        frameSeqUnit (frameSeqGet B hdom hsh hx0 hPins W v verdict hg hv z.1.1 z.1.2 z.2)
      else .error ()
    else .error ())

/-- On a serving branch the total builder uses the existing accepting reference family. -/
theorem frameSeq_build_accept
    (z : (proofRetainedL1 B hdom hsh hx0 W v × FrameSeqL2) × JTowerSaltCoins) :
    frameSeqBuild B hdom hsh hx0 hPins W v vd z =
      (some (ZkSDXBO1.boStmt cfg (extend (vJ B W v)) vd),frameSeqUnit (frameSeqGet B hdom hsh hx0 hPins W v vd ha hc z.1.1 z.1.2 z.2)) := by
  unfold frameSeqBuild
  rw [dite_eq_left ha,dite_eq_left hc]

/-- The original whole-run statement is public on EVERY branch, including refused receipts. -/
theorem frameSeq_run_stmt (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) :
    ((B1RunProg.jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H u 0).1 =
      some (ZkSDXBO1.boStmt cfg u (B1RunProg.verdictOf x)) := by
  let s := B1RunProg.dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (B1RunProg.verdictOf x) H u
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x))
  let st := B1RunProg.mkStartState s h.header h.source
  have hr := SolB1DRunCuts.run_tail hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u
  rw [hr]
  change ((SolB1DRunCuts.tailForm (SolB1DRunCuts.actualTailOps hL cs C
    (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x))) s h.token st)
    cfg.hdr h.token.getRoot (B1RunProg.verdictOf x) st).res H u B1RunProg.jInBase).1 = _
  have hi := (B1StageProg.jIncSliceSpecJ hL (fun _ => ∅) cs C
    (B1StageRunIn.shieldConfigR_inc_stgSame (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x)))
    s h.token true st 1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide)).hptLen
  exact congrArg Prod.fst (SolB1DRunCuts.tail_res _ cfg.hdr h.token.getRoot (B1RunProg.verdictOf x) st H u
    B1RunProg.jInBase B1StageProg.jIncLen (B1StageProg.jBlkLen*blocks) B1StageProg.jOutcLen hi
    (fun act st' tag => (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C
      (B1StageRunIn.shieldConfigR_blk_stgSame (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x)))
      (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x))) s 0 blocks (by decide) act st' tag).1)
    (fun act st' tag => (B1StageRunIn.jOutcFixedProg_ptLen_resIndepH hL cs C
      (B1StageRunIn.shieldConfigR_outc_stgSame (B1RunProg.dInstStatic cfg (B1RunProg.verdictOf x))) s act st' tag).1))



/-- A unit-error receipt which is not successful is the ORIGINAL refusal value. -/
theorem frameSeq_error_of_not_ok {α : Type} (r : Except Unit α) (hn : ¬ r.isOk=true) : r=.error () := by
  cases r with
  | error e => cases e; rfl
  | ok a => exact False.elim (hn rfl)



/-- On a refused public branch the builder preserves the original unit refusal, on plain view DATA. -/
theorem frameSeq_build_refuse (verdict : ℕ)
    (z : (proofRetainedL1 B hdom hsh hx0 W v × FrameSeqL2) × JTowerSaltCoins)
    (hg : ¬ goodAt B hdom hsh hx0 W v) :
    frameSeqBuild B hdom hsh hx0 hPins W v verdict z =
      (some (ZkSDXBO1.boStmt cfg (extend (vJ B W v)) verdict),.error ()) := by
  unfold frameSeqBuild
  rw [dite_eq_right hg]

/-- The ACTUAL piece-[B] model, with the existing public pins and fits. -/
noncomputable abbrev frameSeqPart (pins : JConfigPinsS R cfg) (dom : (startMsg cfg.domain).length ≤ L)
    (fit : 64+((cfg.hw cfg.hdr).shape.length+(cfg.hw cfg.hdr).params.length+(cfg.hw cfg.hdr).chunk.length+84) ≤ L) :=
  ZkSAInst.bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB pins dom fit

/-- Full actual-model decomposition at EVERY vector and classifier verdict, with no accepting premise. -/
theorem frameSeq_hdecomp (pins : JConfigPinsS R cfg) (dom : (startMsg cfg.domain).length ≤ L)
    (fit : 64+((cfg.hw cfg.hdr).shape.length+(cfg.hw cfg.hdr).params.length+(cfg.hw cfg.hdr).chunk.length+84) ≤ L)
    (sh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin ((frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit).FM W).k → Dig) (verdict : ℕ)
    (x : JAdmInput R) (hx : classifySpecP R x.1=some verdict) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let B0 := frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit
    (B0.FM W).out x cs v = frameSeqBuild B0 dom sh hx0 pins W v verdict
      (((ZkSDXBV1.bvView B0 dom sh hx0 pins W v verdict ⟨x.1,hx⟩ cs),
        (fun s => (d2At B0 dom sh hx0 pins W v verdict s).view ⟨x.1,hx⟩
          (proofCoins B0 dom sh hx0 W v cs) (cs.1.2 s))),cs.2) := by
  classical
  let B0 := frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit
  let y : AdmissibleFor R verdict := ⟨x.1,hx⟩
  let z : (proofRetainedL1 B0 dom sh hx0 W v × FrameSeqL2) × JTowerSaltCoins :=
    ((ZkSDXBV1.bvView B0 dom sh hx0 pins W v verdict y cs,
      fun s => (d2At B0 dom sh hx0 pins W v verdict s).view y (proofCoins B0 dom sh hx0 W v cs) (cs.1.2 s)),cs.2)
  change (B0.FM W).out x cs v = frameSeqBuild B0 dom sh hx0 pins W v verdict z
  by_cases hg : goodAt B0 dom sh hx0 W v
  · let hc : Nonempty (AdmissibleFor R verdict) := ⟨y⟩
    obtain ⟨e,he,hseq⟩ := frameSeq_ready B0 dom sh hx0 pins W v verdict hg hc y cs
    have hxy : asAdm y=x := by apply Subtype.ext; rfl
    have hex : EndsOk hL R hR hW hIn hOut cfg dom sh dBase x cs
        (fun _ => zeroDig) (extend (vJ B0 W v)) e := by
      simpa only [hxy] using he
    have hm := ZkSDXBO1.bo_ends_out_verdict pins dom fit sh W v verdict x hx cs (fun _ => zeroDig) e hex
    have hb := frameSeq_build_accept B0 dom sh hx0 pins W v verdict hg hc z
    have hp := congrArg (fun q : Except String JFrames =>
      (some (ZkSDXBO1.boStmt cfg (extend (vJ B0 W v)) verdict),frameSeqUnit q)) hseq
    exact hm.trans (hb.trans hp).symm
  · have hm := ZkSDXBO1.bo_model_out_H pins dom fit sh W v x cs (fun _ => zeroDig)
    have hs := frameSeq_run_stmt (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase)
      dom sh x cs (fun _ => zeroDig) (extend (vJ B0 W v))
    have hn : ¬ ((B1RunProg.jRunFixedProg L hL R hR hW hIn hOut cfg dom sh dBase x cs).res
        (fun _ => zeroDig) (extend (vJ B0 W v)) 0).2.isOk=true := by
      intro hok
      exact hg ((B1ShapeIndep.jAccepts_iff L hL R hR hW hIn hOut cfg dom sh dBase hx0 x cs
        (fun _ => zeroDig) (vJ B0 W v)).mpr hok)
    have hr := frameSeq_error_of_not_ok _ hn
    have hvd : B1RunProg.verdictOf x=verdict := Option.some.inj ((B1RunProg.hvOf x).symm.trans hx)
    have hp := congrArg (fun n => (some (ZkSDXBO1.boStmt cfg (extend (vJ B0 W v)) n),
      (.error () : Except Unit JFrames))) hvd
    have hb := frameSeq_build_refuse B0 dom sh hx0 pins W v verdict z hg
    exact (hm.trans (Prod.ext hs hr)).trans (hp.trans hb.symm)



/-- The error-type conversion preserves the entire accepted receipt. -/
theorem frameSeq_unit_ok {α : Type} (a : α) : frameSeqUnit (.ok a)=.ok a := rfl

/-- ACTUAL piece [D] on the inhabited-input branch: all original data families and proved all-v builder. -/
noncomputable def frameSeqDPartA (pins : JConfigPinsS R cfg) (dom : (startMsg cfg.domain).length ≤ L)
    (fit : 64+((cfg.hw cfg.hdr).shape.length+(cfg.hw cfg.hdr).params.length+(cfg.hw cfg.hdr).chunk.length+84) ≤ L)
    (sh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R)) :
    ZkSAsm.DPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB
      (frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit) :=
  let B0 := frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit
  ZkSDAsm.dPartA_of B0 (towSideAt B0 dom sh hx0) (ZkSD2Asm.hdOfAt B0) (epTot B0 dom sh pins)
    (d2At B0 dom sh hx0 pins) (frameSeqBuild B0 dom sh hx0 pins)
    (frameSeq_hdecomp (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase)
      pins dom fit sh hx0)



/-- The exact view-only input image used by the actual piece-[D] builder. -/
noncomputable def frameSeqInput : (proofRetainedL1 B hdom hsh hx0 W v × FrameSeqL2) × JTowerSaltCoins :=
  ((ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs,
    fun s => (d2At B hdom hsh hx0 hPins W v vd s).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 s)),cs.2)

/-- The constructed piece [D]'s ACTUAL build field is applied to its original retained image. -/
theorem frameSeq_dp_applies (pins : JConfigPinsS R cfg) (dom : (startMsg cfg.domain).length ≤ L)
    (fit : 64+((cfg.hw cfg.hdr).shape.length+(cfg.hw cfg.hdr).params.length+(cfg.hw cfg.hdr).chunk.length+84) ≤ L)
    (sh : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin ((frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit).FM W).k → Dig) (verdict : ℕ)
    (y : AdmissibleFor R verdict) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let B0 := frameSeqPart (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit
    (B0.FM W).out (asAdm y) cs v =
      (frameSeqDPartA (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit sh hx0).build W v verdict
        (frameSeqInput B0 dom sh hx0 pins W v verdict y cs) := by
  exact (frameSeqDPartA (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB) pins dom fit sh hx0).hdecomp_some W v verdict (asAdm y) y.2 cs

/-- Dropping the middle chain changes the ENTIRE ordered receipt for every frame payload. -/
def frameSeqControl : Prop :=
  ∀ (fi fo : Frame) (fm : Fin blocks → Frame),
    frameSeqFrames fi (List.ofFn fm) fo ≠ frameSeqFrames fi [] fo

theorem frameSeq_failure : frameSeqControl := by
  intro fi fo fm h
  have hl := congrArg List.length h
  simp only [frameSeqFrames,List.length_cons,List.length_append,List.length_ofFn,List.length_nil] at hl
  exact (by decide : (blocks+1+1 : ℕ) ≠ 0+1+1) (by omega)

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh admFit)

/-- The constructed nonempty piece [D] at the ACTUAL admitted deployed sample and public fits. -/
noncomputable def frameSeqAtS (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (hx0 : Nonempty (JAdmInput admRunS)) :
    ZkSAsm.DPartA (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) dBase rJ tJ rB tB
      (ZkSAInst.bPartA (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
        (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit) :=
  frameSeqDPartA (hL:=le_rfl) (hR:=admRunS_shieldU1) (hW:=admRunS_weightsValid)
    (hIn:=admRunS_inValid) (hOut:=admRunS_outValid) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB)
    CompleteSVJ.jConfigPinsS_adm admDom admFit admSh hx0

/-- REAL deployed accepting sample: the ACTUAL constructed DPartA.build at the original view image
agrees with the ACTUAL model and yields accepted 28-frame receipts for every admitted input/full coin.
The same builder's refusal/count discrimination and own missing-middle control are INSIDE the spec. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1=admTokS
  honestAccepts x := (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (W : Unit),
    let B0 := ZkSAInst.bPartA (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit
    let Dp := frameSeqAtS dBase rJ tJ rB tB ⟨x⟩
    ∃ v : Fin (B0.FM W).k → Dig,goodAt B0 admDom admSh ⟨x⟩ W v ∧
      ∀ (vd : ℕ) (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
        let arg := frameSeqInput B0 admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs
        (B0.FM W).out (asAdm y) cs v = Dp.build W v vd arg ∧
          ZkSDXBO1.boControl (Dp.build W v vd arg)) ∧ frameSeqControl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_,frameSeq_failure⟩
  intro dBase rJ tJ rB tB W B0 Dp
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B0 ⟨admX⟩ W
  refine ⟨v,ha,?_⟩
  intro vd y cs arg
  have hd := frameSeq_dp_applies (hL:=le_rfl) (hR:=admRunS_shieldU1) (hW:=admRunS_weightsValid)
    (hIn:=admRunS_inValid) (hOut:=admRunS_outValid) (dBase:=dBase) (rJ:=rJ) (tJ:=tJ) (rB:=rB) (tB:=tB)
    CompleteSVJ.jConfigPinsS_adm admDom admFit admSh ⟨admX⟩ W v vd y cs
  refine ⟨hd,?_⟩
  obtain ⟨e,_,_,hr⟩ := ZkSDXBO1.bo_ready CompleteSVJ.jConfigPinsS_adm admDom admFit admSh ⟨admX⟩ W v vd ha y cs
  have hc := ZkSDXBO1.bo_control CompleteSVJ.jConfigPinsS_adm admDom admFit W v (asAdm y) cs e hr
  exact (congrArg ZkSDXBO1.boControl hd).mp hc

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameSeq
