/-
The public SUV seal with the original probability targets and no remaining privacy witness input.
Both input-domain branches construct piece [D]; honest-run acceptance applies the literal total builder.
The pure encoder twins are used only through the proved original-program bridges on accepting branches
(R-ok to pure-ok); no inverse encoder bridge is assumed. Whole accepted endpoint payload equalities replace
per-claim reader reconstruction, so no actual_*_reader membership premise enters this construction.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFrameSeq
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXEM1
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ZkSSeal14

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSeal
open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifyArithP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV)
open ZK60.Lib.SegmentRun.JPrivacy.Leakage (jPublishedLeak)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinD111 (εJ_d111)


open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTowerSaltCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFrameSeq
  (frameSeqDPartA frameSeqControl frameSeq_failure)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (astJointRung astJointTail astBlkRung astBlkTail astJoint_coins_eq astBlk_coins_eq astKs astQs)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)

section Parts
variable {Hdr PB Theta : Type} (L : ℕ) (hL : 2^20 ≤ L)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks,b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
  (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (pins : SampleSJ.JConfigPinsS R cfg)
  (dom : cfg.domain = JDeployedConstsJ.jRunDomainBytes) (hp : JHdrPinS cfg.hw)

include hL hp in
/-- The original start/header shape fits from public header pins and the public length floor. -/
theorem sealShape : 48+abLabShape.length+(cfg.hw cfg.hdr).shape.length ≤ L := by
  have hfit := ZkSAsm.hfitS L hL R cfg hp
  have hlab : abLabShape.length ≤ 100 := by decide
  omega

/-- Total piece [D], with both domain branches constructed internally from public premises. -/
noncomputable def dPartS : ZkSAsm.DPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB
    (ZkSAsm.bPartS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB pins dom hp) := by
  classical
  exact if hx : Nonempty (JAdmInput R) then
    frameSeqDPartA (hL:=hL) (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (dBase:=dBase)
      pins (ZkSAsm.hdomS L hL R cfg dom) (ZkSAsm.hfitS L hL R cfg hp) (sealShape L hL R cfg hp) hx
    else ZkSDXEM1.emptyDPartA _ hx

/-- The actual restricted witness, with all decomposition fields supplied by the total constructor. -/
noncomputable def restrictedWitness : ZkSAWit.JDeployedB1WitnessSA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB :=
  ZkSAsm.assembleS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB pins dom hp
    (dPartS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB pins dom hp)
end Parts

section Image
variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2^20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks,b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R}
  {dBase : ShieldSample.Draws} {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : ZkSAInst.BPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (Dp : ZkSAsm.DPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB B)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ) (y : AdmissibleFor R vd)
  (cs : JFullSaltedCoins rJ tJ rB tB)

/-- Exact retained input image of the literal piece-[D] fields, including original all-rung coin casts. -/
noncomputable def sealImage :
    (JNativeL1View jInstalledEpSpec astKs (astJointRung (Dp.jdOf W v))
      (fun k => astBlkRung (Dp.bdOf W v k)) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s))) × JTowerSaltCoins :=
  let c := jL1CoinsEquiv (astJoint_coins_eq rJ (astJointRung (Dp.jdOf W v)) tJ (astJointTail (Dp.jdOf W v)))
    (fun k => astBlk_coins_eq (rB k) (astBlkRung (Dp.bdOf W v k)) (tB k) (astBlkTail (Dp.bdOf W v k))) cs.1.1
  (((Dp.D1 W v vd).view y c,fun s => (Dp.D2 W v vd s).view y c (cs.1.2 s)),cs.2)

/-- The original model equals this builder at its actual retained input image for every vector and input. -/
theorem seal_image_applies :
    (B.FM W).out (asAdm y) cs v = Dp.build W v vd (sealImage B Dp W v vd y cs) :=
  Dp.hdecomp_some W v vd (asAdm y) y.2 cs
end Image

section Seal

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R) (geom : ZK60.Lib.SegmentRun.JPrivacy.Leakage.JChunkGeom)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- The original public SUV production-ready statement and probability budgets, with piece [D] constructed. -/
noncomputable def sealSUV15 :=
  fun (hdom : cfg.domain = JDeployedConstsJ.jRunDomainBytes)
    (hWeights : ∀ b ∈ R.blks,b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (dBase : ShieldSample.Draws)
    (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    hPV hVV hEF hPv hnI (h0 : o0.1.1 = []) hio
    (hRValid : R.Valid) (hPins : SampleSJ.JConfigPinsS R cfg) =>
  (ZkSSeal14.sealSUV14D Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 b0 o0 s0 nI hR geom
    hdom hWeights hIn hOut dBase rJ tJ rB tB hPV hVV hEF hPv hnI h0 hio hRValid hPins
    (dPartS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hdom hp) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (jPublishedLeak R geom)
      εcTarget εJ_d111 εsTarget εzkTarget)
end Seal

/-- The public-premise combined SUV seal, with the original targets and no remaining decomposition binder. -/
theorem jDeployedSUV_productionReadyL15 : type_of% @sealSUV15 := @sealSUV15

/-- A deliberately broken builder erases its entire receipt while preserving the statement. -/
def sealEraseReceipt {Hdr : Type} (out : Option (ClsStmt Hdr) × Except Unit JFrames) :
    Option (ClsStmt Hdr) × Except Unit JFrames := (out.1,.ok [])

/-- Receipt erasure falsifies the actual decomposition equality on an accepted original receipt. -/
theorem seal_erase_failure {Hdr : Type} (out : Option (ClsStmt Hdr) × Except Unit JFrames)
    (hc : ZkSDXBO1.boControl out) : out ≠ sealEraseReceipt out :=
  hc.2.2 out.1 [] (by decide)

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jDeployedConfigS_dom)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh admFit)

/-- Public-premise satisfiability and the literal total Dp.build's accepted original receipt at the SAME real sample.
All admitted inputs/full coins are covered. Refusal and frame-count discrimination apply to that builder output. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1=admTokS
  honestAccepts x := (type_of% FinSl10.pubSatAdm) ∧
    (∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
      (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (W : Unit),
      let cfg := jDeployedConfigS admRunS
      let pins := CompleteSVJ.jConfigPinsS_adm
      let dom := (jDeployedConfigS_dom (R:=admRunS)).1
      let hp := (SWSdP.hpS_deployed admRunS (2^20) le_rfl).1
      let B0 := ZkSAsm.bPartS (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
        admRunS_inValid admRunS_outValid cfg dBase rJ tJ rB tB pins dom hp
      let Dp := dPartS (2^20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid
        admRunS_inValid admRunS_outValid cfg dBase rJ tJ rB tB pins dom hp
      ∃ v : Fin (B0.FM W).k → Dig, ZkSD2Asm.goodAt B0 admDom admSh ⟨x⟩ W v ∧
        ∀ (vd : ℕ) (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
          let arg := sealImage B0 Dp W v vd y cs
          (B0.FM W).out (asAdm y) cs v = Dp.build W v vd arg ∧
            ZkSDXBO1.boControl (Dp.build W v vd arg) ∧
            (B0.FM W).out (asAdm y) cs v ≠ sealEraseReceipt (Dp.build W v vd arg)) ∧ frameSeqControl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,FinSl10.pubSatAdm,?_,frameSeq_failure⟩
  intro dBase rJ tJ rB tB W cfg pins dom hp B0 Dp
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B0 ⟨admX⟩ W
  refine ⟨v,ha,?_⟩
  intro vd y cs arg
  have hd := seal_image_applies B0 Dp W v vd y cs
  obtain ⟨e,_,_,hr⟩ := ZkSDXBO1.bo_ready pins admDom admFit admSh ⟨admX⟩ W v vd ha y cs
  have hc := ZkSDXBO1.bo_control pins admDom admFit W v (asAdm y) cs e hr
  have hb := (congrArg ZkSDXBO1.boControl hd).mp hc
  exact ⟨hd,hb,fun h => seal_erase_failure _ hb (hd.symm.trans h)⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSeal
