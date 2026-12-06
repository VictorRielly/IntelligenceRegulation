/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 3 (profile J, `w16b6j-dev-v1`): **the composed run
statement with BOTH stage opening premises DISCHARGED** (`jrun_knowledge_stagesJF`).

`KnowJO.jrun_knowledge_stagesJO` (IN-C's opening premise already discharged by `jso_bndIH`) with `hopenOut :=
StageOpen.BndO.jso_bndO` (the opening lane's, at the H-tower) and `εOutOpen := jsoEpsOut qO` (`= u126 qO 3932161`), at
J's installed OUT-C (`jcsVoJ … b`, W16R2/U1's `shdU1_outcV`): OUT-C's `A`/`H` opening contracts `jcsPAO`, `jcsPHO`
(`rcPcsAt` at the verifier's `pcsVerify`, `RunOpenGeoStage.rcPcsAt_stage`), `S = 8` masks, claim counts `nA`, `nH` of
U1's registered contract `shdU1_Oout`, the decoded group counts from J's OUT-C decoder (`jcsj_outGroups`), the profile's
squeeze runs (`jcsj_PO_sqs`), the run header's squeeze count on the traces (`StageOpen.SqO.jso_preSq26` with the IN-C
count `hin` and the block count `1091`, `jcInst_blkCountH`, `jcInst_blkSq`), and the remaining block / decoder facts
as in `InstJ`.

Named premises added against `jrun_knowledge_stagesJO` (none carries a conclusion): `hq102O : qO + 1 ≤ 2^102`, and the
two header-size fits of OUT-C's profile `hsqO`, `hlenO`. Removed: `hopenOut`, `εOutOpen`, `rHO`, `SO`. So the stage
terms `hIn`/`hOut` at installed J carry NO opening premise; what stays named: `hcl` (`CloseIn`, ruling (c)), `hb`
(premise (d), `vdChk_le`), `hep`, `hPV`, `hPvO`, `hVV`, the instance's decoder equations, the header fits and budget
ranges, and the closure lane's terms (`hJ`, `hFirst`, `hLater`, `f`). `EpOkP` open.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `KnowJO`'s, plus `jsoEpsOut (2^64) < 1` (`BndO.jsoEpsOut_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4F
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJointJ
import ZK60Formal.JRunWide
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH (jcBlkJH jcQbJH jcBlkJH_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH (jcInst_blkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_canon_in)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsViJ jcsVoJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ (jcsEpsInJ jcsEpsOutJ jrun_knowledge_stagesJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn jsoEpsIn_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH (jso_bndIH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX (jso_canonX_in)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role JointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jso_bndO jsoEpsOut jsoEpsOut_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO (JsoPcsA JsoPcsH jsoPO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO (jso_preSq26)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO (jcsPJ jcsGsJ jcsIcJ jrun_knowledge_stagesJO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_canon_out jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsj_outGeom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jcInst_blkCountH jcInst_hfitBH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcInst_hPm jcCnt_sums w16shield_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep (jcInst_blkSq)
open scoped ENNReal

/-! ## 1. J's installed OUT-C opening contracts -/

/-- OUT-C's `A` opening contract at the installed verifier (`rcPcsAt` at its `pcsVerify`). -/
abbrev jcsPAO (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow b : ℕ) :
    JsoPcsA (jcsVoJ tag Rp wDigest bOutRow b) :=
  rcPcsAt (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    (jcsVoJ tag Rp wDigest bOutRow b).pcsVerify H .a root cl o t) tag 12 2 256
    (jcsVoJ tag Rp wDigest bOutRow b).lay.aRows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num)

/-- OUT-C's `H` opening contract at the installed verifier. -/
abbrev jcsPHO (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow b : ℕ) :
    JsoPcsH (jcsVoJ tag Rp wDigest bOutRow b) :=
  rcPcsAt (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    (jcsVoJ tag Rp wDigest bOutRow b).pcsVerify H .h root cl o t) tag 12 2 256
    (jcsVoJ tag Rp wDigest bOutRow b).lay.hRows (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num)

/-- OUT-C's profile part at the installed instance (`ProfO.jsoPO`: eight masks, U1's claim counts, the geometry's groups). -/
abbrev jcsPOJ (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig)
    (bOutRow b : ℕ) : RtPart :=
  jsoPO (jcsVoJ tag Rp wDigest bOutRow b) 8 (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nA
    (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nH (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.aGroups
    (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.hGroups (jcsPAO tag Rp wDigest bOutRow b) (jcsPHO tag Rp wDigest bOutRow b)

section NumO

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow b : ℕ)

theorem jcsj_PAO_rows : (jcsPAO tag Rp wDigest bOutRow b).rows = 76 := (shdP_outcLay_nums Rp wDigest).1

theorem jcsj_PHO_rows : (jcsPHO tag Rp wDigest bOutRow b).rows = 38 := (shdP_outcLay_nums Rp wDigest).2.1

/-- The installed OUT-C opening contracts meet `RkPcsAt ogStage` (`RunOpenGeoStage.rcPcsAt_stage`). -/
theorem jcsj_Oc_pcs {K : Type} [Field K] [Algebra GF K] (U : K) :
    RkPcsAt U tag ogStage (jcsPAO tag Rp wDigest bOutRow b) ∧ RkPcsAt U tag ogStage (jcsPHO tag Rp wDigest bOutRow b) :=
  ⟨rcPcsAt_stage U tag _ 12 _ (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num) rfl,
    rcPcsAt_stage U tag _ 12 _ (fun _ _ _ _ _ _ => rfl) (by norm_num) (by norm_num) rfl⟩

/-- OUT-C's profile squeeze runs are positive and at most `2^61` (`jso_bndO`'s `hsqs`). -/
theorem jcsj_PO_sqs (L : ℕ) (hL20 : 2 ^ 20 ≤ L) :
    ∀ n ∈ (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
  have hA := jcsj_PAO_rows tag Rp wDigest bOutRow b
  have hH := jcsj_PHO_rows tag Rp wDigest bOutRow b
  have hnA : (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nA = 29 := rfl
  have hnH : (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nH = 10 := rfl
  have hm : (jcsPAO tag Rp wDigest bOutRow b).m = 64 := rfl
  have hmH : (jcsPHO tag Rp wDigest bOutRow b).m = 64 := rfl
  intro n hn
  simp only [RtPart.sqs, jIncPart, jcsPOJ, jsoPO, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  rcases hn with ⟨-, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [hA, hH, hnA, hnH, hm, hmH]) <;> norm_num

end NumO

/-! ## 2. Facts on the run's traces -/

section Tr

variable {L : ℕ} {SrcC FP InSeg Blk WideClaims : Type}

/-- **The decoded `A` / `H` group counts** from J's OUT-C decoder (the `CoreShape` conjuncts of `jcspo_dec_shape`). -/
theorem jcsj_outGroups (gO : StageGeom) (Jg : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (hgt : gO.g.slots.length = gO.g.terms.length)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)} {G : QB L → Dig}
    (hRo : (R G).decodeOut = decodeJointOutBytes gO Jg expand) (T : JTrace E R I JT J tags cfg first l segs G) :
    T.outSeg.core.aOpen.groupVecs.length = gO.g.aGroups ∧ T.outSeg.core.hOpen.groupVecs.length = gO.g.hGroups := by
  have h := T.hdecOut
  rw [hRo] at h
  obtain ⟨plain, -, -, hp, -, -⟩ := decodeJointOutBytes_some gO Jg expand _ _ _ _ _ _ h
  obtain ⟨-, hsh⟩ := jcspo_dec_shape hgt hp
  exact ⟨hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2.1⟩

end Tr

/-! ## 3. OUT-C's opening premise at the installed instance, and the composed statement -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk WideClaims : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf} {Hdr : Type}

local notation "CinJp" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **OUT-C's opening premise at J's installed OUT-C** (`jso_bndO` with its instance premises discharged; the module
header lists them). -/
theorem jcsj_openOut (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L) (h64 : 64 ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow b : ℕ) (epRoot : Dig)
    (Jg : JointGeo) (expandO : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)) (l : ℕ)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b)))
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a pp : Dig)
      (d : JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) × Dig × Dig),
      decIn0 raw a pp = some d → (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRo : ∀ G, (R G).decodeOut
      = decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (qO : ℕ) (hqO : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))) ≤ qO)
    (hq102O : qO + 1 ≤ 2 ^ 102)
    (hsqO : sqN Rt.hdr + inSq + ZK60.J.blocks * 1091 + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).sq < 2 ^ 64)
    (hlenO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks
      + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).len ≤ 2 ^ 21) :
    JcsOpenBndOut U tag h64 key domain hs hL (jcsVoJ tag Rp wDigest bOutRow b)
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e (jcsPAO tag Rp wDigest bOutRow b).rows (jcsPHO tag Rp wDigest bOutRow b).rows 8 E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
        (decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
        (jcsVoJ tag Rp wDigest bOutRow b) ZK60.J.blocks)) (fun o : List Op => o) (jsoEpsOut qO) := by
  have hK : Fintype.card K = gP ^ 2 := by
    have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
      rw [← hK2]
      exact Module.card_eq_pow_finrank
    have hgP : Fintype.card GF = gP := ZMod.card gP
    rw [hcard, hgP]
  have hP := jcsj_Oc_pcs tag Rp wDigest bOutRow b U
  have hOo := shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow
  have hgtO : (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim).g.slots.length
      = (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim).g.terms.length := by
    rw [jcsj_outGeom tag Rp wDigest bOutRow b]
    exact hOo.hgt () b
  have hc : ∀ (j : ℕ) (raw : List UInt8) (b' p' : Dig) (dd : (Block.Core × Option (List UInt8)) × Dig),
      jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower j raw b' p' = some dd →
      ∀ (t : Tr) (G : QB L → Dig),
        sqN ((jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j dd.1 t).run G).1
          = 1091 := by
    intro j raw b' p' dd hdd t G'
    have hn : (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length = 23 := by
      rw [jPk_slots]
      exact w16shield_len
    have hd0' : d0.2.1.length = sumFrom (jCntA j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length
        ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jPk tag ioIn ioOut checkOpening Rp j).geom.slots.length + 1 := by
      rw [hn, (jcCnt_sums j).1, (jcCnt_sums j).2]
      exact hd0
    have h := jcInst_blkCountH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand
      maxTower bdig0 d0 j hd0' raw b' p' dd.1 dd.2 hdd t G'
    rw [(jcInst_blkSq tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).1] at h
    exact h.1
  exact jso_bndO (K := K) (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims)
    (JointProof := List UInt8) (E := E) (R := R) (JT := JT) (J := (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) (tags := tags)
    (cfg := jCfgV2 kOpen nttLog) (fH := F.fH) (l := l)
    U hU hK hbij key domain hs hL hL20 hL64 tag h64 (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
    epRoot (jcsVoJ tag Rp wDigest bOutRow b) 8 (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nA
    (shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).nH (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.aGroups
    (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.hGroups 14 (jcsPAO tag Rp wDigest bOutRow b)
    (jcsPHO tag Rp wDigest bOutRow b) hP.1 hP.2 rfl (shdP_outcLay_nums Rp wDigest).2.2.1
    (fun H core t ch recs acc t4 h hl => ⟨((shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).hcnt () b H core t ch recs acc t4 h hl).1,
      ((shdU1_Oout (Hdr := Unit) L hL20 tag Rp wDigest bOutRow).hcnt () b H core t ch recs acc t4 h hl).2.1⟩)
    (hOo.hgt () b) (fun k hk => (hOo.hgeomL () b k hk).1) (fun k hk => (hOo.hgeomL () b k hk).2)
    (by rw [jcsj_PAO_rows tag Rp wDigest bOutRow b]; omega) (by rw [jcsj_PHO_rows tag Rp wDigest bOutRow b]; omega)
    (by show 8 * (2 * 8 + 4) ≤ L; omega) (by norm_num)
    Rt (fun _ => tag) (fun _ => 23)
    (fun k => jcInst_hPm tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (fun k i hi => jPk_hgeom tag ioIn ioOut checkOpening Rp k i hi)
    (fun G k raw b p fr fin h => by
      rw [hRd G] at h
      exact jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
        (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _ h)
    jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (sqN Rt.hdr + inSq + ZK60.J.blocks * 1091) (jcsj_PO_sqs tag Rp wDigest bOutRow b L hL20) hsqO hlenO
    stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    (decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO) hRo
    Adv qa hAdv
    (fun G T j hj => jcInst_hfitBH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 hL20
      (F.fH (liftH G)) lim mLim expand maxTower R hRd G (T.blk j hj) (fun _ => 23))
    (fun G T => (jcspo_canon_out _ Jg expandO hgtO (hRo G) T).1)
    (fun G T => by
      have h := (jcspo_canon_out _ Jg expandO hgtO (hRo G) T).2
      rw [jcsj_outGeom tag Rp wDigest bOutRow b] at h
      exact h)
    (fun G T => jcsj_outGroups _ Jg expandO hgtO (hRo G) T)
    (jso_preSq26 Rt (fun _ => 23) bdig0 hbd st0 pos0 hst hpos decIn0 hdi
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
      (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
        bdig0 hRs d0) inSq 1091 (fun raw a pp d h => (hin raw a pp d h).2) hc)
    qO hqO hq102O

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE WITH BOTH STAGE TERMS AND BOTH STAGE OPENING PREMISES DISCHARGED**
(`jrun_knowledge_stagesJO` with `hopenOut := jcsj_openOut`, i.e. the opening lane's `jso_bndO`; the module header
lists the added and removed premises). -/
theorem jrun_knowledge_stagesJF (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L) (h64 : 64 ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (hPV : Rp.inp.Valid) (hVV : Rp.inp.V = 131072) (hPvO : Rp.out.Valid)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow b : ℕ) (hb : b ≤ 1)
    (cx0 : IncCtx) (epRoot : Dig)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (Jg : JointGeo) (expandO : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk
      WideClaims (List UInt8)))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk
      WideClaims (List UInt8)))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)) (l : ℕ)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
      (jcsVoJ tag Rp wDigest bOutRow b)))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hinI : ∀ seg : JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow), Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart (jcsPJ tag Rp embDigest bInRow)) (jIncData (jcsViJ tag Rp embDigest bInRow) cx0 seg.1)))
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (hdI : decIn0 = jDecIn (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec incoming)
    (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a pp : Dig) (d : JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) × Dig × Dig),
      decIn0 raw a pp = some d → (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRo : ∀ G, (R G).decodeOut
      = decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = [])
    (hRtL : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20) (hRtS : sqN Rt.hdr + inSq + 28210 < 2 ^ 64)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k))
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k)
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (hms : ∀ k cu rt ts, (bi k).msX cu rt ts
      = Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U jcsEv k (csAH4 k) (xc4J xJ))
    (n0I n0O : ℕ) (hn0I : n0I ≤ Rt.hdr.length + 4 + 20)
    (hn0O : n0O ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
      kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + 8)
    (qI ℓI : ℕ) (hqI : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ qI)
    (hℓI : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓI)
    (qO ℓO : ℕ) (hqO : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))) ≤ qO)
    (hℓO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen (jcsVoJ tag Rp wDigest bOutRow b).bp 0 (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.slots ≤ ℓO)
    (hcl : ∀ G : QB L → Dig,
      let C := shdP_cin Hdr tag
      let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
      CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hep : epRoot = s.inRoot) (hsq : sqN (clsHdrOf hw s) + (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart (jcsPJ tag Rp embDigest bInRow)).len ≤ 2 ^ 21) (hq102 : qI + 1 ≤ 2 ^ 102)
    (hq102O : qO + 1 ≤ 2 ^ 102)
    (hsqO : sqN Rt.hdr + inSq + ZK60.J.blocks * 1091 + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).sq < 2 ^ 64)
    (hlenO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).len
      ≤ 2 ^ 21)
    (εJ : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U jcsEv (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) F.fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) F.fH G).base G) ≤ εlater k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (f : ∀ k, k < blocks → JcBlk4NH U key domain hs hL fams π ix ιL πL κL xJ k (bi k) F.fH) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
            (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
              (jcsVoJ tag Rp wDigest bOutRow b))
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
            (jcSegs Adv) U jcsEv (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
            (fun G t => ((CinJp tag).decodeIn
              (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
                (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
              ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ
        + jcsEpsInJ U hbij tag h64 key domain hs hL Rp embDigest bInRow Rt.hdr.length Rt.rootPos n0I (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows xJ qI ℓI
            (jsoEpsIn qI)
        + jcsEpsOutJ U hbij tag h64 key domain hs hL Rp wDigest bOutRow b
            (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
              nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2) Rt.rootPos n0O (jcsPHO tag Rp wDigest bOutRow b).rows xJ qO ℓO (jsoEpsOut qO)
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k
          + jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))))
          + (if h : k < blocks then (f k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0)
          + (if h : k < blocks then (f k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0)
          + (if h : k < blocks then (f k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k,
                jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (f k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k,
              jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0) := by
  have hO2 := jcsj_openOut U hU hK2 hbij key domain hs hL hL64 hL20 h64 tag ioIn ioOut checkOpening Rp embDigest bInRow
    wDigest bOutRow b epRoot Jg expandO E R JT l srcEval tags kOpen nttLog first0 F Rt stmtD0 hsd bdig0 hbd st0 pos0 hst
    hpos decIn0 hdi inSq hin lim mLim expand maxTower hRd hRs hRo d0 hd0 Adv qa hAdv qO hqO hq102O hsqO hlenO
  rw [jcsj_PAO_rows tag Rp wDigest bOutRow b] at hO2
  exact jrun_knowledge_stagesJO U hU hK2 hbij key domain hs hL hL64 hL20 h64 tag ioIn ioOut checkOpening Rp hPV hVV hPvO embDigest bInRow wDigest bOutRow b hb cx0 epRoot geomOk pfx limit segTrailer opDec incoming Jg expandO E R JT l srcEval tags kOpen nttLog first0 F Rt hw s hhdr hinI stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi hdI inSq hin lim mLim expand maxTower hRd hRs hRo d0 hd0 o0 ho0 hRtL hRtS Adv qa hAdv xJ fams hF hW h24 bi hbiA hjp hhl hjpos hms csAH4 hcs n0I n0O (jcsPHO tag Rp wDigest bOutRow b).rows 8 hn0I hn0O qI ℓI hqI hℓI qO ℓO hqO hℓO (jsoEpsOut qO) hO2 hcl hep hsq hlen hq102 εJ εfirst εlater hJ hFirst hLater π ix f

end End

/-! ## 4. Closed J7 Run Soundness (`FinJ4F` + `FirstJointJCov` + `LaterJointJ` + `CBStg`) -/

section ClosedJ7

variable {PB FPj : Type} {Vi : IncV} {p : RtPart} {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At jb4Base JcCsIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (PosN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB budB εJ budN sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB sumSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT eSupJ hBL_pfx hBRL_J_CT ctInW_wdCT_disj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (JcBrH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (WinsL vTotFL ctInW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF forestOC_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ guessJ_prob_le)
open ZK60.Lib.SegmentRun.JTower (JFirst idxCnt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J hqBJ
  W2GoodJ hLaterJ_inst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU xPair0)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (hFirstJ_inst noCollB traceBindAbs traceFirstFromSq
  forestJ1 jointSrcV jointSrcFlat)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)

/-- **CLOSED J7 CENSUS OPENING BOUND** (`jrun_knowledge_stagesJF`'s `hJ` / `CBStg`'s census side event):
wires `JRunSound.jopen_bound`, `JRunWide.jEvalClaims_trace` / `censusTrue_of_wideTrue`,
`FirstJointJCov.hFirstJ_inst` (which plugs `FirstJointJ.JointFirstBad` into `FirstJointJ.hFirstJ_of_cover`),
and `LaterJointJ.hLaterJ_inst` (which plugs `LaterRbrJ.ljCsF_rbr`) at `(iEH (entryAt ...), iR, iB, iI, iBT, iJT)`. -/
theorem jcs_census_bound_J7
    {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hL384 : 384 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8)
    (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB)
    (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hEv : ∀ G, (iR V Ic G).evalClaims = jEvalClaims)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows (Adv.runLog G).2 fr.nextRoot)
    -- Later-rungs parameters for `LaterJointJ.hLaterJ_inst`
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm)
    (e2J e3J B2J B3J : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
    (dur : Fin (2 ^ s2J.codeLog) → K)
    (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K)
    (dun : Fin (2 ^ s3J.codeLog) → K)
    (dDn : Fin (2 ^ sBJ.codeLog) → K)
    (dMn : Fin (2 ^ sBJ.codeLog) → K)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (kB : Option Dig) (εmax : ℝ≥0∞) (sHd nH : ℕ)
    {α β : Type}
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ForestJ.ItF R Ks L)))
    (fk : α → List (List UInt8)) (hAdvA : Adv = Ar.bind (fun o => OC.ret (fk o)))
    (Wd : RunFS.Wins Unit ι (ForestJ.ItF R Ks L) (QB L) Dig α) (hd : α → List (ForestJ.ItF R Ks L))
    (hntt : 18 ≤ V.nttLog)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hsh : HdShape hd (WinSt.stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (WinSt.stepsF R Ks L off Wf hW hW64).items).length ≤ nH)
    {d2J : ℕ} (henc2 : Function.Injective (ljEncB (K := K) s2J hn2J))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2J hn2J)) d2J)
    (h22 : 2 * e2J < d2J)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2J hn2J)) e2J B2J)
    {d3J : ℕ} (henc3 : Function.Injective (ljEncB (K := K) s3J hn3J))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3J hn3J)) d3J)
    (h23 : 2 * e3J < d3J)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3J hn3J)) e3J B3J)
    {dBJ : ℕ} (hAJ : 1 ≤ AJ)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) eBJ AJ)
    (hencB : Function.Injective (ljEncB (K := K) sBJ hnBJ))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) dBJ)
    (h2B : 2 * eBJ < dBJ) (heBA : eBJ = eAJ)
    (hL2 : 8 * s2J.lanes ≤ L) (hL3 : 8 * s3J.lanes ≤ L) (hLB : 8 * sBJ.lanes ≤ L)
    (hLm : 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn P')
      ((ljCsF U hbij J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd ())
    (hchs : ∀ o, ∃ h0, (Wd.root (), h0) ∈ chs o ∧ Wd.heads () o <+: h0)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hW hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hW hW64) (chs o) ≤ nV)
    (B : ℝ≥0∞)
    (hB : ∀ G o, RunFS.vTotF (ForestJ.forestJ R Ks L st hinj hst)
      (WinSt.stepsF R Ks L off Wf hW hW64) Wd G [] (chs o) ≤ B)
    (qaLater : ℕ) (hAr : Ar.Bounded qaLater)
    (Vx : List (List UInt8) → OC (QB L) Dig β) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : (Adv.bind Vx).Bounded TV)
    (Xo : (QB L → Dig) → Prop) (εXo : ℝ≥0∞) (hXoB : prH Xo ≤ εXo)
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
        (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replay (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replay (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE J a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
          s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 V.tags h64 kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G)) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcV V.tags L (by omega) U
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) U jcsEv X G)
      ≤ ((qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95)
        + (((qaLater : ℝ≥0∞) * εmax + B + collBound (qaLater + nV) Dig + collBound (qaLater + nV + 1) Dig)
          + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))) := by
  intro A_xev r_xev X
  have hlink : ∀ G,
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      (∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
          (iBT V G) (iJT V G) blocks (Adv.run G),
        WideTrue U jcsEv (X G) T.wc) →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) U jcsEv X G := by
    intro G _ hwT T
    have he := T.heval
    rw [hEv G, jEvalClaims_trace T, Option.some.injEq] at he
    obtain ⟨-, hinv, -⟩ := T.census_entries
    have hwt := hwT T
    rw [← he] at hwt
    exact censusTrue_of_wideTrue U hU jcsEv (X G) T.c hinv hwt
  have hFst := hFirstJ_inst hcardK U hU hbij hL384 hLJ key domain V base hw s Ic Adv qa hAdv hqa
    PreOC qPre hPre hqPre hPre_no_trace hPre_match hPre_w2 e2J
  have hLat := hLaterJ_inst U hU hbij J a₃F labF mw tsOf e2J e3J B2J B3J Wf a2 b2a a3 b3a kk eBJ AJ eAJ aB aP
    hasMsgB labB relB hmP labP h64 dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
    key domain hL kB εmax sHd nH V base hw s Ic Adv Ar chs fk hAdvA Wd hd hntt hp heF hm2 ht0
    ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hl0 hmP0 hlP hs0 hsh hhb
    henc2 hd2 h22 hmca2 henc3 hd3 h23 hmca3 hAJ hcaB hencB hdB h2B heBA
    hL2 hL3 hLB hLm hwin hchs ℓ hℓ nV hnV B hB qaLater hAr Vx rW r3f rBf rMf TV hCmV Xo εXo hXoB hF
  exact jopen_bound _ _ _ (W2GoodJ U (by omega) key domain V base hw s Ic Adv e2J) _ _ hlink hFst hLat

open Classical in
/-- **CLOSED J7 RUN SOUNDNESS (`FinJ4F.jrun_JH4F` + `CBSegL` + `CBStg.cbCen_cover`)**:
discharges `hcCen` directly via `CBStg.cbCen_cover` against `εCen` (bounded by `jcs_census_bound_J7`), and evaluates
`FinJ4F` under `CBSegL` 1x `c_T` charging and D105 budgets (`rhsJ_CBSegL_le`). -/
theorem jrun_JH4F_closed_cen_d105 {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB) {Hdr : Type} (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he : ∀ w τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF R Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p V J nB cfg F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ R Ks L st hinj hst) (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl (cr k))).inW w P τ)
    (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K') (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) ev X b4)
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (εCen : ℝ≥0∞)
    (hCen : prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G
      ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G) ≤ εCen)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hcFirst : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hcLater : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) (X G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + εCen := by
  let C := ForestJ.forestJ R Ks L st hinj hst
  let Stp := WinSt.stepsF R Ks L off Wf hWf hW64
  let vF := vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0
  let ctP : Fin blocks → List (QB L × Dig) → List (ForestJ.ItF R Ks L × Dig) → Prop :=
    fun k => ctInW C (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl (cr k)
  let Cm := runF C Stp (Adv.bind vF) chs
  let Xg : (QB L → Dig) → Prop := fun G => FreshHitQ (guessTgtJ R Ks st hinj hst) (Cm.runLog G).2
  let CenBad : (QB L → Dig) → Prop := fun G =>
    RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G
    ∧ ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) U ev X G
  let Xw' : JWin5 → (QB L → Dig) → Prop := fun w G =>
    if w = (.inl .census : JWin5) then CenBad G else Xw w G
  have hdisj : ∀ k₁ k₂ P τ, ctP k₁ P τ → ctP k₂ P τ → k₁ = k₂ :=
    fun k₁ k₂ P τ h₁ h₂ => ctInW_wdCT_disj C _ iP iA f lbl cr hcr k₁ k₂ P τ h₁ h₂
  have hTwF' : ∀ G, ∀ k < blocks, (C.toEnc cT).vSumFrom eFst G [] ((hT_hd G k).flatMap Stp.items)
      ≤ (budB .first : ℝ≥0∞) * uJ := by
    intro G k hk
    refine (hTwF G k hk).trans (le_of_eq ?_)
    simp only [capB, budB]; norm_num
  have hB : ∀ G : QB L → Dig,
      vTotFL C Stp (eSupJ Wd cR cT) G [] (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks ++
        chs ((Adv.bind vF).run G)) ≤ ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ :=
    hBL_pfx C Stp (eSupJ Wd cR cT)
      (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) chs
      (fun G => (Adv.bind vF).run G) (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hpfx
      (fun G => hBRL_J_CT C Stp Wd G cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks (le_refl _)
        hRT hAR hAT hPR hPT hroot eFst eLat heFst heLat bR (hRw G) hRbud (hTwF' G) (hTwL G))
  have hCmB : Cm.Bounded (qa + bVJ hdr p V J nB cfg F + nV) :=
    ((hA.bind (VLogF.vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).bind
      (fun o => (forestOC_bounded C Stp (chs o)).mono (hnV o))).mono (by omega)
  have hXgB : prH Xg ≤ uJ := by
    refine (guessJ_prob_le R Ks st hinj hst Cm (qa + bVJ hdr p V J nB cfg F + nV) hCmB).trans ?_
    have hD : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
    unfold uJ
    rw [hD, inv_two_pow_eq]
    refine natCast_div_le_div (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero) ?_
    let T := qa + bVJ hdr p V J nB cfg F + nV
    have hT : T ≤ 2 ^ 64 := by omega
    have hT1 : T + 1 ≤ 2 ^ 64 := by omega
    calc T * (T + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT1)
      _ = 1 * 2 ^ 256 := by norm_num
  have hXw_eq : ∀ w : JWin5, w ≠ .inl .census → Xw' w = Xw w := by
    intro w hw
    funext G
    simp only [Xw', ite_eq_right_iff]
    intro h
    exact False.elim (hw h)
  have hcCen' : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) G →
      ¬ CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U ev X G →
      evWin C Stp Wd (AsmInst.runP Adv vF) chs (.inl .census) G ∨ Xw' (.inl .census) G := by
    intro G hacc hnc
    simpa only [Xw', ↓reduceIte] using
      CBStg.cbCen_cover C Stp (AsmInst.runP Adv vF) chs _ _ G hacc hacc hnc
  have hmain := FinJ4F.jrun_JH4F (K := K') U hU key domain hs hL V base hw s Ic hdr cx0 J nB d0 tags cfg F o0
    C Stp Wd cR cT hRT hroot εJ he hdis ctP hdisj ((capB .first : ℝ≥0∞) * uJ) ((capB .later : ℝ≥0∞) * uJ)
    (fun _ => le_rfl) (fun _ => le_rfl) hround hstab chs hwin ℓ hℓ nV hnV Adv qa hA
    (fun G => repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) hℓr hposN hrep
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) hB Xg hcovL ev X fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    hBr hcsIO Xw' hcCen'
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcInLk G hacc hlk)
    (fun G hacc hcn hni hnl => by rw [hXw_eq _ (by decide)]; exact hcInSd G hacc hcn hni hnl)
    (fun G hacc hlk => by rw [hXw_eq _ (by decide)]; exact hcOutLk G hacc hlk)
    (fun G hacc hcn hno hnl => by rw [hXw_eq _ (by decide)]; exact hcOutSd G hacc hcn hno hnl)
    (fun k G hacc hfe hnb => by rw [hXw_eq _ (fun h => by cases h)]; exact hcFirst k G hacc hfe hnb)
    (fun k G hacc hle => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLater k G hacc hle)
    (fun k G hacc hme => by rw [hXw_eq _ (fun h => by cases h)]; exact hcM k G hacc hme)
    (fun k G hacc hse => by rw [hXw_eq _ (fun h => by cases h)]; exact hcSc k G hacc hse)
    (fun k G hacc hre => by rw [hXw_eq _ (fun h => by cases h)]; exact hcRel k G hacc hre)
    (fun k G hacc hle hnl => by rw [hXw_eq _ (fun h => by cases h)]; exact hcLk k G hacc hle hnl)
    (fun k G hacc hie => by rw [hXw_eq _ (fun h => by cases h)]; exact hcIO k G hacc hie)
  have hrhs := FinJ4F.rhsJ_CBSegL_le cR cT hRT qa (bVJ hdr p V J nB cfg F) nV hq64
    (∑ w : JWin5, (budN w : ℝ≥0∞) * uJ) le_rfl
    ((Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl (fun w hw => ?_))) hSide
      rw [hXw_eq w (Finset.ne_of_mem_erase hw)])
    (prH Xg) hXgB
  have hsplit : (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig
      + ∑ w : JWin5, prH (Xw' w)
      + prH Xg
    ≤ (qa : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ((56 : ℕ) : ℝ≥0∞) * max (sumSg (CBForest.rtJ cR cT) sgJB εJ cR)
        ((capB .first : ℝ≥0∞) * uJ + (capB .later : ℝ≥0∞) * uJ)
      + ∑ w : JWin5, (budN w : ℝ≥0∞) * uJ
      + collBound (qa + bVJ hdr p V J nB cfg F + nV) Dig
      + collBound (qa + bVJ hdr p V J nB cfg F + nV + 1) Dig
      + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w))
      + prH Xg + εCen := by
    rw [← Finset.add_sum_erase Finset.univ (fun w => prH (Xw' w)) (Finset.mem_univ (.inl .census))]
    have hcen0 : prH (Xw' (.inl .census)) ≤ εCen := by
      simpa only [Xw', ↓reduceIte] using hCen
    calc _ + (prH (Xw' (.inl .census)) + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)))
          + prH Xg
        = (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg)
          + prH (Xw' (.inl .census)) := by ring
      _ ≤ (_ + (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw' w)) + prH Xg) + εCen :=
        add_le_add_right hcen0 _
  exact hmain.trans (hsplit.trans (add_le_add_left hrhs εCen))

open Classical in
/-- **CLOSED WIRED J7 RUN SOUNDNESS (`FinJ4F.jrun_JH4F_wired` + `jcs_census_bound_J7`)**:
instantiates `FinJ4F.jrun_JH4F_wired` directly (which plugs `CBStg.cbCen_cover`, `later_winOK_of_ljCsF` /
`LaterRbrJ.ljCsF_rbr`, `hcFirst_of_bat_jB`, and `hcLater_of_facts_jB`) and discharges `hCen` with `jcs_census_bound_J7`
(which plugs `FirstJointJCov.hFirstJ_inst` and `LaterJointJ.hLaterJ_inst`). -/
theorem jrun_JH4F_closed_wired_d105
    {K' : Type} [Field K'] [Fintype K'] [Algebra GF K']
    (hcardK : Fintype.card K' = gP ^ 2)
    (U : K') (hU : U ^ 2 = algebraMap GF K' 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (h64 : 64 ≤ L) (hL384 : 384 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : WireVerify.PublicInstance PB) {Hdr : Type} (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (hEv : ∀ G, (iR V Ic G).evalClaims = jEvalClaims)
    (hdr : List Op) (cx0 : IncCtx) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut)
    {ι : Type} [DecidableEq ι] (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wd : RunFS.Wins JWin5 ι (ForestJ.ItF R Ks L) (QB L) Dig
      ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op))
    (cR cT cA cP : ι) (hRT : cR ≠ cT) (hAR : cA ≠ cR) (hAT : cA ≠ cT) (hPR : cP ≠ cR) (hPT : cP ≠ cT)
    (hroot : ∀ w, Wd.root w = CBForest.rtJ cR cT w)
    (he_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) → ∀ τ it, Wd.e w τ it ≤ εJ w)
    (hdis : ∀ (τ : List (ForestJ.ItF R Ks L × Dig)) w w' a b, Wd.root w = cR → Wd.root w' = cR →
      sgJB w = some a → sgJB w' = some b → Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b)
    (iP iA f : ℕ) (lbl : List UInt8) (cr : Fin blocks → ι) (hcr : Function.Injective cr)
    (hround_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) → ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs' : List (ForestJ.ItF R Ks L), τ.map Prod.fst = hs'.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((WinSt.stepsF R Ks L off Wf hWf hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab_other : ∀ w, (∀ k : Fin blocks, w ≠ .inr (k, .later)) →
      ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ForestJ.ItF R Ks L × Dig)) (qs : List (QB L)),
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ForestJ.ItF R Ks L) (ds : List Dig),
        (Wd.St w P (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds) ↔
          Wd.St w P' (τ ++ (WinSt.stepsF R Ks L off Wf hWf hW64).ents it ds)))
    (chs : ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      → List (ι × List (ForestJ.ItF R Ks L)))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, RunFS.fLen (WinSt.stepsF R Ks L off Wf hWf hW64) (chs o) ≤ nV)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (hq64 : qa + bVJ hdr p V J nB cfg F + nV + 1 ≤ 2 ^ 64)
    (hR_hd : (QB L → Dig) → List (ForestJ.ItF R Ks L))
    (hT_hd hA_hd hP_hd : (QB L → Dig) → ℕ → List (ForestJ.ItF R Ks L))
    (hpfx : ∀ G q, q ∈ chs ((Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items <+:
          r.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)
    (hℓr : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items).length ≤ ℓ)
    (hposN : ∀ G, PosN (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) G
      (repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks) 56 (Adv.runLog G).2
      ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2)
    (hrep : ∀ G, ∀ q ∈ repJ cR cT cA cP (hR_hd G) (hT_hd G) (hA_hd G) (hP_hd G) blocks,
      ∀ z ∈ OC.queries G (((ForestJ.forestJ R Ks L st hinj hst).toEnc q.1).chainOC
        (q.2.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((FinJ.vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 (Adv.run G)).runLog G).2).map Prod.fst)
    (eFst eLat : List (ForestJ.ItF R Ks L × Dig) → ForestJ.ItF R Ks L → ℝ≥0∞)
    (heFst : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .first)) (τ.map Prod.fst) then Wd.e (.inr (k, .first)) τ it else 0) ≤ eFst τ it)
    (heLat : ∀ (k : Fin blocks) τ it,
      (if Wd.inW (.inr (k, .later)) (τ.map Prod.fst) then Wd.e (.inr (k, .later)) τ it else 0) ≤ eLat τ it)
    (bR : JWin5 → ℝ≥0∞)
    (hRw : ∀ G w, Wd.root w = cR →
      cW (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64) Wd G w (cR, hR_hd G) ≤ bR w)
    (hRbud : ∀ w, Wd.root w = cR → bR w ≤ (budN w : ℝ≥0∞) * uJ)
    (hTwF : ∀ G, ∀ k < blocks,
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eFst G []
        ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (capB .first : ℝ≥0∞) * 10 * uJ)
    (hTwL : ∀ G, ∀ k < blocks, ((ForestJ.forestJ R Ks L st hinj hst).toEnc cT).vSumFrom eLat G []
      ((hT_hd G k).flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) ≤ (budB .later : ℝ≥0∞) * uJ)
    (hcovL : ∀ w H P τ qs pre it post,
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
        (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
          (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      NoCollL (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs →
      Wd.heads w (OC.run H (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((ForestJ.forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H []
        (pre.flatMap (WinSt.stepsF R Ks L off Wf hWf hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        (Adv.bind (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs)).2 →
      (wdCT Wd (fun k => ctInW (ForestJ.forestJ R Ks L st hinj hst) (ZK60.Lib.SegmentRun.JTowerSound.LaterKWin.toTFK R Ks L off) iP iA f lbl (cr k))).inW w P τ)
    (fams : List (ℕ × ℕ)) (hFm : ZK60.Circuit.FamsOK fams)
    (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (b4 : (k : ℕ) → BlkInst4 K' L SrcC FirstRungP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop)
    (lkIn lkOut : (QB L → Dig) → Prop)
    (hBr : JcBrH key domain (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) (jb4Base b4) fH)
    -- Census / joint-opening parameters for `jcs_census_bound_J7`
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ)
        (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars
        s2J.rows (Adv.runLog G).2 fr.nextRoot)
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (Jc : JFirst K' μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
    (tsOf : SxF × (Qc → K') → List WTerm)
    (e2J e3J B2J B3J : ℕ) (WfCen : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K')
    (dur : Fin (2 ^ s2J.codeLog) → K')
    (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K')
    (dun : Fin (2 ^ s3J.codeLog) → K')
    (dDn : Fin (2 ^ sBJ.codeLog) → K')
    (dMn : Fin (2 ^ sBJ.codeLog) → K')
    (Rcen : List UInt8 → Bool) (KsCen : Option Dig → Prop) [DecidablePred KsCen] (offCen : Option Dig → UInt64)
    {ιCen : Type} (stCen : ιCen → QB L) (hinjCen : Function.Injective stCen) (hstCen : ∀ c, decodeLink (stCen c).2.1 = none)
    (hWCen : ∀ k, 0 < WfCen k) (hW64Cen : ∀ k, WfCen k ≤ 2 ^ 64)
    (kB : Option Dig) (εmax : ℝ≥0∞) (sHd nH : ℕ)
    {αCen βCen : Type}
    (ArCen : OC (QB L) Dig αCen) (chsCen : αCen → List (ιCen × List (ForestJ.ItF Rcen KsCen L)))
    (fkCen : αCen → List (List UInt8)) (hAdvA : Adv = ArCen.bind (fun o => OC.ret (fkCen o)))
    (WdCen : RunFS.Wins Unit ιCen (ForestJ.ItF Rcen KsCen L) (QB L) Dig αCen)
    (hdCen : αCen → List (ForestJ.ItF Rcen KsCen L))
    (hntt : 18 ≤ V.nttLog)
    (hp : Jc.p = gP) (heF : HEq Jc.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : Jc.m2 = idxCnt Jc.t Jc.t) (ht0 : 0 < Jc.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K' s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hshCen : HdShape hdCen (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) sHd (a2 - 1))
    (hhbCen : ∀ a, ((hdCen a).flatMap (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen).items).length ≤ nH)
    {d2J : ℕ} (henc2 : Function.Injective (ljEncB (K := K') s2J hn2J))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K') s2J hn2J)) d2J)
    (h22 : 2 * e2J < d2J)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K') s2J hn2J)) e2J B2J)
    {d3J : ℕ} (henc3 : Function.Injective (ljEncB (K := K') s3J hn3J))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K') s3J hn3J)) d3J)
    (h23 : 2 * e3J < d3J)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K') s3J hn3J)) e3J B3J)
    {dBJ : ℕ} (hAJ : 1 ≤ AJ)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K') sBJ hnBJ)) eBJ AJ)
    (hencB : Function.Injective (ljEncB (K := K') sBJ hnBJ))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K') sBJ hnBJ)) dBJ)
    (h2B : 2 * eBJ < dBJ) (heBA : eBJ = eAJ)
    (hL2 : 8 * s2J.lanes ≤ L) (hL3 : 8 * s3J.lanes ≤ L) (hLB : 8 * sBJ.lanes ≤ L)
    (hLm : 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwinCen : IsLWinK2 Rcen KsCen stCen kB domain hL offCen WfCen
      (fun P' => ljCsF U hbij Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn P')
      ((ljCsF U hbij Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
        s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J WfCen
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) WdCen hdCen ())
    (hchsCen : ∀ o, ∃ h0, (WdCen.root (), h0) ∈ chsCen o ∧ WdCen.heads () o <+: h0)
    (ℓCen : ℕ) (hℓCen : ∀ o, ∀ q ∈ chsCen o, (q.2.flatMap (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen).items).length ≤ ℓCen)
    (nVCen : ℕ) (hnVCen : ∀ o, RunFS.fLen (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) (chsCen o) ≤ nVCen)
    (BCen : ℝ≥0∞)
    (hBCen : ∀ G o, RunFS.vTotF (ForestJ.forestJ Rcen KsCen L stCen hinjCen hstCen)
      (WinSt.stepsF Rcen KsCen L offCen WfCen hWCen hW64Cen) WdCen G [] (chsCen o) ≤ BCen)
    (qaLater : ℕ) (hArCen : ArCen.Bounded qaLater)
    (Vx : List (List UInt8) → OC (QB L) Dig βCen) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : (Adv.bind Vx).Bounded TV)
    (XoCen : (QB L → Dig) → Prop) (εXo : ℝ≥0∞) (hXoB : prH XoCen ≤ εXo)
    (hFCen : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G → ¬ XoCen G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr)
        (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replay (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replay (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE Jc a₃F labF V.nttLog ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ mw tsOf
          s2J s3J sBJ L Rcen KsCen offCen stCen hinjCen hstCen WfCen hWCen hW64Cen V.tags h64 kB kk
          a2 b2a a3 b3a aB aP WdCen () (ArCen.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G))
    -- Main run covers (including `.later` `WinOK` + `hFirstSub` + `hLaterSub`)
    (hcsIO : JcCsIO4 U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) jcsEv
      (fun G =>
        jointSrcFlat U (jointSrcV V.tags L (by omega) U
          (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
            ((Adv.bind PreOC).runLog G).2)
          (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig))) b4)
    (hLaterOK : ∀ k : Fin blocks, CBWd.WinOK (ForestJ.forestJ R Ks L st hinj hst)
      (WinSt.stepsF R Ks L off Wf hWf hW64) Wd (εJ (.inr (k, .later))) ℓ (.inr (k, .later)))
    (Xw : JWin5 → (QB L → Dig) → Prop)
    (hSide : (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (Xw w)) ≤ (sideN : ℝ≥0∞) * uJ)
    (hcInLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inLk) G
        ∨ Xw (.inl .inLk) G)
    (hcInSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U jcsEv
        (fun G =>
          jointSrcFlat U (jointSrcV V.tags L (by omega) U
            (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
              ((Adv.bind PreOC).runLog G).2)
            (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig))) G →
      ¬ InSat G → ¬ lkIn G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .inSd) G
        ∨ Xw (.inl .inSd) G)
    (hcOutLk : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G → lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outLk) G
        ∨ Xw (.inl .outLk) G)
    (hcOutSd : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) G →
      CensusOK (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) U jcsEv
        (fun G =>
          jointSrcFlat U (jointSrcV V.tags L (by omega) U
            (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
              ((Adv.bind PreOC).runLog G).2)
            (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig))) G →
      ¬ OutSat G → ¬ lkOut G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inl .outSd) G
        ∨ Xw (.inl .outSd) G)
    (hFirstSub : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evFirst U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs) k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .first)) G
        ∨ Xw (.inr (k, .first)) G)
    (hLaterSub : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      evLater key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .later)) G
        ∨ Xw (.inr (k, .later)) G)
    (hcM : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evM U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G)
    (hcSc : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evSc U key domain hs hL k.1 ((jcAt4H (b4 k.1) fH G).atG key domain hs hL G) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G)
    (hcRel : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V)
        (iJT V) blocks (fun G => Adv.run G) G →
      ¬ (¬ evRel U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G ∧ ¬ hlp k.1 G) →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .rel)) G
        ∨ Xw (.inr (k, .rel)) G)
    (hcLk : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evLk U key domain hs hL fams k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → ¬ hlp k.1 G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .lk)) G
        ∨ Xw (.inr (k, .lk)) G)
    (hcIO : ∀ (k : Fin blocks) G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G →
      evIO U key domain hs hL π ix k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G)
        (jointSrcFlat U (jointSrcV V.tags L (by omega) U
          (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
            ((Adv.bind PreOC).runLog G).2)
          (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig))) G →
      evWin (ForestJ.forestJ R Ks L st hinj hst) (WinSt.stepsF R Ks L off Wf hWf hW64)
        Wd (AsmInst.runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G) :
    prH (fun G : QB L → Dig => verifyReceiptH (liftH G) V (entryAt base domain key hw s) (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
          blocks (fun G => Adv.run G) jcsEv
          (fun G =>
            jointSrcFlat U (jointSrcV V.tags L (by omega) U
              (cutAt absAny (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)
                ((Adv.bind PreOC).runLog G).2)
              (match (Adv.bind PreOC).run G with | some (_, root, _, _) => root | none => zeroDig)))
          (jb4Base b4) InSat OutSat π ix G)
      ≤ ((qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95)
        + (((qa : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95)
          + (((qaLater : ℝ≥0∞) * εmax + BCen + collBound (qaLater + nVCen) Dig + collBound (qaLater + nVCen + 1) Dig)
            + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig)))) := by
  have hCen := jcs_census_bound_J7 hcardK U hU hbij h64 hL384 hLJ key domain hL V base hw s Ic hEv Adv qa hA
    (by omega) PreOC qPre hPre hqPre hPre_no_trace hPre_match hPre_w2 Jc a₃F labF mw tsOf e2J e3J B2J B3J WfCen a2
    b2a a3 b3a kk eBJ AJ eAJ aB aP hasMsgB labB relB hmP labP dVr dur dVn dun dDn dMn Rcen KsCen offCen stCen
    hinjCen hstCen hWCen hW64Cen kB εmax sHd nH ArCen chsCen fkCen hAdvA WdCen hdCen hntt hp heF hm2 ht0
    ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hl0 hmP0 hlP hs0 hshCen hhbCen henc2 hd2 h22 hmca2 henc3 hd3 h23 hmca3
    hAJ hcaB hencB hdB h2B heBA hL2 hL3 hLB hLm hwinCen hchsCen ℓCen hℓCen nVCen hnVCen BCen hBCen qaLater hArCen
    Vx rW r3f rBf rMf TV hCmV XoCen εXo hXoB hFCen
  exact FinJ4F.jrun_JH4F_wired (K' := K') U hU R Ks off Wf hWf hW64 key domain hs hL V base hw s Ic hdr cx0 J nB
    d0 tags cfg F o0 st hinj hst Wd cR cT cA cP hRT hAR hAT hPR hPT hroot he_other hdis iP iA f lbl cr hcr
    hround_other hstab_other chs hwin ℓ hℓ nV hnV Adv qa hA hq64 hR_hd hT_hd hA_hd hP_hd hpfx hℓr hposN hrep
    eFst eLat heFst heLat bR hRw hRbud hTwF hTwL hcovL jcsEv _ fams hFm hW h24 b4 fH InSat OutSat π ix hlp lkIn lkOut
    hBr hcsIO hLaterOK Xw _ hCen hSide hcInLk hcInSd hcOutLk hcOutSd hFirstSub hLaterSub hcM hcSc hcRel hcLk hcIO

/-- **Closed D105 J7 constant floor (`qa = 0`)**: `0 * 2^-100 + 2^-95 + 2^-95`. -/
noncomputable def d105ClosedFloor : ℝ≥0∞ :=
  (0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95

/-- **Companion strict `< 1` bound for the closed D105 J7 ceiling (`qa = 0`)**, and proof that D105
(`2^-95 + 2^-95 = 2^-94`) strictly exceeds `εsTarget 0 = 2^-100`. -/
theorem jrun_JH4F_closed_d105_lt_one :
    (0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1
    ∧ ¬ ((0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95 ≤ εsTarget 0) := by
  have h1 : (0 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 + (2⁻¹ : ℝ≥0∞) ^ 95
      = ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 95 : ℕ) : ℝ≥0∞) := by
    rw [zero_mul, zero_add, inv_two_pow_eq, ← ENNReal.add_div, Nat.cast_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)
  · rw [h1]
    intro hle
    have ht : εsTarget 0 = (1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞) := by
      simp [εsTarget, inv_two_pow_eq]
    rw [ht] at hle
    have hmul := mul_le_mul_left hle (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
    have hL : ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 95 : ℕ) : ℝ≥0∞) * (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 * 2 ^ 100 : ℕ) : ℝ≥0∞) := by
      rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), Nat.cast_mul]
    have hR : (1 : ℝ≥0∞) / ((2 ^ 100 : ℕ) : ℝ≥0∞) * (((2 ^ 95 : ℕ) : ℝ≥0∞) * ((2 ^ 100 : ℕ) : ℝ≥0∞))
        = ((2 ^ 95 : ℕ) : ℝ≥0∞) := by
      rw [mul_comm ((2 ^ 95 : ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [hL, hR] at hmul
    norm_cast at hmul

end ClosedJ7

/-! ## 5. Non-vacuity -/

/-- The component's non-vacuity (gate convention): `KnowJO`'s witness and fixtures, OUT-C's discharged opening
bound's value below `1` at `q = 2^64` (`BndO.jsoEpsOut_lt_one`), and `d105ClosedFloor < 1` together with
its negative control against `εsTarget 0 = 2^-100`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := KnowJO.nonVacuitySpec.Fixture
  premises x := KnowJO.nonVacuitySpec.premises x
  honestAccepts x := KnowJO.nonVacuitySpec.honestAccepts x ∧ jsoEpsOut (2 ^ 64) < 1
    ∧ d105ClosedFloor < 1 ∧ ¬ (d105ClosedFloor ≤ εsTarget 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, hp, hh⟩ := KnowJO.nonVacuity
  exact ⟨x, hp, hh, jsoEpsOut_lt_one, jrun_JH4F_closed_d105_lt_one.1, jrun_JH4F_closed_d105_lt_one.2⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
