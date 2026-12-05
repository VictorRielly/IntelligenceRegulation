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

/-! ## 4. Non-vacuity -/

/-- The component's non-vacuity (gate convention): `KnowJO`'s witness and fixtures, and OUT-C's discharged opening
bound's value below `1` at `q = 2^64` (`BndO.jsoEpsOut_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := KnowJO.nonVacuitySpec.Fixture
  premises x := KnowJO.nonVacuitySpec.premises x
  honestAccepts x := KnowJO.nonVacuitySpec.honestAccepts x ∧ jsoEpsOut (2 ^ 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, hp, hh⟩ := KnowJO.nonVacuity
  exact ⟨x, hp, hh, jsoEpsOut_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
