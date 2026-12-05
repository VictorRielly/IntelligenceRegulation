/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 3 (profile J, `w16b6j-dev-v1`): **the composed run
statement with the stage terms discharged** (`jrun_knowledge_stagesJ`).

`RunBrM4H.jrun_knowledge_4bNHM` (the closure lane's installed endpoint) at J's installed stages
`I := jStageStepsS (liftH G) (jcsViJ …) p epRoot (jcsVoJ … b)`, `ev := jcsEv`, with the stage relations FIXED:
`InSat := jcsInRel Rp piB jcsPix0 tokX (jcX4 …)` (`tokX` the decoded input message, written inline) and
`OutSat := jcsOutRel Rp piB jcsPix0 b (jcX4 …)`, and its premises `hIn`, `hOut` DISCHARGED by `InstJ.jcsj_hIn`,
`InstJ.jcsj_hOut`, with the explicit errors `εIn := jcsEpsInJ …` (IN-C, at query budget `qI`, operation count `ℓI`)
and `εOut := jcsEpsOutJ …` (OUT-C, at `qO`, `ℓO`): opening term + slot term + define-draw term + LogUp term each.

Named premises added against `jrun_knowledge_4bNHM` (none carries a conclusion): `hopenIn` (`JcsOpenBndIn`, the opening
lane's `jso_bndI` at the H-tower when gated), `hopenOut` (`JcsOpenBndOut`, the opening lane's OUT-C discharge), `hcl`
(`CloseIn` for every oracle, ruling (c)), premise (d) `hb : b ≤ 1` (`vdChk_le`), `hPV : Rp.inp.Valid`,
`hPvO : Rp.out.Valid`, `hVV : Rp.inp.V = 131072` (W16R2's interim L63-7); the instance's definitional equations
`hdI` (the IN-C decoder is `jDecIn …`), `hRo` (the OUT-C decoder is `decodeJointOutBytes` at `jOutStageGeom`), `hhdr`,
`hinI` (both `rfl` at `JRunInst.jRtInst`); the free positions `n0I`, `n0O` with `hn0I`, `hn0O`; the budgets `hqI`,
`hℓI`, `hqO`, `hℓO` (parametric in the query budget, ruling 05:16:00Z). Removed: `hIn`, `hOut`, `InSat`, `OutSat`,
`εIn`, `εOut`, `ev`, `I`. `EpOkP` stays open (not part of the stage relations, ruling (b)).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `InstJ`'s (doom conjuncts inhabited, leading terms below `1`, premise
(d) inhabited and refutable).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH (jcBlkJH jcQbJH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jrun_knowledge_4bNHM)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcsRepO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenBndIn JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsViJ jcsVoJ jcsj_hIn jcsj_hOut)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role JointGeo)
open scoped ENNReal

/-! ## 1. The two stage errors, named -/

section Eps

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **IN-C's error at the installed instance** (`InstJ.jcsj_hIn`'s right side; `hl` the run header's length, `rootPos`
J's root position, `q`, `ℓ` IN-C's prover's budget and operation count). -/
noncomputable def jcsEpsInJ (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
    (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (bInRow hl rootPos n0 rH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (q ℓ : ℕ)
    (εInOpen : ℝ≥0∞) : ℝ≥0∞ :=
  (εInOpen
      + ((((q + ℓ + 1) * 4 : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
    + (((((q * 2
          + sqND (stgDefsV (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) 15 (hl + 4)
              (Block.absOfC (chainEncB key domain hs L hL))
            (sshΦIC U hbij tag h64 (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow)
              (jcsViJ tag Rp embDigest bInRow) n0 (hl + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e
              41 rH (jCsIOI U jcsEv xJ rootPos (endpointClaim tag L h64 key domain hs hL U))) sshDgI)) : ℕ)
            : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
      + ((((q * shdP_eI + 15 * shdP_eI) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))

/-- **OUT-C's error at the installed instance** (`InstJ.jcsj_hOut`'s right side; `H` OUT-C's header length on the
replay, `rootPos` J's root position, `q`, `ℓ` OUT-C's prover's budget and operation count). -/
noncomputable def jcsEpsOutJ (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
    (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig)
    (bOutRow b H rootPos n0 rH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (q ℓ : ℕ)
    (εOutOpen : ℝ≥0∞) : ℝ≥0∞ :=
  (εOutOpen
      + ((((q + ℓ + 1) * 5 : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
    + (((((q * 12
          + sqND (stgDefsV (shdU1_P0out tag Rp wDigest bOutRow) 2 H (Block.absOfC (chainEncB key domain hs L hL))
            (sshΦO U hbij tag h64 (shdU1_P0out tag Rp wDigest bOutRow) (fun _ => jcsVoJ tag Rp wDigest bOutRow b) n0
              H ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv xJ rootPos)) sshDgO)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
      + ((((q * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))

end Eps

/-! ## 2. The composed statement -/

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

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE WITH THE STAGE TERMS DISCHARGED**: `jrun_knowledge_4bNHM` at J's
installed stages, `InSat`/`OutSat` IN-C's and OUT-C's relations at the four-cut matrix `jcX4`, `hIn`/`hOut` by
`InstJ.jcsj_hIn`/`jcsj_hOut` (the module header lists the added and removed premises). -/
theorem jrun_knowledge_stagesJ (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L) (h64 : 64 ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (hPV : Rp.inp.Valid) (hVV : Rp.inp.V = 131072) (hPvO : Rp.out.Valid)
    -- J's installed stages (W16R2's registered IN-C / OUT-C) and the verdict (premise (d) NAMED)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow b : ℕ) (hb : b ≤ 1)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig)
    (Gs : StageGeom) (Ic : RtInc L (fun _ : Unit => jcsViJ tag Rp embDigest bInRow) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (Jg : JointGeo) (expandO : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) p) StageSeg Blk
      WideClaims (List UInt8)))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow) p) StageSeg Blk
      WideClaims (List UInt8)))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)) (l : ℕ)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    -- the run's schedule and the replay's components
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot
      (jcsVoJ tag Rp wDigest bOutRow b)))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hinI : ∀ seg : JInSeg (jcsViJ tag Rp embDigest bInRow) p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData (jcsViJ tag Rp embDigest bInRow) cx0 seg.1)))
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg (jcsViJ tag Rp embDigest bInRow) p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (hdI : decIn0 = jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming)
    (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a p' : Dig) (d : JInSeg (jcsViJ tag Rp embDigest bInRow) p × Dig × Dig),
      decIn0 raw a p' = some d → (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRo : ∀ G, (R G).decodeOut
      = decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
    (d0 : SrcC × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = [])
    (hRtL : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20) (hRtS : sqN Rt.hdr + inSq + 28210 < 2 ^ 64)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true)
    -- the 26 blocks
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
    -- the stages' free positions, query budgets and operation counts (parametric in the budget)
    (n0I n0O rHI rHO SI SO : ℕ) (hn0I : n0I ≤ Rt.hdr.length + 4 + 20)
    (hn0O : n0O ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
      kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + 8)
    (qI ℓI : ℕ) (hqI : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ qI)
    (hℓI : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓI)
    (qO ℓO : ℕ) (hqO : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))) ≤ qO)
    (hℓO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen (jcsVoJ tag Rp wDigest bOutRow b).bp 0 (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.slots ≤ ℓO)
    -- the stages' opening facts (the opening lane's) and the input commitment's closeness: NAMED
    (εInOpen εOutOpen : ℝ≥0∞)
    (hopenIn : JcsOpenBndIn U tag h64 key domain hs hL s (jcsViJ tag Rp embDigest bInRow) (Rt.hdr.length + 4)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rHI SI E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 0))
      (fun o : JOut => o.1.1) εInOpen)
    (hopenOut : JcsOpenBndOut U tag h64 key domain hs hL (jcsVoJ tag Rp wDigest bOutRow b)
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rHO SO E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
        (decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
        (jcsVoJ tag Rp wDigest bOutRow b) ZK60.J.blocks)) (fun o : List Op => o) εOutOpen)
    (hcl : ∀ G : QB L → Dig,
      let C := shdP_cin Hdr tag
      let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
      CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    -- the closure lane's remaining terms (unchanged)
    (εJ : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U jcsEv (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) F.fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) F.fH G).base G) ≤ εlater k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (f : ∀ k, k < blocks → JcBlk4NH U key domain hs hL fams π ix ιL πL κL xJ k (bi k) F.fH) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
            (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot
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
        + jcsEpsInJ U hbij tag h64 key domain hs hL Rp embDigest bInRow Rt.hdr.length Rt.rootPos n0I rHI xJ qI ℓI
            εInOpen
        + jcsEpsOutJ U hbij tag h64 key domain hs hL Rp wDigest bOutRow b
            (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
              nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2) Rt.rootPos n0O rHO xJ qO ℓO εOutOpen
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
  subst hdI
  have hRi : ∀ G, (R G).decodeIn
      = jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming := hdi
  have hIn := jcsj_hIn (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims) (JointProof := List UInt8)
    (E := E) (R := R) (JT := JT) (l := l)
    U hU hK2 hbij key domain hs hL hL20 hL64 tag h64 Rp hPV hVV embDigest bInRow p cx0 epRoot
    (jcsVoJ tag Rp wDigest bOutRow b) Gs Ic geomOk pfx limit segTrailer opDec incoming n0I rHI SI xJ
    ioIn ioOut checkOpening srcEval tags kOpen nttLog first0 F Rt hw s hhdr hinI hn0I
    stmtD0 hsd bdig0 hbd st0 pos0 hst hpos hRi lim mLim expand maxTower hRd hRs d0 o0 Adv qa hAdv qI ℓI hqI hℓI
    εInOpen hopenIn hcl
  have hOut := jcsj_hOut (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims)
    (E := E) (R := R) (JT := JT) (l := l)
    U hU hK2 hbij key domain hs hL hL20 hL64 tag h64 Rp hPvO wDigest bOutRow b hb
    (jcsViJ tag Rp embDigest bInRow) p epRoot n0O rHO SO xJ ioIn ioOut checkOpening srcEval tags kOpen nttLog first0 F
    Rt hn0O stmtD0 hsd bdig0 hbd st0 pos0 hst hpos _ hdi lim mLim expand maxTower hRd hRs d0 Jg expandO hRo
    Adv qa hAdv qO ℓO hqO hℓO εOutOpen hopenOut
  exact jrun_knowledge_4bNHM U hU hK2 key domain hs hL hL64 hL20 E R
    (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) p epRoot (jcsVoJ tag Rp wDigest bOutRow b))
    JT l tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F
    Rt stmtD0 hsd bdig0 hbd st0 pos0 hst hpos _ hdi inSq hin lim mLim expand maxTower hRd hRs d0 hd0 o0 ho0 hRtL hRtS
    Adv qa hAdv jcsEv xJ fams hF hW h24 bi hbiA hjp hhl hjpos hms csAH4 hcs
    (fun G => jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
      (fun G t => ((CinJp tag).decodeIn
        (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0
            (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv G)
          j.val) 768).1
        ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
      (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0
        (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv E R) G)
    (fun G => jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0
        (jDecIn (jcsViJ tag Rp embDigest bInRow) p Gs Ic geomOk pfx limit segTrailer opDec incoming) Adv E R) G)
    εJ _ _ εfirst εlater hJ hIn hOut hFirst hLater π ix f

end End

/-! ## 3. Non-vacuity -/

/-- The component's non-vacuity (gate convention): `InstJ`'s witness (the stage events' doom conjuncts inhabited, the
installed bounds' leading terms below `1`, premise (d) inhabited and refutable). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := InstJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := InstJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ
