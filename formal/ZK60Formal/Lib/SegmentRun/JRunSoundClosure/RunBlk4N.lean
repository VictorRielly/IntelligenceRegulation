/-
D102 step 7, lane J7 closure: **`jrun_knowledge_4bN`**, `RunBlk4.lean`'s `jrun_knowledge_4b` over the blocks' facts
`JcBlk4N` (`hEval : SlotEvalN`, finding L31-1; ruling 2026-12-05T03:16:15Z item 1): `jrun_knowledge_4cN` at J's
installed instance with `hblk`, `hblkB`, `hdec` discharged exactly as in `jrun_knowledge_4b`. This is the endpoint
the installed `BlkInst4`/`JcBlk4N` plugs into.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RunBlk4`'s (the installed cap `1551`, not `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ReplayDec
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.End
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.EndN
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4N

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.EndN
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE OVER FOUR-CUT BLOCKS, EVERY BLOCK COMPUTATION CONSTRUCTED**:
`jrun_knowledge_4cN` (blocks' facts `JcBlk4N`, `hEval : SlotEvalN`) with `hblk`, `hblkB` and `hdec` discharged. -/
theorem jrun_knowledge_4bN (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (h99 : 99 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    -- the run's schedule and the replay's components (`jcRep_run`)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame = (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2)
    (o0 : JOut)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    -- the 26 blocks: the adversary then the replay, the fourth cut at J's root, J's IO at the fourth cut
    (bi : ℕ → BlkInst4 K L SrcC FP S Lay)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) o0 k))
    (bl : ℕ → ℕ) (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen bl k) (ho0 : o0.1.1 = [])
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    -- the run–block bridge
    (hBr : ∀ G (T : JTrace E R I JT (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv) G) k (hk : k < blocks),
      BAcc key domain k (bi k).base G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).base.jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (fun G => evFirst U key domain hs hL k ((bi k).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k).base) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k).base) ≤ εM k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
        (f : ∀ k, k < blocks → JcBlk4N U key domain hs hL fams π ix ιL πL κL xJ k (bi k)) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)) I (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChain key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k
          + (if h : k < blocks then (f k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j)))) else 0)
          + (if h : k < blocks then (f k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j)))) else 0)
          + (if h : k < blocks then (f k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (f k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k, jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j)))) else 0) :=
  jrun_knowledge_4cN U hU hK2 key domain hs hL hL64 hL81 h99 E R I JT l
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first Rt (fun _ => 23)
    stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) (jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (fun j fr t => jcBlkD_bounded _ _ _ _ _ _ _ _ j fr t)
    (jcInst_blkRep tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first lim mLim expand maxTower R hRd bdig0 hRs d0)
    o0 Adv qa hAdv ev xJ fams hF hW h24 bi hbiA hjpos csAH4 hcs hBr InSat OutSat εJ εIn εOut εfirst εlater εM hJ hIn hOut
    hFirst hLater hM π ix
    (fun k _ => jcDec_inst key domain Rt bl tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k (bi k).base Adv Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0
      decIn0 lim mLim expand maxTower _ o0 (hbiA k) (hjp k) (hhl k) ho0)
    f

end End

/-! ## Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4N
