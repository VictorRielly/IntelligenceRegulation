/-
D102 step 7, lane J7 closure, session 10, item 4: **the four-cut endpoint at the oracle-indexed first rung,
SPECIALIZED at J's installed instance, the block computation constructed** (`BridgeH.End4.jrun_knowledge_4cNH`'s twin of
`RunBlk4.jrun_knowledge_4b`).

`jrun_knowledge_4bNH` is `jrun_knowledge_4cNH` at `J := jInstJ … first0` (J's installed parameters; `first0` is J's own
rung field, which the oracle-indexed rung `F.fH` replaces at every block), `cfg := jCfgV2 kOpen nttLog`, `mS := 23`, the
frame decoder `jDecFrame` at `jPk` (`hRd`), with:
* `blkOC := jcBlkJH …` (the source part `jcSrcOC`, the terminal part at the oracle-indexed rung `jcTermOCH … F`),
  `qb := jcQbJH …`, `hblkB` DISCHARGED (`jcBlkJH_bounded`), `hblk` DISCHARGED (`RepInstH.jcInst_blkRepH`);
* `hdec` DISCHARGED at every oracle (`ReplayDec.jcDec_inst` at the rung `F.fH (liftH G)`, the instance
  `jcAtH (bi k).base F.fH G`) from `hjp`, `hhl`, `ho0`.
Every other premise is `jrun_knowledge_4cNH`'s, unchanged and named: `hBr` (`Hdr4.jcBr4H`), the tower lane's `hFirst`,
`hLater`, `hM` (`BlkM.jM_boundH`), the run's `hJ`, `hIn`, `hOut`, the per-block facts `f : JcBlk4NH …` (their open
premises: `hIO`, `hDA`, the IO fields), `hcs`, `hjpos`, `hbiA`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RunBlk4`'s (the installed per-block cap `1551` and its failure fixture).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepInstH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepInstH
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. J's installed block computation at the oracle-indexed first rung -/

section Blk

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- **J's installed block computation at a `FirstOC`**: `jcBlkOC` with the source part `jcSrcOC` and the terminal part
`jcTermOCH` (the first rung read at the oracle). -/
noncomputable def jcBlkJH (F : FirstOC L SrcC FP) (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr) :=
  jcBlkOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (fun _ => 23) bdig0
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
    (jcSrcOC (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) d0)
    (jcTermOCH tags (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))

/-- **Its budget**: the two `pb-run-*` absorbs, the source part, the cap, the terminal part (`jcTermBH`), the cap. -/
noncomputable def jcQbJH (F : FirstOC L SrcC FP) (j : ℕ) : ℕ :=
  2 + ((16 + jcSlotsB (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P 0
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j))
    + (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j
      + (jcTermBH (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) j
        + (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j + 0))))

theorem jcBlkJH_bounded (F : FirstOC L SrcC FP) (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t : Tr) :
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j fr t).Bounded
      (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j) :=
  jcBlkOC_bounded _ _ _ _ _ _
    (fun j => 16 + jcSlotsB (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j).P 0
      (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 j))
    (jcTermBH (jCfgV2 kOpen nttLog) F (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
    (fun j fr t => jcSrcOC_bounded _ _ d0 j fr t)
    (fun j fr sc t => jcTermOCH_bounded tags (jCfgV2 kOpen nttLog) F _ j fr sc t) j fr t

end Blk

/-! ## 2. The endpoint at J's installed instance -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, FOUR-CUT BLOCKS AT THE ORACLE-INDEXED FIRST RUNG, ONE SHAPE PER
BLOCK, EVERY BLOCK COMPUTATION CONSTRUCTED** (`jrun_knowledge_4cNH` with `blkOC`, `qb`, `hblkB`, `hblk`, `hdec`
discharged; the module header lists what stays named). -/
theorem jrun_knowledge_4bNH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (h99 : 99 ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    -- the run's schedule and the replay's components
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2) (o0 : JOut) (ho0 : o0.1.1 = [])
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true)
    -- the 26 blocks
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 k))
    (bl : ℕ → ℕ) (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen bl k)
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ))
    (hBr : JcBrH key domain E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (fun k => (bi k).base) F.fH)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k ((jcAt4H (bi k) F.fH G).atG key domain hs hL G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAt4H (bi k) F.fH G).base G) ≤ εlater k)
    (hM : ∀ k < blocks, prH (fun G => evM U key domain hs hL k (jcAt4H (bi k) F.fH G).base G) ≤ εM k)
    (π : K → GF) (ix : Ct × Cw → ℕ) {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (f : ∀ k, k < blocks → JcBlk4NH U key domain hs hL fams π ix ιL πL κL xJ k (bi k) F.fH) :
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD key domain hs hL π ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k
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
              jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j)))) else 0) :=
  jrun_knowledge_4cNH U hU hK2 key domain hs hL hL64 hL81 h99 E R I JT l
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) tags (jCfgV2 kOpen nttLog) F.fH Rt
    (fun _ => 23) stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (fun j fr t => jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0 j fr t)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    o0 Adv qa hAdv ev xJ fams hF hW h24 bi hbiA hjpos csAH4 hcs hBr InSat OutSat εJ εIn εOut εfirst εlater εM hJ hIn
    hOut hFirst hLater hM π ix
    (fun k _ G => jcDec_inst key domain Rt bl tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog (F.fH (liftH G))
      k (jcAtH (bi k).base F.fH G) Adv Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 lim mLim expand maxTower _
      o0 (hbiA k) (by show jcJpH (bi k).jp F.fH G = _; rw [hjp k]; rfl) (hhl k) ho0 G)
    f

end End

/-! ## 3. Non-vacuity -/

section NonVac

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
