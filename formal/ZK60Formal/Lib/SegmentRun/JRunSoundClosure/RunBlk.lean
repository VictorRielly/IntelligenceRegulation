/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the endpoint of R1 + R2: **run soundness at J's
installed instance with the replay AND every block computation CONSTRUCTED** (`jrun_knowledge_blk`).

`jrun_knowledge_rep` (`Replay.lean`) takes the per-block computation `blkOC`, its budget `qb` with `hblkB`, and the
per-block premise `hblk : JcBlkRep …`. Here all four are supplied:
* `jcBlkD J mS tags cfg first bdig0 nB d0` := `jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB)`
  (R2a's block computation with R2b's source part and R2c's terminal part), and its budget `jcQbD J cfg nB j`
  (`jcBlkOC_det_bounded`'s bound);
* at J's installed instance: `jcNBJ` := `jBlkLen (jInstJ …) (fun _ => 23) jCntA jCntH` (block `j`'s exact operation
  count), `jcBlkJ`, `jcQbJ` the instantiations;
* `jcInst_hd`: every slot of every accepted block stage has degree at least one (the frame decoder's shape
  `jDecFrame_shape` with `hRd`, then `jPk_hgeom`);
* `jcInst_hnB`: the cap `JcLenRep` at `jcNBJ`, with EQUALITY (`blockRun_ops_length` with `jPk_hdefA`/`jPk_hdefH` and
  the decoder's shape);
* `hPm` is `jPk_hPm` (`M` is `maskField tag 23`), `hRs` is the theorem's own premise.
So `jrun_knowledge_blk` is `jrun_knowledge_rep` with `blkOC`, `qb`, `hblkB`, `hblk` REMOVED and one parameter added:
`d0` (the source part's default answer when a frame has more slots than the cap; on traces it is never returned).
Every other hypothesis is `jrun_knowledge_rep`'s, unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256` and the fixture block parameters `BlkRep.ncJP` (caps `0`),
the constructed block computation `jcBlkD` on the empty-slot core `Replay.ncCore` is bounded by its budget `jcQbD`
and NOT bounded by `0` (`ncBlkD_not_bounded0`: its first `pb-run-*` absorb, 68 bytes, is asked). The installed-instance
lemmas `jcInst_hd`/`jcInst_hnB` quantify over accepted block stages at installed J (an inhabited `BlockRun` at
installed J is the concrete `bi` step's).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ReplayDec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRep
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. The constructed block computation and its budget -/

section Blk

variable {L : ℕ} {SrcC FP : Type}

/-- **The constructed block computation**: R2a's `jcBlkOC` with R2b's source part `jcSrcOC` and R2c's terminal part
`jcTermOC`. -/
def jcBlkD (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr) :=
  jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB)

/-- **Its budget** (`jcBlkOC_det_bounded`'s bound): the two `pb-run-*` absorbs, the source part, the frame-fixed
operations (cap), the terminal part, the tower's operations (cap). An upper bound. -/
def jcQbD (J : ℕ → JParams SrcC FP) (cfg : BlockCfg) (nB : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + ((12 + nB j + jcChainB cfg.later) + (nB j + 0))))

theorem jcBlkD_bounded (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t : Tr) :
    (jcBlkD (L := L) J mS tags cfg first bdig0 nB d0 j fr t).Bounded (jcQbD J cfg nB j) :=
  jcBlkOC_det_bounded J mS bdig0 nB tags cfg first d0 j fr t

end Blk

/-! ## 2. The deterministic facts at J's installed instance -/

section Inst

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **J's installed cap**: block `j`'s exact operation count (`jBlkLen` at J's installed parameters, `M` of size
`23`, the slots' private-table counts `jCntA`, `jCntH`). -/
noncomputable def jcNBJ : ℕ → ℕ :=
  jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH

/-- **J's installed block computation**. -/
noncomputable def jcBlkJ (bdig0 : ℕ → Dig) (d0 : SrcC × List Fp2 × List Fp2) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr) :=
  jcBlkD (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) tags
    (jCfgV2 kOpen nttLog) first bdig0 (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) d0

/-- **Its budget**. -/
noncomputable def jcQbJ (j : ℕ) : ℕ :=
  jcQbD (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (jCfgV2 kOpen nttLog)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) j

/-- **Every slot of an accepted block stage has degree at least one** at J's installed instance: the run's frame
decoder (`hRd`) gives the geometry's slot count (`jDecFrame_shape`), and every installed slot has degree at least one
(`jPk_hgeom`). -/
theorem jcInst_hd (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) :
    ∀ (G : QB L → Dig) (s : List (List UInt8)) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length →
        1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j).P i).2.2 := by
  intro G s b j tr c tr' c' Bk i hi
  have h := Bk.hdec
  rw [hRd G] at h
  obtain ⟨hsl, -⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact jPk_hgeom tag ioIn ioOut checkOpening Rp j i (hsl ▸ hi)

/-- **The cap at J's installed instance**: every accepted block stage has EXACTLY `jcNBJ j` operations
(`blockRun_ops_length` with the decoder's shape and the installed private-table counts). -/
theorem jcInst_hnB (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower) :
    JcLenRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first
      (fun _ => 23) (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) := by
  intro G s b j _ tr c tr' c' Bk
  have h := Bk.hdec
  rw [hRd G] at h
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) j _ _ _ _ _ h
  exact le_of_eq (blockRun_ops_length (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    tags (jCfgV2 kOpen nttLog) first (fun _ => 23) jCntA jCntH
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (R G) s b j tr c tr' c' Bk hsl hrd)

/-- **R1's per-block premise at J's installed instance, from the installed facts alone.** -/
theorem jcInst_blkRep (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0) (d0 : SrcC × List Fp2 × List Fp2) :
    JcBlkRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first
      (fun _ => 23) bdig0 (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) :=
  jcBlkRep_det R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog)
    first (fun _ => tag) (fun _ => 23) (fun k => jPk_hPm tag ioIn ioOut checkOpening Rp k) bdig0 hRs
    (jcInst_hd tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first lim mLim expand maxTower R hRd)
    (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (jcInst_hnB tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first lim mLim expand maxTower R hRd) d0

end Inst

/-! ## 3. Run soundness with the replay and every block computation constructed -/

section RunBlk

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE WITH THE REPLAY AND EVERY BLOCK COMPUTATION CONSTRUCTED** (D102 step 7,
J7 closure, R1 + R2): `jrun_knowledge_rep` with `blkOC := jcBlkJ …` (`jcBlkOC` over `jcSrcOC` and `jcTermOC`),
`qb := jcQbJ …`, `hblkB` DISCHARGED (`jcBlkD_bounded`) and `hblk` DISCHARGED (`jcInst_blkRep`: `jcBlkRep_det` with
`jPk_hPm`, `jcInst_hd`, `jcInst_hnB` and the theorem's own `hRs`, `hRd`). Added: `d0` only. -/
theorem jrun_knowledge_blk (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64)
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    -- the run's binding digest, position tag and IN-C decoder do not read the oracle
    (st0 pos0 : Tr → Dig) (hRst : ∀ G, (R G).state = st0) (hRpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (hRdi : ∀ G, (R G).decodeIn = decIn0)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (l : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- block `k`'s prover: the adversary, then the replay over the CONSTRUCTED block computations `jcBlkD`
    (d0 : SrcC × List Fp2 × List Fp2)
    (o0 : JOut)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key (ZK60.ProtocolClassify.clsHdrOf hw s)
      (fun seg => ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
      (jIncPart p).len stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
      (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0) o0 k))
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (W2GoodJ : (QB L → Dig) → Prop)
    (hFirstJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ W2GoodJ G ∧ ¬ WideOK E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εJf)
    (hLaterJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (π : K → GF) (ix : Ct × Cw → ℕ)
    {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < ZK60.J.blocks, JcDec key domain k (bi k))
    (f : ∀ k, k < ZK60.J.blocks → JcBlk U key domain hs hL (by omega) fams π ix ιL πL κL k (bi k)
      (qa + (1 + ((ZK60.ProtocolClassify.clsHdrOf hw s).length + ((2 + (jIncPart p).len)
        + ∑ j ∈ Finset.range k, jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first j)))))
    (hXs : ∀ k (hk : k < ZK60.J.blocks), ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G →
      (f k hk).Xc (bcu key domain hs hL (bi k) G) (brt (bi k) G) = jcXr xJ absOf Lg E R (jcSegs Adv) G)
    (csAH : ℕ → Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k (hk : k < ZK60.J.blocks), (bi k).csX = withIO U ev k (csAH k) (f k hk).Xc) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k
          + (if h : k < ZK60.J.blocks then (f k h).eM else 0) + (if h : k < ZK60.J.blocks then (f k h).eSc else 0)
          + (if h : k < ZK60.J.blocks then (f k h).eRel else 0) + (if h : k < ZK60.J.blocks then (f k h).eLk else 0))
        + ∑ k ∈ Finset.range ZK60.J.blocks, (if h : k < ZK60.J.blocks then (f k h).eIO else 0) :=

  jrun_knowledge_rep U hU hK2 key domain hs hL hL20 hL64 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags kOpen
    nttLog first lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs hRd hEv st0 pos0 hRst
    hRpos decIn0 hRdi JT l Adv qa hAdv ev xJ absOf Lg epX fams hF hW h24 bi hjp hhl
    (jcBlkJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first bdig0 d0)
    (jcQbJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first)
    (fun j fr t => jcBlkD_bounded _ _ _ _ _ _ _ _ j fr t)
    (jcInst_blkRep tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first lim mLim expand maxTower R hRd bdig0
      hRs d0)
    o0 hbiA InSat OutSat εJf εJl εIn εOut εfirst εlater W2GoodJ hFirstJ hLaterJ hIn hOut hFirst hLater π ix hdec f hXs
    csAH hcs

end RunBlk

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture's constructed block computation (`L = 256`): the fixture parameters `ncJP` at every block, `M` of
size `0`, caps `0`, zero digests, block `0`. -/
def ncBlkD (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB 256) Dig (List Op × Tr) :=
  jcBlkD (fun _ => ncJP) (fun _ => 0) (fun _ => MTag.legacy) ncJP.cfg (fun _ : Unit => ncJP.first ())
    (fun _ => zeroDig) (fun _ => 0) ((), [], []) 0 fr t

theorem ncBlkD_bounded (fr : Core × Option (List UInt8)) (t : Tr) :
    (ncBlkD fr t).Bounded (jcQbD (fun _ => ncJP) ncJP.cfg (fun _ => 0) 0) :=
  jcBlkD_bounded _ _ _ _ _ _ _ _ 0 fr t

/-- **Failure fixture**: the constructed block computation is NOT bounded by `0` (its first `pb-run-*` absorb,
`68 ≤ 256` bytes, is asked). -/
theorem ncBlkD_not_bounded0 (fr : Core × Option (List UInt8)) (t : Tr) : ¬ (ncBlkD fr t).Bounded 0 := by
  have h : (absorbMsg t.state ZK60.ProtocolClassify.labRunStage (le64 1)).length ≤ 256 := by
    simp only [absorbMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [ZK60.ProtocolClassify.labRunStage]
  simp [ncBlkD, jcBlkD, jcBlkOC, jcOpsN, jStageOps, jOpsOC, h, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): the constructed block computation at the fixture is bounded by its
budget `jcQbD` and not bounded by `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (Core × Option (List UInt8)) × Tr
  premises _ := True
  honestAccepts x := (ncBlkD x.1 x.2).Bounded (jcQbD (fun _ => ncJP) ncJP.cfg (fun _ => 0) 0)
    ∧ ¬ (ncBlkD x.1 x.2).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((ncCore, none), ⟨zeroDig, 0, none⟩), trivial, ncBlkD_bounded _ _, ncBlkD_not_bounded0 _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
