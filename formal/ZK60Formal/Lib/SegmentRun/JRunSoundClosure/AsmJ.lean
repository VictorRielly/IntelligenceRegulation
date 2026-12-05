/-
D102 step 7, lane J7 closure, session 15, item 3: **ONE assembled statement of J's run soundness at the installed
instance**: `RunBrM4H.jrun_knowledge_4bNHM` with every premise discharged so far plugged in and the remaining premises
listed in one place, by owner.

Plugged in:
* the first rung `F := ExpandJ.jcFirstOCJ tags Gf kOpen nttLog allowZero` (J8's `decodeOC`; `E : FirstExpandOC`
  DISCHARGED), `SrcC := BlockSrc`, `FP := FirstRungP`;
* the block shapes and layouts at the installed layers: `S k := shieldShape (jcLyJ k)`, `Lay k := jcLayJ k`
  (`shdP_bitLay (jcLyJ k)` typed at `CtU1 …`)
  with `jcLyJ k := export_u1[k % 26]` (`k < 26` is block `k`'s own layer); `fams := famsLogUpW16U1` with `hF`
  (`famsOK_shieldU1`), `hW` (`shieldU1_shapes_w16Widths`), `h24` (definitional) DISCHARGED;
* the 26 instances: `bi k` IS `BiJ4.jcBi4R` at J's installed parameters (`hbi`, a definition: `rfl` at
  `bi := fun k => jcBi4R …`), with public data `jcPbJ hR k` (the run's block `k` public data, `hR : ShieldU1Run Rp`),
  role data `jcRJ`, claim semantics `withIO4 … (jcCsAHR …) (xc4J xJ)`, `M`'s table `Link.msOfTab …`; so the endpoint's
  `hbiA`, `hjp`, `hhl`, `hjpos`, `hms`, `csAH4`, `hcs` are DISCHARGED;
* `f`: `BiJ4.jcBlk4NH_RJ` at every block `k < 26`, with `hPk` (`jcPbJ_hPk`), `hLy` (`jcLyJ_mem`), `hdec`
  (`ReplayDec.jcDec_inst` at the oracle's rung), `h22s` (`jPk_slots`) DISCHARGED.

Remaining premises (named hypotheses below, by owner):
* tower lane: `hFirst`, `hLater`; the tower's code data `dA dH posI kr rows encG e Q` with `hkr : 7 ≤ kr`;
* stage lanes: `hIn`, `hOut` (via `jcsst_hIn_of` / `jcsst_hOut_of` and the opening lane's `jso_bndIH`);
* IO (ruling (i)): `hIO` (with `ev`) and the IO slot fields `n`, `h21`, `h22`, `aIn`, `aOut`, `bIn4`, `bOut4`, `pos`,
  `hA`, `hB`, `hvIO`;
* run: `hJ`;
* this lane: the mask rows `Rm`, `Wd`, `hlin`, `hNs`, the endpoint family `rE QE XE4`, `hcard`; the replay's run data
  premises of `RunBrM4H` (`Rt`, `hsd`, `hbd`, `hst`, `hpos`, `hdi`, `hin`, `hRd`, `hRs`, `hd0`, `ho0`, `hRtL`, `hRtS`,
  numeric or definitional facts of the run);
* Fiat–Shamir accounting: the per-block terms `jMEps 34 23 q_k`, `eSc`, `eRel`, `eLk`, `eIO` at the replayed budget
  `q_k`; Neon's ruling 06:01:00Z (option (B), a run-level chain theorem with `Adv` the only prover) replaces them;
  the constant term stays symbolic pending Victor's decision.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every installed run the layer/public-data premise `hPk` holds at
EVERY block `k < 26` with `jcLyJ`, `jcPbJ` (so `jcLyJ`'s `% 26` never changes an installed block); failure fixture
`jcLyJ_wrap`: block `26` wraps to layer `0` (the instance is only used at `k < 26`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ExpandJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.Exec.Link (sqN)
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4 (JcPkAt jcPkAt_inst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcIOAgree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ (jcFirstOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.B6b.TowerExec (FirstBlock Role FirstGeo BlockSrc FirstRungP)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1 shieldExportU1 shieldExportU1_length ShieldU1Run famsOK_shieldU1
  shieldU1_shapes_w16Widths)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub shdU1_blk_cal_eq shdU1_blks_length)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Block `k`'s layer and public data at an installed run -/

section Layer

/-- **Block `k`'s layer** (`export_u1[k % 26]`; for `k < 26` block `k`'s own). -/
def jcLyJ (k : ℕ) : ShieldLayer :=
  shieldExportU1[k % 26]'(by rw [shieldExportU1_length]; exact Nat.mod_lt _ (by norm_num))

theorem jcLyJ_mem (k : ℕ) : jcLyJ k ∈ shieldExportU1 := List.getElem_mem _

/-- **Block `k`'s bit-cube layout**, typed at `export_u1`'s cell types (`shdP_bitLay` itself). -/
def jcLayJ (k : ℕ) : ZK60.Layout.W16Layout (shieldShape (jcLyJ k)) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1 :=
  shdP_bitLay (jcLyJ k)

/-- **Block `k`'s public data at an installed run** (the run's own, read at the layer). -/
noncomputable def jcPbJ {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (k : ℕ) :
    ZK60.Block.BlockPublic (shieldShape (jcLyJ k)) :=
  cast (congrArg (fun cal => ZK60.Block.BlockPublic (cal.over shieldS0))
      (shdU1_blk_cal_eq hR (k % 26) (Nat.mod_lt _ (by norm_num))))
    (Rp.blks[k % 26]'(by rw [shdU1_blks_length hR]; exact Nat.mod_lt _ (by norm_num))).pub

/-- **`hPk` at every block `k < 26` of an installed run** (`InstK4.jcPkAt_inst` at `jcLyJ`, `jcPbJ`). -/
theorem jcPbJ_hPk (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) {Rp : ClassifyRunPublicP shieldS0}
    (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    JcPkAt tag ioIn ioOut checkOpening Rp k (jcLyJ k) (jcPbJ hR k) := by
  have key : ∀ j (hj : j < 26), j = k → JcPkAt tag ioIn ioOut checkOpening Rp k
      (shieldExportU1[j]'(by rw [shieldExportU1_length]; exact hj))
      (cast (congrArg (fun cal => ZK60.Block.BlockPublic (cal.over shieldS0)) (shdU1_blk_cal_eq hR j hj))
        (Rp.blks[j]'(by rw [shdU1_blks_length hR]; exact hj)).pub) := by
    intro j hj h
    subst h
    exact jcPkAt_inst tag ioIn ioOut checkOpening Rp hR j hj
  exact key (k % 26) (Nat.mod_lt _ (by norm_num)) (Nat.mod_eq_of_lt hk)

/-- **J's installed row log at EVERY block** (`jPk_cov`). -/
theorem jcJ_hlc {SrcC FP : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (k : ℕ) :
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k).P.logCols = 14 := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  show (jPk tag ioIn ioOut checkOpening Rp k).logCols = 14
  rw [e]
  rfl

/- `jcLyJ` is sealed from here on: the layout types `CtR (cfgShieldR13 (jcLyJ k))` then meet `CtU1` without
evaluating `export_u1[k % 26]` (the comparison is decided by `CtR`'s unfolding alone). -/
attribute [irreducible] jcLyJ

end Layer

/-! ## 2. The assembled statement -/

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, ASSEMBLED**: `jrun_knowledge_4bNHM` at J's installed first rung
(`jcFirstOCJ`), layers, families and the 26 constructed instances (`hbi`), with every premise discharged so far plugged
in; the remaining premises are the named hypotheses (owners in the module header). -/
theorem jrun_knowledge_J (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    (E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig BlockSrc (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FirstRungP)
    -- J's installed first rung (E DISCHARGED by J8's decodeOC)
    (Gf : FirstGeo) (allowZero : Bool)
    -- the run's schedule and the replay's components (this lane: run data)
    (Rt : JRt key domain L E R I) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (inSq : ℕ)
    (hin : ∀ (raw : List UInt8) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d →
      (Rt.inOps d.1).length = Rt.inLen ∧ sqN (Rt.inOps d.1) = inSq)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : BlockSrc × List Fp2 × List Fp2) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (o0 : JOut) (ho0 : o0.1.1 = [])
    (hRtL : Rt.hdr.length + Rt.inLen + 40218 ≤ 2 ^ 20) (hRtS : sqN Rt.hdr + inSq + 28210 < 2 ^ 64)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    -- tower lane: the code data of the per-role tie
    {ι : Type} [Fintype ι] (dA dH : ℕ) (posI : ι → ℕ) (kr rows : ℕ) (hkr : 7 ≤ kr)
    (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ)
    -- this lane: the endpoint family and the mask rows
    (rE QE : ℕ → Cm → ℕ)
    (XE4 : (k : ℕ) → List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE k cm)
      → Fin (2 ^ rowLog (jPk tag ioIn ioOut checkOpening Rp k) cm + QE k cm) → K)
    (Rm : ℕ → Cuts3 L → RootsO → ℕ → ℕ → K)
    -- the 26 instances ARE the construction (definition)
    (bi : (k : ℕ) → BlkInst4 K L BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hbi : ∀ k, bi k = jcBi4R U (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
      (jcJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
      (Rt.hdr.length + 2 + Rt.inLen
        + ZK60.J.Run.jBlksLen (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) k + 2)
      (Rt.hdr.length + 1)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
          (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) bdig0 d0) o0 k))
      (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) (rE k) (QE k) (XE4 k) (Rm k)
      (jcLyJ k).cnA (jcLyJ k).cnM ioIn ioOut ev k (xc4J xJ)
      (fun cu rt ts => Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
      (jcPbJ hR k) (shdP_w16Pub (jcLyJ k) (jcPbJ hR k)) (fun _ => True))
    -- this lane: field fact, mask rows' linearity and slot shapes
    (hcard : 78 < Fintype.card K) (Wd : ℕ → ℕ) (hlin : ∀ k cu rt, MLin U ((bi k).msX cu rt) (Rm k cu rt) (Wd k))
    (hNs : ∀ k j, j < (bi k).jp.P.geom.slots.length
      → 0 < (slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1
      ∧ (slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1 < 64
      ∧ ((slotShape (bi k).jp.P j).1 + (slotShape (bi k).jp.P j).2.1) * (slotShape (bi k).jp.P j).2.2 + 2 ≤ Wd k)
    -- IO (ruling (i))
    (hIO : ∀ k, k < blocks → ∀ cu c4 jr rt, JcIOAgree U (jPk tag ioIn ioOut checkOpening Rp k) ev k
      (xc4J xJ cu c4 jr rt)
      (jcDof4R (jPk tag ioIn ioOut checkOpening Rp k) (jcJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0 k) (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) (rE k) (QE k)
        (XE4 k) cu c4 jr rt))
    (n : ℕ → ℕ) (h21 : ∀ k, n k ≤ (bi k).jp.P.draws 21) (h22 : ∀ k, n k ≤ (bi k).jp.P.draws 22)
    (aIn aOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (n k) → Bool) → K)
    (bIn4 bOut4 : (k : ℕ) → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin (n k) → Bool) → K)
    (pos : (k : ℕ) → CtU1 × CwU1 → (Fin (n k) → Bool)) (πr : K → GF) (ix : CtU1 × CwU1 → ℕ)
    (hA : ∀ k cu rt c, ((bi k).xtE cu rt).X c = πr (aIn k cu rt (pos k c))
      ∧ ((bi k).xtE cu rt).X2 c = πr (aOut k cu rt (pos k c)))
    (hB : ∀ k cu c4 jr rt c, bIn4 k cu c4 jr rt (pos k c) = xc4J xJ cu c4 jr rt (k * width + ix c)
      ∧ bOut4 k cu c4 jr rt (pos k c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ k G bga rs acc, AccTJ4 U key domain hs hL k
        (jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G) G bga rs acc →
      SchedVan U (bi k).jp.P (ioDefSchedJ (bi k).jp.P (n k) (h21 k) (h22 k) (aIn k) (aOut k)
          (fun cu rt => bIn4 k cu (cut4 key domain hs hL (bi k).jpos (bi k).A G) (jr4 (bi k).jpos (bi k).A G) rt)
          (fun cu rt => bOut4 k cu (cut4 key domain hs hL (bi k).jpos (bi k).A G) (jr4 (bi k).jpos (bi k).A G) rt))
        (cutsOf key domain hs hL (bi k).A G) (rootsOf ((bi k).A.run G).2) bga rs)
    -- run, stage and tower lanes
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks,
      prH (fun G => evFirst U key domain hs hL k
        ((jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G).atG key domain hs hL G) G)
        ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k
      (jcAt4H (bi k) (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G).base G) ≤ εlater k) :
    let fJ : ∀ k, k < blocks → JcBlk4NH (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
        (Cf := CfU1) (Lay := jcLayJ k) U key domain hs hL famsLogUpW16U1 πr ix SgIxU1 PrIxU1 TbIxU1 xJ k (bi k)
        (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH :=
      fun k hk => jcBlk4NH_RJ U hU hK2 key domain hs hL hL20 πr ix xJ k
        (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0 (jcLyJ k) (jcLyJ_mem k) (jcPbJ hR k) (jcPbJ_hPk tag ioIn ioOut checkOpening hR k hk)
        dA dH posI kr rows hkr encG e Q Rt.hdr.length Rt.inLen
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) _ (rE k) (QE k) (XE4 k) (Rm k) ev
        (xc4J xJ) _ (fun _ => True) (bi k) (hbi k)
        (fun G hacc => jcDec_inst key domain Rt (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G)) k
          (jcAtH (SrcC := BlockSrc) (FP := FirstRungP) (S := shieldShape (jcLyJ k))
            (Lay := jcLayJ k) (bi k).base (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G) Adv Rt.hdr Rt.inOps Rt.inLen
          stmtD0 bdig0 st0 pos0 decIn0 lim mLim expand maxTower _ o0 (by rw [hbi k]; rfl) (by rw [hbi k]; rfl)
          (by rw [hbi k]; rfl) ho0 G hacc)
        hcard (Wd k) (hlin k) (hNs k) (hIO k hk)
        (by rw [hbi k]; show 22 < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length
            rw [jPk_slots]; decide)
        (n k) (h21 k) (h22 k) (aIn k) (aOut k) (bIn4 k) (bOut4 k) (pos k) (hA k) (hB k) (hvIO k)
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)) I
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
              ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
            (jcSegs Adv) U ev (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ InSat G ∧ OutSat G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD (K := K) (L := L) (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
            (Cf := CfU1) (SrcC := BlockSrc) (FP := FirstRungP) (S := fun k => shieldShape (jcLyJ k))
            (Lay := fun k => jcLayJ k) key domain hs hL πr ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k
          + jMEps (K := K) 34 23 (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j))))
          + (if h : k < blocks then (fJ k h).eSc (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0)
          + (if h : k < blocks then (fJ k h).eRel (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0)
          + (if h : k < blocks then (fJ k h).eLk (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen)
              + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
                (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0))
        + ∑ k ∈ Finset.range blocks, (if h : k < blocks then (fJ k h).eIO (qa + (1 + (Rt.hdr.length
            + ((2 + Rt.inLen) + ∑ j ∈ Finset.range k, jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
              first0 (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j)))) else 0) := by
  intro fJ
  exact jrun_knowledge_4bNHM (K := K) (L := L) (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
    (Cf := CfU1) (SrcC := BlockSrc) (FP := FirstRungP) (InSeg := InSeg) (OutSeg := OutSeg) (Blk := Blk)
    (WideClaims := WideClaims) (JointProof := JointProof) (S := fun k => shieldShape (jcLyJ k))
    (Lay := fun k => jcLayJ k) U hU hK2 key domain hs hL hL64 hL20 E R I JT l tag ioIn ioOut checkOpening Rp srcEval
    tags kOpen nttLog first0 (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) Rt stmtD0 hsd bdig0 hbd st0 pos0
    hst hpos decIn0 hdi inSq hin lim mLim expand maxTower hRd hRs d0 hd0 o0 ho0 hRtL hRtS Adv qa hAdv ev xJ
    famsLogUpW16U1 famsOK_shieldU1 (fun k => shieldU1_shapes_w16Widths _ (jcLyJ_mem k)) (fun _ => rfl) bi
    (fun k => by rw [hbi k]; rfl) (fun k => by rw [hbi k]; rfl) (fun k => by rw [hbi k]; rfl)
    (fun k => by rw [hbi k]; rfl) (fun k cu rt ts => by rw [hbi k]; rfl)
    (fun _ => jcCsAHR U (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q))
    (fun k => by rw [hbi k]; rfl) InSat OutSat εJ εIn εOut εfirst εlater hJ hIn hOut hFirst hLater πr ix fJ

end End

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: block `26` wraps to layer `0` (the instance is only used at `k < 26`). -/
theorem jcLyJ_wrap : jcLyJ 26 = jcLyJ 0 := by
  unfold jcLyJ
  rfl

/-- The component's non-vacuity (gate convention): at every installed run, `hPk` holds at every block `k < 26` with
`jcLyJ`/`jcPbJ` (in particular at the last block `25`); block `26` wraps to layer `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := jcLyJ 26 = jcLyJ 0
    ∧ ∀ (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp),
        ∀ k, k < 26 → JcPkAt tag ioIn ioOut checkOpening Rp k (jcLyJ k) (jcPbJ hR k)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, jcLyJ_wrap, fun tag ioIn ioOut checkOpening _ hR k hk => jcPbJ_hPk tag ioIn ioOut checkOpening hR k hk⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ
