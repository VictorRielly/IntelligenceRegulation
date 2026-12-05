/-
D102 step 7, lane J7 closure, session 16, item 1b (Neon 2026-12-05, the stage-port lane's final report and the J10
note on `W2Good`): **ONE assembled statement of J's run soundness at the installed instance with the stage side
DISCHARGED** (`jrun_knowledge_JF`).

`Stages.KnowJF.jrun_knowledge_stagesJF` (the stage lane's composed statement: `hIn`, `hOut` and BOTH stage opening
premises discharged at J's installed IN-C / OUT-C) at the closure lane's installed pieces:
* the first rung `F := ExpandJ.jcFirstOCJ` (J8's `decodeOC`), `S`/`Lay` the installed layers (`AsmJ.jcLyJ`,
  `jcLayJ`), `fams := famsLogUpW16U1` (`hF`, `hW`, `h24`), the 26 instances by construction (`hbi`, a definition:
  `BiJ4.jcBi4R` with the claim semantics at the stage lane's IO reading `ev := jcsEv`, the mask rows `AsmJR.jcRmJ`, and
  `W2Good k` a PARAMETER, per the J10 note), so `hbiA`, `hjp`, `hhl`, `hjpos`, `hms`, `csAH4`, `hcs` are DISCHARGED;
  `f := BiJ4.jcBlk4NH_RJ` per block with `hPk`, `hLy`, `hdec`, `h22s`, `hcard`, `hlin`, `hNs` discharged (`AsmJ`,
  `AsmJR`);
* J's installed run schedule `Rt = jRtInst …` (a definition, `hRt`) at the installed IN-C contract
  `Ic := Stages.KnowJO.jcsIcJ` (W16R2's `shdP_Iin`; so `Ic` is DISCHARGED), from which `hhdr`, `hinI`, `hsd`, `hbd`,
  `inSq`/`hin`, `hRtL`, `hRtS` (to `hpL`, `hpS`) are discharged; `d0`, `o0` the replay's defaults;
* `hbij` (`fp2_bijective` at `U^2 = 7`, `7` no square) and `h64` (from `hL20`) discharged.

Remaining named premises (by owner):
* tower: `hFirst`, `hLater` (with `W2Good`), the tie's code data `dA dH posI kr rows encG e Q`, `hkr : 7 ≤ kr`;
* run: `hJ`;
* IO (ruling (i)): `hIO` at `ev := jcsEv` (with the endpoints' `rE QE XE4`), `n`, `h21`, `h22`, `aIn`, `aOut`, `bIn4`,
  `bOut4`, `pos`, `hA`, `hB`, `hvIO`;
* stage side (as named in `KnowJF`): `hcl` (ruling (c)), `hb`, `hep`, `hPV`, `hPvO`, `hVV`, the budget ranges `n0I`,
  `n0O`, `qI`, `ℓI`, `qO`, `ℓO` with their facts, the header fits `hsq`, `hlen`, `hsqO`, `hlenO`, `hq102`, `hq102O`;
* verifier records' component equations: `hE`, `hRb`, `hRs`, `hst`, `hpos`, `hdi`, `hdI`, `hRd`, `hRo`; IN-C part
  numerics `hpL`, `hpS`;
* Fiat–Shamir accounting: the per-block replayed-budget terms (ruling (B) replaces them).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `AsmJR.jcNsJ` (the `hNs` discharge) at the last slot `22` of every
installed block; failure fixture `AsmJR.jcNsJ_fix` (width `2` in place of `512` fails at slot `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJF

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.ReplayDec
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcIOAgree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
open ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ (jcFirstOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJR
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsViJ jcsVoJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ (jcsEpsInJ jcsEpsOutJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO (jcsPJ jcsGsJ jcsIcJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJF (jcsPHO jcsPOJ jrun_knowledge_stagesJF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jsoEpsOut jsoEpsOut_lt_one)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes jOutStageGeom)
open ZK60.B6b.TowerExec (FirstBlock Role FirstGeo BlockSrc FirstRungP JointGeo)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1 ShieldU1Run famsOK_shieldU1 shieldU1_shapes_w16Widths)
open scoped ENNReal

/-- **`hbij` at `U^2 = 7`** (`7` is no square in Goldilocks). -/
theorem jcJF_bij {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U) :=
  ZK60.Hiding.fp2_bijective hK2 hU seven_not_square

section End

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {Blk WideClaims : Type} {Hdr : Type}

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, STAGE SIDE DISCHARGED**: `Stages.KnowJF.jrun_knowledge_stagesJF`
at J's installed first rung, layers, families, the 26 constructed instances (with `W2Good k`), the installed run
schedule and IN-C contract, and the closure lane's discharged block premises; the remaining named premises are listed
in the module header. -/
theorem jrun_knowledge_JF (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hPV : Rp.inp.Valid) (hVV : Rp.inp.V = 131072) (hPvO : Rp.out.Valid)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow b : ℕ) (hb : b ≤ 1)
    (cx0 : IncCtx) (epRoot : Dig)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (Jg : JointGeo) (expandO : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    -- the installed run header
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hpL : (jIncPart (jcsPJ tag Rp embDigest bInRow)).len + 40226 ≤ 2 ^ 20)
    (hpS : (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq + 28210 < 2 ^ 64)
    (E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8))
    (l : ℕ)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : BlockSrc → FirstBlock FirstRungP) (Gf : FirstGeo) (allowZero : Bool)
    -- the verifier records' component equations
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (hdI : decIn0 = jDecIn (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec
      incoming)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRo : ∀ G, (R G).decodeOut
      = decodeJointOutBytes (jOutStageGeom (shdP_outcPub Rp wDigest) 14 shdP_stgDim) Jg expandO)
    -- J's installed run schedule (a definition)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b)))
    (hRt : Rt = jRtInst key domain hw s hhf hL20 (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) cx0 epRoot
      (jcsVoJ tag Rp wDigest bOutRow b) (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs)
    (src0 : BlockSrc) (c0 : Core)
    -- the run adversary
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    -- tower lane: the code data of the per-role tie, and the W2 predicates
    {ι : Type} [Fintype ι] (dA dH : ℕ) (posI : ι → ℕ) (kr rows : ℕ) (hkr : 7 ≤ kr)
    (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ) (W2Good : ℕ → (QB L → Dig) → Prop)
    -- IO (ruling (i)): the endpoints' matrices
    (rE QE : ℕ → Cm → ℕ)
    (XE4 : (k : ℕ) → List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE k cm)
      → Fin (2 ^ rowLog (jPk tag ioIn ioOut checkOpening Rp k) cm + QE k cm) → K)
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
          (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) bdig0 (jcD0J src0)) (jcO0J c0) k))
      (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q) (rE k) (QE k) (XE4 k)
      (jcRmJ U tag hL20 k)
      (jcLyJ k).cnA (jcLyJ k).cnM ioIn ioOut jcsEv k (xc4J xJ)
      (fun cu rt ts => Link.msOfTab U 23 (Link.colsC tag L (Nat.le_trans (by norm_num) hL20) cu.2.1 rt.2.1) ts)
      (jcPbJ hR k) (shdP_w16Pub (jcLyJ k) (jcPbJ hR k)) (W2Good k))
    -- IO (ruling (i))
    (hIO : ∀ k, k < blocks → ∀ cu c4 jr rt, JcIOAgree U (jPk tag ioIn ioOut checkOpening Rp k) jcsEv k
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
    -- stage side (as named in KnowJF)
    (n0I n0O : ℕ) (hn0I : n0I ≤ Rt.hdr.length + 4 + 20)
    (hn0O : n0O ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval
      tags kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + 8)
    (qI ℓI : ℕ) (hqI : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ qI)
    (hℓI : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓI)
    (qO ℓO : ℕ) (hqO : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0
        (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) j))) ≤ qO)
    (hℓO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen (jcsVoJ tag Rp wDigest bOutRow b).bp 0 (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.slots ≤ ℓO)
    (hcl : ∀ G : QB L → Dig,
      let C := shdP_cin Hdr tag
      let ops := epxOps tag L (Link.le64_of_le20 hL20) key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
      CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (hep : epRoot = s.inRoot) (hsq : sqN (clsHdrOf hw s) + (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart (jcsPJ tag Rp embDigest bInRow)).len ≤ 2 ^ 21)
    (hq102 : qI + 1 ≤ 2 ^ 102) (hq102O : qO + 1 ≤ 2 ^ 102)
    (hsqO : sqN Rt.hdr + (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq + ZK60.J.blocks * 1091
      + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).sq < 2 ^ 64)
    (hlenO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + (jIncPart (jcsPOJ L hL20 tag Rp wDigest bOutRow b)).len
      ≤ 2 ^ 21)
    -- run and tower lanes
    (εJ : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
        (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
        ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
      ∧ ¬ CensusOK E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
          (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
        (jcSegs Adv) U jcsEv (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ εJ)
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
        (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) _ (rE k) (QE k) (XE4 k)
        (jcRmJ U tag hL20 k) jcsEv
        (xc4J xJ) _ (W2Good k) (bi k) (hbi k)
        (fun G hacc => jcDec_inst key domain Rt (jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0)
          tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G)) k
          (jcAtH (SrcC := BlockSrc) (FP := FirstRungP) (S := shieldShape (jcLyJ k))
            (Lay := jcLayJ k) (bi k).base (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH G) Adv Rt.hdr
          Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 lim mLim expand maxTower _ (jcO0J c0) (by rw [hbi k]; rfl)
          (by rw [hbi k]; rfl) (by rw [hbi k]; rfl) rfl G hacc)
        (card_K_gt K) 512
        (jcRmJ_hlin U tag hL20 bi (fun k => by rw [hbi k]; rfl) k)
        (jcNsJ_of tag ioIn ioOut checkOpening Rp bi (fun k => by rw [hbi k]; rfl) k) (hIO k hk)
        (by rw [hbi k]; show 22 < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length
            rw [jPk_slots]; decide)
        (n k) (h21 k) (h22 k) (aIn k) (aOut k) (bIn4 k) (bOut4 k) (pos k) (hA k) (hB k) (hvIO k)
    prH (fun G : QB L → Dig => RunAcc E R
        (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
        (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
          (jcsVoJ tag Rp wDigest bOutRow b))
        (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
          ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R
            (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
            (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot
              (jcsVoJ tag Rp wDigest bOutRow b))
            (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog)
              ((jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero).fH (liftH G))) JT l
            (jcSegs Adv) U jcsEv (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
            (fun G t => ((epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
                (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
                EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag).decodeIn
              (fun j => epxAt tag L (Link.le64_of_le20 hL20) key domain hs hL abRdIn 11 6 s.inRoot
                (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
              ((epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
                (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
                EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag).place
                (shdP_epPos t).1) (shdP_epPos t).2)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
          ∧ (∀ k < blocks, BSat key domain hs hL (bi k).base G)
          ∧ JChainD (K := K) (L := L) (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
            (Cf := CfU1) (SrcC := BlockSrc) (FP := FirstRungP) (S := fun k => shieldShape (jcLyJ k))
            (Lay := fun k => jcLayJ k) key domain hs hL πr ix (fun k => (bi k).base)
            (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G))
      ≤ εJ
        + jcsEpsInJ U (jcJF_bij U hU hK2) tag (Link.le64_of_le20 hL20) key domain hs hL Rp embDigest bInRow
            Rt.hdr.length Rt.rootPos n0I (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows xJ qI ℓI (jsoEpsIn qI)
        + jcsEpsOutJ U (jcJF_bij U hU hK2) tag (Link.le64_of_le20 hL20) key domain hs hL Rp wDigest bOutRow b
            (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
              nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2) Rt.rootPos n0O
            (jcsPHO tag Rp wDigest bOutRow b).rows xJ qO ℓO (jsoEpsOut qO)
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
  exact jrun_knowledge_stagesJF (K := K) (L := L) (Ct := CtU1) (Cw := CwU1) (Cg := CgU1) (Cj := CjU1) (Cd := CdU1)
    (Cf := CfU1) (SrcC := BlockSrc) (FP := FirstRungP) (Blk := Blk) (WideClaims := WideClaims)
    (S := fun k => shieldShape (jcLyJ k)) (Lay := fun k => jcLayJ k) (Hdr := Hdr)
    U hU hK2 (jcJF_bij U hU hK2) key domain hs hL hL64 hL20 (Link.le64_of_le20 hL20) tag ioIn ioOut checkOpening Rp
    hPV hVV hPvO embDigest bInRow wDigest bOutRow b hb cx0 epRoot geomOk pfx limit segTrailer opDec incoming Jg expandO
    E R JT l srcEval tags kOpen nttLog first0 (jcFirstOCJ (L := L) tags Gf kOpen nttLog allowZero) Rt hw s
    (by subst hRt; rfl) (by subst hRt; intro seg; rfl) stmtD0
    (jcRtJ_hsd key domain hw s hhf hL20 _ _ _ _ cx0 epRoot _ stmtD0 bdig0 E R hE hRb hRs Rt hRt) bdig0
    (jcRtJ_hbd key domain hw s hhf hL20 _ _ _ _ cx0 epRoot _ stmtD0 bdig0 E R hE hRb hRs Rt hRt) st0 pos0 hst hpos
    decIn0 hdi hdI (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq
    (jcRtJ_hin key domain hw s hhf hL20 _ _ _ _ cx0 epRoot _ stmtD0 bdig0 E R hE hRb hRs Rt hRt decIn0)
    lim mLim expand maxTower hRd hRs hRo (jcD0J src0) (jcD0J_len src0) (jcO0J c0) rfl
    (jcRtJ_hRtL key domain hw s hhf hL20 _ _ _ _ cx0 epRoot _ stmtD0 bdig0 E R hE hRb hRs Rt hRt hpL)
    (jcRtJ_hRtS key domain hw s hhf hL20 _ _ _ _ cx0 epRoot _ stmtD0 bdig0 E R hE hRb hRs Rt hRt hpS)
    Adv qa hAdv xJ famsLogUpW16U1 famsOK_shieldU1 (fun k => shieldU1_shapes_w16Widths _ (jcLyJ_mem k)) (fun _ => rfl)
    bi (fun k => by rw [hbi k]; rfl) (fun k => by rw [hbi k]; rfl) (fun k => by rw [hbi k]; rfl)
    (fun k => by rw [hbi k]; rfl) (fun k cu rt ts => by rw [hbi k]; rfl)
    (fun _ => jcCsAHR U (jcRJ tags L (Nat.le_trans (by norm_num) hL20) dA dH posI kr rows encG e Q))
    (fun k => by rw [hbi k]; rfl) n0I n0O hn0I hn0O qI ℓI hqI hℓI qO ℓO hqO hℓO hcl hep hsq hlen hq102 hq102O hsqO
    hlenO εJ εfirst εlater hJ hFirst hLater πr ix fJ

end End

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): the slot facts hold at the last slot of every installed block
(`AsmJR.jcNsJ`); failure fixture `AsmJR.jcNsJ_fix` (width `2` fails at slot `0`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0) (k : ℕ),
        0 < (slotShape (jPk tag ioIn ioOut checkOpening Rp k) 22).1
          + (slotShape (jPk tag ioIn ioOut checkOpening Rp k) 22).2.1)
    ∧ ¬ (((W16R2.shieldSlots.getD 0 (0, 0, 0)).1 + (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.1)
        * (W16R2.shieldSlots.getD 0 (0, 0, 0)).2.2 + 2 ≤ 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, ⟨fun tag ioIn ioOut checkOpening Rp k => (jcNsJ tag ioIn ioOut checkOpening Rp k 22
    (by rw [jPk_slots]; decide)).1, jcNsJ_fix⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJF
