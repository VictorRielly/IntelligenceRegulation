/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 3 (profile J, `w16b6j-dev-v1`): **the composed run
statement with IN-C's opening premise DISCHARGED** (`jrun_knowledge_stagesJO`).

`KnowJ.jrun_knowledge_stagesJ` at J's installed IN-C contract (`jcsPJ := rcIncPart (jcsViJ …) 256 256`,
`jcsGsJ := rcIncGeom (jcsViJ …) 28`, `jcsIcJ := shdP_Iin …`, W16R2's registered ones) with `hopenIn :=
StageOpen.BndIH.jso_bndIH` (the opening lane's, gated j7o-g10) and `εInOpen := jsoEpsIn qI` (`= u126 qI 4259841`). Its
instance premises are DISCHARGED here: `hK` (from `hK2`), `hRr` (six endpoint rows), `htag`, `hIA`/`hIH`/`hIX`
(`RunOpenGeoStage.rcIncAt_pA_stage`/`_pH_stage`/`rcIncAt_pX_ep`), `hkM` (eight functionals), the fits `hfIA`, `hfIH`,
`hfX`, `hfM`, `hk`, `hsqs` (the part's squeeze runs, `jcsj_sqs`), `hm`, `hcanT` (`jcsr_canon_in`), `hcanXT` (the
opening lane's `StageOpen.CanX.jso_canonX_in`), `rA = 41` (`shdN_rA`).

Named premises added against `jrun_knowledge_stagesJ`: `hep : epRoot = s.inRoot` (the instance's input-endpoint root),
`hsq`, `hlen` (the run header's squeeze count and length fit `jso_bndIH`'s profile), `hq102 : qI + 1 ≤ 2^102` (the
opening bound's range; parametric budget, ruling 05:16:00Z). Removed: `hopenIn`, `εInOpen`, `p`, `Gs`, `Ic`, `rHI`,
`SI`. `hopenOut` stays NAMED until the opening lane's OUT-C discharge (route O2-O5) lands.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `InstJ`'s, plus `jsoEpsIn (2^64) < 1` (`BndI.jsoEpsIn_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndIH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.CanX
import ZK60Formal.RunOpenGeoStage
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO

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
open scoped ENNReal

/-! ## 1. J's installed IN-C contract -/

/-- J's installed IN-C part (W16R2's registered profile counts, `q = eq = 256`). -/
abbrev jcsPJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) : RtPart :=
  rcIncPart (jcsViJ tag Rp embDigest bInRow) 256 256

/-- J's installed IN-C stage geometry (28 segments). -/
abbrev jcsGsJ (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) :
    StageGeom :=
  rcIncGeom (jcsViJ tag Rp embDigest bInRow) 28

/-- J's installed IN-C contract (W16R2's `shdP_Iin`). -/
abbrev jcsIcJ (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) :
    RtInc L (fun _ : Unit => jcsViJ tag Rp embDigest bInRow) (fun _ => jcsGsJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) :=
  shdP_Iin (Hdr := Unit) L hL20 tag Rp embDigest (embFoldL Rp.inp) bInRow

section Num

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)

/-- The installed part's squeeze runs are positive and at most `2^61` (`jso_bndIH`'s `hsqs`). -/
theorem jcsj_sqs : ∀ n ∈ (jIncPart (jcsPJ tag Rp embDigest bInRow)).sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
  have hA : (jcsViJ tag Rp embDigest bInRow).lay.aRows = 41 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).1
  have hH : (jcsViJ tag Rp embDigest bInRow).lay.hRows = 76 := (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.1
  have hX : (jcsViJ tag Rp embDigest bInRow).geo.epRows = 6 := rfl
  intro n hn
  simp only [RtPart.sqs, jIncPart, jcsPJ, rcIncPart, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hn
  rcases hn with ⟨-, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [hA, hH, hX]) <;> norm_num

/-- The installed contract's `H` opening has `76` rows. -/
theorem jcsj_pH_rows (L : ℕ) (hL20 : 2 ^ 20 ≤ L) : (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows = 76 := by
  change (incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14).hRows = 76
  exact (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.1

/-- The installed contract's numbers `jso_bndIH` takes: six endpoint rows, its tag, eight functionals, the fits. -/
theorem jcsj_Ic_nums (L : ℕ) (hL20 : 2 ^ 20 ≤ L) :
    (jcsIcJ L hL20 tag Rp embDigest bInRow).pX.rows = 6 ∧ (jcsIcJ L hL20 tag Rp embDigest bInRow).tag = tag
      ∧ (jcsViJ tag Rp embDigest bInRow).lay.nFunctionals = 8
      ∧ 8 * (jcsIcJ L hL20 tag Rp embDigest bInRow).pA.rows ≤ L ∧ 8 * (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows ≤ L
      ∧ 8 * (jcsIcJ L hL20 tag Rp embDigest bInRow).pX.rows ≤ L ∧ 8 * (2 * (jcsPJ tag Rp embDigest bInRow).S + 4) ≤ L
      ∧ (0 < 8 ∧ 8 ≤ 2 ^ 20 ∧ 2 * (jcsPJ tag Rp embDigest bInRow).S + 2 ≤ 2 ^ 20) := by
  have hX : (jcsIcJ L hL20 tag Rp embDigest bInRow).pX.rows = 6 := rfl
  have hS : (jcsPJ tag Rp embDigest bInRow).S = 4 := rfl
  have hA := shdN_rA tag Rp embDigest (embFoldL Rp.inp) bInRow (Hdr := Unit) L hL20
  have hH := jcsj_pH_rows tag Rp embDigest bInRow L hL20
  have hk : (jcsViJ tag Rp embDigest bInRow).lay.nFunctionals = 8 :=
    (shdP_incLay_nums Rp embDigest (embFoldL Rp.inp)).2.2.1
  refine ⟨hX, rfl, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; omega
  · rw [hH]; omega
  · rw [hX]; omega
  · rw [hS]; omega
  · rw [hS]; norm_num

/-- The installed contract's three openings meet `RkPcsAt` (`RunOpenGeoStage`'s lemmas at L29's verifier). -/
theorem jcsj_Ic_pcs {K : Type} [Field K] [Algebra GF K] (U : K) (L : ℕ) (hL20 : 2 ^ 20 ≤ L) :
    RkPcsAt U tag ogStage (jcsIcJ L hL20 tag Rp embDigest bInRow).pA
      ∧ RkPcsAt U tag ogStage (jcsIcJ L hL20 tag Rp embDigest bInRow).pH
      ∧ RkPcsAt U tag ogEp (jcsIcJ L hL20 tag Rp embDigest bInRow).pX :=
  ⟨rcIncAt_pA_stage U tag (Hdr := Unit) L hL20 (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl,
    rcIncAt_pH_stage U tag (Hdr := Unit) L hL20 (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 3 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl,
    rcIncAt_pX_ep U tag (Hdr := Unit) L hL20 (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow)
      shdP_stgDim shdP_epDim 2 256 28 (by norm_num) (by norm_num) (by show 2 ^ 12 + 256 ≤ 2 ^ 15; norm_num)
      (by show 2 ^ 8 + 256 ≤ 2 ^ 15; norm_num) rfl⟩

end Num

/-! ## 2. The composed statement with `hopenIn` discharged -/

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

/-- **IN-C's opening premise at J's installed contract** (`jso_bndIH` with its instance premises discharged; `rA = 41`
by `shdN_rA`). -/
theorem jcsj_openIn (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L) (h64 : 64 ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow b : ℕ) (cx0 : IncCtx) (epRoot : Dig)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow)) StageSeg Blk WideClaims (List UInt8)))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)) (l : ℕ)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP) (F : FirstOC L SrcC FP)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b)))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (hep : epRoot = s.inRoot)
    (hinI : ∀ seg : JInSeg (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow), Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart (jcsPJ tag Rp embDigest bInRow))
        (jIncData (jcsViJ tag Rp embDigest bInRow) cx0 seg.1)))
    (hsq : sqN (clsHdrOf hw s) + (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart (jcsPJ tag Rp embDigest bInRow)).len ≤ 2 ^ 21)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg (jcsViJ tag Rp embDigest bInRow)
      (jcsPJ tag Rp embDigest bInRow) × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (hdI : decIn0 = jDecIn (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec
      incoming)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (hRd : ∀ G, (R G).decodeFrame
      = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (d0 : SrcC × List Fp2 × List Fp2) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (qI : ℕ) (hqI : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ qI) (hq102 : qI + 1 ≤ 2 ^ 102) :
    JcsOpenBndIn U tag h64 key domain hs hL s (jcsViJ tag Rp embDigest bInRow) (Rt.hdr.length + 4)
      ogStage.lc ogStage.h ogStage.Q ogStage.e (jcsIcJ L hL20 tag Rp embDigest bInRow).pA.rows (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows (jcsPJ tag Rp embDigest bInRow).S E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
      (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) (F.fH (liftH G))) JT l (jcSegs Adv)
      (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower)
        (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0) o0 0))
      (fun o : JOut => o.1.1) (jsoEpsIn qI) := by
  have hK : Fintype.card K = gP ^ 2 := by
    have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
      rw [← hK2]
      exact Module.card_eq_pow_finrank
    have hgP : Fintype.card GF = gP := ZMod.card gP
    rw [hcard, hgP]
  have hlogs := shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)
  have hN := jcsj_Ic_nums tag Rp embDigest bInRow L hL20
  have hP := jcsj_Ic_pcs tag Rp embDigest bInRow U L hL20
  have hRi : ∀ G, (R G).decodeIn = jDecIn (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec
      incoming := fun G => (hdi G).trans hdI
  have hopenIn := jso_bndIH (K := K) (SrcC := SrcC) (FP := FP) (Blk := Blk) (WideClaims := WideClaims)
    (JointProof := List UInt8) (Hdr := Hdr) (E := E) (R := R) (JT := JT)
    (J := jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0) (tags := tags)
    (cfg := jCfgV2 kOpen nttLog) (fH := F.fH) (l := l)
    U hU hK hbij key domain hs hL hL20 hL64 tag h64 (jcsViJ tag Rp embDigest bInRow) (jcsGsJ tag Rp embDigest bInRow)
    (jcsPJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) 8 cx0 epRoot
    (jcsVoJ tag Rp wDigest bOutRow b) Rt hw s hhdr hep hinI hlogs.2.2.2.2 hN.1 hP.1 hP.2.1 hP.2.2 hN.2.1 hN.2.2.1
    hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2.1 hN.2.2.2.2.2.2.1
    (jcsj_sqs tag Rp embDigest bInRow) hsq hlen hN.2.2.2.2.2.2.2
    (fun _ => 23) stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi
    (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) hRd
    (jcBlkJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (jcBlkJH_bounded tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F bdig0 d0)
    (jcInst_blkRepH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F lim mLim expand maxTower R hRd
      bdig0 hRs d0)
    o0 Adv qa hAdv
    (fun G T => jcsr_canon_in (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec
      incoming (hRi G) T)
    (fun G T => jso_canonX_in (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow)
      (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec
      incoming (hRi G) T)
    qI hqI hq102
  exact hopenIn

/-- **RUN SOUNDNESS FOR J AT ITS INSTALLED INSTANCE, STAGE TERMS DISCHARGED, IN-C'S OPENING PREMISE DISCHARGED**
(`jrun_knowledge_stagesJ` at J's installed IN-C contract with `hopenIn := jso_bndIH`; the module header lists the added
and removed premises). -/
theorem jrun_knowledge_stagesJO (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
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
    (n0I n0O rHO SO : ℕ) (hn0I : n0I ≤ Rt.hdr.length + 4 + 20)
    (hn0O : n0O ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags
      kOpen nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + 8)
    (qI ℓI : ℕ) (hqI : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ qI)
    (hℓI : Rt.hdr.length + (2 + Rt.inLen) + 2 ≤ ℓI)
    (qO ℓO : ℕ) (hqO : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks,
      jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j))) ≤ qO)
    (hℓO : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
      nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen (jcsVoJ tag Rp wDigest bOutRow b).bp 0 (jcsVoJ tag Rp wDigest bOutRow b).bp.geom.slots ≤ ℓO)
    (εOutOpen : ℝ≥0∞)
    (hopenOut : JcsOpenBndOut U tag h64 key domain hs hL (jcsVoJ tag Rp wDigest bOutRow b)
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen
        nttLog first0) (fun _ => 23) jCntA jCntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rHO SO E R
      (fun G => jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0))
      (fun G => jStageStepsS (liftH G) (jcsViJ tag Rp embDigest bInRow) (jcsPJ tag Rp embDigest bInRow) epRoot (jcsVoJ tag Rp wDigest bOutRow b))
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
    (hep : epRoot = s.inRoot) (hsq : sqN (clsHdrOf hw s) + (jIncPart (jcsPJ tag Rp embDigest bInRow)).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart (jcsPJ tag Rp embDigest bInRow)).len ≤ 2 ^ 21) (hq102 : qI + 1 ≤ 2 ^ 102)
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
  have hO := jcsj_openIn U hU hK2 hbij key domain hs hL hL64 hL20 h64 tag ioIn ioOut checkOpening Rp embDigest bInRow
    wDigest bOutRow b cx0 epRoot geomOk pfx limit segTrailer opDec incoming E R JT l srcEval tags kOpen nttLog first0 F Rt
    hw s hhdr hep hinI hsq hlen stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi hdI lim mLim expand maxTower hRd hRs d0
    o0 Adv qa hAdv qI hqI hq102
  rw [shdN_rA tag Rp embDigest (embFoldL Rp.inp) bInRow (Hdr := Unit) L hL20] at hO
  exact jrun_knowledge_stagesJ U hU hK2 hbij key domain hs hL hL64 hL20 h64 tag ioIn ioOut checkOpening Rp hPV hVV hPvO embDigest bInRow wDigest bOutRow b hb (jcsPJ tag Rp embDigest bInRow) cx0 epRoot (jcsGsJ tag Rp embDigest bInRow) (jcsIcJ L hL20 tag Rp embDigest bInRow) geomOk pfx limit segTrailer opDec incoming Jg expandO E R JT l srcEval tags kOpen nttLog first0 F Rt hw s hhdr hinI stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi hdI inSq hin lim mLim expand maxTower hRd hRs hRo d0 hd0 o0 ho0 hRtL hRtS Adv qa hAdv xJ fams hF hW h24 bi hbiA hjp hhl hjpos hms csAH4 hcs n0I n0O (jcsIcJ L hL20 tag Rp embDigest bInRow).pH.rows rHO (jcsPJ tag Rp embDigest bInRow).S SO hn0I hn0O qI ℓI hqI hℓI qO ℓO hqO hℓO (jsoEpsIn qI) εOutOpen
    hO
    hopenOut hcl εJ εfirst εlater hJ hFirst hLater π ix f

end End

/-! ## 3. Non-vacuity -/

/-- The component's non-vacuity (gate convention): `InstJ`'s witness and fixtures, and the discharged opening bound's
value below `1` at `q = 2^64` (`BndI.jsoEpsIn_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := InstJ.nonVacuitySpec.Fixture
  premises x := InstJ.nonVacuitySpec.premises x
  honestAccepts x := InstJ.nonVacuitySpec.honestAccepts x ∧ jsoEpsIn (2 ^ 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, hp, hh⟩ := InstJ.nonVacuity
  exact ⟨x, hp, hh, jsoEpsIn_lt_one⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.KnowJO
