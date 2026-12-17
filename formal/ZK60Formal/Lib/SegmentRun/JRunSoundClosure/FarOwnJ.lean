/-
Profile J (`w16b6j-dev-v1`), the far case at the ADVERSARY'S OWN LOG: **`Pr[RunAcc ∧ ¬ CloseInJ (Adv's log)] ≤
jfxEpsFarT q`**.

`FarTightJ.jfx_far_bndIHT` bounds the far case with `CloseInJ` read on IN-C's stage prover's log (`FarClJ.jfxFarEv_iff`).
That log is the common log `jcLg4` plus later queries (`RunPv.jcsp_log`), and on such a log `CloseInJ` is the one at the
adversary's own log (`OwnLogJ.own_closeInJ`: key separation `KeySep tag key`, `143 ≤ L`). So:

* **`jfx_far_own`**: with the premises of `jfx_far_bndIHT` and `hsep`, `h143`, `Pr[RunAcc ∧ ¬ CloseInJ … s
  (Adv.runLog G).2] ≤ jfxEpsFarT q`; at J's budget `q = qa + 613` (`InLenJ.jFarN_J`) this is
  `qa·262,172·2^-128 + 160,973,608·2^-128` (`FarTightJ.jfxEpsFarT_J`). This is the `b` of
  `SplitJTZ.jDeployed_closed_JTZ_le`'s far case.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FarTightJ`'s (the bound below `1`, the not-close conjunct inhabited);
no new probability bound beyond `FarTightJ`'s (this file moves its event).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarTightJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarClJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FarOwnJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify Code
open ZK60.Exec.StageV (IncV OutcV StageGeom IncCtx incHeadDraws StageSeg incCtx)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcRep_runH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.XI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarXCJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarCovJ
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarBndJ (jfxFarEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Ext
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarTightJ (jfxEpsFarT jfx_far_bndIHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarClJ (jfxFarEv_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (own_closeInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcLg4)
open ZK60.HonestShield (KeySep)
open scoped ENNReal

section Bnd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **THE FAR CASE AT THE ADVERSARY'S OWN LOG**: `Pr[RunAcc ∧ ¬ CloseInJ … s (Adv.runLog G).2] ≤ jfxEpsFarT q`. -/
theorem jfx_far_own (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK : Fintype.card K = gP ^ 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L)
    (Vi : IncV) (Gs : StageGeom) (p : RtPart) (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s) (hep : epRoot = s.inRoot)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hRr : I.pX.rows = 6) (hIX : RkPcsAt U tag ogEp I.pX) (hfX : 8 * I.pX.rows ≤ L) (hnC : I.nIn + 6 ≤ 2 ^ 61)
    -- the profile's numeric facts (`jsoPfI_valid`)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : sqN (clsHdrOf hw s) + (jIncPart p).sq < 2 ^ 64)
    (hlen : (clsHdrOf hw s).length + 2 + (jIncPart p).len ≤ 2 ^ 21)
    -- the replay of the run (`jcRep_runH`, `jcRep_bounded`, `jso_repI_run`)
    (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Block.Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Block.Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    -- the decoder's canonicity (discharged by the J7 lane: `jcsr_canon_in`, `CanX.jso_canonX_in`)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.inSeg.1.core)
    (hcanXT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), ∀ z ∈ T.inSeg.1.closes, Block.HidingCanon z)
    -- the query count
    (hsep : KeySep tag key) (h143 : 143 ≤ L)
    (q : ℕ) (hq : qa + (1 + (Rt.hdr.length + (2 + Rt.inLen))) ≤ q) (hq102 : q + 1 ≤ 2 ^ 102) :
    prH (fun G => RunAcc E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
      (jcSegs Adv) G ∧ ¬ CloseInJ Hdr tag L h64 key domain hs hL s (Adv.runLog G).2)
      ≤ jfxEpsFarT q := by
  refine le_trans (prH_mono ?_) (jfx_far_bndIHT U hU hK hbij key domain hs hL hL20 hL64 tag h64 Vi Gs p I cx0 epRoot Vo Rt hw s hhdr hep hin hRr hIX hfX hnC hsqs hsq hlen mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC qb hblkB hblk o0 Adv qa hAdv hcanT hcanXT q hq hq102)
  intro G hG
  obtain ⟨hacc, hnc⟩ := hG
  obtain ⟨Rx, hRx⟩ := jcsp_log Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 0 Adv G
  have hRx' : ((jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0
      0)).runLog G).2 = jcLg4 domain key (clsHdrOf hw s) stmtD0 st0 pos0 decIn0 Adv G ++ Rx := by
    rw [← hhdr]
    exact hRx
  refine (jfxFarEv_iff tag h64 key domain hs hL s _ _ _ _ _ _ _ _ _ G).mpr ⟨hacc, fun hc => hnc ?_⟩
  exact (own_closeInJ tag h64 key domain hs hL hsep h143 hw s stmtD0 st0 pos0 decIn0 Adv G _ Rx hRx').mp hc

end Bnd

/-! ## Non-vacuity -/

/-- `FarTightJ`'s. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FarTightJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FarTightJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FarOwnJ
