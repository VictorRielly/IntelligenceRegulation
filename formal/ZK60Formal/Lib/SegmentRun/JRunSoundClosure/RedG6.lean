/-
Profile J v2 (D109), the reduction lane: **the final theorem's chain re-pointed onto the guarded carried fact** (ruling
J7c-fn1 (a)): `RedFx.dry6_badSUV` and `RedD7.dry7_badSUV` with the J7c route `SWRepB.dry5_badSUV` replaced by
`SWFnA.dry5g_badSUV` (same binders in the same order; only `hFn`'s type changes, to `SWFnA.FnS2`, whose anchor and
plan clauses apply only when the block's listing is non-empty).

* **`dry6g_badSUV`**: `RedFx.dry6_badSUV` over `SWFnA.dry5g_badSUV` (every supplied argument unchanged);
* **`dry7g_badSUV`** / **`soundSUV7g`**: `RedD7.dry7_badSUV` over `dry6g_badSUV` (the window family `gS := RedGs.gSF`,
  `gB := RedGs.gBF … Zh sH eI gT`, its pins and the IO field's window inputs supplied as before).

Definitions whose types are the theorems; their binder lists are the punch list. No premise carries a conclusion. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RedGs`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedFx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedD7
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWFnA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedG6

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ) (hR : ShieldU1Run R) (qa : ℕ)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH THE BLOCK D DATA AT S, `hFn` GUARDED**: `SWFnA.dry5g_badSUV` with `hs`, `hL`, `kc`, `ff`, O's seven reduction
fields, `RD := rdS` (PIN `kr = 7`), `Rm := RmS`, `msX := msXS`, `hlin := hlinS`, `hL2`, `e2 := e2S` supplied. A
definition whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry6g_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI gS gB hgI hgL hgO hgK O hcR hcT hcA hcP hS hSi
    hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio o Zh sH eI sk εmax hoff hWr hw hok =>
  SWFnA.dry5g_badSUV Lq hL20 R cfg hp (FarDepSJ.hs_of_domS hdom) (FarDepSJ.hL_of_domS hdom hL20) hL64 h64 U hU hbij
    hK sJ0 d0 o0 s0 A nI (KcS.kcS Lq cfg (XsS.XsS Lq cfg) (KcS.RpS Lq hL20 cfg) (KcS.BpS Lq cfg)) hR
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
    (SBFm.msXS U cfg.P₀.stageTag Lq h64) (RedPn.hL2S hL20) RedPn.e2S qa
    hWeights hIn hOut dBase rJ tJ rB tB h1 hdom
    (FarDepSJ.farFactsS_pin Lq hL20 hL64 R cfg hdom hp (HcanS.hcanS Lq cfg)) hqa hA0 hd0 hPV hVV hEF hPv hnI gS gB
    hgI hgL hgO hgK
    (RedOq.J7OthQ.toP O hU RDLn.bVE2S
      (fun b => RDLn.vOCSE2S_bounded Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 cfg.P₀.blockKey ForestJT.towerDom
        ForestJT.anchorDom ForestJT.planDom (fun b' r x y => DecOutS.decOutS_bounded Lq cfg b' r x y) b)
      (AdaptDeployedJ.aProj_bounded s0 hA0) RedFin.hVS)
    hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (SBPo3.hlinS U cfg.P₀.stageTag Lq h64) o Zh sH eI sk εmax hoff hWr hw hok

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE DRY RUN WITH THE WINDOW FAMILY PINNED, `hFn` GUARDED**: `dry6g_badSUV` at `gS := gSF`, `gB := gBF … Zh sH eI gT`,
the pins `hgI` … `hgK`, and the IO field's `o`, `hoff`, `hWr`, `hw` (hence `sk`, `εmax`) supplied. A definition whose
type is the theorem; its binder list is the punch list. -/
noncomputable def dry7g_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI (Zh : Fin blocks → JOut → List Link.Stp)
    (sH eI : Fin blocks → ℕ) gT O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0
    hio hok =>
  dry6g_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ tJ
    rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT)
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.2
    O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn co hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (RedGs.oS cfg) Zh sH eI _ _ (RedGs.hoffS cfg) (RedGs.hWrS cfg sJ0)
    (BatIoF.hw_SE2F (cfg := cfg) (sJ := sJ0) (Lq := Lq) (h64 := h64) (U := U) (hbij := hbij) (Rw := fun _ => false)
      (Ks := KsT cfg.key cfg.P₀.blockKey) (hk' := Or.inl rfl) (off := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (o := RedGs.oS cfg) (Wf := WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (hW := SWDry3.hW_S (cInS cfg) (gOS cfg)) (hW64 := SWDry3.hW64_S (cInS cfg) (gOS cfg)) (Zh := Zh) (sH := sH)
      (eI := eI) (c := JRootT.run) (hs := hs_of_domS hdom) (hL := hL_of_domS hdom hL20)
      (Alk := BatWX.AlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
        (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
        (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
        (hL_of_domS hdom hL20))
      (T := BatWX.TSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
        (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
        (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
      (mlk := BatWX.mlkSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
        (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
        (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom)
        (hL_of_domS hdom hL20))
      (F4 := BatWX.F4Sk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
        (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
        (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S)
      (DS := BatWX.DSk Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
        (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
        (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64)
        (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64 (RedPn.hL2S hL20) RedPn.e2S (RedGs.hcardS hK))
      (gT := gT) (gS := RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (hi := SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)
      (st := stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) (decOut := decOutS Lq cfg)
      (d0 := d0) (o0 := o0) (xJ := SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))
      (RD := RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (nE := NRS) (kO := cfg.P₀.blockKey) (nT := NRS)
      (dT := ForestJT.towerDom) (dA := ForestJT.anchorDom) (dP := ForestJT.planDom) (s0 := s0) (A := A) rfl)
    hok

end Final

/-- **THE FINAL THEOREM AT SUV, WINDOW FAMILY PINNED, `hFn` GUARDED** (the statement of `dry7g_badSUV`). -/
theorem soundSUV7g : type_of% @dry7g_badSUV := @dry7g_badSUV

/-! ## Non-vacuity -/

/-- `RedGs`'s (module header). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedGs.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedGs.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedG6
