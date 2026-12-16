/-
Profile J v2 (D109), the reduction lane, the ruling on FINDING J7b-co1 (option (a)): **the final theorem at SUV and
its knowledge-soundness twin with the census slot DISCHARGED** by the census lane's `SBCqS.cenSU_coS_kc`.

* **`dry6h_badSUV`**: `RedG6.dry6g_badSUV` over `RedCh.dry5h_badSUV`, with the census slot at the final chain's replay
  `PreOCS Lq cfg (KcS.kcS ..)` supplied by `SBCqS.cenSU_coS_kc … hA0 hqa h1` (the census bound for every adversary;
  its premises are the domain pin, the header pin, `U² = 7`, `U` a basis, `|K| = p²`, `Lq < 2^64`, `A.Bounded qa`,
  `1 ≤ qa < 2^100`, all already binders of the chain). The binder `co` is gone;
* **`dry7h_badSUV`** / **`dry9h_badSUV`** / **`soundSUV9h`**: `RedG6.dry7g_badSUV` / `RedG9.dry9_badSUV` without `co`;
* **`ks9h`** / **`ksSUV9h`**: `RedG9.ks9` without `co`: `KnowledgeSound … FinD111.εJ_d111` at SUV.
Definitions whose types are the theorems; their binder lists are the punch list.

No premise carries a conclusion. No new probability bound; the constant does not move (`εJ_d111`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SolPosFinalS`'s (via `RedG9`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedCh
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedG9
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCqS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedCh9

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE)

section Final6

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ) (hR : ShieldU1Run R) (qa : ℕ)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **`RedG6.dry6g_badSUV` WITH THE CENSUS SLOT DISCHARGED** by `SBCqS.cenSU_coS_kc` at the final chain's replay
`PreOCS Lq cfg (KcS.kcS ..)`, over `RedCh.dry5h_badSUV`; the binder `co` is gone. A definition whose type is the
theorem; its binder list is the punch list. -/
noncomputable def dry6h_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI gS gB hgI hgL
    hgO hgK O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio o Zh sH eI sk εmax hoff hWr hw hok =>
  RedCh.dry5h_badSUV Lq hL20 R cfg hp (FarDepSJ.hs_of_domS hdom) (FarDepSJ.hL_of_domS hdom hL20) hL64 h64 U hU hbij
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
    hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn
    (SBCqS.cenSU_coS_kc Lq hL20 U hbij R cfg hU hL64 hdom hp hK s0 A qa hA0 hqa h1)
    hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (SBPo3.hlinS U cfg.P₀.stageTag Lq h64) o Zh sH eI sk εmax hoff hWr hw hok

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **`RedG6.dry7g_badSUV` over `dry6h_badSUV`** (the window family pinned; no `co`). A definition whose type is
the theorem; its binder list is the punch list. -/
noncomputable def dry7h_badSUV :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) hd0 hPV hVV hEF hPv hnI (Zh : Fin blocks → JOut → List Link.Stp)
    (sH eI : Fin blocks → ℕ) gT O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    hok =>
  dry6h_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ tJ
    rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI
    (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT)
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.1
    (RedGs.gSF_pins Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI).2.2.2
    O hcR hcT hcA hcP hS hSi hB hBi hBT hposN hFn hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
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

end Final6


section Final9

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (nI : ℕ) (hR : ShieldU1Run R)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **`RedG9.dry9_badSUV` over `dry7h_badSUV`** (the position lane's deliveries plugged in; no `co`). A definition
whose type is the theorem; its binder list is the punch list. -/
noncomputable def dry9h_badSUV (A : AdvS Hdr Lq) (qa : ℕ) :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB h1 hqa (hA0 : A.Bounded qa) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) hPV hVV hEF hPv hnI
    gT O hcR hcT hcA hcP hB hBi hBT hcLaterF hcMF hcScF hcRelF hcLkF (h0 : o0.1.1 = []) hio =>
  dry7h_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 A nI hR qa hdom hWeights hIn hOut dBase rJ
    tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0) (RedHk.eIS cfg sJ0) gT O hcR hcT
    hcA hcP
    (fun G s => RedG9.hSE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    (fun G s => RedG9.hSiE Lq hL20 cfg hdom U hbij sJ0 d0 o0 s0 A nI G s)
    hB hBi hBT
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).1
    (SolPosFinalS.posFn_closed Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) hL64 h64 sJ0 d0 o0 s0 A
      hd0).2
    hcLaterF hcMF hcScF hcRelF hcLkF h0 hio
    (fun k G => RedHk.hokS Lq cfg sJ0 (DecOutS.decOutS Lq cfg) d0 o0 RDLn.NRS cfg.P₀.blockKey RDLn.NRS
      ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom s0 A hL20 hL64 hd0 h0 k G)

set_option linter.defProp false in
include hp hU hbij hK hL64 in
/-- **THE SUV KNOWLEDGE-SOUNDNESS TWIN OVER `dry9h_badSUV`**: `RedG9.ks9` with the census slot discharged (no `co`). -/
noncomputable def ks9h :=
  fun (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes) hWeights hIn hOut dBase
    rJ tJ rB tB hd0 hPV hVV hEF hPv hnI h0 hio
    (gT O : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcR hcT hcA hcP : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hB hBi hBT : ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _)
    (hcLaterF hcMF hcScF hcRelF hcLkF :
      ∀ (qa : ℕ) (A : AdvS Hdr Lq) (_ : 1 ≤ qa) (_ : qa < 2 ^ 100) (_ : A.Bounded qa), _) =>
  FinD111.ksSUV_of Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
    (fun qa A h1 hqa hA0 =>
      dry9h_badSUV Lq hL20 R cfg hp hL64 h64 U hU hbij hK sJ0 d0 o0 s0 nI hR A qa hdom hWeights hIn hOut dBase
        rJ tJ rB tB h1 hqa hA0 hd0 hPV hVV hEF hPv hnI (gT qa A h1 hqa hA0) (O qa A h1 hqa hA0)
        (hcR qa A h1 hqa hA0) (hcT qa A h1 hqa hA0) (hcA qa A h1 hqa hA0) (hcP qa A h1 hqa hA0)
        (hB qa A h1 hqa hA0) (hBi qa A h1 hqa hA0) (hBT qa A h1 hqa hA0)
        (hcLaterF qa A h1 hqa hA0) (hcMF qa A h1 hqa hA0) (hcScF qa A h1 hqa hA0) (hcRelF qa A h1 hqa hA0)
        (hcLkF qa A h1 hqa hA0) h0 hio)

end Final9

/-- **THE FINAL THEOREM AT SUV, CENSUS SLOT DISCHARGED** (the statement of `dry9h_badSUV`). -/
theorem soundSUV9h : type_of% @dry9h_badSUV := @dry9h_badSUV

/-- **THE FINAL KNOWLEDGE-SOUNDNESS THEOREM AT SUV, D111, CENSUS SLOT DISCHARGED** (the statement of `ks9h`). -/
theorem ksSUV9h : type_of% @ks9h := @ks9h

/-! ## Non-vacuity -/

/-- `RedG9`'s (`SolPosFinalS`'s, module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RedG9.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RedG9.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedCh9
