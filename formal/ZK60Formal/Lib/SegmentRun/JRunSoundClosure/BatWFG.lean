/-
D108, the S bundle's window system (the J7 instance lane): **every window of the final family with block family `gB`
is `WinOK`, and O's fields `he`, `hround`, `hstab`, `hℓ` there** (the ruling on FINDING red-sH2, option (a); twins
of `BatWF`'s), for every `gB` kind-wise equal to the single-start family `gBF .. ZhS (sHK j) eIS` at some per-kind
starts `sHK` (`hkw`; `rfl` at `BatGTG.gBK sHK`, so at the ruling's per-kind family).

* **`hBok_LG`**: every block kind of `gB (gTLG .. gB)` is `WinOK` at `BatWF.εBF` / `nBF` (`BatRkG.hBok_SG` with
  `BatOkG.hTfOk_LG`, `BatOkG.hTbOk_LG` and the NAMED `.later` input `hTl`, as in `BatWF`);
* **`WdFK`**: the final family `HdisJ.wdB gSF (gB (gTLG .. gB)) (hiSJ ..)`; **`wdF_okG`**: every window of it is
  `WinOK` (`BatWS.wdS_ok`, bind cut `BatOkT.hnb_L`);
* **`he_FG`** (at `εJ`), **`hround_FG`**, **`hstab_FG`**, **`hℓ_FG`** (at `ℓ := RDLn.NRS`, `BatWF.nF_le_NRS`).

Named premises (none carrying a conclusion): the public pins `hU`, `hVV`, `hnI`, `hhf`; `hTl` (the `.later` window's
`WinOK`, as in `BatWF`); `hkw` (satisfiable: `rfl` at `BatGTG.gBK`). No probability bound; the caps are
`ConstJ.εJ`'s, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWS`'s (the census family meets `wdS_ok`'s premises; failure
control: a cap-`1` census component misses the cap premise).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRkG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWFG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS MS NOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatOkS (fSF stpSF nSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (εOfJ nOfJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)
  (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
  (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS)
  (hTl : ∀ k, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg) (BatGTL.wLS Lq R cfg sJ0 o0 csL skL k)
    ((capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap ())
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hK hTl hkw in
/-- **Every block kind of `gB (gTLG .. gB)` is `WinOK`** (module header). -/
theorem hBok_LG : ∀ k j, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB) k j)
      (BatWF.εBF R cfg sJ0 (K := K) k j) (BatWF.nBF cfg sJ0 k j) () :=
  BatRkG.hBok_SG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR gB sHK hkw _ BatWF.εTL (BatWF.nTL cfg sJ0)
    (fun k => BatOkG.hTfOk_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB k)
    (fun k => BatOkG.hTbOk_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB k)
    hTl

include hK hTl hkw in
/-- **EVERY WINDOW OF THE FINAL FAMILY IS `WinOK`** (module header). -/
theorem wdF_okG (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32) :
    ∀ w, WinOK (fSF Lq hL20 R cfg hdom h64 sJ0) (stpSF Lq R cfg)
      (wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
        (SBRg.hiSJ Lq hL20 cfg hhf sJ0))
      (εOfJ GsJ.εSJ (BatWF.εBF R cfg sJ0 (K := K)) w) (nOfJ (nSS R cfg sJ0) (BatWF.nBF cfg sJ0) w) w :=
  BatWS.wdS_ok h64 cfg.key cfg.P₀.blockKey cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BatWX.hkeyS cfg sJ0)
    (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) _ _ _ GsJ.εSJ (BatWF.εBF R cfg sJ0 (K := K)) (nSS R cfg sJ0) (BatWF.nBF cfg sJ0)
    (BatOkS.hSok_S Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A nI hU hVV hnI)
    (hBok_LG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB hTl sHK hkw)
    (fun k => BatOkT.hnb_L Lq hL20 R cfg sJ0 hhf k)

/-- **The final family with block family `gB`** (O's `Wd`): `HdisJ.wdB gSF (gB (gTLG .. gB)) (hiSJ ..)`. -/
noncomputable abbrev WdFK :=
  wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (gB (BatHcG.gTLG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB))
    (SBRg.hiSJ Lq hL20 cfg hhf sJ0)

variable (hU : U ^ 2 = algebraMap GF K 7) (hVV : cfg.P₀.statement.inp.V = 131072) (hnI : nI ≤ 32)

include hK hTl hkw hU hVV hnI in
/-- **O's `he`** at `εJ` (module header). -/
theorem he_FG : ∀ w τ it,
    (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).e w τ it ≤ εJ w := by
  intro w τ it
  refine ((wdF_okG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB hTl hhf sHK hkw hU hVV hnI w).e τ it).trans ?_
  rcases w with s | ⟨k, j⟩
  · exact GsJ.gSJ_cap s
  · exact BatOkS.hBcap_S (R := R) (hK := hK) (cfg := cfg) (sJ0 := sJ0) (εT := BatWF.εTL) (k := k) (hTf := le_rfl) (hTb := le_rfl)
      (hTl := le_rfl) j

include hK hTl hkw hU hVV hnI in
/-- **O's `hround`** (module header). -/
theorem hround_FG : ∀ w P τ it,
    (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).inW w (τ.map Prod.fst) →
    (∃ hs' : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq),
      τ.map Prod.fst = hs'.flatMap (stpSF Lq R cfg).items) →
    ¬ (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P τ →
    (PMF.uniformOfFintype (Fin ((stpSF Lq R cfg).wd it) → Dig)).toOuterMeasure
      {b | (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P
        (τ ++ (stpSF Lq R cfg).ents it (List.ofFn b))}
      ≤ (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).e w τ it :=
  CBWd.wd_round _ _ _ _ _ (wdF_okG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB hTl hhf sHK hkw hU hVV hnI)

include hK hTl hkw hU hVV hnI in
/-- **O's `hstab`** (module header). -/
theorem hstab_FG : ∀ w (H : QB Lq → Dig) (P P' : List (QB Lq × Dig))
    (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig)) (qs : List (QB Lq)),
    ((fSF Lq hL20 R cfg hdom h64 sJ0).toEnc
      ((WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).root w)).Chain H τ qs →
    (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).inW w (τ.map Prod.fst) →
    (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
    ((WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P τ ↔
      (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P' τ) ∧
    ∀ (it : ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (ds : List Dig),
      ((WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P
          (τ ++ (stpSF Lq R cfg).ents it ds) ↔
        (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf).St w P'
          (τ ++ (stpSF Lq R cfg).ents it ds)) :=
  CBWd.wd_stab _ _ _ _ _ (wdF_okG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB hTl hhf sHK hkw hU hVV hnI)

include hK hTl hkw hU hVV hnI in
/-- **O's `hℓ`** at `ℓ := NRS` on the per-window listing (module header). -/
theorem hℓ_FG : ∀ o, ∀ q ∈ CBFor2.chsW (WdFK Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI csL skL gB hhf) o,
    (q.2.flatMap (stpSF Lq R cfg).items).length ≤ RDLn.NRS :=
  CBFor2.chsW_hℓ _ (stpSF Lq R cfg) (nOfJ (nSS R cfg sJ0) (BatWF.nBF cfg sJ0)) RDLn.NRS (BatWF.nF_le_NRS cfg sJ0)
    (fun w o => (wdF_okG Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL gB hTl hhf sHK hkw hU hVV hnI w).hh o)

end AtS

/-! ## Non-vacuity -/

/-- `BatWS`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWFG
