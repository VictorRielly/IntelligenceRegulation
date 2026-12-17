/-
D108, the S bundle's window system (the J7 instance lane): **`BatGT`'s final-family objects, generic in the block
family** (the ruling on FINDING red-sH2, option (a), done once): the per-kind head starts change the block family, so
its listing, its window run and the tower item `gT` change with it; every object here takes the block family `gB` as
a parameter.

* **`chsFG gB wL`**, **`runSG gB wL`**, **`gTFinG gB wL`**: `BatGT.chsF` / `runS` / `gTFin` with the block family
  `gB` in place of `gBF .. sHS ..` (the listing of `wdJT gSF (gB (gTfam wL (OC.ret ())))`, the window run at the final
  pass at that listing, and `gTfam wL` at that run);
* **`chsW_gTFinG`**: for every `gB` that reads `gT` only through roots and heads (`hgB`, `BatGT.gBF_rh`'s form), the
  per-window listing of `wdJT gSF (gB (gTFinG gB wL))` at any bounds IS `chsFG gB wL`;
* **`chsFG_F`**, **`runSG_F`**, **`gTFinG_F`**: at `gB := gBF .. sHS ..` these are `BatGT`'s objects;
* **`hgB_gBF`**: `hgB` holds at the single-start family `gBF .. Zh sH eI` for EVERY `Zh`, `sH`, `eI`;
* **`gBK sHK`** (kind-wise family: kind `j` of block `k` is kind `j` of `gBF .. ZhS (sHK j) eIS`), **`hgB_K`**; and
  for any `gB` kind-wise equal to `gBF` at starts `sHK` (`hkw`): **`hgB_kw`** (so `chsW_gTFinG` applies),
  **`kw_first`**, **`kw_bind`**, **`kw_later`** (the tower kinds pass through), **`kw_root`** (the run kinds sit on
  `.run`). `gBK_S`: at the constant starts `sHS` the kind-wise family is `gBF .. sHS ..` itself.

No premise carries a conclusion; `hgB` and `hkw` hold at `gBF` (`hgB_gBF`, `rfl`) and at `gBK` (`hgB_K`, `rfl`). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatGT`'s (the fuel covers the last block; one lower fails).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGTG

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- S's window type. -/
local notation "WinS" => Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS

/-! ## 1. The listing, the run and the item `gT`, generic in the block family -/

/-- **The listing** of the final family with block family `gB`, at the placeholder run. -/
noncomputable def chsFG (gB : (Fin blocks → JBW8 → WinS) → Fin blocks → JBW8 → WinS) (wL : Fin blocks → WinS) :
    OutS → List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :=
  chsW (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (gB (BatGT.gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL (OC.ret ()))))

/-- **The window run** at the final pass and the listing `chsFG gB`. -/
noncomputable def runSG (gB : (Fin blocks → JBW8 → WinS) → Fin blocks → JBW8 → WinS) (wL : Fin blocks → WinS) :
    OC (QB Lq) Dig Unit :=
  runF (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
    (stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
      (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
    (runP (aProj s0 A) (vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom
      planDom))
    (chsFG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB wL)

/-- **THE ITEM `gT` for the block family `gB`**: the tower windows at the window run `runSG gB`. -/
noncomputable def gTFinG (gB : (Fin blocks → JBW8 → WinS) → Fin blocks → JBW8 → WinS) (wL : Fin blocks → WinS) :
    Fin blocks → JBW8 → WinS :=
  BatGT.gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL
    (runSG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB wL)

/-- **THE LISTING OF THE FINAL FAMILY IS `chsFG gB`**, for every block family that reads `gT` only through roots
and heads (at any bounds `ub`). -/
theorem chsW_gTFinG (gB : (Fin blocks → JBW8 → WinS) → Fin blocks → JBW8 → WinS)
    (hgB : ∀ gT gT' : Fin blocks → JBW8 → WinS, (∀ k j, (gT k j).root () = (gT' k j).root ()) →
      (∀ k j, (gT k j).heads () = (gT' k j).heads ()) →
      ∀ k j, (gB gT k j).root () = (gB gT' k j).root () ∧ (gB gT k j).heads () = (gB gT' k j).heads ())
    (wL : Fin blocks → WinS) (ub : JWin5 → Option ℕ) :
    chsW (bndW (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (gB (gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB wL))) ub)
      = chsFG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI gB wL :=
  BatGT.chsW_bndW_congr _ _ _ ub
    (fun k j => (hgB _ _
      (fun k' j' => (BatGT.gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').1)
      (fun k' j' => (BatGT.gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').2) k j).1)
    (fun k j => (hgB _ _
      (fun k' j' => (BatGT.gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').1)
      (fun k' j' => (BatGT.gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').2) k j).2)

/-! ## 2. At the single-start family these are `BatGT`'s objects -/

/-- **`chsFG` at `gBF .. sHS ..` is `BatGT.chsF`.** -/
theorem chsFG_F (wL : Fin blocks → WinS) :
    chsFG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0)) wL
      = BatGT.chsF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL := by
  unfold chsFG BatGT.chsF
  rfl

/-- **`runSG` at `gBF .. sHS ..` is `BatGT.runS`.** -/
theorem runSG_F (wL : Fin blocks → WinS) :
    runSG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0)) wL
      = BatGT.runS Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL := by
  unfold runSG BatGT.runS
  rw [chsFG_F]

/-- **`gTFinG` at `gBF .. sHS ..` is `BatGT.gTFin`.** -/
theorem gTFinG_F (wL : Fin blocks → WinS) :
    gTFinG Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR nI
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0)) wL
      = BatGT.gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL := by
  unfold gTFinG BatGT.gTFin
  rw [runSG_F]

/-- **`hgB` at the single-start family, at EVERY header data `Zh`, `sH`, `eI`** (`BatGT.gBF_rh` at any start). -/
theorem hgB_gBF (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ) :
    ∀ gT gT' : Fin blocks → JBW8 → WinS, (∀ k j, (gT k j).root () = (gT' k j).root ()) →
      (∀ k j, (gT k j).heads () = (gT' k j).heads ()) →
      ∀ k j, (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT k j).root ()
          = (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT' k j).root ()
        ∧ (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT k j).heads ()
          = (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR Zh sH eI gT' k j).heads () := by
  intro gT gT' hr hh k j
  cases j
  · exact ⟨hr k .first, hh k .first⟩
  · exact ⟨hr k .bind, hh k .bind⟩
  · exact ⟨hr k .later, hh k .later⟩
  all_goals exact ⟨rfl, rfl⟩

/-! ## 3. Kind-wise families -/

/-- **The kind-wise family**: kind `j` of block `k` is kind `j` of the single-start family at the start `sHK j`
(header data `ZhS`, `eIS`). The ruling's per-kind family is this shape at `sHK .m = sHM`, `sHK .lk = sHL`, `sHS`
elsewhere. -/
noncomputable def gBK (sHK : JBW8 → Fin blocks → ℕ) (gT : Fin blocks → JBW8 → WinS) : Fin blocks → JBW8 → WinS :=
  fun k j => RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (sHK j)
    (RedHk.eIS cfg sJ0) gT k j

/-- **At the constant starts `sHS` the kind-wise family is the single-start family.** -/
theorem gBK_S :
    gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (fun _ => RedHk.sHS cfg sJ0)
      = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) := rfl

variable {Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR} in
/-- **`hgB` for every family kind-wise equal to `gBF` at starts `sHK`.** -/
theorem hgB_kw (gB : (Fin blocks → JBW8 → WinS) → Fin blocks → JBW8 → WinS) (sHK : JBW8 → Fin blocks → ℕ)
    (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
      (sHK j) (RedHk.eIS cfg sJ0) gT k j) :
    ∀ gT gT' : Fin blocks → JBW8 → WinS, (∀ k j, (gT k j).root () = (gT' k j).root ()) →
      (∀ k j, (gT k j).heads () = (gT' k j).heads ()) →
      ∀ k j, (gB gT k j).root () = (gB gT' k j).root () ∧ (gB gT k j).heads () = (gB gT' k j).heads () := by
  intro gT gT' hr hh k j
  rw [hkw gT k j, hkw gT' k j]
  exact hgB_gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (sHK j) (RedHk.eIS cfg sJ0)
    gT gT' hr hh k j

/-- **`hgB` at the kind-wise family.** -/
theorem hgB_K (sHK : JBW8 → Fin blocks → ℕ) :
    ∀ gT gT' : Fin blocks → JBW8 → WinS, (∀ k j, (gT k j).root () = (gT' k j).root ()) →
      (∀ k j, (gT k j).heads () = (gT' k j).heads ()) →
      ∀ k j, (gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK gT k j).root ()
          = (gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK gT' k j).root ()
        ∧ (gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK gT k j).heads ()
          = (gBK Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR sHK gT' k j).heads () :=
  hgB_kw _ sHK (fun _ _ _ => rfl)

variable {Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR}
variable (gB : (Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
    Dig OutS) → Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq)
    Dig OutS) (sHK : JBW8 → Fin blocks → ℕ)
  (hkw : ∀ gT k j, gB gT k j = RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg)
    (sHK j) (RedHk.eIS cfg sJ0) gT k j)

include hkw in
/-- **The `.first` kind passes the tower window through.** -/
theorem kw_first (gT : Fin blocks → JBW8 → WinS) (k : Fin blocks) : gB gT k .first = gT k .first :=
  (hkw gT k .first).trans rfl

include hkw in
/-- **The `.bind` kind passes the tower window through.** -/
theorem kw_bind (gT : Fin blocks → JBW8 → WinS) (k : Fin blocks) : gB gT k .bind = gT k .bind :=
  (hkw gT k .bind).trans rfl

include hkw in
/-- **The `.later` kind passes the tower window through.** -/
theorem kw_later (gT : Fin blocks → JBW8 → WinS) (k : Fin blocks) : gB gT k .later = gT k .later :=
  (hkw gT k .later).trans rfl

include hkw in
/-- **The five run kinds sit on the run root.** -/
theorem kw_root (gT : Fin blocks → JBW8 → WinS) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false)
    (hb : j ≠ .bind) : (gB gT k j).root () = JRootT.run := by
  rw [hkw gT k j]
  cases j
  · exact absurd hj (by decide)
  · exact absurd rfl hb
  · exact absurd hj (by decide)
  all_goals rfl

end AtS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatGT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatGT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGTG
