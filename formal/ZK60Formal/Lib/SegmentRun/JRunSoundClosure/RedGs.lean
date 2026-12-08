/-
Profile J v2 (D109), the reduction lane: **the window family's pins at S** (the coordinator's ownership change: the
stage family `gS`, its four pins `hgI` … `hgK`, the block family `gB`, and the IO field's window inputs `o`, `hoff`,
`hWr`, `hw`, `sk`, `εmax` at the final instance).

* **`gcS`**: the census component, `WdStgJ.wCen` at the run root (state always true, no range, no heads, cap `0`;
  the census is charged on its own forest by the census data `co`, so the run forest's census slot is the null
  window, as `WdStgJ.gSJ` at J and `ConstJ.capN .census = 0`);
* **`gSF`**: `SWDry.gSS` at the final instance (the four stage windows at `ApSE2`, `nE = nT = NRS`, the three `K_open`
  domains, the PIN `kr = 7`, `m2 = 69`, `wB = 551`, `lat = rsLat laterV2`) with census component `gcS`;
  **`gSF_pins`** (the four pins `hgI` … `hgK`, `SWDry.gSS_pins`), **`gSF_cen`**, **`gSF_cen_heads`** (no census
  heads, so the census conjuncts of the head facts hold at once);
* **`oS`**, **`hoffS`** (the IO window's offset: `offS … cfg.key`, `rfl`), **`hcardS`** (`78 < |K|` from `|K| = gP²`),
  **`hWrS`** (`hWr` at every block: on block `k`'s own range the pinned rule is the profile's, `BatWR.hWr_WS` at
  `prMS`, `hdrSq = cIn + 1091·k`, `819` slot squeezes);
* **`sxS`**, **`gBF Zh sH eI gT`**: the block family `BatWX.gBJSS` at the final instance's objects (prover
  `aProj s0 A`, `xJB`, `RD := rdS`, `Rm := RmS`, `msX := msXS`, `hL2S`, `e2S`, the IO window `BatIo.wIOS … sxS`,
  window prover `ApSE2`, output map `fOutT o0`), generic in the header data `Zh`, `sH`, `eI` and the tower windows
  `gT` (J7's `hcFirst` family);
* **`hwS`**: the IO field's `hw` at `gSF`, `gBF …` (`BatIoF.hw_SE2F`, root start `rfl`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the census component has no heads and cap `0` at a concrete run root;
failure control: a window whose heads are non-empty is not a prefix of the empty listing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedFx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatIoF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdStgJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedGs

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)

/-! ## 1. The stage family at S -/

section Stage

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **The census component**: the null window at the run root (no range, no heads, cap `0`). -/
def gcS : Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS :=
  WdStgJ.wCen JRootT.run

/-- **No census heads.** -/
theorem gcS_heads (o : OutS) : (gcS Lq cfg).heads () o = [] := rfl

/-- **The census component's cap is `0`.** -/
theorem gcS_e (τ : List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq × Dig))
    (it : ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) : (gcS Lq cfg).e () τ it = 0 := rfl

/-- **The census component sits on the run root.** -/
theorem gcS_root : (gcS Lq cfg).root () = JRootT.run := rfl

variable (sJ0 : ClsStmt Hdr)

/-! ## 2. The IO window's offset and own-range rule at S -/

/-- **The IO windows' offset at block `k`**: the pinned rule's offset on the run key. -/
noncomputable def oS (_k : Fin blocks) : UInt64 := offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) cfg.key

/-- **`hoff`**. -/
theorem hoffS : ∀ k : Fin blocks, offS cfg.P₀.blockKey (cInS cfg) (gOS cfg) cfg.key = oS cfg k := fun _ => rfl

/-- **`|K| > 78`** from `|K| = gP²`. -/
theorem hcardS {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) : 78 < Fintype.card K := by
  rw [hK]
  norm_num [gP]

/-- **`hWr` AT S**: on block `k`'s own range the pinned rule read at `oS` is block `k`'s profile's rule. -/
theorem hWrS : ∀ (k : Fin blocks) (k' : ℕ), (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrSq ≤ k' →
    k' < (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).cM + (2 * (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).S + 67) →
    WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) (UInt64.ofNat k' + oS cfg k)
      = (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).W (UInt64.ofNat k') := by
  intro k
  have hk26 : k.1 < 26 := k.2
  have hhs : (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl).hdrSq = cInS cfg + 1091 * k.1 := by
    show (jIncPart (FarDepSJ.pDS cfg)).sq + k.1 * 1091 = _
    ring
  exact BatWR.hWr_WS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2) cfg.P₀.blockKey cfg.key
    (BatWX.hkeyS cfg sJ0) (prMS cfg sJ0 k.1 k.2 (jpS cfg sJ0 k.1) rfl) k.1 hk26 rfl hhs
    (SBHs2.jpS_shape cfg sJ0 k.1).2


end Stage

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
  (A : AdvS Hdr Lq) (nI : ℕ) (hR : ShieldU1Run R)

/-- **THE STAGE FAMILY AT THE FINAL INSTANCE**: `SWDry.gSS` at `ApSE2`, the PIN, with census component `gcS`. -/
noncomputable def gSF : JStW4 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    OutS :=
  SWDry.gSS Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) U hbij sJ0 d0 o0 NRS NRS ForestJT.towerDom
    ForestJT.anchorDom ForestJT.planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (gcS Lq cfg)

/-- **THE FOUR STAGE PINS `hgI`, `hgL`, `hgO`, `hgK` AT `gSF`** (`SWDry.gSS_pins`). -/
theorem gSF_pins : type_of% (SWDry.gSS_pins Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) U hbij sJ0 d0 o0
    NRS NRS ForestJT.towerDom ForestJT.anchorDom ForestJT.planDom s0 A 7 69 551 (rsLat laterV2)
    (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (gcS Lq cfg)) :=
  SWDry.gSS_pins Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) U hbij sJ0 d0 o0 NRS NRS ForestJT.towerDom
    ForestJT.anchorDom ForestJT.planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (gcS Lq cfg)

/-- **`gSF`'s census component is `gcS`.** -/
theorem gSF_cen : gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI .census = gcS Lq cfg := rfl

/-- **`gSF` lists no census heads.** -/
theorem gSF_cen_heads (o : OutS) : (gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI .census).heads () o = [] := rfl

/-! ## 3. The block family at S and the IO field's `hw` -/

/-- S's IO schedule at block `k` (`SWIoS.ioSqS` at `xJB`, `rdS`). -/
noncomputable abbrev sxS (k : Fin blocks) :=
  SWIoS.ioSqS Lq cfg sJ0 U (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20))
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (hs_of_domS hdom) (hL_of_domS hdom hL20) k.1 k.2

/-- **THE BLOCK FAMILY AT THE FINAL INSTANCE** (`BatWX.gBJSS` at S's objects, the IO window `wIOS … sxS`), generic in
the header data `Zh`, `sH`, `eI` and the tower windows `gT`. -/
noncomputable def gBF (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
      OutS) :
    Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS :=
  BatWX.gBJSS Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U
    (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
    (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (SBPo3.RmS U cfg.P₀.stageTag Lq h64) (SBFm.msXS U cfg.P₀.stageTag Lq h64)
    h64 (RedPn.hL2S hL20) RedPn.e2S (hs_of_domS hdom) (hL_of_domS hdom hL20) (hcardS hK) hbij (fun _ => false)
    (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (oS cfg)
    (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
    (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Zh sH eI JRootT.run (fun k => fOutT o0 k.1)
    (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
      ForestJT.planDom s0 A)
    (BatIo.wIOS cfg sJ0 Lq U (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (Or.inl rfl)
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (oS cfg) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) Zh sH eI JRootT.run
      (fun k => fOutT o0 k.1)
      (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS ForestJT.towerDom ForestJT.anchorDom
        ForestJT.planDom s0 A)
      (sxS Lq hL20 R cfg hdom h64 U sJ0))
    gT

end Final

/-! ## Non-vacuity -/

/-- Premise: a window whose heads on an output are a prefix of the empty listing; honest: the census component
(`gcS`) at a concrete query size and configuration. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises hd := hd <+: []
  honestAccepts hd := hd = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], List.nil_prefix, rfl⟩

/-- **Failure control**: non-empty heads are not a prefix of the empty listing. -/
theorem nonVacuity_fail : ¬ nonVacuitySpec.premises [0] := by
  show ¬ ([0] <+: ([] : List ℕ))
  intro h
  exact absurd (List.IsPrefix.length_le h) (by simp)

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedGs
