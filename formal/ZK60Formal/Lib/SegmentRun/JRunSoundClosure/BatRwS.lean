/-
D108, the S bundle's window system (the J7 instance lane): **O's replay fields `bR`, `hRw`, `hRbud` at the final
family** `HdisJ.wdB gSF (gBF .. gTL) hi` (any bind cut `hi`, any chain encoder and steps, any head listing).

* generic, S's block kinds: **`potMG`**, **`ePot_wMS`** (`M` at any column extractor: three rounds at
  `maskEps 34 23`, the extractor is not read); **`sqND_defSx_le`**, **`ePot_wDefS`** (`Rel` at any five define
  schedules whose slots lie in W16R2's relation layers at escape count at most `80`: at most `scEps 170400`);
  **`ePot_wIO1`**, **`sqND_ioSq4`** (the IO window at the four-cut IO schedule: `scEps 38`); **`hks_DSF`**,
  **`hdg_DSF`** (S's `Rel` schedule `SBFrR.DSF` keeps only slots of the W16R2 layers, escape count `80`);
* at S: **`jpS_nFun`** (S's block parameters have `34` functionals); **`hSe_S`** (every stage component of `gSF`
  within `bRJ 267 666`: `NdJ.ndI_J` / `ndO_J` at `viDS`, `voS`); **`hBe_S`** (every run-root block kind of
  `gBF .. gT` within `bRJ 267 666`, for ANY tower family `gT` off the run root on `.first` / `.later` whose bind
  window is within `2·uJ`); **`hTb_L`** (`gTL`'s bind window, `RwJ.ePot_bindK2` at S's first rung, `wT = 156`);
  **`hRw_S`**, **`hRbud_S`**: O's `hRw` at `bR := bRJ 267 666` and `hRbud` (`NdJ.hRbudJ_J`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RwJ`'s (one-window potential fixture; failure control: the potential
bound is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNumO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRwS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ (potSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot ePot_one ePot_mono ePot_wdB hRw_of_ePot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ budNC potSk_sqSk sum_scEps sqND_defSx rel_nd)
open ZK60.Lib.SegmentRun.J100.Rest100 (scEps_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wDef defSx capM_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatMS (wMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatIo (wIO1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4 (ioSq4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS)
open scoped ENNReal

/-! ## 1. Generic: S's run-root block kinds -/

section Gen

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (cx : ColEx L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M` at an extractor**: three rounds at `maskEps` (the extractor is not read). -/
theorem potMG : potSk (mSkG U hbij pr L cx kB domain hs hL) = 3 * maskEps (K := K) J.P.nFunctionals pr.S := by
  simp only [potSk, mSkG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- **`M`'s window at an extractor is within `3·3245831·uJ`** (`34` functionals, `S = 23`, `|K| = p²`). -/
theorem ePot_wMS (hK : Fintype.card K = gP ^ 2) (hnF : J.P.nFunctionals = 34) (hS : pr.S = 23) :
    EPot (wMS U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL) ()
      (((3 * 3245831 : ℕ) : ℝ≥0∞) * uJ) := by
  refine ePot_one _ (mSkG U hbij pr L cx kB domain hs hL) _ _ (fun _ _ => rfl) ?_
  rw [potMG, hnF, hS, Nat.cast_mul, mul_assoc]
  exact mul_le_mul' (by norm_num) (capM_J (K := K) hK)

/-- A define schedule whose slots lie in `ks` at escape count at most `80` has at most `Σ_{k ∈ ks} draws k · 80`
draw-escapes. -/
theorem sqND_defSx_le (D : DefSched K L J.P) (ks : List ℕ) (hks : List.Sublist D.ks ks) (hdg : ∀ k, D.dg k ≤ 80) :
    sqND (defSx pr kB domain hs hL D) ≤ (ks.map (fun k => J.P.draws k * 80)).sum := by
  rw [sqND_defSx]
  calc (D.ks.map (fun k => J.P.draws k * D.dg k)).sum ≤ (D.ks.map (fun k => J.P.draws k * 80)).sum :=
        List.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (hdg k))
    _ ≤ (ks.map (fun k => J.P.draws k * 80)).sum :=
        (hks.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **`Rel` at five schedules inside W16R2's relation layers is within `scEps 170400`.** -/
theorem ePot_wDefS (DS : ℕ → DefSched K L J.P)
    (hks : ∀ i, List.Sublist (DS i).ks (ZK60.Exec.Block.w16r2RelKs (if i < 4 then i else 0)))
    (hdg : ∀ i k, (DS i).dg k ≤ 80) (hdr : J.P.draws = W16R2.shieldDraws) :
    EPot (wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80) () (scEps 170400) := by
  refine ⟨_, 5, fun i => sqSk (defSx pr kB domain hs hL (DS i)), _, _, fun _ _ => rfl, ?_⟩
  simp only [potSk_sqSk]
  rw [sum_scEps]
  refine scEps_mono (le_trans (Finset.sum_le_sum (fun i _ =>
    sqND_defSx_le pr kB domain hs hL (DS i) _ (hks i) (hdg i))) ?_)
  rw [hdr]
  exact rel_nd

/-- **The IO window at a squeeze schedule `sxs` is within `scEps (sqND sxs)`.** -/
theorem ePot_wIO1 (sxs : List (SqX K L)) :
    EPot (wIO1 U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap sxs) () (scEps (sqND sxs)) :=
  ⟨_, 1, fun _ => sqSk sxs, _, _, fun _ _ => rfl, by rw [Finset.sum_range_one, potSk_sqSk]⟩

end Gen

section GenIO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The four-cut IO schedule has `38` draw-escapes** (slots `21`, `22` at W16R2's draws, escape count `1`). -/
theorem sqND_ioSq4 (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8)) (n : ℕ)
    (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22) (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (hdr : P.draws = W16R2.shieldDraws) :
    sqND (ioSq4 P hdrLen jpos absOf n h21 h22 aIn aOut bIn4 bOut4) = 38 := by
  show P.draws 21 * 1 + (P.draws 22 * 1 + 0) = 38
  rw [hdr]
  decide

end GenIO

section GenRel

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
  {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (U : K) (b : BlkInst4 K L SrcC FP S Lay)
  (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
  (rE QE : Cm → ℕ)
  (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
    → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K)

/-- **S's `Rel` schedule keeps only slots of W16R2's relation layers.** -/
theorem hks_DSF (i : ℕ) :
    List.Sublist (SBFrR.DSF U b hdr hlc RD rE QE XE4 hcard i).ks
      (ZK60.Exec.Block.w16r2RelKs (if i < 4 then i else 0)) := by
  dsimp only [SBFrR.DSF]
  split_ifs
  · exact List.filter_sublist
  · exact List.filter_sublist

/-- **S's `Rel` schedule's escape count is `80`.** -/
theorem hdg_DSF (i k : ℕ) : (SBFrR.DSF U b hdr hlc RD rE QE XE4 hcard i).dg k ≤ 80 := by
  dsimp only [SBFrR.DSF]
  split_ifs
  · exact le_rfl
  · exact le_rfl

end GenRel

/-! ## 2. At the final family -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- **S's block parameters have `34` functionals.** -/
theorem jpS_nFun (s : ClsStmt Hdr) (k : ℕ) : (jpS cfg s k).P.nFunctionals = 34 := by
  rw [SBPar.jpS_P]
  obtain ⟨Ly, Pb, e, _⟩ := SBPar.jPkR_cov2 ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 cfg.P₀.stageTag
    cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 k
  rw [e]
  rfl

/-- **Every stage component of `gSF` is within `bRJ 267 666`** (IN-C's slots and defines `267`, OUT-C's `666`). -/
theorem hSe_S : ∀ s, (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s).root () = JRootT.run →
    EPot (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI s) () (bRJ 267 666 (.inl s)) := by
  intro s _
  cases s with
  | census => exact RwJ.ePot_wCen ..
  | inLk => exact RwJ.ePot_wStLk ..
  | inSd =>
    refine RwJ.ePot_wStSD (Nd := 267) (hNd := ?_) ..
    exact le_of_eq (NdJ.ndI_J (Vi := viDS cfg) (cx := rcCx0) (hP := SWNum.stgSame_bp _ _ _)
      (hlw8 := SWNum.hlw8_S cfg) (hti := SWNum.hti_S cfg) (hvoc := SWNum.hvoc_S cfg) (hlt := SWNum.hlt12_S cfg) ..)
  | outLk => exact RwJ.ePot_wOutLk ..
  | outSd =>
    refine RwJ.ePot_wOutSD (Nd := 666) (hNd := ?_) ..
    exact le_of_eq (NdJ.ndO_J (Vo := OutShS.voS cfg 0) (hP := SWNumO.hP_O cfg 0) (hdB := SWNumO.hdB_O cfg 0)
      (hllo := SWNumO.hllo_O cfg 0) (hldo := SWNumO.hldo_O cfg 0) (hltab := SWNumO.hltab_O cfg 0)
      (hlt := SWNumO.hlt12_O cfg 0) ..)

/-- **Every run-root block kind of `gBF .. gT` is within `bRJ 267 666`**, for any tower family `gT` whose `.first`
and `.later` windows are off the run root and whose bind window is within `2·uJ`. -/
theorem hBe_S (gT : Fin blocks → JBW8 →
      Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig SBHBr.OutS)
    (hTf : ∀ k, (gT k .first).root () ≠ JRootT.run) (hTl : ∀ k, (gT k .later).root () ≠ JRootT.run)
    (hTb : ∀ k, EPot (gT k .bind) () (((2 : ℕ) : ℝ≥0∞) * uJ)) :
    ∀ k j, (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT k j).root () = JRootT.run →
      EPot (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT k j) () (bRJ 267 666 (.inr (k, j))) := by
  intro k j hr
  cases j with
  | first => exact absurd hr (hTf k)
  | later => exact absurd hr (hTl k)
  | bind => exact hTb k
  | m => exact ePot_wMS (hK := hK) (hnF := jpS_nFun R cfg sJ0 k.1) (hS := rfl) ..
  | lk => exact RwJ.ePot_wLk ..
  | sc => exact RwJ.ePot_wSc (hsl := QCntS.jpS_slots cfg sJ0 k.1) ..
  | rel =>
    refine ePot_wDefS (hks := ?_) (hdg := ?_) (hdr := QCntS.jpS_draws cfg sJ0 k.1) ..
    · exact fun i => hks_DSF ..
    · exact fun i k' => hdg_DSF ..
  | io =>
    refine ePot_mono (ePot_wIO1 ..) (le_of_eq (congrArg scEps ?_))
    exact sqND_ioSq4 (hdr := QCntS.jpS_draws cfg sJ0 k.1) ..

variable (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)

/-- **`gTL`'s `.first` windows are off the run root.** -/
theorem hTf_L (k : Fin blocks) :
    (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .first).root () ≠ JRootT.run := by
  change JRootT.tower ≠ JRootT.run
  decide

/-- **`gTL`'s `.later` windows are off the run root.** -/
theorem hTl_L (k : Fin blocks) :
    (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .later).root () ≠ JRootT.run := by
  change JRootT.tower ≠ JRootT.run
  decide

/-- **`gTL`'s bind windows are within `2·uJ`** (one round at S's first rung's `errB`, `wT = 156`). -/
theorem hTb_L (k : Fin blocks) :
    EPot (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL k .bind) ()
      (((2 : ℕ) : ℝ≥0∞) * uJ) :=
  RwJ.ePot_bindK2 (Jf := BatTwF.JkS Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR k) (hp := rfl) (hF := hK)
    (hw := by show (156 : ℕ) ≤ 2 ^ 60; norm_num) (k := k) ..

/-- **O's `hRw` at the final family** at `bR := bRJ 267 666`, for any bind cut, chain encoder, steps and listing. -/
theorem hRw_S (hi : ℕ → ℕ) (C : ChainEncF JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig)
    (Stp : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))
    (hd : (QB Lq → Dig) → List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) :
    ∀ G w, (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)) hi).root w
        = JRootT.run →
      RepJ.cW C Stp (HdisJ.wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
        (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)) hi)
        G w (JRootT.run, hd G) ≤ bRJ 267 666 w :=
  hRw_of_ePot C Stp _ JRootT.run hd (bRJ 267 666)
    (ePot_wdB _ _ hi JRootT.run (bRJ 267 666) (hSe_S Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (hBe_S Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR _
        (hTf_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)
        (hTl_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)
        (hTb_L Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI csL skL)))

/-- **O's `hRbud`** at `bR := bRJ 267 666` (`NdJ.hRbudJ_J`). -/
theorem hRbud_S (Wd : Wins JWin5 JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig
    SBHBr.OutS) : ∀ w, Wd.root w = JRootT.run → bRJ 267 666 w ≤ (budNC w : ℝ≥0∞) * uJ :=
  fun w _ => NdJ.hRbudJ_J w

end AtS

/-! ## Non-vacuity -/

/-- `RwJ`'s (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RwJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RwJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRwS
