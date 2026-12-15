/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 1: **the block `.later`
windows' first-rung reader parameters fixed at S** (`SBKs.csLS`'s `xF`, `J0`, `a₃F`, `labF`, `nttLog`, `s`, `mw`,
`tsL`), and `hTl`, `hcLaterF` at them.

The block's later chain is read off the pass's full recorded tower of block `k` (`SolLatHeadsS.laterHeads`): the
tower header (`9` absorbs, the first under `b6b-native-rung-parent`), the first rung's head rounds (from position
`10`), its BAT, then W2, W3 and BASE. The bind's draws are made on the block's outer transcript, so the header carries
no bind round, and the first rung's claim terms are read from the LOG (ruling (b) on FINDING J7b-hR1, at the block:
cut at the block anchor's own label).

* **`jfJB`** (generic): the first rung read in a later chain at a generic statement type, at the block's keyed labels
  `FirstJ.jfLab` (`SBHrC.jfJC` with the head labels replaced; the census rung reads the joint labels);
* at S: **`xFB`** (`SBXn.childXH 9` at the block rule `SBKw.WfL`), **`J0B`** (`jfJB` at the block's first geometry
  `BatTwF.G0S`: shape `a`, `uWords` mask words, `k` fold rounds, radius `524150`, `B = 2^21`, `wT = 156`, the block
  rule, header `a₁ = 9`, head window `a₂ = 10`, key `some P₀.blockKey`, the statement is the header, zero bind data),
  **`a₃FB`** (`BatHdS.a₃S`, the BAT window of the `.first` tower window), **`labFB`** (`BatAliveJ.jfBatLab`),
  **`nttB`** (`21`), **`sB`**, **`mwB`**, and the claim terms **`tsLB A k`**: `SBRdB.blockTs` at block `k`'s bind
  rung `BatTwF.JkS` (whose `childX` reads the bind's statement and draws off the block's outer chain), S's forest and
  its reader `toTFK`, the block prover `SBKs.bAS A k`, the block key, the `.first` window's fuel `40989`, the block's
  parameters, `k` rounds, the shape's width, zero allowed (the block verifier's `firstBlock .. true`);
* **`csLB`**, **`skLB`**: `SBKs.csLS` / `skLS` at these;
* **`hTl_B`**: `SBKs.hTl_S` with its input `hts` DISCHARGED (`SBRdB.blockTs_frozen` at `a₁ = 9`);
* **`hcLaterF_B`**: `SBKl.hcLaterF_S` with the first rung's public shape (`p = gP`, `eF` the `fp2` bijection,
  `m2 = idxCnt t t`, `0 < t`) and the NTT size (`21`) DISCHARGED; its one input is the block facts provider
  `BlkFactsS` at these parameters.

No premise carries a conclusion. No probability bound; the cap is `ConstJ.capB .later`, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the block rung's mask-sum label is the block's
`b6b-source-fold-mask-sum`; failure control: it is not the census rung's label (the twin is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRdB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHrC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBKr

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK keyBytes WTerm Shp)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (evLaterG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS hs_of_domS hL_of_domS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS hLwS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwP (PinB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm (LaterFactsESG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VB rWB r3fB rBfB rMfB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwF (G0S JkS)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open scoped ENNReal

/-! ## 1. The block first rung read in a later chain -/

section Gen

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The block first rung on source shape `s`, read in a later chain** (module header): `SBHrC.jfJC` at the block's
keyed head labels `FirstJ.jfLab` (mask sum, fold rounds, W2 root, BAT). -/
noncomputable def jfJB {SxF : Type} {L : ℕ} (s : Shp) (hn : 0 < s.width)
    (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxF)
    (datB : List (QB L × Dig) → SxF →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
    (uB : List (QB L × Dig) → SxF → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K) :
    JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxF (QB L) :=
  { SBHrC.jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP with
    lab₂ := ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfLab kk kr }

end Gen

/-! ## 2. The reader parameters at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (hR : ShieldU1Run R) (nI : ℕ)

/-- **The block statement reader**: the draws-free tower header of `9` absorbs at the block rule. -/
noncomputable def xFB : Fin blocks → List (TItem × Dig) → Option (List (TItem × Dig) × (Fin 156 → K)) :=
  fun _ => SBXn.childXH 9 (SBKw.WfL cfg)

/-- **The block first rung in the later chain** (module header): `jfJB` at the block's first geometry. -/
noncomputable def J0B : AdvS Hdr Lq → Fin blocks →
    JFirst K (Fin ((G0S R cfg sJ0).a.width + (G0S R cfg sJ0).a.pads)) ℕ (Fin 156) (List UInt8) (List UInt8)
      (List (TItem × Dig)) (QB Lq) :=
  fun _ _ => jfJB U hbij (G0S R cfg sJ0).a (hnS cfg sJ0 0) (hnQS cfg sJ0 0) (G0S R cfg sJ0).uWords 524150
    (G0S R cfg sJ0).k (2 ^ 21) 156 (SBKw.WfL cfg) 9 10 (some cfg.P₀.blockKey) id
    (fun _ _ => ⟨fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩) (fun _ _ _ => 0) (fun _ _ _ => 0)

/-- The first rung's BAT window in the tower chain (the `.first` window's `a₃`). -/
noncomputable def a₃FB : Fin blocks → ℕ :=
  fun k => BatHdS.a₃S (jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k.1) 69 551)

/-- The first rung's BAT label. -/
noncomputable def labFB : Fin blocks → List UInt8 := fun _ => jfBatLab (some cfg.P₀.blockKey)

/-- The schedule's NTT size. -/
noncomputable def nttB : Fin blocks → ℕ := fun _ => 21

/-- The first rung's source shape. -/
noncomputable def sB : Fin blocks → Shp := fun _ => (G0S R cfg sJ0).a

/-- The first rung's mask words. -/
noncomputable def mwB : Fin blocks → ℕ := fun _ => (G0S R cfg sJ0).uWords

/-- **The block claim terms** (module header): the labelled two-cut reader at block `k`'s bind rung. -/
noncomputable def tsLB (A : AdvS Hdr Lq) (k : Fin blocks) :
    List (QB Lq × Dig) → List (TItem × Dig) × (Fin 156 → K) → List WTerm :=
  SBRdB.blockTs U hbij (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A hR k)
    (forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
    (toTFK (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)))
    (SBKs.bAS Lq hL20 cfg h64 U sJ0 b0 o0 s0 hR A k) cfg.P₀.blockKey 40989
    (b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
      (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
      (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
      (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
      (RedPn.hL2S hL20) RedPn.e2S k.1).jp.P
    (G0S R cfg sJ0).k (G0S R cfg sJ0).a.width true

/-- **Block `k`'s `.later` state at S at the block reader** (`SBKs.csLS`). -/
noncomputable abbrev csLB : AdvS Hdr Lq → Fin blocks → List (QB Lq × Dig) → List (CSub Dig) :=
  SBKs.csLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR (xFB cfg) (J0B Lq cfg U hbij sJ0) (a₃FB cfg sJ0) (labFB cfg)
    nttB (sB cfg sJ0) (mwB cfg sJ0) (tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)

/-- **Block `k`'s `.later` skeleton at S at the block reader** (`SBKs.skLS`). -/
noncomputable abbrev skLB : AdvS Hdr Lq → Fin blocks → List CSk :=
  SBKs.skLS Lq hL20 cfg h64 U hbij sJ0 b0 o0 s0 hR (xFB cfg) (J0B Lq cfg U hbij sJ0) (a₃FB cfg sJ0) (labFB cfg)
    nttB (sB cfg sJ0) (mwB cfg sJ0) (tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)

include hK in
/-- **`hTl` AT S at the block reader, with no input** (`SBKs.hTl_S`; `hts` from `SBRdB.blockTs_frozen` at `a₁ = 9`). -/
theorem hTl_B (qa : ℕ) (A : AdvS Hdr Lq) (hqa : 1 ≤ qa) (hqa' : qa < 2 ^ 100) (hA : A.Bounded qa) (k : Fin blocks) :
    WinOK (BatOkS.fSF Lq hL20 R cfg hdom h64 sJ0) (BatOkS.stpSF Lq R cfg)
      (BatGTL.wLS Lq R cfg sJ0 o0 (csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
        (skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A) k)
      ((ConstJ.capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap () :=
  SBKs.hTl_S Lq hL20 cfg hdom h64 U hbij hK sJ0 b0 o0 s0 hR (xFB cfg) (J0B Lq cfg U hbij sJ0) (a₃FB cfg sJ0)
    (labFB cfg) nttB (sB cfg sJ0) (mwB cfg sJ0) (tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR) 9
    (by unfold SolLatHeadsS.a2; omega)
    (fun A' k' => SBRdB.blockTs_frozen U hbij (JkS Lq hL20 R cfg hdom h64 U hbij sJ0 (SBHs2.d0F b0) o0 s0 A' hR k')
      _ _ _ _ _ _ _ _ _ (SBKw.WfL cfg) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (SBKw.WfL cfg) (SWDry3.hW_S (cInS cfg) (gOS cfg))
      (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
    qa A hqa hqa' hA k

/-- The block rung's field size. -/
theorem p_B (A : AdvS Hdr Lq) (k : Fin blocks) : (J0B Lq cfg U hbij sJ0 A k).p = gP := rfl

/-- The block rung's field bijection. -/
theorem eF_B (A : AdvS Hdr Lq) (k : Fin blocks) :
    HEq (J0B Lq cfg U hbij sJ0 A k).eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij) := HEq.rfl

/-- The block rung's derivation count. -/
theorem m2_B (A : AdvS Hdr Lq) (k : Fin blocks) :
    (J0B Lq cfg U hbij sJ0 A k).m2 = idxCnt (J0B Lq cfg U hbij sJ0 A k).t (J0B Lq cfg U hbij sJ0 A k).t := rfl

/-- The block rung's check count is `275`. -/
theorem t_B (A : AdvS Hdr Lq) (k : Fin blocks) : (J0B Lq cfg U hbij sJ0 A k).t = 275 :=
  (BatPin.gfS_nums (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog).2.2.1

end AtS

section AtSA

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (hp : JHdrPinS cfg.hw)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (b0 : BlockSrc) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R) (nI : ℕ)

/-- S's block instances at the final instance's objects (`BatHcO`'s). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's forest key set. -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's forest at the final instance. -/
local notation "FS" => forestJ (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
  (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
  (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))

/-- S's steps. -/
local notation "SS" => stepsF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq
  (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
  (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg))

/-- The final pass. -/
local notation "VF" => vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) (SBHs2.d0F b0) o0 NRS cfg.P₀.blockKey NRS towerDom
  anchorDom planDom

/-- The final window family at the block `.later` state `csLS` and skeleton `skLS`. -/
local notation "WdF" => wdB (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 (SBHs2.d0F b0) o0 s0 A nI)
  (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
    (RedHk.eIS cfg sJ0) (BatGTL.gTL Lq hL20 R cfg hdom h64 U hbij hK sJ0 (SBHs2.d0F b0) o0 s0 A hR nI
      (csLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)
      (skLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR A)))
  (SBRg.hiSJ Lq hL20 cfg (hhf_of_pinS cfg.hw hp hL20) sJ0)

include hp hU in
/-- **THE WINDOW FIELD `hcLaterF` AT THE BLOCK READER** (module header): `SBKl.hcLaterF_S` with the rung's public
shape and the NTT size discharged; its one input is the block facts provider. -/
theorem hcLaterF_B
    (hF : ∀ k, SBKl.BlkFactsS Lq hL20 R cfg hp hdom h64 U hbij hK sJ0 b0 o0 s0 A hR nI (xFB cfg)
      (J0B Lq cfg U hbij sJ0) (a₃FB cfg sJ0) (labFB cfg) nttB (sB cfg sJ0) (mwB cfg sJ0)
      (tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR) k) :
    ∀ (k : Fin blocks) (G : QB Lq → Dig),
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      ¬ FreshHitQ (guessTgtJ (fun _ => false) (KS) (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
          (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
          (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
        (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdF)))).2 →
      NoCollL (OC.runLog G (runF (FS) (SS) ((aProj s0 A).bind (VF)) (chsW (WdF)))).2 →
      evLaterG (laterChainR lrV2) cfg.key cfg.domain k.1
        (jcAtH (jb4At cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) (BWS) G k.1) (fHS cfg sJ0) G) G →
      evWin (FS) (SS) (WdF) (runP (aProj s0 A) (VF)) (chsW (WdF)) (.inr (k, .later)) G
        ∨ SWDry.XwFin Lq hL20 R cfg hp (hs_of_domS hdom) (hL_of_domS hdom hL20) h64 U sJ0 (SBHs2.d0F b0) o0 NRS NRS
          towerDom anchorDom planDom s0 A 7 69 551 (rsLat laterV2) (SWDry3.hW_S (cInS cfg) (gOS cfg))
          (SWDry3.hW64_S (cInS cfg) (gOS cfg)) nI (.inr (k, .later)) G :=
  SBKl.hcLaterF_S (Lq := Lq) (hL20 := hL20) (R := R) (cfg := cfg) (hp := hp) (hdom := hdom) (h64 := h64) (U := U)
    (hU := hU) (hbij := hbij) (hK := hK) (sJ0 := sJ0) (b0 := b0) (o0 := o0) (s0 := s0) (A := A) (hR := hR) (nI := nI)
    (xF := xFB cfg) (J0 := J0B Lq cfg U hbij sJ0) (a₃F := a₃FB cfg sJ0) (labF := labFB cfg) (nttLog := nttB)
    (s := sB cfg sJ0) (mw := mwB cfg sJ0) (tsL := tsLB Lq hL20 cfg hdom h64 U hbij sJ0 b0 o0 s0 hR)
    (fun k => p_B Lq cfg U hbij sJ0 A k) (fun k => eF_B Lq cfg U hbij sJ0 A k)
    (fun k => m2_B Lq cfg U hbij sJ0 A k) (fun k => by rw [t_B Lq cfg U hbij sJ0 A k]; norm_num)
    (fun _ => rfl) hF

end AtSA

/-! ## Non-vacuity -/

/-- The block rung's mask-sum label is the block's; failure control: it is not the census rung's. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option Dig
  premises kk := kk = some zeroDig
  honestAccepts kk := ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfLab kk 7 0 = keyBytes kk ++ ascii "b6b-source-fold-mask-sum"
    ∧ ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfLab kk 7 0 ≠ SBHrC.jfLabC kk 7 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨some zeroDig, rfl, rfl, ?_⟩
  show ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfLab (some zeroDig) 7 0 ≠ SBHrC.jfLabC (some zeroDig) 7 0
  decide +kernel

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBKr
