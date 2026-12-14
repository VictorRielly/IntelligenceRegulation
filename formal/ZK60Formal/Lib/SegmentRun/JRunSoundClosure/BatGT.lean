/-
D108, the S bundle's window system (the J7 instance lane): **the tower window family `gT` at the final instance**
(the reduction lane's `RedG9.ks9` item `gT`), built without a circular listing.

The `.first` window's state reads the run `runF … (runP (aProj s0 A) (vOCSE2 ..)) chs` at the per-window listing
`chs := CBFor2.chsW Wd`, and `Wd` is the family built from `gT` itself. The listing reads only the windows' roots and
heads, and neither depends on the run. So:

* **`gTfam wL Ar`**: block `k`'s tower windows (`BatHdS.gTSF`) at S's actual objects (block instances `b4SSw ..` at
  `decOutS`, the reduction lane's role data `RedPn.rdS`, first parameters `jSegS .. (cntBS cfg k) 69 551`, extractor
  `cxSR`, radius `524150`, the first rung's MCA bad count `B = 2^21` (`2^codeLog`, as `BatSW.errR_jfJLG_le` reads it
  against `capB .first = 2^21 + 1`), coefficient tables `2502`, `2604`, `256`, W2 at `laterV2.w2`, `iP = 0`, `iA = 1`,
  fuel `f = 40989`, `aT = 10`, `a₃ = a₃S`, roots `.tower` / `.run`, caps `capB .first · uJ`, `capB .bind · uJ`,
  `sHd = sEnt = 1`, the bind's `sHdBS`, heads `hdwF` / `BatTk.hdBFt … nBtS`), at a run `Ar` and the `.later` windows
  `wL` (a NAMED parameter: the block `.later` windows, from the position lane);
* **`chsF`**: the listing of the family at the placeholder run `OC.ret ()`; **`runS`**: the window run at that
  listing; **`gTFin`** (the item `gT`): `gTfam wL (runS ..)`;
* **`isLWin_chs`** (generic): a first-rung window pin moves along an equation of listings;
* **`chsW_bndW_congr`** (generic), **`gBF_rh`**, **`gTfam_rh`**: the listing reads only roots and heads, the block
  family reads `gT` only on the tower kinds, and `gTfam`'s roots and heads do not read the run;
* **`chsW_gTFin`**: the per-window listing of the final family (`bndW (wdJT gSF (gBF .. gTFin)) ub`, any bounds, so
  the reduction lane's `HdisJ.wdB gSF (gBF .. gTFin) hi`) IS `chsF`;
* **`hfB_S`**: `nBtS k + 1 ≤ 40989` at every block (the fuel covers all 26 blocks; `40988 = nBtS 25`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the fuel at the last block (`nBtS 25 + 1 = 40989` at the closed counts
`1888 + 1553 · 25 + 275`); failure control: the fuel one lower fails there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHcF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedGs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedHk
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGT

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc ptsK firstOpeningProfile keyBytes)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS hdwF a₁S a₂S a₃S eBS sHdBS aMS gTSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHcF (hnS hnQS hleS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open scoped ENNReal

/-! ## 1. The listing reads only roots and heads (generic) -/

section Gen

variable {ι It Q D α : Type}

/-- **The per-window listing of a bounded family depends only on the components' roots and heads** (any bounds
`ub`; `HdisJ.wdB gS g hi` is `bndW (wdJT gS g) (ubJ hi)`). -/
theorem chsW_bndW_congr (gS : JStW4 → Wins Unit ι It Q D α) (g g' : Fin blocks → JBW8 → Wins Unit ι It Q D α)
    (ub : JWin5 → Option ℕ) (hr : ∀ k j, (g k j).root () = (g' k j).root ())
    (hh : ∀ k j, (g k j).heads () = (g' k j).heads ()) :
    chsW (bndW (wdJT gS g) ub) = chsW (wdJT gS g') := by
  funext o
  unfold chsW
  refine List.map_congr_left (fun w _ => ?_)
  rcases w with s | ⟨k, j⟩
  · rfl
  · show ((g k j).root (), (g k j).heads () o) = ((g' k j).root (), (g' k j).heads () o)
    rw [hr k j, hh k j]

/-- **A first-rung window pin moves along an equation of listings** (the `.first` window's state reads the run
only through its listing). -/
theorem isLWin_chs {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
    {L : ℕ} {J : ZK60.Lib.SegmentRun.JTower.JFirst F μ ν Qc M₁ M₂ Sx (QB L)} {R : List UInt8 → Bool}
    {Ks : Option Dig → Prop} [DecidablePred Ks] {off : Option Dig → UInt64} {ι' : Type} {st : ι' → QB L}
    {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none} {It' β : Type}
    {C : ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS.ChainEncF ι' It' (QB L) Dig} {Stp : Steps It'}
    {Ap : OC (QB L) Dig β} {iP iA f : ℕ} {lbl : List UInt8} {aT a₃ : ℕ} {labB : List UInt8} {kT : Option Dig}
    {domT : List UInt8} {hLT : (startMsg domT).length ≤ L} {Wf : UInt64 → ℕ} {εmax : ℝ≥0∞} {sHd sEnt : ℕ}
    {W α' : Type} {Wd : Wins W ι' (ItF R Ks L) (QB L) Dig α'} {hdw : α' → List (ItF R Ks L)} {w : W}
    {chs chs₀ : β → List (ι' × List It')} (h : chs = chs₀)
    (hw : ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.IsLWinK2 R Ks st kT domT hLT off Wf
      (ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub.csT J R Ks off st hinj hst (runF C Stp Ap chs₀) iP iA f lbl aT a₃
        labB) (ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub.skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.IsLWinK2 R Ks st kT domT hLT off Wf
      (ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub.csT J R Ks off st hinj hst (runF C Stp Ap chs) iP iA f lbl aT a₃
        labB) (ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub.skT J aT a₃ labB) εmax sHd sEnt Wd hdw w := h ▸ hw

end Gen

/-! ## 2. The tower family at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
  (hR : ShieldU1Run R) (nI : ℕ)

/-- S's block instances at the final instance's objects (`O`'s `b4`). -/
local notation "BWS" => b4SSw Lq cfg sJ0 (decOutS Lq cfg) d0 o0 (aProj s0 A) U jcsEv
  (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)) hR
  (RedPn.rdS (cfg.pubAt sJ0).tags Lq h64) (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
  (XE4Sk Lq cfg sJ0 (SBX.xJB U (FinalCSJ2.tgS cfg) (FinalCSJ.fit64S hL20) (FinalCSJ.fitRS hL20)))
  (SBPo3.RmS U cfg.P₀.stageTag Lq h64) cfg.P₀.ioIn cfg.P₀.ioOut (SBFm.msXS U cfg.P₀.stageTag Lq h64) h64
  (RedPn.hL2S hL20) RedPn.e2S

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog (cntBS cfg k) 69 551

/-- S's step rule at the PIN. -/
local notation "WS" => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-- S's forest key set (`O`'s). -/
local notation "KS" => KsT cfg.key cfg.P₀.blockKey

/-- S's window type. -/
local notation "WinS" => Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq) (QB Lq) Dig OutS

/-- **The tower windows of every block at S's actual objects, at a run `Ar` and the `.later` windows `wL`.** -/
noncomputable def gTfam (wL : Fin blocks → WinS) (Ar : OC (QB Lq) Dig Unit) : Fin blocks → JBW8 → WinS :=
  gTSF U hbij (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    WS cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20) BWS (fun k => SBHs2.prMS cfg sJ0 k.1 k.2 (BWS k.1).jp rfl) (fun k => PSk k.1)
    (fun k => hnS cfg sJ0 k.1) (fun k => hnQS cfg sJ0 k.1) 524150 (2 ^ 21) (cfg.pubAt sJ0).tags h64
    laterV2.w2.role laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes (RedPn.hL2S hL20)
    (encLin (ptsK laterV2.w2.codeLog) (coefForm SBLs.hn2V)) RedPn.e2S (rowBits laterV2.w2.rowVars)
    (ljCol laterV2.w2.width laterV2.w2.pads SBLs.hn2V) 2502 2604 256 (fun k => hleS cfg sJ0 k.1)
    (fun k => a₁S cfg sJ0 k.1) (fun k => a₂S cfg sJ0 k.1) Ar 0 1 40989
    (keyBytes (some cfg.P₀.blockKey) ++ ascii "b6b-native-rung-parent") 10 (fun k => a₃S (PSk k.1))
    JRootT.tower JRootT.run (some cfg.P₀.blockKey) cfg.key ((capB .first : ℝ≥0∞) * uJ) ((capB .bind : ℝ≥0∞) * uJ)
    1 1 (fun k => sHdBS cfg sJ0 k.1)
    (fun k => hdwF (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) (PSk k.1).kOpen (Or.inr rfl) cfg.key
      (nHS (PSk k.1)) (mHS (PSk k.1)) (jpS cfg sJ0) (nBS cfg sJ0) (loGS cfg sJ0) (hiGS cfg sJ0) o0 k)
    (fun k => BatTk.hdBFt (fun _ => false) (KS) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)) cfg.key (Or.inl rfl)
      (fun j => sHdBS cfg sJ0 j.1) (fun j => eBS cfg sJ0 j.1) (fun j => BatTk.nBtS cfg sJ0 j.1) k)
    wL

/-- **`gTfam`'s roots and heads do not read the run.** -/
theorem gTfam_rh (wL : Fin blocks → WinS) (Ar Ar' : OC (QB Lq) Dig Unit) (k : Fin blocks) (j : JBW8) :
    (gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL Ar k j).root ()
        = (gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL Ar' k j).root ()
      ∧ (gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL Ar k j).heads ()
        = (gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL Ar' k j).heads () := by
  cases j <;> exact ⟨rfl, rfl⟩

/-- **The block family reads `gT` only through its tower kinds**: equal roots and heads of the tower windows give
equal roots and heads of every block window. -/
theorem gBF_rh (gT gT' : Fin blocks → JBW8 → WinS)
    (hr : ∀ k j, (gT k j).root () = (gT' k j).root ()) (hh : ∀ k j, (gT k j).heads () = (gT' k j).heads ())
    (k : Fin blocks) (j : JBW8) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT k j).root ()
        = (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) gT' k j).root ()
      ∧ (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) gT k j).heads ()
        = (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
          (RedHk.eIS cfg sJ0) gT' k j).heads () := by
  cases j
  · exact ⟨hr k .first, hh k .first⟩
  · exact ⟨hr k .bind, hh k .bind⟩
  · exact ⟨hr k .later, hh k .later⟩
  all_goals exact ⟨rfl, rfl⟩

/-- **The listing**: the per-window listing of the final family at the placeholder run. -/
noncomputable def chsF (wL : Fin blocks → WinS) : OutS → List (JRootT × List (ItF (fun _ => false) (KS) Lq)) :=
  chsW (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
      (RedHk.eIS cfg sJ0) (gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL (OC.ret ()))))

/-- **The window run** at the final pass and the listing `chsF`. -/
noncomputable def runS (wL : Fin blocks → WinS) : OC (QB Lq) Dig Unit :=
  runF (forestJ (fun _ => false) (KS) Lq (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom)))
    (stepsF (fun _ => false) (KS) Lq (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) WS
      (SWDry3.hW_S (cInS cfg) (gOS cfg)) (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
    (runP (aProj s0 A) (vOCSE2 cfg Lq sJ0 (decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS towerDom anchorDom
      planDom))
    (chsF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL)

/-- **THE ITEM `gT`**: the tower windows at the window run. -/
noncomputable def gTFin (wL : Fin blocks → WinS) : Fin blocks → JBW8 → WinS :=
  gTfam Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL (runS Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL)

/-- **THE LISTING OF THE FINAL FAMILY IS `chsF`** (at any bounds `ub`, so at the reduction lane's
`HdisJ.wdB gSF (gBF .. gTFin) hi = bndW (wdJT ..) (ubJ hi)`). -/
theorem chsW_gTFin (wL : Fin blocks → WinS) (ub : JWin5 → Option ℕ) :
    chsW (bndW (wdJT (RedGs.gSF Lq hL20 R cfg hdom U hbij sJ0 d0 o0 s0 A nI)
      (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR (RedHk.ZhS cfg) (RedHk.sHS cfg sJ0)
        (RedHk.eIS cfg sJ0) (gTFin Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL))) ub)
      = chsF Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR nI wL :=
  chsW_bndW_congr _ _ _ ub
    (fun k j => (gBF_rh Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR _ _
      (fun k' j' => (gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').1)
      (fun k' j' => (gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').2) k j).1)
    (fun k j => (gBF_rh Lq hL20 R cfg hdom h64 U hbij hK sJ0 d0 o0 s0 A hR _ _
      (fun k' j' => (gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').1)
      (fun k' j' => (gTfam_rh Lq hL20 R cfg hdom h64 U hbij sJ0 d0 o0 s0 A hR wL _ _ k' j').2) k j).2)

/-- **The fuel covers every block**: `nBtS k + 1 ≤ 40989` (`nBtS k = 2163 + 1553 · k`). -/
theorem hfB_S (k : Fin blocks) : BatTk.nBtS cfg sJ0 k.1 + 1 ≤ 40989 := by
  have hk : k.1 < 26 := k.2
  unfold BatTk.nBtS aMS
  rw [SBHs2.hdrLenS_eq cfg sJ0 k.1, SBHs2.pDS_len cfg, (SBHs2.jpS_shape cfg sJ0 k.1).1]
  omega

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fuel at block `k` at the closed counts (`2163 + 1553 · k`). -/
def fxN (k : ℕ) : ℕ := 8 + 2 + 602 + k * 1553 + 2 + 16 + 1258 + 275

theorem fx_last : fxN 25 + 1 = 40989 := by decide

theorem fx_fail : ¬ (fxN 25 + 1 ≤ 40988) := by decide

/-- Premise: a block index below `26`; honest: its fuel fits `40989`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k < 26
  honestAccepts k := fxN k + 1 ≤ 40989

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(25 : ℕ), (by decide : (25 : ℕ) < 26), (by decide : fxN 25 + 1 ≤ 40989)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGT
