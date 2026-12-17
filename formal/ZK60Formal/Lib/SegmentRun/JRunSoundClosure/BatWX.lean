/-
D108, the S bundle's window system (the J7 instance lane), work item 1: **S's block windows at S's own lookup, score
and define data, their `hw` inputs in the restated fields' exact form, and S's root map for the extended replay**.

* **`AlkSk`**, **`TSk`**, **`mlkSk`**, **`F4Sk`**, **`DSk`**: block `k`'s lookup entries, table, multiplicities, score
  cut reader and five define schedules at S's block instance `SBIc.bSS .. k` (`ev := jcsEv`, the endpoint matrices
  `SBIc.XE4Sk`): `SBFr.AlkS`, `TU1`, `SBFr.mlkS`, `(bSS ..).F4`, `SBFrR.DSF`, exactly the objects `SBFl.hcLk_SS`,
  `SBIc.hcSc_SS` and `SBFl.hcRel_SS` read;
* **`gBJSS`**: `BatWB.gBJS` at these data (S's salted extractor, profile, key, domain and `jpos := 9` as there);
* **`hwLk_BJS`**, **`hwSc_BJS`**, **`hwRel_BJS`**: the `hw` premise of `hcLk_SS`, `hcSc_SS`, `hcRel_SS` VERBATIM at
  `ev := jcsEv`, `rE := fun _ => rES ..`, `QE := fun _ => QES`, `XE4 := XE4Sk ..` and the bundle's family
  `HdisJ.wdB gS (gBJSS ..) hi` (`M`'s is `BatWB.hwM_BJ`, which reads no lookup data);
* **S's root map**: `kOS := (cfg.pubAt sJ).blockKey`, **`hkeyS`** (`cfg.key ≠ some kOS`, from the configuration's
  key pins `JV2KeysPinned`), `stS := ForestJT.stT cfg.key cfg.domain hL kOS h64`, **`stS_inj`**, **`stS_hst`**, and
  **`hrep_SES`**: `RDSe2.hrep_SE2` at the roots `run`/`tower`/`anchor`/`plan`, the domains `towerDom`, `anchorDom`,
  `planDom` (the code's three `K_open` starts), the keys `KsT cfg.key kOS` and no mask rule; its only premises are
  `ℓ ≤ nE`, `ℓ ≤ nT` (public constants).

Named premises (none carrying a conclusion): the configuration's facts `hs`, `hL`, `hcard`; the public cut bounds.
No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed keys (run key `some jV2StageTranscript`, `K_open :=
jV1OpeningTranscript`) the start map is injective; failure control: with the run key `some kO` and the run domain the
plan's, it is not (`ForestJT.fxSt_collide`), so the key pin is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJT
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Keys
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWX

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (lkSxB scSx defSx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (bSS XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWB (gBJS hwLk_BJ hwSc_BJ hwRel_BJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT stT stT_inj stT_hst KsT towerDom anchorDom planDom
  towerDom_len anchorDom_len planDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 hRSE2 hTSE2 hrep_SE2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2StageTranscript jV1OpeningTranscript dig_ne_of_toList_ne)
open scoped ENNReal

/-! ## 1. S's lookup, score and define data -/

section Data

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ιr : Type} [Fintype μ] [DecidableEq μ] [Fintype ιr]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ιr)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hcard : 78 < Fintype.card K)

/-- **S's lookup entries** at block `k` (`hcLk_SS`'s `Alk`). -/
noncomputable abbrev AlkSk (k : Fin blocks) : List (QB Lq × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K :=
  SBFr.AlkS U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
    (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k.1) cfg.key cfg.domain hs hL

/-- **S's lookup table** at block `k` (`hcLk_SS`'s `T`). -/
noncomputable abbrev TSk (k : Fin blocks) : TbIxU1 → Tup K :=
  TU1 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).Pb (shieldShape (jcLyJ k.1)).nG

/-- **S's lookup multiplicities** at block `k` (`hcLk_SS`'s `mlk`). -/
noncomputable abbrev mlkSk (k : Fin blocks) : List (QB Lq × Dig) → TbIxU1 → K :=
  SBFr.mlkS U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
    (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k.1) cfg.key cfg.domain hs hL

/-- **S's score cut reader** at block `k` (`hcSc_SS`'s `F4`). -/
noncomputable abbrev F4Sk (k : Fin blocks) : Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO →
    (j : ℕ) → Seen → (Fin ((slotShape (jpS cfg sJ k.1).P j).1 + (slotShape (jpS cfg sJ k.1).P j).2.1) → K) → K :=
  (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).F4

/-- **S's five define schedules** at block `k` (`hcRel_SS`'s `DSF`). -/
noncomputable abbrev DSk (k : Fin blocks) : ℕ → DefSched K Lq (jpS cfg sJ k.1).P :=
  DSF U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1)
    (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
    (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k.1) hcard

end Data

/-! ## 2. S's block windows at S's data and the fields' `hw` -/

section Win

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ιr : Type} [Fintype μ] [DecidableEq μ] [Fintype ιr]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ιr)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (hcard : 78 < Fintype.card K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
  (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  {ι α : Type} (c : ι) (fk : Fin blocks → α → JOut) (Ap : OC (QB Lq) Dig α)
  (wIO : Fin blocks → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)
  (gT : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)

/-- **S's block windows at S's lookup, score and define data.** -/
noncomputable def gBJSS (k : Fin blocks) : JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α :=
  gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL
    (AlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (TSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (mlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (F4Sk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard) wIO gT k

variable (gS : JStW4 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α) (hi : ℕ → ℕ)
  (st : ι → QB Lq) (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩))

include hc in
/-- **`SBFl.hcLk_SS`'s `hw` VERBATIM AT S** (`ev := jcsEv`, `rE`, `QE`, `XE4` S's) at the bundle's family. -/
theorem hwLk_BJS : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf
    hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posA
      + 1) (eI k) st cfg.domain hL
    (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH)
      (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (SBFr.AlkS U (bS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
        ((fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) k.1) ((fun _ => QES) k.1) (XE4Sk Lq cfg sJ xJ k.1) cfg.key cfg.domain
        hs hL)
      (TU1 (bS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
        (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k.1).Pb (shieldShape (jcLyJ k.1)).nG)
      (SBFr.mlkS U (bS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
        ((fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) k.1) ((fun _ => QES) k.1) (XE4Sk Lq cfg sJ xJ k.1) cfg.key cfg.domain
        hs hL)]
      (Ap.bind (fun a => OC.ret (fk k a))))
    (sqSk (lkSxB (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL
      (AlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL k)
      (TSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k)
      (mlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL k)))
    (scEps 35422208)
    (wdB gS (gBJSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL hcard hbij Rw Ks hk' off o Wf hW hW64
      Zh sH eI c fk Ap wIO gT) hi)
    (fk k) (.inr (k, .lk)) :=
  hwLk_BJ cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL
    (AlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (TSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (mlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (F4Sk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard) wIO gT gS hi st hc

include hc in
/-- **`SBIc.hcSc_SS`'s `hw` VERBATIM AT S** (`F4 := (bSS ..).F4`) at the bundle's family. -/
theorem hwSc_BJS : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf
    hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
      + 1) (eI k) st cfg.domain hL
    (csAt U (blockSchedXR4 (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P
      (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).F4) (Ap.bind (fun a => OC.ret (fk k a))))
    (scSk U (scSx (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL 9
      (F4Sk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k))) (scEps 5)
    (wdB gS (gBJSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL hcard hbij Rw Ks hk' off o Wf hW hW64
      Zh sH eI c fk Ap wIO gT) hi)
    (fk k) (.inr (k, .sc)) :=
  hwSc_BJ cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL
    (AlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (TSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (mlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (F4Sk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard) wIO gT gS hi st hc

include hc in
/-- **`SBFl.hcRel_SS`'s `hw` VERBATIM AT S** (`DSF` at S's instance) at the bundle's family. -/
theorem hwRel_BJS : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k)
    Wf hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
      + 1) (eI k) st cfg.domain hL (4 + 1)
    (fun i => sqAt U ((DSF U (bS Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
        (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k.1)
      (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
        (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD
      ((fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) k.1) ((fun _ => QES) k.1) (XE4Sk Lq cfg sJ xJ k.1) hcard i).ks.map
      (defSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P
        (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard k i).Φ
        (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard k i).dg))
      (Ap.bind (fun a => OC.ret (fk k a))))
    (fun i => sqSk (defSx (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL
      (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard k i))) (scEps 80)
    (wdB gS (gBJSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL hcard hbij Rw Ks hk' off o Wf hW hW64
      Zh sH eI c fk Ap wIO gT) hi)
    (fk k) (.inr (k, .rel)) :=
  hwRel_BJ cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL
    (AlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (TSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (mlkSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hs hL)
    (F4Sk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2)
    (DSk Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hcard) wIO gT gS hi st hc

end Win

/-! ## 3. S's root map and the extended replay's `hrep` at it -/

section Root

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (Lq : ℕ)
  (sJ : ClsStmt Hdr) (h64 : 64 ≤ Lq)

/-- **S's `K_open`**: the block tower's transcript key at the statement. -/
noncomputable abbrev kOS : Dig := (cfg.pubAt sJ).blockKey

/-- **The run key is not `K_open` at S** (the configuration's key pins). -/
theorem hkeyS : cfg.key ≠ some (kOS cfg sJ) := by
  have h1 : cfg.key = some jV2StageTranscript := cfg.hkeys.key
  have h2 : kOS cfg sJ = jV1OpeningTranscript := cfg.hkeys.blockKey
  rw [h1, h2]
  intro e
  exact dig_ne_of_toList_ne (by unfold jV2StageTranscript jV1OpeningTranscript; decide) (Option.some.inj e)

variable (hL : (startMsg cfg.domain).length ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none)

/-- **S's start map** (`ForestJT.stT` at the run key, the run domain and `K_open`). -/
noncomputable abbrev stS : JRootT → QB Lq := stT cfg.key cfg.domain hL (kOS cfg sJ) h64

theorem stS_inj : Function.Injective (stS cfg Lq sJ h64 hL) :=
  stT_inj cfg.key cfg.domain hL (kOS cfg sJ) h64 (hkeyS cfg sJ)

include hs in
theorem stS_hst : ∀ c, decodeLink (stS cfg Lq sJ h64 hL c).2.1 = none :=
  stT_hst cfg.key cfg.domain hL (kOS cfg sJ) h64 hs

include h64 in
theorem hLT : (startMsg towerDom).length ≤ Lq := by rw [towerDom_len]; omega
include h64 in
theorem hLA : (startMsg anchorDom).length ≤ Lq := by rw [anchorDom_len]; omega
include h64 in
theorem hLP : (startMsg planDom).length ≤ Lq := by rw [planDom_len]; omega

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE nT : ℕ)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (ℓ : ℕ)

/-- **THE BUNDLE'S `hrep` AT S'S ROOT MAP** (`RDSe2.hrep_SE2` at `stS`, the roots `run`/`tower`/`anchor`/`plan`, the
code's three `K_open` domains, the keys `KsT cfg.key kOS`, no mask rule); premises: the public cuts only. -/
theorem hrep_SES (hℓ : ℓ ≤ nE) (hℓT : ℓ ≤ nT) (G : QB Lq → Dig) :
    ∀ q ∈ repJ JRootT.run JRootT.tower JRootT.anchor JRootT.plan
      (hRSE2 cfg Lq sJ decOut d0 o0 nE (kOS cfg sJ) nT towerDom anchorDom planDom Adv (fun _ => false)
        (KsT cfg.key (kOS cfg sJ)) off Wf hWf hW64 ℓ (Or.inl rfl) G)
      (hTSE2 cfg Lq sJ decOut d0 o0 nE (kOS cfg sJ) nT towerDom anchorDom planDom Adv (fun _ => false)
        (KsT cfg.key (kOS cfg sJ)) off Wf hWf hW64 ℓ (Or.inr rfl) G) (fun _ => []) (fun _ => []) blocks,
    ∀ z ∈ OC.queries G (((forestJ (fun _ => false) (KsT cfg.key (kOS cfg sJ)) Lq (stS cfg Lq sJ h64 hL)
        (stS_inj cfg Lq sJ h64 hL) (stS_hst cfg Lq sJ h64 hL hs)).toEnc q.1).chainOC
      (q.2.flatMap (stepsF (fun _ => false) (KsT cfg.key (kOS cfg sJ)) Lq off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE (kOS cfg sJ) nT towerDom anchorDom planDom (Adv.run G)).runLog G).2).map
        Prod.fst :=
  hrep_SE2 cfg Lq sJ decOut d0 o0 nE (kOS cfg sJ) nT towerDom anchorDom planDom Adv (fun _ => false)
    (KsT cfg.key (kOS cfg sJ)) off Wf hWf hW64 ℓ (Or.inl rfl) (Or.inr rfl) JRootT.run JRootT.tower JRootT.anchor
    JRootT.plan hL rfl (hLT Lq h64) rfl (hLA Lq h64) rfl (hLP Lq h64) rfl hℓ hℓT G

end Root

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (rungG_len fxSt_collide planDom_len)

/-- The deployed keys differ. -/
theorem fxKey_ne : (some jV2StageTranscript : Option Dig) ≠ some jV1OpeningTranscript := fun e =>
  dig_ne_of_toList_ne (by unfold jV2StageTranscript jV1OpeningTranscript; decide) (Option.some.inj e)

/-- Honest: at the deployed keys the start map is injective. Failure control: with the run key `K_open` and the run
domain the plan's, it is not (the key pin is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kO := kO = jV1OpeningTranscript
    ∧ ¬ Function.Injective (stT (L := 64) (some kO) planDom (by rw [planDom_len]; omega) kO le_rfl)
  honestAccepts kO := Function.Injective (stT (L := 64) (some jV2StageTranscript) rungGDomain rungG_len kO le_rfl)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨jV1OpeningTranscript, ⟨rfl, fxSt_collide _⟩, stT_inj _ _ _ _ _ fxKey_ne⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWX
