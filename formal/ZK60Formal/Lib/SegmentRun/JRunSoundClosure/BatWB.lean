/-
D108, the S bundle's window system (the J7 instance lane), work item 2: **S's block windows `gBJS` and their `hw`
inputs to the restated window fields**, at the bounded family the bundle uses (`HdisJ.wdB gS g hi`).

* **`isBWinRB_bndW`**, **`isBUWinRB_bndW`** (generic): a window's data equations transfer to the bounded family
  `CBSeg.bndW Wd ub` at every window the bound leaves free (`ub w = none`; at `HdisJ.ubJ hi` every window but the bind);
* **`gBJS`**: block `k`'s eight windows at S's objects: `BatMS.gRunSM` at S's salted extractor `SWExt.cxS
  cfg.P₀.stageTag Lq h64`, S's profile `SBHs2.prMS cfg sJ k k.2 (jpS cfg sJ k) rfl`, the run key `cfg.key`, the
  domain `cfg.domain`, `jpos := 9`; the lookup data `Alk k`, `T k`, `mlk k`, the score cut reader `F4 k`, the define
  schedules `DS k`, the IO window `wIO k` and the tower windows `gT k` per block (at S: `SBFr.AlkS`, `TU1`,
  `SBFr.mlkS`, `(bSS ..).F4`, `SBFrR.DSF`; IO per ruling J7-io1);
* **`hwM_BJ`**: `SBFm.hcM_SS`'s `hw` VERBATIM (sI `hdrLenS cfg sJ k + 8`, the salted `M` schedule `SBMw.mCsG` at
  `cxS`, cap `maskEps nFunctionals 23`) at `Wd := wdB gS (gBJS ..) hi`;
* **`hwLk_BJ`**, **`hwSc_BJ`**, **`hwRel_BJ`**: `SBFl.hcLk_SS`'s, `SBIc.hcSc_SS`'s and `SBFl.hcRel_SS`'s `hw` at the
  same family, with `sk k`/`εmax k` the windows' own (`sqSk`/`scSk`, `scEps 35422208`/`scEps 5`/`scEps 80`); their
  schedules are `hcLk_SS`'s `[lkSqR ..]`, `hcSc_SS`'s `blockSchedXR4 .. 9 .. F4`, `hcRel_SS`'s `defSqR` map at `4 + 1`
  schedules once `Alk k`, `T k`, `mlk k`, `F4 k`, `DS k` are S's;
* **`gBJS_root`**: the roots (run-root kinds on `c`, tower kinds where `gT` puts them).

Named premises (none carrying a conclusion): `hc : st c = (cfg.key, startMsg cfg.domain)` (the forest's root map). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a one-window family a free window's range under the bound is the
unbounded one (`fxB_free`); failure control: a bound `some 1` excludes the one-item list (`fxB_cut`), so `hu` is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatMS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdisJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFl
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWB

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB csInB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB ubJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT gJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wLk wSc wDef wLk_is wSc_is wDef_is lkSxB scSx defSx
  isBWinRB_wdOf isBUWinRB_wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatMS (wMS wMS_is gRunSM gRunSM_root)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

/-! ## 1. Data equations transfer to the bounded family at free windows -/

section Bnd

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
  {SrcC FP : Type} {J : JParams SrcC FP} {pr : JMProf J}
  {kB : Option Dig} {hk : Ks kB} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ}
  {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH sI eI : ℕ}
  {ι : Type} {st : ι → QB L} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W} {ub : W → Option ℕ}

theorem bndW_inW_free (hu : ub w = none) : (bndW Wd ub).inW w = Wd.inW w := by
  funext its
  show (Wd.inW w its ∧ ∀ e, ub w = some e → its.length < e) = Wd.inW w its
  rw [hu]
  exact propext ⟨fun h => h.1, fun h => ⟨h, fun e he => by cases he⟩⟩

/-- **A bounded run-rule block window stays one in the bounded family** where the bound is free. -/
theorem isBWinRB_bndW {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} (hu : ub w = none)
    (h : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax (bndW Wd ub) f w :=
  ⟨h.root_eq, (bndW_inW_free hu).trans h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

/-- **A bounded union window stays one in the bounded family** where the bound is free. -/
theorem isBUWinRB_bndW {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk} {εmax : ℝ≥0∞}
    (hu : ub w = none)
    (h : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax (bndW Wd ub) f w :=
  ⟨h.root_eq, (bndW_inW_free hu).trans h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

end Bnd

/-! ## 2. S's block windows -/

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (sJ : ClsStmt Hdr)
  (Lq : ℕ) (h64 : 64 ≤ Lq)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
  (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  {ι α : Type} (c : ι) (fk : Fin blocks → α → JOut) (Ap : OC (QB Lq) Dig α)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (Alk : Fin blocks → List (QB Lq × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : Fin blocks → TbIxU1 → Tup K)
  (mlk : Fin blocks → List (QB Lq × Dig) → TbIxU1 → K)
  (F4 : (k : Fin blocks) → Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
    (Fin ((slotShape (jpS cfg sJ k.1).P j).1 + (slotShape (jpS cfg sJ k.1).P j).2.1) → K) → K)
  (DS : (k : Fin blocks) → ℕ → DefSched K Lq (jpS cfg sJ k.1).P)
  (wIO : Fin blocks → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)
  (gT : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)

/-- **S's block windows** (`BatMS.gRunSM` at S's extractor, profile, key, domain and `jpos := 9`). -/
noncomputable def gBJS (k : Fin blocks) : JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α :=
  gRunSM U hbij Rw Ks (cxS cfg.P₀.stageTag Lq h64) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k)
    Wf hW hW64 (Zh k) (sH k) (eI k) c (fk k) Ap cfg.domain hs hL (Alk k) (T k) (mlk k) 9 (F4 k) (wIO k) (gT k) (DS k)

variable (gS : JStW4 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α) (hi : ℕ → ℕ)
  (st : ι → QB Lq) (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩))

/-- **The roots of S's block windows.** -/
theorem gBJS_root (cT : ι) (k : Fin blocks) (hIO : (wIO k).root () = c) (hTf : (gT k .first).root () = cT)
    (hTb : (gT k .bind).root () = c) (hTl : (gT k .later).root () = cT) :
    ∀ j, (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS wIO gT k
      j).root () = if onT j then cT else c :=
  gRunSM_root U hbij Rw Ks (cxS cfg.P₀.stageTag Lq h64) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off
    (o k) Wf hW hW64 (Zh k) (sH k) (eI k) c (fk k) Ap cfg.domain hs hL (Alk k) (T k) (mlk k) 9 (F4 k) (wIO k) (gT k)
    (DS k) cT hIO hTf hTb hTl

include hc in
/-- **`SBFm.hcM_SS`'s `hw`** at the bundle's family `wdB gS (gBJS ..) hi`. -/
theorem hwM_BJ : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf
    hW hW64 (Zh k) (sH k) (hdrLenS cfg sJ k.1 + 8) (eI k) st cfg.domain hL
    (mCsG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
      (Ap.bind (fun a => OC.ret (fk k a))))
    (mSkG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
    (maskEps (K := K) (jpS cfg sJ k.1).P.nFunctionals 23)
    (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS wIO gT) hi)
    (fk k) (.inr (k, .m)) := fun k =>
  isBWinRB_bndW rfl (isBWinRB_wdOf _ ((.inr (k, .m)) : JWin5)
    (wMS_is U hbij Rw Ks (cxS cfg.P₀.stageTag Lq h64) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k)
      Wf hW hW64 (Zh k) (sH k) (eI k) c (fk k) Ap cfg.domain hs hL st hc))

include hc in
/-- **`SBFl.hcLk_SS`'s `hw`** at the bundle's family (`sk k := sqSk (lkSxB ..)`, `εmax k := scEps 35422208`). -/
theorem hwLk_BJ : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf
    hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posA
      + 1) (eI k) st cfg.domain hL
    (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH)
      (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (Alk k) (T k)
      (mlk k)] (Ap.bind (fun a => OC.ret (fk k a))))
    (sqSk (lkSxB (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL (Alk k) (T k) (mlk k)))
    (scEps 35422208)
    (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS wIO gT) hi)
    (fk k) (.inr (k, .lk)) := fun k =>
  isBWinRB_bndW rfl (isBWinRB_wdOf _ ((.inr (k, .lk)) : JWin5)
    (wLk_is U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k) (eI k) c
      (fk k) Ap cfg.domain hs hL (Alk k) (T k) (mlk k) 35422208 st hc))

include hc in
/-- **`SBIc.hcSc_SS`'s `hw`** at the bundle's family (`jpos = 9`; `sk k := scSk ..`, `εmax k := scEps 5`). -/
theorem hwSc_BJ : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf
    hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
      + 1) (eI k) st cfg.domain hL
    (csAt U (FourCut.Sc.blockSchedXR4 (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P
      (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (F4 k))
      (Ap.bind (fun a => OC.ret (fk k a))))
    (scSk U (scSx (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL 9 (F4 k))) (scEps 5)
    (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS wIO gT) hi)
    (fk k) (.inr (k, .sc)) := fun k =>
  isBWinRB_bndW rfl (isBWinRB_wdOf _ ((.inr (k, .sc)) : JWin5)
    (wSc_is U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k) (eI k) c
      (fk k) Ap cfg.domain hs hL 9 (F4 k) 5 st hc))

include hc in
/-- **`SBFl.hcRel_SS`'s `hw`** at the bundle's family (`4 + 1` schedules `DS k`; `εmax k := scEps 80`). -/
theorem hwRel_BJ : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k)
    Wf hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
      + 1) (eI k) st cfg.domain hL (4 + 1)
    (fun i => sqAt U ((DS k i).ks.map (defSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH)
      (jpS cfg sJ k.1).P (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen
      (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (DS k i).Φ (DS k i).dg)) (Ap.bind (fun a => OC.ret (fk k a))))
    (fun i => sqSk (defSx (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key cfg.domain hs hL (DS k i))) (scEps 80)
    (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS wIO gT) hi)
    (fk k) (.inr (k, .rel)) := fun k =>
  isBUWinRB_bndW rfl (isBUWinRB_wdOf _ ((.inr (k, .rel)) : JWin5)
    (wDef_is U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k) (eI k) c
      (fk k) Ap cfg.domain hs hL 5 (DS k) 80 st hc))

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- A one-window family on `Unit` with every list in range. -/
def fxWd : Wins Unit Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 0

theorem fxB_free : (bndW fxWd (fun _ => none)).inW () [()] := ⟨trivial, fun e he => by cases he⟩

theorem fxB_cut : ¬ (bndW fxWd (fun _ => some 1)).inW () [()] := fun h => absurd (h.2 1 rfl) (by decide)

/-- Honest: a free window's range under the bound is the unbounded one at `[()]`. Failure control: the bound
`some 1` excludes `[()]` (`hu` is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (bndW fxWd (fun _ => some 1)).inW () [()]
  honestAccepts _ := (bndW fxWd (fun _ => none)).inW () [()]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxB_cut, fxB_free⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWB
