/-
D102 step 7, J7 closure B (FINDING 8, option (a); FINDING 9, option (b); item 2): **the kinds' plug-ins on the
bounded run-rule windows** (twins of `WinBF.mFPlug_ev`, `WinCvR.lkFPlug_ev`, `WinCvR.defFPlug_ev`,
`WinCvS.scFPlug_ev`, calling `CBBRB.bRB_ev` / `CBBURB.bURB_ev` with the own-range rule premise and the output guard
`OKRB`), and **the move of a kind's event from a block prover to the run prover** at one oracle.

* `cbRet_run`, `cbRet_log`: the run prover `Ap.bind (ret ∘ f)` runs to `f (Ap.run G)` with `Ap`'s log;
* **`cbMJF_mv`**, **`cbDefF_mv`**, **`cbLkF_mv`**, **`cbScF_mv`**: each kind's window event (`WinBF.EvMJF`,
  `WinCvR.EvDefF`, `WinCvR.EvLkF`, `WinCvS.EvScF`) reads its prover only through its run and its log at `G`, so it
  moves from a block prover `A` to `Ap.bind (ret ∘ f)` when `A.run G = f (Ap.run G)` and `A`'s log at `G` is `Ap`'s;
* **`cbM_ev`** (`M`, start `hdrLen + 8`), **`cbLk_ev`** (LogUp, start `hdrLen + posA + 1`), **`cbSc_ev`** (the slots,
  start `hdrLen + posH + 1`), **`cbDef_ev`** (a union of define layers, start `hdrLen + posH + 1`): the kind's event at
  the run prover is `BindEvJ.evWin` of its bounded run-rule window, the event `FinJ.jrun_J`'s covers conclude.

Named premises (none carries a conclusion): the window's data equations (`IsBWinRB` / `IsBUWinRB` at the kind's
schedule), the own-range rule premise `hWr` (`CBEvR.hWr_J` at J), and the output guard `hok` given the shape (the
profile's shape, the slots' squeeze count, no rekey-shaped item; `CBEvR.okrb_J` at J); the kinds' own premises as
the originals' (`hks`, `hdr1`, `hΦ`, `hgeom`, `hgt`, `hjpos`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the run prover `ret`-bound to the identity at the one-answer fixture
runs to its output with its log (`fxRet`); failure fixture `fxRet_fail`: bound to a constant it runs to that constant,
not to the adversary's output, so the move needs `A.run G = f (Ap.run G)`. No new probability bound (the windows'
round bounds are `CBBRB.bRB_round` / `CBBURB.bURB_round`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBURB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvS
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mCs mSk mW_win mW_end mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvR (EvDefF EvLkF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvS (EvScF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB bRB_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB bURB_ev)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal

/-! ## 1. The run prover and the move of an event -/

section Mv

variable {L : ℕ}

/-- The run prover `Ap.bind (ret ∘ f)` runs to `f (Ap.run G)`. -/
theorem cbRet_run {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (G : QB L → Dig) :
    (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G) := by
  rw [OC.run_bind]
  rfl

/-- The run prover `Ap.bind (ret ∘ f)` logs `Ap`'s log. -/
theorem cbRet_log {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (G : QB L → Dig) :
    ((Ap.bind (fun a => OC.ret (f a))).runLog G).2 = (Ap.runLog G).2 := by
  rw [OC.runLog_bind]
  simp [OC.runLog]

variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The union window's event moves** between provers with the same run and log at `G`. -/
theorem cbDefF_mv (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (n : ℕ) (DS : ℕ → DefSched K L J.P)
    (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G) (h2 : (A.runLog G).2 = (A'.runLog G).2)
    (h : EvDefF U pr key domain hs hL R n DS A G) : EvDefF U pr key domain hs hL R n DS A' G := by
  unfold EvDefF cutsOf at h ⊢
  rw [h1, h2] at h
  exact h

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

/-- **LogUp's window event moves** between provers with the same run and log at `G`. -/
theorem cbLkF_mv (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K)
    (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig)
    (h1 : A.run G = A'.run G) (h2 : (A.runLog G).2 = (A'.runLog G).2)
    (h : EvLkF U pr key domain hs hL R Alk T mlk A G) : EvLkF U pr key domain hs hL R Alk T mlk A' G := by
  unfold EvLkF cutsOf at h ⊢
  rw [h1, h2] at h
  exact h

/-- **The slots' window event moves** between provers with the same run and log at `G`. -/
theorem cbScF_mv (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (jpos : ℕ)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G) (h2 : (A.runLog G).2 = (A'.runLog G).2)
    (h : EvScF U pr key domain hs hL R jpos F4 A G) : EvScF U pr key domain hs hL R jpos F4 A' G := by
  unfold EvScF cut4 jr4 cutsOf at h ⊢
  rw [h1, h2] at h
  exact h

end Mv

section MvM

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s window event moves** between provers with the same run and log at `G`. -/
theorem cbMJF_mv (R : List UInt8 → Bool) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (h1 : A.run G = A'.run G)
    (h2 : (A.runLog G).2 = (A'.runLog G).2) (h : EvMJF U hbij pr L h64 key domain hs hL R A G) :
    EvMJF U hbij pr L h64 key domain hs hL R A' G := by
  unfold EvMJF EvMJ GMJ at h ⊢
  rw [h1, h2] at h
  exact h

/-- **`hEv` at `M`'s bounded run-rule window**: `EvMJF` at the run prover is the window's event. -/
theorem cbM_ev (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hL64 : L < 2 ^ 64)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCs U hbij pr L h64 key domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSk U hbij pr L h64 key domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI (f (Ap.run G)))
    (hev : EvMJF U hbij pr L h64 key domain hs hL R (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hM, hsh, hnr⟩ := hev
  have hgood := evMJ_good U hbij pr L h64 key domain hs hL _ G hM
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := mW_end U hbij pr L h64 key domain hs hL _ G _ hP hM
  rw [cbRet_run] at hgood hsh hnr hE
  exact bRB_ev hL64 hoff hWr (mW_win U hbij pr L h64 key domain hs hL _) (by omega) hw Ap chs G (hok hgood hsh hnr)
    hsh hnr hE

end MvM

/-! ## 2. The plug-ins of LogUp, the slots and the define layers -/

section Plug

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`hEv` at a bounded run-rule union window of define layers**: `EvDefF` at the run prover is the window's event
(`WinSq.defJ_event` for the winning layer, then `CBBURB.bURB_ev`). -/
theorem cbDef_ev (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {n : ℕ} {DS : ℕ → DefSched K L J.P} {sk : ℕ → List CSk} {εmax : ℝ≥0∞}
    (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBUWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st
      domain hL n
      (fun i => sqAt U ((DS i).ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen
        (absOfC (chainEncB key domain hs L hL)) (DS i).Φ (DS i).dg)) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hks : ∀ i < n, ∀ j ∈ (DS i).ks, j < J.P.geom.slots.length) (hdr1 : ∀ i < n, ∀ j ∈ (DS i).ks, 0 < J.P.draws j)
    (hΦ : ∀ i < n, ∀ cu rt j h, j ∈ (DS i).ks → (∀ x, (DS i).Φ cu rt j h x = 0) → (DS i).Gd cu rt j h)
    (hgeom : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : EvDefF U pr key domain hs hL R n DS (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hgood, hsh, hnr, i, hi, hwi⟩ := hev
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (defJ_event U pr key domain hs hL hL64 hL81 (DS i).ks (hks i hi) (hdr1 i hi) (DS i).Gd (DS i).Φ
    (DS i).dg (fun cu rt j h hj => hΦ i hi cu rt j h hj) hgeom hgt _ G _ hP hgood hwi).2
  rw [cbRet_run] at hgood hsh hnr hE
  exact bURB_ev hL64 hoff hWr
    (fun i' _ => sqW_win U _ _ _ (defJ_win pr _ (DS i').ks (DS i').Φ (DS i').dg)) (by omega) hw Ap chs G i hi
    (hok hgood hsh hnr) hsh hnr hE

variable [DecidableEq K] {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]

/-- **`hEv` at LogUp's bounded run-rule window**: `EvLkF` at the run prover is the window's event
(`WinSq.lkJ_event`, then `CBBRB.bRB_ev`). -/
theorem cbLk_ev (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {sk : List CSk} {εmax : ℝ≥0∞}
    (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)
    (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1) eI st
      domain hL
      (sqAt U [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1) eI
        (f (Ap.run G)))
    (hev : EvLkF U pr key domain hs hL R Alk T mlk (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hgood, hsh, hnr, hlw⟩ := hev
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (lkJ_event U pr key domain hs hL hL64 hL81 Alk T mlk _ G _ hP hgood hlw).2
  rw [cbRet_run] at hgood hsh hnr hE
  exact bRB_ev hL64 hoff hWr (sqW_win U _ _ _ (lkJ_win pr _ Alk T mlk)) (by omega) hw Ap chs G (hok hgood hsh hnr)
    hsh hnr hE

end Plug

section PlugSc

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`hEv` at the slots' bounded run-rule window**: `EvScF` at the run prover is the window's event
(`WinSc.scJ_event`, then `CBBRB.bRB_ev`). -/
theorem cbSc_ev [Fintype K] [DecidableEq K] (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α}
    {f : α → JOut} {w : W} {sk : List CSk} {εmax : ℝ≥0∞} (jpos : ℕ) (hjpos : jpos < pr.hdrLen)
    (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
    (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st
      domain hL
      (csAt U (blockSchedXR4 (jRootHdr J.srcA J.srcH) J.P pr.hdrLen jpos (absOfC (chainEncB key domain hs L hL)) F4)
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (hgeom : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2 ∧ (slotShape J.P k).2.2 < gP
      ∧ 56 + 16 * ((slotShape J.P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P k ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : GoodOJ pr L (f (Ap.run G)) → Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : EvScF U pr key domain hs hL R jpos F4 (Ap.bind (fun a => OC.ret (f a))) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G := by
  obtain ⟨hgood, hsh, hnr, hbw⟩ := hev
  have hP := mW_proverLog (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs f G
  have hE := (scJ_event U pr hU key domain hs hL hL64 hL81 jpos hjpos F4 hgeom hgt _ G _ hP hgood hbw).2
  rw [cbRet_run] at hgood hsh hnr hE
  exact bRB_ev hL64 hoff hWr (scW_win U _ _ _ (scJ_win (K := K) _ J.P pr.hdrLen jpos _ F4)) (by omega) hw Ap chs G
    (hok hgood hsh hnr) hsh hnr hE

end PlugSc

/-! ## Non-vacuity -/

section NonVac

/-- **The run prover bound to the identity runs to the adversary's output** (the one-answer oracle fixture). -/
theorem fxRet : ((OC.ret (7 : ℕ) : OC Unit Unit ℕ).bind (fun a => OC.ret (id a))).run (fun _ => ()) = 7 := rfl

/-- **Failure fixture**: bound to the constant `0` it runs to `0`, not to the adversary's output `7`. -/
theorem fxRet_fail : ((OC.ret (7 : ℕ) : OC Unit Unit ℕ).bind (fun _ => OC.ret (0 : ℕ))).run (fun _ => ()) ≠ 7 := by
  decide

/-- The component's non-vacuity (gate convention): the run prover's output under the identity and under a constant. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises a := a = 7
  honestAccepts a := ((OC.ret a : OC Unit Unit ℕ).bind (fun b => OC.ret (id b))).run (fun _ => ()) = 7
    ∧ ((OC.ret a : OC Unit Unit ℕ).bind (fun _ => OC.ret (0 : ℕ))).run (fun _ => ()) ≠ 7

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(7 : ℕ), rfl, fxRet, fxRet_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
