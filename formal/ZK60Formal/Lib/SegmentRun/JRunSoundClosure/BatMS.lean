/-
D108, the S bundle's window system (the J7 instance lane): **block `k`'s `M` window at an extractor** and **the block
windows with the extractor's `M` and a given `IO` window** (`gRunSM`, twin of `BatWn.gRunS`).

`BatWn.gRunS` takes v1's `M` window `WdRunJ.wM`, whose schedule `WinM.mCs` reads v1's column extractor (`DmJ`); S's
`M` field `SBFm.hcM_SS` reads the window at the salted extractor `SWExt.cxS` (`SBMw.mCsG … cxS …`). Here:

* **`wMS`**, **`wMS_is`** (`IsBWinRB` at `mCsG … cx`, `mSkG … cx`, `sI := hdrLen + 8`), **`wMS_ok`** (`WinOK` at
  cap `maskEps nFunctionals S`, heads at most `eI`, from `SBMw.mFactsG`, `mW_winG`, `mStab0G`): twins of `WdRunJ.wM`,
  `wM_is`, `wM_ok` at any column extractor `cx`;
* **`gRunSM`**: block `k`'s eight windows: `M` at `cx`, `Lk`, `Sc`, `Rel` at `DS` as `gRunS`, `IO` the given window
  `wIO` (S's IO schedule reads the fourth cut; its form is under ruling, FINDING J7-io1), the tower kinds from `gT`;
  **`gRunSM_m`**, **`gRunSM_rel`** (`rfl`), **`gRunSM_root`**, **`gRunSM_ok`** (every window `WinOK` at
  `WdBlkJ.εRunJ` / `nRunJ`; `IO`'s and the tower kinds' `WinOK` as given).

Named premises (none carries a conclusion): as `BatWn.gRunS_ok` less `IO`'s schedule facts, plus `IO`'s `WinOK` at
`εRunJ … .io`. No probability bound; the caps are v1's (`M`'s cap does not read the extractor).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinM`'s (an `M` schedule fixture; failure control as there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatMS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix (bWd bWd_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wLk wSc wDef wLk_ok wSc_ok wDef_ok lkE_u1J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ (εRunJ nRunJ scSx_deg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 hN_u1)
open scoped ENNReal

/-! ## 1. `M`'s window at an extractor -/

section M

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (cx : ColEx L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **Block `k`'s `M` window at the extractor `cx`** (twin of `WdRunJ.wM`). -/
noncomputable def wMS : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c (maskEps (K := K) J.P.nFunctionals pr.S) f
    (mCsG U hbij pr L cx kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSkG U hbij pr L cx kB domain hs hL)

theorem wMS_is (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCsG U hbij pr L cx kB domain hs hL (Ap.bind (fun a => OC.ret (f a)))) (mSkG U hbij pr L cx kB domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S)
      (wMS U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL) f () :=
  bWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI c _ f st domain hL hc _ _

/-- **`M`'s window at `cx` is `WinOK`** at cap `maskEps nFunctionals S`, heads of at most `eI` items. -/
theorem wMS_ok (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hkF : 0 < J.P.nFunctionals) (hoff : off kB = o) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wMS U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL)
      (maskEps (K := K) J.P.nFunctionals pr.S) eI () := by
  obtain ⟨hsk, hR, hε, hrel⟩ := SBMw.mFactsG U hbij pr L cx kB domain hs hL hkF (Ap.bind (fun a => OC.ret (f a)))
  exact winOK_bRB (hs := hs) hinj hst hsk hR hε hrel hoff (SBMw.mW_winG U hbij pr L cx kB domain hs hL _)
    (SBMw.mStab0G U hbij pr L cx kB domain hs hL (fun x => Wf (x + o)) _)
    (wMS_is U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hc)

end M

/-! ## 2. The block windows with the extractor's `M` and a given `IO` -/

section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (cx : ColEx L)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable (Alk : List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : TbIxU1 → Tup K)
  (mlk : List (QB L × Dig) → TbIxU1 → K)
variable (jpos : ℕ)
  (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
    (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)
variable (wIO : Wins Unit ι (ItF R Ks L) (QB L) Dig α) (gT : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)

/-- **Block `k`'s eight windows**: `M` at the extractor `cx`; `Lk`, `Sc`, `Rel` (at `DS`) as `BatWn.gRunS`; `IO` the
given window; the tower kinds from `gT`. -/
noncomputable def gRunSM (DS : ℕ → DefSched K L J.P) : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α
  | .m => wMS U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL
  | .lk => wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208
  | .sc => wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5
  | .rel => wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80
  | .io => wIO
  | .first => gT .first
  | .bind => gT .bind
  | .later => gT .later

theorem gRunSM_m (DS : ℕ → DefSched K L J.P) :
    gRunSM U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 wIO gT DS .m
      = wMS U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL := rfl

theorem gRunSM_rel (DS : ℕ → DefSched K L J.P) :
    gRunSM U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 wIO gT DS .rel
      = wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80 := rfl

/-- **The roots**: the run-root kinds on `c` (`IO` where `wIO` puts it), the tower kinds where `gT` puts them. -/
theorem gRunSM_root (DS : ℕ → DefSched K L J.P) (cT : ι) (hIO : wIO.root () = c) (hTf : (gT .first).root () = cT)
    (hTb : (gT .bind).root () = c) (hTl : (gT .later).root () = cT) :
    ∀ j, (gRunSM U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 wIO gT DS
      j).root () = if onT j then cT else c
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => rfl
  | .lk => rfl
  | .sc => rfl
  | .rel => rfl
  | .io => hIO

variable (εT : JBW8 → ℝ≥0∞) (nT : JBW8 → ℕ)

/-- **Every block window is `WinOK`** (`M` at `cx`; `Rel` at `DS` from its degree facts; `Lk`, `Sc` as v1's; `IO` and
the tower kinds as given). -/
theorem gRunSM_ok (DS : ℕ → DefSched K L J.P) (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o) (hkF : 0 < J.P.nFunctionals)
    (hjpos : jpos < pr.hdrLen) (hdm : ∀ i, i < J.P.geom.slots.length → (slotShape J.P i).2.2 ≤ 5)
    (hdegS : ∀ i < 5, ∀ k ∈ (DS i).ks, ∀ cu rt h, IndDegLE ((DS i).dg k) ((DS i).Φ cu rt k h))
    (hdgS : ∀ i < 5, ∀ k ∈ (DS i).ks, (DS i).dg k ≤ 80)
    (hIO : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) wIO (εRunJ (K := K) pr εT .io)
      (nRunJ eI nT .io) ())
    (hTf : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .first) (εT .first) (nT .first) ())
    (hTb : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .bind) (εT .bind) (nT .bind) ())
    (hTl : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .later) (εT .later) (nT .later) ()) :
    ∀ j, WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (gRunSM U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 wIO gT DS j)
      (εRunJ (K := K) pr εT j) (nRunJ eI nT j) ()
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .io => hIO
  | .m => wMS_ok U hbij R Ks cx pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hinj hst hc hkF hoff
  | .lk => wLk_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208 st hinj hst
      hc hoff (hN_u1 (K := K)) (lkE_u1J T)
  | .sc => wSc_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5 st hinj hst hc hoff
      hjpos (scSx_deg pr kB domain hs hL jpos F4 hdm)
  | .rel => wDef_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80 st hinj hst hc hoff
      hdegS hdgS

end Blk

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `WinM`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := WinM.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := WinM.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatMS
