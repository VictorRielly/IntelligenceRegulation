/-
D108, the S bundle's window system (the J7 instance lane), **THE BLOCK WINDOWS AT S** (`gRunS`, twin of
`WdBlkJ.gRunJ`): block `k`'s `M`, `Lk`, `Sc`, `IO` windows as v1's (none reads the leaf rule or the extractor: their
data are the block's profile `pr`, header parse `Zh`, item ranges and the run prover), the `Rel` window at ANY define
schedule `DS` of five layers (ruling: S's is the filtered schedule `SBFrR.DSF`), cap `5·scEps 80` (unchanged), and the
tower kinds where `gT` puts them (`BatSZ.hdBS` for the bind, the first rung's heads for `.first`).

* **`gRunS`**, **`gRunS_root`**;
* **`gRunS_ok`**: every window `WinOK` at `WdBlkJ.εRunJ` / `nRunJ` (the `Rel` window by `WdRunJ.wDef_ok` at `DS`,
  from `DS`'s individual degrees `hdegS` and degree bound `hdgS ≤ 80`; the other run kinds as `WdBlkJ.gRunJ_ok`);
* **`gRunS_rel`** (`= wDef … 5 DS 80`, `rfl`) and **`hwRel_wdJT`**: block `k`'s `Rel` window of the assembled family
  `WdAsmJ.wdJT gS g` is the union window `IsBUWinRB … 5 …` at `DS` (`SBFl.hcRel_SS`'s `hw`, with `DS := SBFrR.DSF`,
  `pr := SBHs2.prMS`, `kB := cfg.key`).

Named premises (none carries a conclusion): `DS`'s degree facts `hdegS`, `hdgS` (facts of the schedule; at `DSF` to
be shown from the layers' polynomials), the tower kinds' `WinOK` (`BatSW`), the per-block facts of `gRunJ_ok`
(`hkF`, `hjpos`, `hdm`), the root equation `hc`, the offset `hoff`. No probability bound; the caps are v1's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WdBlkJ`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdBlkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdAsmJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdStgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCapJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
import ZK60Formal.JRunChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWn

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wM wLk wSc wDef scSx wM_ok wLk_ok wSc_ok wDef_ok wDef_is isBUWinRB_wdOf lkE_u1J capM_J
  capSc_J capRel_J capIO_J capLk_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ (w16r2RelH w16r2RelH_dg jPk_dmax)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4 blockSlotXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4 (jcR4_hdeg jcH4_hdeg)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 hN_u1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ (ioDS εRunJ nRunJ scSx_deg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT gJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open scoped ENNReal


section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (h64 : 64 ≤ L)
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
variable (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (J.P.draws k))
  (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → SlotPoly K (J.P.draws k))
variable (m : ℕ) (h21 : m ≤ J.P.draws 21) (h22 : m ≤ J.P.draws 22)
  (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K)
variable (gT : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)

/-- J's IO define schedule as a one-schedule family. -/
noncomputable def ioDS : ℕ → DefSched K L J.P := fun _ => ioDefSchedJ J.P m h21 h22 aIn aOut bIn bOut

variable (εT : JBW8 → ℝ≥0∞) (nT : JBW8 → ℕ)

/-- **Block `k`'s eight windows at S**: v1's `M`, `Lk`, `Sc`, `IO`; `Rel` at the schedule `DS`; the tower kinds. -/
noncomputable def gRunS (DS : ℕ → DefSched K L J.P) : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α
  | .m => wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL
  | .lk => wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208
  | .sc => wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5
  | .rel => wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80
  | .io => wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 1 (ioDS m h21 h22 aIn aOut bIn bOut) 1
  | .first => gT .first
  | .bind => gT .bind
  | .later => gT .later

/-- **`Rel`'s window at S is the union window at `DS`.** -/
theorem gRunS_rel (DS : ℕ → DefSched K L J.P) :
    gRunS U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 m h21 h22 aIn aOut
      bIn bOut gT DS .rel = wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80 := rfl

/-- **The roots**: the run-root kinds on `c`; the tower kinds where `gT` puts them. -/
theorem gRunS_root (DS : ℕ → DefSched K L J.P) (cT : ι) (hTf : (gT .first).root () = cT)
    (hTb : (gT .bind).root () = c) (hTl : (gT .later).root () = cT) :
    ∀ j, (gRunS U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 m h21 h22 aIn
      aOut bIn bOut gT DS j).root () = if onT j then cT else c
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => rfl
  | .lk => rfl
  | .sc => rfl
  | .rel => rfl
  | .io => rfl

/-- **Every block window at S is `WinOK`** (`Rel` at `DS` from its degree facts; the rest as v1's). -/
theorem gRunS_ok (DS : ℕ → DefSched K L J.P) (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o) (hkF : 0 < J.P.nFunctionals)
    (hjpos : jpos < pr.hdrLen) (hdm : ∀ i, i < J.P.geom.slots.length → (slotShape J.P i).2.2 ≤ 5)
    (hdegS : ∀ i < 5, ∀ k ∈ (DS i).ks, ∀ cu rt h, IndDegLE ((DS i).dg k) ((DS i).Φ cu rt k h))
    (hdgS : ∀ i < 5, ∀ k ∈ (DS i).ks, (DS i).dg k ≤ 80)
    (hTf : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .first) (εT .first) (nT .first) ())
    (hTb : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .bind) (εT .bind) (nT .bind) ())
    (hTl : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .later) (εT .later) (nT .later) ()) :
    ∀ j, WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (gRunS U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 m h21 h22 aIn
        aOut bIn bOut gT DS j)
      (εRunJ (K := K) pr εT j) (nRunJ eI nT j) ()
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => wM_ok U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hinj hst hc hkF hoff
  | .lk => wLk_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208 st hinj hst
      hc hoff (hN_u1 (K := K)) (lkE_u1J T)
  | .sc => wSc_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5 st hinj hst hc hoff
      hjpos (scSx_deg pr kB domain hs hL jpos F4 hdm)
  | .rel => wDef_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80 st hinj hst hc hoff
      hdegS hdgS
  | .io => wDef_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 1
      (ioDS m h21 h22 aIn aOut bIn bOut) 1 st hinj hst hc hoff
      (fun _ _ k _ cu rt h => ioDefSchedJ_indDeg J.P m h21 h22 aIn aOut bIn bOut cu rt k h)
      (fun _ _ _ _ => le_rfl)

/-- **`hw` for `Rel` at the assembled family**: block `k`'s `Rel` window of `wdJT gS g` is the union window at `DS`
whenever `g k .rel` is `wDef … 5 DS 80` (e.g. `gRunS_rel`). -/
theorem hwRel_wdJT (DS : ℕ → DefSched K L J.P) (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩))
    (gS : CBStW.JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (g : Fin blocks → JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α)
    (k : Fin blocks) (hg : g k .rel = wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st domain hL 5
      (fun i => sqAt U (WdRunJ.defSx pr kB domain hs hL (DS i)) (Ap.bind (fun a => OC.ret (f a))))
      (fun i => sqSk (WdRunJ.defSx pr kB domain hs hL (DS i))) (scEps 80) (wdJT gS g) f (.inr (k, .rel)) := by
  refine isBUWinRB_wdOf (gJ gS g) (.inr (k, .rel)) ?_
  show IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st domain hL 5
      (fun i => sqAt U (WdRunJ.defSx pr kB domain hs hL (DS i)) (Ap.bind (fun a => OC.ret (f a))))
      (fun i => sqSk (WdRunJ.defSx pr kB domain hs hL (DS i))) (scEps 80) (g k .rel) f ()
  rw [hg]
  exact wDef_is U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 DS 80 st hc

end Blk

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: `WdBlkJ`'s. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := WdBlkJ.nonVacuitySpec.Fixture
  premises x := WdBlkJ.nonVacuitySpec.premises x
  honestAccepts x := WdBlkJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  WdBlkJ.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWn
