/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 5: **one block's eight windows
from its instance data, with `WinOK` for the five run-root kinds at J's schedules and every cap against `ConstJ.εJ`**.

The run-root kinds read only data a block instance fixes before the run (`BlkInst4.jp`, `jpos`, `F4`, the `M`
profile `pr`, the export_u1 LogUp readers, the relation and helper slot polynomials, the IO planes) and the run
prover's block projection `Ap.bind (ret ∘ f)`; the three tower kinds are given windows (`CBTw.winOK_bindJ`,
`winOK_ct`, `winOK_lj` at `WdTwJ.wK2`).

* **`gRunJ`**: block `k`'s windows: `M` (`WdRunJ.wM`), `Lk` (`wLk` at export_u1's index types and escape count
  `35422208`), `Sc` (`wSc` at `dmax = 5`), `Rel` (`wDef` over W16R2's `4 + 1` relation and helper layers
  `WinCapJ.w16r2RelH`, escape count `80`), `IO` (`wDef` over one `JRun.ioDefSchedJ`, escape count `1`); `first`, `bind`,
  `later` from `gT`; `εRunJ`, `nRunJ` (their caps and heads bounds);
* **`gRunJ_ok`**: every window is `WinOK`, from the run-root kinds' window cores (`WdRunJ.wM_ok`, `wLk_ok`, `wSc_ok`,
  `wDef_ok`) with the schedules' facts DISCHARGED (`BlockW16U1LookBase.hN_u1`, `WdRunJ.lkE_u1J`, the slot degree bound
  `hdm`, `FourCut.SchedH4.jcR4_hdeg` / `jcH4_hdeg`, `WinCapJ.w16r2RelH_dg`, `JRun.ioDefSchedJ_indDeg`) and the tower
  kinds' `WinOK`;
* **`gRunJ_cap`**: every cap is at most `εJ (.inr (k, j))` (`capM_J`, `capSc_J`, `capRel_J`, `capIO_J`, `capLk_J`; the
  tower kinds' caps as given, `CapFbJ` and `WdTwJ.ljCapL_blk_le` at J);
* `gRunJ_root`: the run-root kinds on `c`, the tower kinds where given;
* `hdm_jPk`: the slot degree bound at J's installed block parameters (`WinCapJ.jPk_dmax`).

Premises (public instance facts; none carries a conclusion): the root's start (`hc`), `off kB = o`, `0 < nFunctionals`,
`jpos < hdrLen`, the slots' degrees at most `5` (at J: `hdm_jPk`), the relation and helper polynomials' certified
degrees at most `80` (at J: `BlockAlgInst.algSp_dg`, `BlockW16U1Help.helperU1_dg`), `|K| = p²`, `34` functionals,
`S = 23`; the tower kinds' `WinOK` and caps.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the census fixture for the tower kinds, `gRunJ`'s tower windows are
`WinOK` at cap `0`; failure fixture `fxBlk_fail`: the `Sc` cap at `dmax = 5` is not below `5·uJ` (`WdRunJ.fxCap_fail`),
so the cap comparison is load-bearing. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdStgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCapJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
import ZK60Formal.JRunChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wM wLk wSc wDef scSx wM_ok wLk_ok wSc_ok wDef_ok lkE_u1J capM_J
  capSc_J capRel_J capIO_J capLk_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ (w16r2RelH w16r2RelH_dg jPk_dmax)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4 blockSlotXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4 (jcR4_hdeg jcH4_hdeg)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 hN_u1)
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

/-- **Block `k`'s eight windows.** -/
noncomputable def gRunJ : JBW8 → Wins Unit ι (ItF R Ks L) (QB L) Dig α
  | .m => wM U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL
  | .lk => wLk U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208
  | .sc => wSc U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5
  | .rel => wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 (w16r2RelH J.P spR spH) 80
  | .io => wDef U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 1
      (ioDS m h21 h22 aIn aOut bIn bOut) 1
  | .first => gT .first
  | .bind => gT .bind
  | .later => gT .later

variable (εT : JBW8 → ℝ≥0∞) (nT : JBW8 → ℕ)

/-- Block `k`'s caps. -/
noncomputable def εRunJ : JBW8 → ℝ≥0∞
  | .m => maskEps (K := K) J.P.nFunctionals pr.S
  | .lk => scEps 35422208
  | .sc => scEps 5
  | .rel => ((5 : ℕ) : ℝ≥0∞) * scEps 80
  | .io => ((1 : ℕ) : ℝ≥0∞) * scEps 1
  | .first => εT .first
  | .bind => εT .bind
  | .later => εT .later

/-- Block `k`'s heads bounds: `eI` items for the run-root kinds. -/
def nRunJ : JBW8 → ℕ
  | .first => nT .first
  | .bind => nT .bind
  | .later => nT .later
  | _ => eI

/-- **The roots**: the run-root kinds on `c`; the tower kinds where `gT` puts them. -/
theorem gRunJ_root (cT : ι) (hTf : (gT .first).root () = cT) (hTb : (gT .bind).root () = c)
    (hTl : (gT .later).root () = cT) :
    ∀ j, (gRunJ U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 spR spH m
      h21 h22 aIn aOut bIn bOut gT j).root () = if onT j then cT else c
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => rfl
  | .lk => rfl
  | .sc => rfl
  | .rel => rfl
  | .io => rfl

/-- `Sc`'s slot facts from the slot degree bound. -/
theorem scSx_deg (hdm : ∀ i, i < J.P.geom.slots.length → (slotShape J.P i).2.2 ≤ 5) :
    ∀ sl ∈ scSx pr kB domain hs hL jpos F4, sl.d < gP ∧ sl.d ≤ 5 := by
  intro sl hsl
  simp only [WdRunJ.scSx, blockSchedXR4, List.mem_map, List.mem_range] at hsl
  obtain ⟨i, hi, rfl⟩ := hsl
  have h := hdm i hi
  exact ⟨lt_of_le_of_lt h (by norm_num [gP]), h⟩

/-- `Rel`'s individual degrees from the certified degrees. -/
theorem relH_hdeg (hdgR : ∀ i, i < 4 → ∀ cu rt k h, k ∈ w16r2RelKs i → (spR i cu rt k h).dg ≤ 80)
    (hdgH : ∀ cu rt k h, k ∈ w16r2RelKs 0 → (spH cu rt k h).dg ≤ 80) :
    ∀ i < 5, ∀ k ∈ (w16r2RelH J.P spR spH i).ks, ∀ cu rt h,
      IndDegLE ((w16r2RelH J.P spR spH i).dg k) ((w16r2RelH J.P spR spH i).Φ cu rt k h) := by
  intro i hi
  by_cases h4 : i < 4
  · have e : w16r2RelH J.P spR spH i = w16r2DR J.P spR i := if_pos h4
    rw [e]
    exact jcR4_hdeg J.P spR hdgR i h4
  · have e : w16r2RelH J.P spR spH i = w16r2DH J.P spH (i - 4) := if_neg h4
    rw [e]
    exact jcH4_hdeg J.P spH hdgH (i - 4) (by omega)

include hbij in
/-- **Every window of block `k` is `WinOK`**: the run-root kinds at J's schedules, the tower kinds as given. -/
theorem gRunJ_ok (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o) (hkF : 0 < J.P.nFunctionals)
    (hjpos : jpos < pr.hdrLen) (hdm : ∀ i, i < J.P.geom.slots.length → (slotShape J.P i).2.2 ≤ 5)
    (hdgR : ∀ i, i < 4 → ∀ cu rt k h, k ∈ w16r2RelKs i → (spR i cu rt k h).dg ≤ 80)
    (hdgH : ∀ cu rt k h, k ∈ w16r2RelKs 0 → (spH cu rt k h).dg ≤ 80)
    (hTf : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .first) (εT .first) (nT .first) ())
    (hTb : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .bind) (εT .bind) (nT .bind) ())
    (hTl : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (gT .later) (εT .later) (nT .later) ()) :
    ∀ j, WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (gRunJ U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk jpos F4 spR spH m
        h21 h22 aIn aOut bIn bOut gT j)
      (εRunJ (K := K) pr εT j) (nRunJ eI nT j) ()
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => wM_ok U hbij R Ks h64 pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL st hinj hst hc hkF hoff
  | .lk => wLk_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL Alk T mlk 35422208 st hinj hst
      hc hoff (hN_u1 (K := K)) (lkE_u1J T)
  | .sc => wSc_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL jpos F4 5 st hinj hst hc hoff
      hjpos (scSx_deg pr kB domain hs hL jpos F4 hdm)
  | .rel => wDef_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 5 (w16r2RelH J.P spR spH) 80
      st hinj hst hc hoff (relH_hdeg spR spH hdgR hdgH)
      (fun i _ k _ => (w16r2RelH_dg J.P spR spH i k).le)
  | .io => wDef_ok U hbij R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hs hL 1
      (ioDS m h21 h22 aIn aOut bIn bOut) 1 st hinj hst hc hoff
      (fun _ _ k _ cu rt h => ioDefSchedJ_indDeg J.P m h21 h22 aIn aOut bIn bOut cu rt k h)
      (fun _ _ _ _ => le_rfl)

/-- **Every cap of block `k` is at most `εJ`** (`|K| = p²`, `34` functionals, `S = 23`; the tower caps as given). -/
theorem gRunJ_cap (hK : Fintype.card K = gP ^ 2) (hnF : J.P.nFunctionals = 34) (hS : pr.S = 23) (k : Fin blocks)
    (hTf : εT .first ≤ εJ (.inr (k, .first))) (hTb : εT .bind ≤ εJ (.inr (k, .bind)))
    (hTl : εT .later ≤ εJ (.inr (k, .later))) :
    ∀ j, εRunJ (K := K) pr εT j ≤ εJ (.inr (k, j))
  | .first => hTf
  | .bind => hTb
  | .later => hTl
  | .m => by
      show maskEps (K := K) J.P.nFunctionals pr.S ≤ εJ (.inr (k, .m))
      rw [hnF, hS]
      exact capM_J hK
  | .lk => capLk_J
  | .sc => capSc_J
  | .rel => capRel_J
  | .io => capIO_J

end Blk

/-! ## The slot degree bound at J -/

/-- **`hdm` at J's installed block parameters** (`WinCapJ.jPk_dmax`). -/
theorem hdm_jPk (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    ∀ i, i < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length →
      (slotShape (jPk tag ioIn ioOut checkOpening Rp k) i).2.2 ≤ 5 :=
  fun i hi => jPk_dmax tag ioIn ioOut checkOpening Rp k i hi

/-! ## Non-vacuity -/

section NonVac

/-- Census components for the tower kinds. -/
def fxTwB : JBW8 → Wins Unit Unit Unit Unit Unit Unit := fun _ => WdStgJ.wCen ()

theorem fxBlk_ok (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) :
    WinOK C S (fxTwB .first) 0 0 () ∧ WinOK C S (fxTwB .bind) 0 0 () ∧ WinOK C S (fxTwB .later) 0 0 () :=
  ⟨WdStgJ.wCen_ok C S (), WdStgJ.wCen_ok C S (), WdStgJ.wCen_ok C S ()⟩

/-- **Failure fixture**: the `Sc` cap comparison is load-bearing (`5·fibC·2^128 > 5·2^256`). -/
theorem fxBlk_fail : ¬ (5 * fibC * 2 ^ 128 ≤ 5 * 2 ^ 256) := WdRunJ.fxCap_fail

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit),
    WinOK C S (fxTwB .first) 0 0 () ∧ WinOK C S (fxTwB .bind) 0 0 () ∧ WinOK C S (fxTwB .later) 0 0 ()
  honestAccepts _ := ¬ (5 * fibC * 2 ^ 128 ≤ 5 * 2 ^ 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxBlk_ok, fxBlk_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdBlkJ
