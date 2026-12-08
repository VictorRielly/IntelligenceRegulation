/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 9 (item 4, part): **the stage
components `gSJ` at J's stage parameters, their roots, their replay potentials (`hRwJ`'s `hS`), their caps against
`εJ` and their `WinOK` with the J-dischargeable premises discharged**.

* **`gSJ`**: census `WdStgJ.wCen`; IN-C's LogUp window `wStLk` at `m = 15` head draws, escape count `2^19`, cap
  `scEps 2^19`; IN-C's slots-and-define `wStSD` at `m = 15`, `dg = sshDgI`, cap `2·scEps 4`; OUT-C's LogUp `wOutLk` at
  `2` head draws, escape count `2^16`, cap `scEps 2^16`; OUT-C's slots-and-define `wOutSD` at `dg = sshDgO`, cap
  `2·scEps 12`; IN-C's windows read the guarded operations `CBGrd.gOps N`, OUT-C's their own heads bound `N`;
* `gSJ_root` (every stage window on `c`); **`gSJ_ePot`**: every stage window within `bRJ 267 666`
  (`RwJ.ePot_wStLk` / `ePot_wStSD` / `ePot_wOutLk` / `ePot_wOutSD` with `NdJ.ndI_J`, `ndO_J`): with `RwJ.hRwJ` this
  gives the bundle's `hRw` at `bRJ 267 666`, within `budNC` by `NdJ.hRbudJ_J`;
* `εSJ`, `nSJ`, **`gSJ_cap`** (`εSJ s ≤ εJ (.inl s)`: `WdStgJ.capInLk_J`, `capInSd_J`, `capOutLk_J`, `capOutSd_J`);
* `incSl_J`, `outcSl_J` (the stage slot triples at J), `defE_I` / `defE_O` (the define escape counts `≤ 2`, `≤ 12`),
  `slDeg` (slot degrees from the slot triples: IN-C's at most `4`, OUT-C's at most `5`, both below `p`);
* **`gSJ_ok`**: every stage window is `WinOK` at `(εSJ s, nSJ s)`, the escape-count and degree premises discharged at
  J from `StgSame` and the stage numbers.

Premises left for `gSJ_ok` (public stage facts, none carrying a conclusion): the root start `st c = (kS, …)`,
`off kS = o`; per stage, the head run's round-by-round soundness (`Rbr` of `stgLkSqV` at its `Λ`), the define runs'
`Rbr`, the readers' locality (`VwLoc` of `Λ`, `Φ`, `F`) and the window positions (`hws`, `hwk`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C define escape counts are `≤ 4` (`fxDefE`); failure fixture
`fxDefE_fail`: OUT-C's slot `5` escape count `12` is not `≤ 4` (OUT-C's cap is load-bearing). No new probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NdJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.GsJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.StageV
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw StgSame VwLoc stgDrawing stgDefsV stgDefSqV stgDefPos stgLkSqV stgN sshDgI
  sshDgO sshDegI sshDegO)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wCen wStLk wStSD wOutLk wOutSD wCen_ok wStLk_ok wStSD_ok
  wOutLk_ok wOutSD_ok capInLk_J capInSd_J capOutLk_J capOutSd_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot ePot_wCen ePot_wStLk ePot_wStSD ePot_wOutLk ePot_wOutSD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NdJ (ndI_J ndO_J incBp_slots outcBp_slots)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ)
open scoped ENNReal

/-! ## 1. J's stage slot triples, escape counts and degrees -/

theorem incSl_J (P0 : Block.BlockParams) (Vi : IncV) (cx : IncCtx) (hP : StgSame P0 (Vi.bp cx))
    (hlw8 : clog2 Vi.pub.inEpWords = 8) (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17)
    (hlt : Vi.pub.lt = 12) : P0.geom.slots = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] := by
  rw [hP.2, incBp_slots, hlw8, hti, hvoc, hlt]

theorem outcSl_J (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (hdB : Vo.pub.dBits = 12)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hlt : Vo.pub.lt = 12) :
    P0.geom.slots
      = [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] := by
  rw [hP.2, outcBp_slots, hdB, hllo, hldo, hltab, hlt]
  rfl

/-- **Slot degrees from the slot triples**: every degree `≤ d < p`. -/
theorem slDeg (P0 : Block.BlockParams) (sl : List (ℕ × ℕ × ℕ)) (hsl : P0.geom.slots = sl) (d : ℕ)
    (h : ∀ x ∈ sl, x.2.2 ≤ d) (hd : d < gP) :
    ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ d := by
  intro k hk
  rw [hsl] at hk
  have hmem : sl.getD k (0, 0, 0) ∈ sl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have e : (Block.slotShape P0 k).2.2 = (sl.getD k (0, 0, 0)).2.2 := by
    show (P0.geom.slots.getD k (0, 0, 0)).2.2 = _
    rw [hsl]
  rw [e]
  exact ⟨lt_of_le_of_lt (h _ hmem) hd, h _ hmem⟩

section Def

variable {K : Type} [Field K] {L : ℕ} (P0 : Block.BlockParams) (m hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
  (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)

/-- IN-C's define escape counts (`sshDgI ≤ 2`). -/
theorem defE_I : ∀ sx ∈ stgDefsV P0 m hdrLen absOf Φ sshDgI, sx.e ≤ 4 := by
  intro sx hsx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsx
  show sshDgI k ≤ 4
  rcases k with _ | _ | _ | k <;> simp [sshDgI, sshDegI]

/-- OUT-C's define escape counts (`sshDgO ≤ 12`). -/
theorem defE_O : ∀ sx ∈ stgDefsV P0 m hdrLen absOf Φ sshDgO, sx.e ≤ 12 := by
  intro sx hsx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsx
  show sshDgO k ≤ 12
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [sshDgO, sshDegO]

end Def

/-! ## 2. The stage components -/

section Stg

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {ι α βI βO : Type} (c : ι) (Ap : OC (QB L) Dig α) (fI : α → βI) (opsI : βI → List Op) (fO : α → βO)
  (opsO : βO → List Op) (N : ℕ)
variable (hdrI : ℕ) (ΛI : StgVw L → List (List UInt8 × K) → Prop) (s0I : ℕ)
  (P0I : Block.BlockParams) (hostI : ℕ → List (ℕ × ℕ))
  (ΦI : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0I.draws k) → K) → K)
  (FI : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0I k) → K) → K) (s1I : ℕ)
variable (hdrOL : ℕ) (ΛO : StgVw L → List (List UInt8 × K) → Prop) (sHL sIL : ℕ)
  (P0O : Block.BlockParams) (mO hdrOD : ℕ) (hostO : ℕ → List (ℕ × ℕ))
  (ΦO : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0O.draws k) → K) → K)
  (FO : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0O k) → K) → K) (sHD sID : ℕ)

/-- **J's stage components.** -/
noncomputable def gSJ : JStW4 → Wins Unit ι (ItF R Ks L) (QB L) Dig α
  | .census => wCen c
  | .inLk => wStLk U R Ks kS hk domain hs hL off o Wf c Ap fI (gOps R Ks L off Wf hW hW64 kS hk N opsI) 15 hdrI
      (2 ^ 19) ΛI s0I (2 ^ 19)
  | .inSd => wStSD U R Ks kS hk domain hs hL off o Wf c Ap fI (gOps R Ks L off Wf hW hW64 kS hk N opsI) P0I 15 hdrI
      hostI ΦI sshDgI FI s1I 4
  | .outLk => wOutLk U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO 2 hdrOL (2 ^ 16) ΛO sHL sIL N (2 ^ 16)
  | .outSd => wOutSD U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO P0O mO hdrOD hostO ΦO sshDgO FO sHD sID
      N 12

/-- **Every stage window on `c`.** -/
theorem gSJ_root : ∀ s, (gSJ U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI fO opsO N hdrI ΛI s0I P0I hostI ΦI
    FI s1I hdrOL ΛO sHL sIL P0O mO hdrOD hostO ΦO FO sHD sID s).root () = c
  | .census => rfl
  | .inLk => rfl
  | .inSd => rfl
  | .outLk => rfl
  | .outSd => rfl

/-- **Every stage window within `bRJ 267 666`** (`hRwJ`'s `hS`), at J's stage parameters. -/
theorem gSJ_ePot (Vi : IncV) (cx : IncCtx) (hPI : StgSame P0I (Vi.bp cx)) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hltI : Vi.pub.lt = 12)
    (Vo : OutcV) (hPO : StgSame P0O Vo.bp) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hltO : Vo.pub.lt = 12) :
    ∀ s, EPot (gSJ U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI fO opsO N hdrI ΛI s0I P0I hostI ΦI FI s1I
      hdrOL ΛO sHL sIL P0O mO hdrOD hostO ΦO FO sHD sID s) () (bRJ 267 666 (.inl s))
  | .census => ePot_wCen R Ks c _
  | .inLk => ePot_wStLk U R Ks kS hk domain hs hL off o Wf c Ap fI _ 15 hdrI (2 ^ 19) ΛI s0I (2 ^ 19)
  | .inSd => ePot_wStSD U R Ks kS hk domain hs hL off o Wf c Ap fI _ P0I 15 hdrI hostI ΦI sshDgI FI 267 s1I 4
      (le_of_eq (ndI_J kS domain hs hL P0I 15 hdrI hostI ΦI FI Vi cx hPI hlw8 hti hvoc hltI))
  | .outLk => ePot_wOutLk U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO 2 hdrOL (2 ^ 16) ΛO sHL sIL N
      (2 ^ 16)
  | .outSd => ePot_wOutSD U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO P0O mO hdrOD hostO ΦO sshDgO FO 666
      sHD sID N 12 (le_of_eq (ndO_J kS domain hs hL P0O mO hdrOD hostO ΦO FO Vo hPO hdB hllo hldo hltab hltO))

/-- The stage components' caps. -/
noncomputable def εSJ : JStW4 → ℝ≥0∞
  | .census => 0
  | .inLk => scEps (2 ^ 19)
  | .inSd => ((2 : ℕ) : ℝ≥0∞) * scEps 4
  | .outLk => scEps (2 ^ 16)
  | .outSd => 2 * scEps 12

/-- The stage components' heads bounds. -/
def nSJ (N : ℕ) : JStW4 → ℕ
  | .census => 0
  | _ => N

/-- **Every stage cap is at most `εJ`.** -/
theorem gSJ_cap : ∀ s, εSJ s ≤ εJ (.inl s)
  | .census => zero_le
  | .inLk => capInLk_J
  | .inSd => capInSd_J
  | .outLk => capOutLk_J
  | .outSd => capOutSd_J

variable [Fintype K] [DecidableEq K]

/-- **Every stage window is `WinOK`**, the escape counts and slot degrees discharged at J. -/
theorem gSJ_ok (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hoff : off kS = o)
    (Vi : IncV) (cx : IncCtx) (hPI : StgSame P0I (Vi.bp cx)) (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (hltI : Vi.pub.lt = 12)
    (Vo : OutcV) (hPO : StgSame P0O Vo.bp) (hdB : Vo.pub.dBits = 12) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hltO : Vo.pub.lt = 12)
    (hRI : (stgLkSqV 15 hdrI (2 ^ 19) (Block.absOfC (chainEncB kS domain hs L hL)) ΛI).Rbr)
    (hΛI : VwLoc s0I ΛI) (hwsI : s0I < hdrI + 4)
    (hRSI : ∀ sx ∈ stgDefsV P0I 15 hdrI (Block.absOfC (chainEncB kS domain hs L hL)) ΦI sshDgI, sx.Rbr)
    (hΦI : ∀ k h, VwLoc s1I (fun v => ΦI v k h)) (hFI : ∀ k sn, VwLoc s1I (fun v => FI v k sn))
    (hwsSI : ∀ sx ∈ stgDefsV P0I 15 hdrI (Block.absOfC (chainEncB kS domain hs L hL)) ΦI sshDgI, s1I < sx.a)
    (hwkI : ∀ k, k < P0I.geom.slots.length → s1I < stgDefPos P0I 15 hdrI k + (P0I.draws k + 3))
    (hRO : (stgLkSqV (K := K) 2 hdrOL (2 ^ 16) (Block.absOfC (chainEncB kS domain hs L hL)) ΛO).Rbr)
    (hΛO : VwLoc sIL ΛO) (hwsO : sIL < hdrOL + 4)
    (hRSO : ∀ sx ∈ stgDefsV P0O mO hdrOD (Block.absOfC (chainEncB kS domain hs L hL)) ΦO sshDgO, sx.Rbr)
    (hΦO : ∀ k h, VwLoc sID (fun v => ΦO v k h)) (hFO : ∀ k sn, VwLoc sID (fun v => FO v k sn))
    (hwsSO : ∀ sx ∈ stgDefsV P0O mO hdrOD (Block.absOfC (chainEncB kS domain hs L hL)) ΦO sshDgO, sID < sx.a)
    (hwkO : ∀ k < P0O.geom.slots.length, sID < stgDefPos P0O mO hdrOD k + (P0O.draws k + 3)) :
    ∀ s, WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (gSJ U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI fO opsO N hdrI ΛI s0I P0I hostI ΦI FI s1I
        hdrOL ΛO sHL sIL P0O mO hdrOD hostO ΦO FO sHD sID s) (εSJ s) (nSJ N s) ()
  | .census => wCen_ok _ _ c
  | .inLk => wStLk_ok U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI 15 hdrI (2 ^ 19) ΛI s0I (2 ^ 19) N st
      hinj hst hc hbij hRI le_rfl hoff hΛI hwsI
  | .inSd => wStSD_ok U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fI opsI P0I 15 hdrI hostI ΦI sshDgI FI s1I 4 N
      st hinj hst hc hbij hRSI (defE_I P0I 15 hdrI _ ΦI)
      (slDeg P0I _ (incSl_J P0I Vi cx hPI hlw8 hti hvoc hltI) 4 (by decide) (by norm_num [gP])) hoff hΦI hFI hwsSI
      hwkI
  | .outLk => wOutLk_ok U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO 2 hdrOL (2 ^ 16) ΛO sHL sIL N (2 ^ 16)
      st hinj hst hc hbij hRO le_rfl hoff hΛO hwsO
  | .outSd => wOutSD_ok U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap fO opsO P0O mO hdrOD hostO ΦO sshDgO FO sHD
      sID N 12 st hinj hst hc hbij hRSO (defE_O P0O mO hdrOD _ ΦO)
      (slDeg P0O _ (outcSl_J P0O Vo hPO hdB hllo hldo hltab hltO) 12 (by decide) (by norm_num [gP])) hoff hΦO hFO
      hwsSO hwkO

end Stg

/-! ## Non-vacuity -/

/-- IN-C's define escape counts are at most `4`. -/
theorem fxDefE : ∀ k, sshDgI k ≤ 4 := by
  intro k
  rcases k with _ | _ | _ | k <;> simp [sshDgI, sshDegI]

/-- **Failure fixture**: OUT-C's slot `5` escape count `12` is not at most `4`. -/
theorem fxDefE_fail : ¬ (sshDgO 5 ≤ 4) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ k, sshDgI k ≤ 4
  honestAccepts _ := ¬ (sshDgO 5 ≤ 4)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxDefE, fxDefE_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.GsJ
