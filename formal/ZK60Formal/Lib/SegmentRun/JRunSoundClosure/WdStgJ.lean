/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 2: **the five stage windows (census,
IN-C LogUp, IN-C slots and define, OUT-C LogUp, OUT-C slots and define) as one-window families, their `WinOK`, and
their caps against `ConstJ.capS`** (units `uJ = 2^-128`).

* **`wCen`** (`CBStg.IsCenWin`: state always true, no range, no heads, cap `0`), `wCen_is`, `wCen_ok`;
* **`wStLk`**, **`wStSD`** (IN-C: `WinStL.IsStLkWin` / `IsStSDWin` by construction, `wStLk_is`, `wStSD_is`), and
  **`wStLk_ok`**, **`wStSD_ok`**: `WinOK` at the guarded operations `CBGrd.gOps … N ops` (`CBWd.winOK_stLk` /
  `winOK_stSD`), caps `scEps emax` / `2·scEps emax`, heads of at most `N` items;
* **`wOutLk`**, **`wOutSD`** (OUT-C: `CBOut.IsOutLkWin` / `IsOutSDWin` by construction, header parse `sH`, window start
  `sI`), **`wOutLk_ok`**, **`wOutSD_ok`** (`CBOut.winOK_outLk` / `winOK_outSd`);
* the transfers to `WdRunJ.wdOf`: `isStLkWin_wdOf`, `isStSDWin_wdOf`, `isOutLkWin_wdOf`, `isOutSDWin_wdOf` (so
  `CBStg`'s and `CBOut`'s covers apply at the assembled family);
* **the stage caps** against `ConstJ.capS`: `capInLk_J` (`scEps 2^19 ≤ (2^19 + 1)·uJ`), `capInSd_J`
  (`2·scEps 4 ≤ 9·uJ`: IN-C's define escape counts are at most `2` and its slot degrees at most `4`), `capOutLk_J`
  (`scEps 2^16 ≤ (2^16 + 1)·uJ`), `capOutSd_J` (`2·scEps 12 ≤ 25·uJ`: OUT-C's define counts at most `12`, slot degrees
  at most `5`). The slots-and-define windows take `emax` from their OWN schedules (`4`, `12`), not from the stage's
  LogUp count (`WinCapLS.stInC_he`'s `2^19` is the combined window's).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the census one-window family is `WinOK` at cap `0` (`wCen_ok`) and its
transfer to the assembled family (`fxCen_wd`); failure fixture `fxStCap_fail`: `2·scEps 4 ≤ 8·uJ` does not follow from
the unit comparison (`8·fibC·2^128 > 8·2^256`), so the cap `9` is the least integer this argument gives. No new
probability bound (the round bounds are `WinStL`'s and `CBOut`'s).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBOut
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw VwLoc stgDefsV stgLkSqV stgDefPos stgN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (stCs stCsSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin IsStSDWin lkSx sdSx sdSc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (IsCenWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOut (IsOutLkWin IsOutSDWin headsOut winOK_outLk winOK_outSd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_stLk winOK_stSD winOK_cen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wdOf uJ_frac scEps_le_uJ natCast_mul_scEps')
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open scoped ENNReal

/-! ## 1. The census window -/

section Cen

variable {ι It Q D α : Type}

/-- **The census window at root `c`**: state always true, no range, no heads, cap `0`. -/
def wCen (c : ι) : Wins Unit ι It Q D α where
  root _ := c
  inW _ _ := False
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 0

theorem wCen_is (c : ι) : IsCenWin (wCen (It := It) (Q := Q) (D := D) (α := α) c) () :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The census window is `WinOK`** at cap `0`, no heads. -/
theorem wCen_ok [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (c : ι) :
    WinOK C Stp (wCen (α := α) c) 0 0 () :=
  winOK_cen C Stp 0 0 (wCen_is c)

end Cen

/-! ## 2. The stage windows -/

section Stg

variable {K : Type} [Field K] [Algebra GF K] (U : K) (R : List UInt8 → Bool) (Ks : Option Dig → Prop)
  [DecidablePred Ks] {L : ℕ}
variable (kS : Option Dig) (hk : Ks kS) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {ι α β : Type} (c : ι) (Ap : OC (QB L) Dig α) (f : α → β) (ops : β → List Op)

/-! ### IN-C -/

/-- **IN-C's LogUp window** at root `c` (`WinStL.IsStLkWin`'s data). -/
noncomputable def wStLk (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (s0 emax : ℕ) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := gSt (RlF R Ks L kS) s0 (fun x => Wf (x + o))
    (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o)
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := csE (fun x => Wf (x + o)) (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) []) (scEps emax)
    (toTF R Ks L off o)

theorem wStLk_is (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (s0 emax : ℕ) (st : ι → QB L)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax
      (wStLk U R Ks kS hk domain hs hL off o Wf c Ap f ops m hdrLen e Λ s0 emax) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **IN-C's LogUp window is `WinOK`** at the guarded operations (cap `scEps emax`, at most `N` items). -/
theorem wStLk_ok [Fintype K] [DecidableEq K] (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (s0 emax N : ℕ) (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : (stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).Rbr) (he : e ≤ emax)
    (hoff : off kS = o) (hΛ : VwLoc s0 Λ) (hws : s0 < hdrLen + 4) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wStLk U R Ks kS hk domain hs hL off o Wf c Ap f (gOps R Ks L off Wf hW hW64 kS hk N ops) m hdrLen e Λ s0 emax)
      (scEps emax) N () :=
  winOK_stLk hinj hst hbij hR he hoff hΛ hws N
    (wStLk_is U R Ks kS hk domain hs hL off o Wf c Ap f _ m hdrLen e Λ s0 emax st hc)

/-- **IN-C's slots and define window** at root `c` (`WinStL.IsStSDWin`'s data). -/
noncomputable def wStSD (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (s0 emax : ℕ) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn s0
  St _ := fun P τ => ∃ i < 2, gSt (RlF R Ks L kS) s0 (fun x => Wf (x + o))
    (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind (fun a => OC.ret (f a)))) (toTF R Ks L off o) P τ
  s _ := s0
  heads _ := fun a => liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps (ops (f a))))
  e _ := fun τ it => ∑ i ∈ Finset.range 2, csE (fun x => Wf (x + o))
    (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
    (scEps emax) (toTF R Ks L off o) τ it

theorem wStSD_is (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (s0 emax : ℕ) (st : ι → QB L)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax
      (wStSD U R Ks kS hk domain hs hL off o Wf c Ap f ops P0 m hdrLen hostOf Φ dg F s0 emax) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **IN-C's slots and define window is `WinOK`** at the guarded operations (cap `2·scEps emax`, at most `N`
items). -/
theorem wStSD_ok [Fintype K] [DecidableEq K] (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (s0 emax N : ℕ) (st : ι → QB L)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.Rbr)
    (he : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.e ≤ emax)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h)) (hF : ∀ k sn, VwLoc s0 (fun v => F v k sn))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3)) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wStSD U R Ks kS hk domain hs hL off o Wf c Ap f (gOps R Ks L off Wf hW hW64 kS hk N ops) P0 m hdrLen hostOf Φ
        dg F s0 emax)
      (((2 : ℕ) : ℝ≥0∞) * scEps emax) N () :=
  winOK_stSD hinj hst hbij hR he hd hoff hΦ hF hws hwk N
    (wStSD_is U R Ks kS hk domain hs hL off o Wf c Ap f _ P0 m hdrLen hostOf Φ dg F s0 emax st hc)

/-! ### OUT-C -/

/-- **OUT-C's LogUp window** at root `c` (`CBOut.IsOutLkWin`'s data: header parse `sH`, window start `sI`). -/
noncomputable def wOutLk (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI N emax : ℕ) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn sI
  St _ := gSt (RlF R Ks L kS) sI (fun x => Wf (x + o))
    (stCs U (lkSx kS domain hs hL m hdrLen e Λ) [] (Ap.bind fun a => OC.ret (f a))) (toTF R Ks L off o)
  s _ := sH
  heads _ := fun a => headsOut R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))
  e _ := csE (fun x => Wf (x + o)) (stCsSk U (lkSx kS domain hs hL m hdrLen e Λ) []) (scEps emax)
    (toTF R Ks L off o)

theorem wOutLk_is (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) (sH sI N emax : ℕ)
    (st : ι → QB L) (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsOutLkWin U R Ks st kS hk domain hs hL off o Wf hW hW64 m hdrLen e Λ sH sI N emax
      (wOutLk U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops m hdrLen e Λ sH sI N emax) Ap f ops () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **OUT-C's LogUp window is `WinOK`** (cap `scEps emax`, at most `N` items). -/
theorem wOutLk_ok [Fintype K] [DecidableEq K] (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop)
    (sH sI N emax : ℕ) (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : (stgLkSqV (K := K) m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).Rbr) (he : e ≤ emax)
    (hoff : off kS = o) (hΛ : VwLoc sI Λ) (hws : sI < hdrLen + 4) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wOutLk U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops m hdrLen e Λ sH sI N emax) (scEps emax) N () :=
  winOK_outLk U R Ks st kS hk domain hs hL off o Wf hW hW64 hinj hst hbij hR he hoff hΛ hws
    (wOutLk_is U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops m hdrLen e Λ sH sI N emax st hc)

/-- **OUT-C's slots and define window** at root `c` (`CBOut.IsOutSDWin`'s data). -/
noncomputable def wOutSD (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (sH sI N emax : ℕ) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn sI
  St _ := fun P τ => ∃ i < 2, gSt (RlF R Ks L kS) sI (fun x => Wf (x + o))
    (stCs U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i)
      (Ap.bind fun a => OC.ret (f a))) (toTF R Ks L off o) P τ
  s _ := sH
  heads _ := fun a => headsOut R Ks L off o Wf hW hW64 kS hk sH sI N (ops (f a))
  e _ := fun τ it => ∑ i ∈ Finset.range 2, csE (fun x => Wf (x + o))
    (stCsSk U (sdSx kS domain hs hL P0 m hdrLen Φ dg i) (sdSc kS domain hs hL P0 m hdrLen hostOf F i))
    (scEps emax) (toTF R Ks L off o) τ it

theorem wOutSD_is (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (sH sI N emax : ℕ) (st : ι → QB L)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) :
    IsOutSDWin U R Ks st kS hk domain hs hL off o Wf hW hW64 P0 m hdrLen hostOf Φ dg F sH sI N emax
      (wOutSD U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops P0 m hdrLen hostOf Φ dg F sH sI N emax) Ap f ops
      () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **OUT-C's slots and define window is `WinOK`** (cap `2·scEps emax`, at most `N` items). -/
theorem wOutSD_ok [Fintype K] [DecidableEq K] (P0 : Block.BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (sH sI N emax : ℕ) (st : ι → QB L)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (kS, ⟨startMsg domain, hL⟩)) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.Rbr)
    (he : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.e ≤ emax)
    (hd : ∀ k < P0.geom.slots.length, (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hoff : off kS = o) (hΦ : ∀ k h, VwLoc sI (fun v => Φ v k h)) (hF : ∀ k sn, VwLoc sI (fun v => F v k sn))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sI < sx.a)
    (hwk : ∀ k < P0.geom.slots.length, sI < stgDefPos P0 m hdrLen k + (P0.draws k + 3)) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wOutSD U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops P0 m hdrLen hostOf Φ dg F sH sI N emax)
      (2 * scEps emax) N () :=
  winOK_outSd U R Ks st kS hk domain hs hL off o Wf hW hW64 hinj hst hbij hR he hd hoff hΦ hF hws hwk
    (wOutSD_is U R Ks kS hk domain hs hL off o Wf hW hW64 c Ap f ops P0 m hdrLen hostOf Φ dg F sH sI N emax st hc)

end Stg

/-! ## 3. Transfers to the assembled family -/

section Tr

variable {K : Type} [Field K] [Algebra GF K] {U : K} {R : List UInt8 → Bool} {Ks : Option Dig → Prop}
  [DecidablePred Ks] {L : ℕ}
variable {kS : Option Dig} {hk : Ks kS} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ}
  {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
variable {ι W α β : Type} {st : ι → QB L} {Ap : OC (QB L) Dig α} {f : α → β} {ops : β → List Op}
variable {P0 : Block.BlockParams} {m hdrLen e : ℕ} {Λ : StgVw L → List (List UInt8 × K) → Prop}
  {hostOf : ℕ → List (ℕ × ℕ)} {Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K}
  {dg : ℕ → ℕ} {F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K} {s0 sH sI N emax : ℕ}

theorem isStLkWin_wdOf (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax (g w) Ap f ops ()) :
    IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax (wdOf g) Ap f ops w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

theorem isStSDWin_wdOf (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax (g w) Ap f ops ()) :
    IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax (wdOf g) Ap f ops w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

theorem isOutLkWin_wdOf (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsOutLkWin U R Ks st kS hk domain hs hL off o Wf hW hW64 m hdrLen e Λ sH sI N emax (g w) Ap f ops ()) :
    IsOutLkWin U R Ks st kS hk domain hs hL off o Wf hW hW64 m hdrLen e Λ sH sI N emax (wdOf g) Ap f ops w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

theorem isOutSDWin_wdOf (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (h : IsOutSDWin U R Ks st kS hk domain hs hL off o Wf hW hW64 P0 m hdrLen hostOf Φ dg F sH sI N emax (g w) Ap f
      ops ()) :
    IsOutSDWin U R Ks st kS hk domain hs hL off o Wf hW hW64 P0 m hdrLen hostOf Φ dg F sH sI N emax (wdOf g) Ap f
      ops w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

end Tr

/-! ## 4. The stage caps against `ConstJ.capS` -/

section Caps

/-- **IN-C LogUp's cap**: `scEps 2^19 ≤ (2^19 + 1)·uJ` (`capS .inLk`). -/
theorem capInLk_J : scEps (2 ^ 19) ≤ ((2 ^ 19 + 1 : ℕ) : ℝ≥0∞) * uJ :=
  scEps_le_uJ (by norm_num [fibC, gP])

/-- **IN-C slots and define's cap** (escape counts at most `4`): `2·scEps 4 ≤ 9·uJ` (`capS .inSd`). -/
theorem capInSd_J : ((2 : ℕ) : ℝ≥0∞) * scEps 4 ≤ ((9 : ℕ) : ℝ≥0∞) * uJ := by
  rw [natCast_mul_scEps']
  exact scEps_le_uJ (by norm_num [fibC, gP])

/-- **OUT-C LogUp's cap**: `scEps 2^16 ≤ (2^16 + 1)·uJ` (`capS .outLk`). -/
theorem capOutLk_J : scEps (2 ^ 16) ≤ ((2 ^ 16 + 1 : ℕ) : ℝ≥0∞) * uJ :=
  scEps_le_uJ (by norm_num [fibC, gP])

/-- **OUT-C slots and define's cap** (escape counts at most `12`): `2·scEps 12 ≤ 25·uJ` (`capS .outSd`). -/
theorem capOutSd_J : 2 * scEps 12 ≤ ((25 : ℕ) : ℝ≥0∞) * uJ := by
  rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num, natCast_mul_scEps']
  exact scEps_le_uJ (by norm_num [fibC, gP])

end Caps

/-! ## Non-vacuity -/

section NonVac

/-- **The census family transfers to the assembled family.** -/
theorem fxCen_wd (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) :
    WinOK C S (wdOf (fun _ : Unit => wCen (α := Unit) ())) 0 0 () :=
  WdRunJ.winOK_wdOf C S _ () (wCen_ok C S ())

/-- **Failure fixture**: `8·fibC·2^128 > 8·2^256`, so the cap `9` of IN-C's slots and define window is not `8`. -/
theorem fxStCap_fail : ¬ (8 * fibC * 2 ^ 128 ≤ 8 * 2 ^ 256) := by
  norm_num [fibC, gP]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit),
    WinOK C S (wdOf (fun _ : Unit => wCen (α := Unit) ())) 0 0 ()
  honestAccepts _ := ¬ (8 * fibC * 2 ^ 128 ≤ 8 * 2 ^ 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxCen_wd, fxStCap_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ
