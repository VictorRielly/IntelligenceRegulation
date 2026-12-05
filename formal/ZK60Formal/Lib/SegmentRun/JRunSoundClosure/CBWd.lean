/-
D102 step 7, J7 closure B (item 1 of session 6): **the window family `Wd` assembled from its kinds**, giving
`FinJ4.jrun_JH4`'s forest premises `hround`, `hstab`, `hcov`, `he`, `hℓ`, `hnV`, `hroot` window by window.

* `WinOK C Stp Wd εw nw w`: the five per-window facts `jrun_JH4` reads at window `w` (its round bound, stability,
  coverage, cap `εw`, heads of at most `nw` items). It is NOT a premise of any final statement: every closure-B kind
  derives it from its data-equation structure;
* the assembly: **`wd_round`**, **`wd_stab`**, **`wd_cov`**, **`wd_e`** (the `∀ w` premises from the per-window facts),
  **`wd_hℓ`** (`ℓ := sup nw`) and **`wd_hnV`** (`nV := Σ_w (nw w + 1)`) at the per-window listing `CBFor2.chsW`,
  **`hroot_of_st`** (roots from the start messages, `st` injective);
* the per-kind constructors: **`winOK_bRB`** (`CBBRB.IsBWinRB`: M, Lk, Sc; cap `εmax`, `eI` items), **`winOK_bURB`**
  (`CBBURB.IsBUWinRB`: Rel, IO; cap `n·εmax`, `eI` items), **`winOK_stLk`** / **`winOK_stSD`** (`WinStL.IsStLkWin` /
  `IsStSDWin` at the guarded operations `CBGrd.gOps … N ops`: caps `scEps emax` / `2·scEps emax`, `N` items),
  **`winOK_cen`** (`CBStg.IsCenWin`: cap `0`, no heads); the range facts for `CBFor2.hdis_of_ranges_top`:
  `rg_bRB`, `rg_bURB`, `rg_csIn`.
The first-rung, bind and later-rung windows' `WinOK` come from the tower / later lanes' plug-ins (`BindWin.bindW_*`,
`FirstCtSub.ctW_*` / `FirstCtStab.ctW_stab`, `LaterKWin.lK_*`); until then they are named inputs of the assembly.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinOK` is inhabited at `CBStg.fxCenWd` for every chain encoding and
step map (`fxOK_cen`, from `winOK_cen`); failure fixture `fxOK_fail`: a window with cap `1` is not `WinOK` at cap `0`
(the cap field is load-bearing). No new probability bound (the round bounds are the plug-ins').

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBGrd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBFor2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Circuit (gP GF)
open ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.ProtocolClassify (StgVw VwLoc stgDefsV stgLkSqV stgDefPos stgN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (csInB IsBWinRB bRB_round bRB_e bRB_stab bRB_cov)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB bURB_round bURB_e bURB_stab bURB_cov)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (IsCenWin cen_round cen_stab cen_cov cen_e)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin IsStSDWin stLkPlug_round stLkPlug_e stLkPlug_stab
  stLkPlug_cov stSDPlug_round stSDPlug_e stSDPlug_stab stSDPlug_cov)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps hh_gOps bRB_hh bURB_hh cen_hh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW chsW_hℓ chsW_fLen)
open scoped ENNReal
open Finset

/-! ## 1. The per-window facts and the assembly -/

section Gen

variable {W ι It Q D α : Type} [Fintype D] [Nonempty D]

/-- **The per-window facts `jrun_JH4` reads at window `w`** (round bound, stability, coverage, cap `εw`, heads of at
most `nw` items). -/
structure WinOK (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (εw : ℝ≥0∞) (nw : ℕ) (w : W) :
    Prop where
  round : ∀ P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
    ¬ Wd.St w P τ →
    (PMF.uniformOfFintype (Fin (Stp.wd it) → D)).toOuterMeasure
      {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it
  stab : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
    (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
      P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
        (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds))
  cov : ∀ o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
    Wd.inW w (pre.flatMap Stp.items)
  e : ∀ τ it, Wd.e w τ it ≤ εw
  hh : ∀ o, ((Wd.heads w o).flatMap Stp.items).length ≤ nw

variable (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (εw : W → ℝ≥0∞) (nw : W → ℕ)
  (hok : ∀ w, WinOK C Stp Wd (εw w) (nw w) w)
include hok

/-- **`hround` for the whole family.** -/
theorem wd_round : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
    ¬ Wd.St w P τ →
    (PMF.uniformOfFintype (Fin (Stp.wd it) → D)).toOuterMeasure
      {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it :=
  fun w => (hok w).round

/-- **`hstab` for the whole family.** -/
theorem wd_stab : ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
    (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
      P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List D),
        (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)) :=
  fun w => (hok w).stab

/-- **`hcov` for the whole family.** -/
theorem wd_cov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
    Wd.inW w (pre.flatMap Stp.items) :=
  fun w => (hok w).cov

/-- **`he` for the whole family** at the per-window caps `εw` (at J: `CBForest.capJ εS cap`). -/
theorem wd_e : ∀ w τ it, Wd.e w τ it ≤ εw w :=
  fun w => (hok w).e

variable [Fintype W]

/-- **`hℓ` at the per-window listing**, `ℓ := sup nw`. -/
theorem wd_hℓ : ∀ o, ∀ q ∈ chsW Wd o, (q.2.flatMap Stp.items).length ≤ (univ : Finset W).sup nw :=
  chsW_hℓ Wd Stp nw _ (fun w => Finset.le_sup (mem_univ w)) (fun w o => (hok w).hh o)

/-- **`hnV` at the per-window listing**, `nV := Σ_w (nw w + 1)`. -/
theorem wd_hnV : ∀ o, fLen Stp (chsW Wd o) ≤ ∑ w, (nw w + 1) :=
  chsW_fLen Wd Stp nw (fun w o => (hok w).hh o)

end Gen

/-- **`hroot` from the start messages**: each window's root has the start message of its assigned root, and the
start map is injective. -/
theorem hroot_of_st {W ι It Q D α Q' : Type} (Wd : Wins W ι It Q D α) (st : ι → Q') (hinj : Function.Injective st)
    (rt : W → ι) (hrt : ∀ w, st (Wd.root w) = st (rt w)) : ∀ w, Wd.root w = rt w :=
  fun w => hinj (hrt w)

/-! ## 2. The census window -/

section Cen

variable {W ι It Q D α : Type} [Fintype D] [Nonempty D]

/-- **The census window is `WinOK`** at every cap and heads bound. -/
theorem winOK_cen (C : ChainEncF ι It Q D) (Stp : Steps It) {Wd : Wins W ι It Q D α} {w : W} (εw : ℝ≥0∞) (nw : ℕ)
    (hw : IsCenWin Wd w) : WinOK C Stp Wd εw nw w where
  round := fun P τ _ _ _ hns => (cen_round hw P τ hns).elim
  stab := fun _ P P' τ _ _ _ _ _ _ => ⟨cen_stab hw P P' τ, fun _ _ => cen_stab hw P P' _⟩
  cov := fun o pre it post h _ => (cen_cov hw o pre it post h).elim
  e := fun τ it => (cen_e hw τ it).trans zero_le
  hh := fun o => (cen_hh Stp hw o).trans (Nat.zero_le _)

end Cen

/-! ## 3. The bounded run-rule block windows (M, Lk, Sc) and union windows (Rel, IO) -/

section Blk

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} {pr : JMProf J}
variable {kB : Option Dig} {hk : Ks kB} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ}
  {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH sI eI : ℕ}
variable {ι : Type} {st : ι → QB L} {domain : List UInt8} {hs : decodeLink (startMsg domain) = none}
  {hL : (startMsg domain).length ≤ L}
variable {W α : Type} {εmax : ℝ≥0∞} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **A bounded run-rule block window is `WinOK`** (cap `εmax`, at most `eI` items). -/
theorem winOK_bRB (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk}
    (hsk : ∀ P, (cs P).map CSub.sk = sk) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax) (hrel : ∀ P, ∀ c ∈ cs P, ∀ τ, ¬ c.rel τ)
    (hoff : off kB = o) (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a)
    (hstab0 : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = sI → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax eI w :=
  ⟨bRB_round hsk hR hε hrel hw, bRB_stab hoff hwin hstab0 hw, bRB_cov hw, bRB_e hw, bRB_hh hw⟩

/-- **A bounded run-rule union window is `WinOK`** (cap `n·εmax`, at most `eI` items). -/
theorem winOK_bURB (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk}
    (hsk : ∀ i < n, ∀ P, (cs i P).map CSub.sk = sk i)
    (hR : ∀ i < n, ∀ P, ∀ c ∈ cs i P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ i < n, ∀ P, ∀ c ∈ cs i P, c.ε ≤ εmax) (hrel : ∀ i < n, ∀ P, ∀ c ∈ cs i P, ∀ τ, ¬ c.rel τ)
    (hoff : off kB = o) (hwin : ∀ i < n, ∀ P, ∀ c ∈ cs i P, sI < c.a)
    (hstab0 : ∀ i < n, ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = sI → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs i P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs i P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd ((n : ℝ≥0∞) * εmax) eI w :=
  ⟨bURB_round hsk hR hε hrel hw, bURB_stab hoff hwin hstab0 hw, bURB_cov hw, bURB_e hw, bURB_hh hw⟩

/-- **The range fact at a bounded block window** for `CBFor2.hdis_of_ranges_top` (`lo ≤ sI`, `eI ≤ hi`). -/
theorem rg_bRB {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk}
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) (lo hi : ℕ)
    (hlo : lo ≤ sI) (hhi : eI ≤ hi) (its : List (ItF R Ks L)) (h : Wd.inW w its) :
    lo ≤ its.length ∧ its.length < hi := by
  rw [hw.inW_eq] at h
  exact ⟨hlo.trans h.1, lt_of_lt_of_le h.2 hhi⟩

/-- **The range fact at a bounded union window.** -/
theorem rg_bURB {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk}
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) (lo hi : ℕ)
    (hlo : lo ≤ sI) (hhi : eI ≤ hi) (its : List (ItF R Ks L)) (h : Wd.inW w its) :
    lo ≤ its.length ∧ its.length < hi := by
  rw [hw.inW_eq] at h
  exact ⟨hlo.trans h.1, lt_of_lt_of_le h.2 hhi⟩

end Blk

/-- **The range fact at an unbounded window** (`inW = csIn s0`: the stage windows, OUT-C the top segment). -/
theorem rg_csIn {W ι It Q D α : Type} {Wd : Wins W ι It Q D α} {w : W} (s0 lo : ℕ) (h : Wd.inW w = csIn s0)
    (hlo : lo ≤ s0) (its : List It) (hi : Wd.inW w its) : lo ≤ its.length := by
  rw [h] at hi
  exact hlo.trans hi

/-! ## 4. The stage windows at guarded operations -/

section Stg

variable {K : Type} [Field K] [Algebra GF K] {U : K} {R : List UInt8 → Bool} {Ks : Option Dig → Prop}
  [DecidablePred Ks] {L : ℕ}
variable {ι : Type} {st : ι → QB L} {kS : Option Dig} {hk : Ks kS} {domain : List UInt8}
  {hs : decodeLink (startMsg domain) = none} {hL : (startMsg domain).length ≤ L} {off : Option Dig → UInt64}
  {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
variable {W α β : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → β}
  {ops : β → List Op} {w : W} {s0 emax : ℕ}

/-- **A stage LogUp window at guarded operations is `WinOK`** (cap `scEps emax`, at most `N` items). -/
theorem winOK_stLk [Fintype K] [DecidableEq K] (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) {m hdrLen e : ℕ} {Λ : StgVw L → List (List UInt8 × K) → Prop}
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : (stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ).Rbr) (he : e ≤ emax)
    (hoff : off kS = o) (hΛ : VwLoc s0 Λ) (hws : s0 < hdrLen + 4) (N : ℕ)
    (hw : IsStLkWin U R Ks st kS hk domain hs hL off o Wf m hdrLen e Λ s0 emax Wd Ap f
      (gOps R Ks L off Wf hW hW64 kS hk N ops) w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd (WinSc.scEps emax) N w :=
  ⟨stLkPlug_round hbij hR he hw, stLkPlug_stab hoff hΛ hws hw, stLkPlug_cov hw, stLkPlug_e hw,
    hh_gOps kS hk N f ops hw.heads_eq⟩

/-- **A stage slots + define window at guarded operations is `WinOK`** (cap `2·scEps emax`, at most `N` items). -/
theorem winOK_stSD [Fintype K] [DecidableEq K] (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) {P0 : Block.BlockParams} {m hdrLen : ℕ} {hostOf : ℕ → List (ℕ × ℕ)}
    {Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K} {dg : ℕ → ℕ}
    {F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K}
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hR : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.Rbr)
    (he : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, sx.e ≤ emax)
    (hd : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP ∧ (Block.slotShape P0 k).2.2 ≤ emax)
    (hoff : off kS = o) (hΦ : ∀ k h, VwLoc s0 (fun v => Φ v k h)) (hF : ∀ k sn, VwLoc s0 (fun v => F v k sn))
    (hws : ∀ sx ∈ stgDefsV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg, s0 < sx.a)
    (hwk : ∀ k, k < P0.geom.slots.length → s0 < stgDefPos P0 m hdrLen k + (P0.draws k + 3)) (N : ℕ)
    (hw : IsStSDWin U R Ks st kS hk domain hs hL off o Wf P0 m hdrLen hostOf Φ dg F s0 emax Wd Ap f
      (gOps R Ks L off Wf hW hW64 kS hk N ops) w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd (((2 : ℕ) : ℝ≥0∞) * WinSc.scEps emax) N w :=
  ⟨stSDPlug_round hbij hR he hd hw, stSDPlug_stab hoff hΦ hF hws hwk hw, stSDPlug_cov hw, stSDPlug_e hw,
    hh_gOps kS hk N f ops hw.heads_eq⟩

end Stg

/-! ## Non-vacuity -/

section NonVac

/-- A census-shaped window with cap `1`. -/
def fxBadWd : Wins Unit Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := False
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 1

/-- **`WinOK` is inhabited**: the census fixture window, for every chain encoding and step map. -/
theorem fxOK_cen (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) : WinOK C S CBStg.fxCenWd 0 0 () :=
  winOK_cen C S 0 0 CBStg.fxCen_is

/-- **Failure fixture**: a window with cap `1` is not `WinOK` at cap `0`. -/
theorem fxOK_fail (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) : ¬ WinOK C S fxBadWd 0 0 () := by
  intro h
  have h1 : (1 : ℝ≥0∞) ≤ 0 := h.e [] ()
  exact absurd h1 (by norm_num)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit), WinOK C S CBStg.fxCenWd 0 0 ()
  honestAccepts _ := ∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit), ¬ WinOK C S fxBadWd 0 0 ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxOK_cen, fxOK_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd
