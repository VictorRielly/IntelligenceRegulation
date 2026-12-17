/-
D108, J7 instance (the coordinator's ruling on option (a) of the shared-run-root finding): **the ranged block predicate
on the shared tower root `c_T`**, the replacement of `RunFSLog.ctInW … (cr k)` with injective block roots `cr`.

J's run is ONE transcript (`VSingF.vOCJsF`: one start), so every block's tower chain traces back (plan, then anchor,
then run state) to the SAME run root `cR`; `RunFSLog.parRoot` is `some cR` for every block, and `ctInW … (cr k)` with
injective `cr` fails for all blocks but one. The blocks are told apart by WHERE the traced run chain ends instead: block
`k`'s bind lies in block `k`'s span `[lo k, hi k)` of the run chain.

* `parRootR` (`parRoot` returning the traced run chain's root AND its length), `parRootR_fst` (its root is
  `parRoot`'s);
* **`ctInWR C toT iP iA f lbl cR lo hi k`**: position `0` of `τ` absorbs a parent digest whose traced run chain has
  root `cR` and length in `[lo k, hi k)`;
* `inRg_disj` (ordered spans, `hi k₁ ≤ lo k₂` for `k₁ < k₂`, are pairwise disjoint), **`ctInWR_disj`** (at most one
  block matches at any `(P, τ)`), **`ctInWR_wdCT_disj`** (the form `FinJ4F.jrun_JH4F`'s `hdisj` reads);
* **`ctInWR_cov`**: `RunFSLog.ctInW_cov`'s coverage, at the run root `cR`, with the run chain's length in block `k`'s
  span (`hn`) as the one added premise: off `guessTgtJ` hits and collisions the trace-back finds exactly `τr`.

No premise carries a conclusion: `hrg` is an ordering of public spans, `hn` the position of block `k`'s bind in the
run chain.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the spans `[10k, 10k + 10)` are ordered and position `15` lies in block
`1`'s span only (`fxRg_in`); failure fixture `fxRg_overlap`: with overlapping spans (`[0, 20)` and `[10, 30)`) position
`15` lies in two blocks' spans, so the ordering premise is load-bearing. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RunFSLog
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.CtInWR

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR trRd ctMsg ctMsg_some)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ chains_in_cut noColl_sub)
open ZK60.Lib.SegmentRun.JTowerSound.RunFSLog (parRoot cutAt_prefix_of_mem)

/-! ## 1. The traced run chain's root and length -/

section Def

variable {L : ℕ} {ι It : Type}

/-- **The run chain behind a parent digest, with its length**: `RunFSLog.parRoot`, returning the traced run chain's
root and its number of steps. -/
def parRootR (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (P : List (QB L × Dig)) (r : Dig) :
    Option (ι × ℕ) :=
  (trRd C toT P f r).bind fun Lp => (absAtR Lp iP).bind fun a =>
    (trRd C toT P f a).bind fun La => (absAtR La iA).bind fun b =>
      (C.traceBackF P f b).map (fun x => (x.1, x.2.length))

/-- Its root is `parRoot`'s. -/
theorem parRootR_fst (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (P : List (QB L × Dig))
    (r : Dig) : (parRootR C toT iP iA f P r).map Prod.fst = parRoot C toT iP iA f P r := by
  unfold parRootR parRoot
  rcases trRd C toT P f r with _ | Lp
  · rfl
  simp only [Option.bind_some]
  rcases absAtR Lp iP with _ | a
  · rfl
  simp only [Option.bind_some]
  rcases trRd C toT P f a with _ | La
  · rfl
  simp only [Option.bind_some]
  rcases absAtR La iA with _ | b
  · rfl
  simp only [Option.bind_some]
  rcases C.traceBackF P f b with _ | x
  · rfl
  rfl

/-- **The ranged block predicate**: position `0` of `τ` absorbs, under `lbl`, a parent digest whose traced run chain
has root `cR` and a length in block `k`'s span `[lo k, hi k)`. -/
def ctInWR (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (lbl : List UInt8) (cR : ι)
    (lo hi : ℕ → ℕ) (k : ℕ) (P : List (QB L × Dig)) (τ : List (It × Dig)) : Prop :=
  ∃ m r n, ctMsg lbl (τ.map (toTE toT)) = some m ∧ digOf? m = some r ∧ parRootR C toT iP iA f P r = some (cR, n)
    ∧ lo k ≤ n ∧ n < hi k

end Def

/-! ## 2. Disjointness -/

/-- **Ordered spans are pairwise disjoint.** -/
theorem inRg_disj (lo hi : ℕ → ℕ) (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) {k₁ k₂ n : ℕ}
    (h₁ : lo k₁ ≤ n ∧ n < hi k₁) (h₂ : lo k₂ ≤ n ∧ n < hi k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · have := hrg _ _ h
    omega
  · exact h
  · have := hrg _ _ h
    omega

section Disj

variable {L : ℕ} {ι It : Type}

/-- **At most one block matches** at any `(P, τ)`. -/
theorem ctInWR_disj (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (lbl : List UInt8) (cR : ι)
    (lo hi : ℕ → ℕ) (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) {k₁ k₂ : ℕ} {P : List (QB L × Dig)}
    {τ : List (It × Dig)} (h₁ : ctInWR C toT iP iA f lbl cR lo hi k₁ P τ)
    (h₂ : ctInWR C toT iP iA f lbl cR lo hi k₂ P τ) : k₁ = k₂ := by
  obtain ⟨m₁, r₁, n₁, hm₁, hr₁, hp₁, hl₁, hh₁⟩ := h₁
  obtain ⟨m₂, r₂, n₂, hm₂, hr₂, hp₂, hl₂, hh₂⟩ := h₂
  rw [hm₁] at hm₂
  cases hm₂
  rw [hr₁] at hr₂
  cases hr₂
  rw [hp₁] at hp₂
  cases hp₂
  exact inRg_disj lo hi hrg ⟨hl₁, hh₁⟩ ⟨hl₂, hh₂⟩

/-- **`FinJ4F.jrun_JH4F`'s `hdisj`** at `ctP k := ctInWR … k.1`. -/
theorem ctInWR_wdCT_disj (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem) (iP iA f : ℕ) (lbl : List UInt8)
    (cR : ι) (lo hi : ℕ → ℕ) (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) (k₁ k₂ : Fin ZK60.J.blocks)
    (P : List (QB L × Dig)) (τ : List (It × Dig)) (h₁ : ctInWR C toT iP iA f lbl cR lo hi k₁.1 P τ)
    (h₂ : ctInWR C toT iP iA f lbl cR lo hi k₂.1 P τ) : k₁ = k₂ :=
  Fin.ext (ctInWR_disj C toT iP iA f lbl cR lo hi hrg h₁ h₂)

end Disj

/-! ## 3. Coverage on J's forest -/

section Cov

variable {L : ℕ} {ι : Type}

/-- **COVERAGE FOR `ctInWR`**: `RunFSLog.ctInW_cov` at the run root `cR`, with the run chain `τr`'s length in block
`k`'s span: off `guessTgtJ` hits and collisions on `Lg`, for a chain `τ` of `cT` whose queries lie in `P <+: Lg` and
whose position `0` absorbs the plan's digest under `lbl`, `ctInWR … k` holds in `P`. -/
theorem ctInWR_cov (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (iP iA f : ℕ) (lbl : List UInt8) (H : QB L → Dig) {P Lg : List (QB L × Dig)}
    (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) Lg) (hnc : NoCollL Lg)
    (hpre : P <+: Lg)
    (cT : ι) {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}
    (hτ : ((forestJ R Ks L st hinj hst).toEnc cT).Chain H τ qs) (hqs : ∀ z ∈ qs, z ∈ P.map Prod.fst)
    (m : List UInt8) (hm0 : ctMsg lbl (τ.map (toTE (toTFK R Ks L off))) = some m)
    (cp ca cR : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cR).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ Lg.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ Lg.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ Lg.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cR).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f)
    (lo hi : ℕ → ℕ) (k : ℕ) (hn : lo k ≤ τr.length ∧ τr.length < hi k) :
    ctInWR (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl cR lo hi k P τ := by
  set C := forestJ R Ks L st hinj hst with hC
  set rP := (C.toEnc cp).lastD H τp with hrP
  obtain ⟨d0, hd0⟩ := ctMsg_some hm0
  have hmem0 : (TItem.absorb lbl m, d0) ∈ τ.map (toTE (toTFK R Ks L off)) := List.mem_of_getElem? hd0
  obtain ⟨y0, hy0, hy0a⟩ := lc_absorb_logged R Ks L off st hinj hst H cT lbl m rP hm hτ d0 hmem0
  obtain ⟨e0, he0P, he0fst⟩ := List.mem_map.mp (hqs y0 hy0)
  have hcutP : cutAt (absK lbl) rP Lg <+: P :=
    cutAt_prefix_of_mem (absK lbl) rP hpre ⟨e0, he0P, by rw [he0fst]; exact hy0a⟩
  obtain ⟨hqpC, hqaC, hqrC⟩ := chains_in_cut R Ks off st hinj hst H hLg hng lbl iP iA cp ca cR hp ha hr hqp hqa hqr
    hiP hiA
  have hsubC : ∀ y ∈ (cutAt (absK lbl) rP Lg).map Prod.fst, y ∈ P.map Prod.fst := by
    obtain ⟨S, hS⟩ := hcutP
    intro y hy
    rw [← hS, List.map_append]
    exact List.mem_append_left _ hy
  have hPL : ∀ e ∈ P, e.2 = H e.1 := fun e he => hLg e (hpre.subset he)
  have hPnc : ∀ a ∈ P.map Prod.fst, ∀ b ∈ P.map Prod.fst, a ≠ b → H a ≠ H b := by
    intro a ha b hb hab
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    rw [← hPL ea hea, ← hPL eb heb]
    exact noColl_sub (fun e he => hpre.subset he) hnc ea hea eb heb hab
  have htp := C.traceBackF_chain H hPL hPnc cp hp (fun y hy => hsubC y (hqpC y hy)) (f - (τp.length + 1))
  rw [show τp.length + 1 + (f - (τp.length + 1)) = f by omega] at htp
  have hta := C.traceBackF_chain H hPL hPnc ca ha (fun y hy => hsubC y (hqaC y hy)) (f - (τa.length + 1))
  rw [show τa.length + 1 + (f - (τa.length + 1)) = f by omega] at hta
  have htr := C.traceBackF_chain H hPL hPnc cR hr (fun y hy => hsubC y (hqrC y hy)) (f - (τr.length + 1))
  rw [show τr.length + 1 + (f - (τr.length + 1)) = f by omega] at htr
  refine ⟨m, rP, τr.length, hm0, hm, ?_, hn.1, hn.2⟩
  unfold parRootR trRd
  rw [htp]
  simp only [Option.map_some, Option.bind_some, hiP]
  rw [hta]
  simp only [Option.map_some, Option.bind_some, hiA]
  rw [htr]
  rfl

end Cov

/-! ## Non-vacuity -/

/-- **Failure fixture**: overlapping spans `[0, 20)` and `[10, 30)` both hold position `15`. -/
theorem fxRg_overlap : ¬ ∀ k₁ k₂ : ℕ, (0 + 10 * k₁ ≤ 15 ∧ 15 < 20 + 10 * k₁) → (0 + 10 * k₂ ≤ 15 ∧ 15 < 20 + 10 * k₂)
    → k₁ = k₂ := by
  intro h
  exact absurd (h 0 1 (by norm_num) (by norm_num)) (by norm_num)

/-- **Witness**: the spans `[10k, 10k + 10)` are ordered, and position `15` lies in block `1`'s span. -/
theorem fxRg_in : (∀ k₁ k₂ : ℕ, k₁ < k₂ → 10 * k₁ + 10 ≤ 10 * k₂) ∧ (10 * 1 ≤ 15 ∧ 15 < 10 * 1 + 10) :=
  ⟨fun _ _ h => by omega, by norm_num⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := (∀ k₁ k₂ : ℕ, k₁ < k₂ → 10 * k₁ + 10 ≤ 10 * k₂) ∧ (10 * 1 ≤ n ∧ n < 10 * 1 + 10)
  honestAccepts n := (∀ k, 10 * k ≤ n ∧ n < 10 * k + 10 → k = 1)
    ∧ ¬ ∀ k₁ k₂ : ℕ, (0 + 10 * k₁ ≤ 15 ∧ 15 < 20 + 10 * k₁) → (0 + 10 * k₂ ≤ 15 ∧ 15 < 20 + 10 * k₂) → k₁ = k₂

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(15 : ℕ), fxRg_in, fun k hk => inRg_disj (fun k => 10 * k) (fun k => 10 * k + 10) (fun _ _ h => by omega) hk
    (by norm_num), fxRg_overlap⟩

end ZK60.Lib.SegmentRun.JTowerSound.CtInWR
