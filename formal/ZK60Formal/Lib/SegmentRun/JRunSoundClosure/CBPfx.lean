/-
D102 step 7, J7 closure B (session 7, the coordinator's ruling on FINDING 15, option (a)): **the parse-prefix lemma
and the restriction of a window's range**, the generic parts of `hwin` at the replay's own chains and of windows that
hold only on their own segment.

* the parse-prefix lemma (prefixes of well-stepped lists are well stepped, `JTower.stpOK_left`): **`parseR_split`** (on a
  clean split `Z1 ++ Z2` of a well-stepped parse, `parseR` of the first part's operations IS `Z1` and of all the
  operations IS `Z1 ++ Z2`), **`parseR_pfx`** (`parseR W ops1 <+: parseR W (ops1 ++ ops2)`), `stpHeads_pfx`,
  **`liftF_pfx`** (lifting keeps prefixes), **`heads_pfx`** (the lifted step heads of `ops1` are a prefix of those of
  `ops1 ++ ops2`), `gL_pfx`, **`gHd_pfx`** (guarded heads are a prefix of the unguarded ones), `items_pfx`
  (heads prefixes give item prefixes, the form `BvJ.hB_pfx`'s `hpfx` reads);
* `hwin` from a chain per root: **`hwin_of`** (every window's heads a prefix of a listed chain on its root);
* the restriction of one window's range: `withInW` (window `w`'s range replaced), **`evWin_withInW`** (the window
  event does not read ranges), **`winOK_withInW`** (`WinOK` survives a smaller range, given the coverage on the
  smaller range), **`cov_csInB`** (the coverage on a bounded range `csInB s e` from the coverage on `csIn s` and a
  heads bound `n < e`: a guarded window's range can be bounded above at no cost).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture rule (`CBHdr.fxPW`, width `2` at counter `0`) the parse
of two squeezes is a prefix of the parse of two squeezes and an absorb (`fxPf_ok`); failure fixture `fxPf_fail`: the
naive per-operation split `[sq 1]` of the first squeeze is not well stepped there, so the clean-split premise is
needed. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBPfx

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b.TowerExec (NIt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR parseR_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (csInB)
open scoped ENNReal

/-! ## 1. The parse-prefix lemma -/

section Parse

/-- **The parse at a clean split**: `parseR` of the first part's operations is the first part, of all the operations
the whole list. -/
theorem parseR_split (W : UInt64 → ℕ) (Z1 Z2 : List Link.Stp) (hok : Link.StpOK W 0 (Z1 ++ Z2)) :
    parseR W (Link.stpsOps Z1) = Z1 ∧ parseR W (Link.stpsOps Z1 ++ Link.stpsOps Z2) = Z1 ++ Z2 :=
  ⟨parseR_eq W _ Z1 rfl (ZK60.Lib.SegmentRun.JTower.stpOK_left W 0 Z1 Z2 hok),
    parseR_eq W _ (Z1 ++ Z2) (Link.stpsOps_append Z1 Z2) hok⟩

/-- **THE PARSE-PREFIX LEMMA**: on a clean split of a well-stepped parse, the parse of the first operations is a
prefix of the parse of all of them. -/
theorem parseR_pfx (W : UInt64 → ℕ) (ops1 ops2 : List Op) (Z1 Z2 : List Link.Stp) (h1 : Link.stpsOps Z1 = ops1)
    (h2 : Link.stpsOps Z2 = ops2) (hok : Link.StpOK W 0 (Z1 ++ Z2)) :
    parseR W ops1 <+: parseR W (ops1 ++ ops2) := by
  subst h1 h2
  rw [(parseR_split W Z1 Z2 hok).1, (parseR_split W Z1 Z2 hok).2]
  exact List.prefix_append Z1 Z2

/-- The step heads of a prefix are a prefix. -/
theorem stpHeads_pfx (c : UInt64) (Z1 Z2 : List Link.Stp) : Link.stpHeads c Z1 <+: Link.stpHeads c (Z1 ++ Z2) := by
  rw [ZK60.Lib.SegmentRun.JTower.stpHeads_append]
  exact List.prefix_append _ _

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)

/-- **Lifting keeps prefixes.** -/
theorem liftF_pfx (kS : Option Dig) (hk : Ks kS) :
    ∀ l1 l2 : List TItem, liftF R Ks L kS hk l1 <+: liftF R Ks L kS hk (l1 ++ l2)
  | [], _ => List.nil_prefix
  | it :: l1, l2 => by
    show liftF R Ks L kS hk (it :: l1) <+: liftF R Ks L kS hk (it :: (l1 ++ l2))
    have := Classical.propDecidable ((NIt.std kS it).Fits R L)
    by_cases h : (NIt.std kS it).Fits R L
    · simp only [liftF, h, ↓reduceDIte]
      obtain ⟨t, ht⟩ := liftF_pfx kS hk l1 l2
      exact ⟨t, by rw [List.cons_append, ht]⟩
    · simp only [liftF, h, ↓reduceDIte]
      exact List.nil_prefix

/-- **The lifted step heads of `ops1` are a prefix of those of `ops1 ++ ops2`** on a clean split of a well-stepped
parse. -/
theorem heads_pfx (W : UInt64 → ℕ) (kS : Option Dig) (hk : Ks kS) (ops1 ops2 : List Op) (Z1 Z2 : List Link.Stp)
    (h1 : Link.stpsOps Z1 = ops1) (h2 : Link.stpsOps Z2 = ops2) (hok : Link.StpOK W 0 (Z1 ++ Z2)) :
    liftF R Ks L kS hk (Link.stpHeads 0 (parseR W ops1))
      <+: liftF R Ks L kS hk (Link.stpHeads 0 (parseR W (ops1 ++ ops2))) := by
  subst h1 h2
  rw [(parseR_split W Z1 Z2 hok).1, (parseR_split W Z1 Z2 hok).2]
  obtain ⟨t, ht⟩ := stpHeads_pfx 0 Z1 Z2
  rw [← ht]
  exact liftF_pfx R Ks L kS hk _ _

end Parse

/-! ## 2. Guards keep prefixes; heads prefixes give item prefixes -/

section Grd

variable {γ It α : Type}

theorem gL_pfx (c : List γ → ℕ) (N : ℕ) (l : List γ) : CBGrd.gL c N l <+: l := by
  rcases CBGrd.gL_cases c N l with e | e
  · rw [e]
  · rw [e]
    exact List.nil_prefix

/-- **Guarded heads are a prefix of the unguarded ones.** -/
theorem gHd_pfx (S : Steps It) (n : ℕ) (hd : α → List It) (a : α) : CBTw.gHd S n hd a <+: hd a :=
  gL_pfx _ n (hd a)

/-- Heads prefixes give item prefixes (`BvJ.hB_pfx`'s `hpfx` form). -/
theorem items_pfx (S : Steps It) {l1 l2 : List It} (h : l1 <+: l2) : l1.flatMap S.items <+: l2.flatMap S.items := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

end Grd

/-! ## 3. `hwin` from a chain per root -/

section Hwin

variable {W ι It Q D α : Type}

/-- **`hwin` from listed chains**: every window's heads are a prefix of a chain listed on its root. -/
theorem hwin_of (Wd : Wins W ι It Q D α) (chs : α → List (ι × List It))
    (h : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd) :
    ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd :=
  h

end Hwin

/-! ## 4. Restricting one window's range -/

section Rst

variable {W ι It Q D α : Type} [DecidableEq W]

/-- **Window `w`'s range replaced by `I`** (every other field unchanged). -/
def withInW (Wd : Wins W ι It Q D α) (w : W) (I : List It → Prop) : Wins W ι It Q D α :=
  { Wd with inW := fun v => if v = w then I else Wd.inW v }

theorem withInW_at (Wd : Wins W ι It Q D α) (w : W) (I : List It → Prop) : (withInW Wd w I).inW w = I := by
  simp [withInW]

theorem withInW_ne (Wd : Wins W ι It Q D α) (w v : W) (I : List It → Prop) (h : v ≠ w) :
    (withInW Wd w I).inW v = Wd.inW v := by
  simp [withInW, h]

/-- **The window event does not read ranges.** -/
theorem evWin_withInW (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (w : W)
    (I : List It → Prop) (A : OC Q D α) (chs : α → List (ι × List It)) (v : W) (G : Q → D) :
    evWin C Stp (withInW Wd w I) A chs v G ↔ evWin C Stp Wd A chs v G :=
  Iff.rfl

variable [Fintype D] [Nonempty D]

/-- **`WinOK` survives a smaller range**, given the coverage on the smaller range. -/
theorem winOK_withInW (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (w : W)
    (I : List It → Prop) (εw : ℝ≥0∞) (nw : ℕ) (hok : WinOK C Stp Wd εw nw w) (hsub : ∀ its, I its → Wd.inW w its)
    (hcov : ∀ o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length → I (pre.flatMap Stp.items)) :
    WinOK C Stp (withInW Wd w I) εw nw w where
  round := fun P τ it hin hbd hns => by
    rw [withInW_at] at hin
    exact hok.round P τ it (hsub _ hin) hbd hns
  stab := fun H P P' τ qs hc hin hq hpre hans => by
    rw [withInW_at] at hin
    exact hok.stab H P P' τ qs hc (hsub _ hin) hq hpre hans
  cov := fun o pre it post h hs => by
    rw [withInW_at]
    exact hcov o pre it post h hs
  e := hok.e
  hh := hok.hh

/-- **The coverage on a bounded range** `csInB s e` from the coverage on `csIn s` and a heads bound `n < e`. -/
theorem cov_csInB (Stp : Steps It) (hd : List It) (s e n : ℕ) (hn : n < e)
    (hh : (hd.flatMap Stp.items).length ≤ n) (pre : List It) (it : It) (post : List It)
    (h : hd = pre ++ it :: post) (hc : csIn s (pre.flatMap Stp.items)) : csInB s e (pre.flatMap Stp.items) := by
  refine ⟨hc, lt_of_le_of_lt ?_ hn⟩
  refine le_trans ?_ hh
  rw [h, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

end Rst

/-! ## Non-vacuity -/

section NonVac

/-- **The parse of two squeezes is a prefix of the parse of two squeezes and an absorb** at the fixture rule. -/
theorem fxPf_ok : parseR CBHdr.fxPW [Op.squeeze, Op.squeeze]
    <+: parseR CBHdr.fxPW ([Op.squeeze, Op.squeeze] ++ [Op.absorb [] []]) :=
  parseR_pfx CBHdr.fxPW _ _ [Link.Stp.sq 2] [Link.Stp.ab [] []] rfl rfl ⟨rfl, by decide, trivial⟩

/-- **Failure fixture**: the per-operation split `[sq 1]` of the first squeeze is not well stepped at the fixture
rule, so a clean split must be given. -/
theorem fxPf_fail : ¬ Link.StpOK CBHdr.fxPW 0 ([Link.Stp.sq 1] ++ [Link.Stp.sq 1]) :=
  fun h => absurd h.1 (by decide)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := parseR CBHdr.fxPW [Op.squeeze, Op.squeeze]
    <+: parseR CBHdr.fxPW ([Op.squeeze, Op.squeeze] ++ [Op.absorb [] []])
  honestAccepts _ := ¬ Link.StpOK CBHdr.fxPW 0 ([Link.Stp.sq 1] ++ [Link.Stp.sq 1])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxPf_ok, fxPf_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBPfx
