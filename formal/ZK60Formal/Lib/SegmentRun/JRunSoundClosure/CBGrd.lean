/-
D102 step 7, J7 closure B (item 1 of session 6): **the stage-operation guards that keep every window's heads bounded**,
and the per-kind heads bounds that `CBFor2.chsW_hℓ` / `CBFor2.chsW_fLen` take (`hh`).

A stage window's heads are the lifted step heads of its operations `ops (f a)` (`WinStL.IsStLkWin.heads_eq`,
`IsStSDWin.heads_eq`); for an arbitrary adversary output these are unbounded, so `ℓ` and `nV` would not exist. The stage
windows therefore read GUARDED operations:

* `gL c N l` (keep `l` when its count `c l` is at most `N`, else `[]`), `gL_cnt`, `gL_of`, `gL_mem`, `gL_cases`;
* `hdCnt` (the item count of a list of operations' lifted step heads, the count `chsW_hℓ` bounds) and
  **`gOps N ops := gL hdCnt N ∘ ops`**; `gOps_cnt` (every output's guarded count is at most `N`), `gOps_of`,
  `gOps_mem`, **`gOps_sq`** (`CBStg`'s squeeze premise `hsqA` transfers), **`gOps_fit`**, **`gOps_lab`** (`hlabA`
  transfers), **`gOps_hops`** (`hopsA` transfers on a trace whose operations meet the guard);
* **`hdCnt_eq`**: on well-stepped operations within `L` with no rekey-shaped item the count IS the number of operations
  (`BindEvJ.bindHd_take` at an empty tail), so the guard is met from a length count (**`gOps_of_len`**);
* heads bounds: **`hh_gOps`** (a window whose heads are the guarded operations' lifted heads; at the stage windows from
  `IsStLkWin.heads_eq` / `IsStSDWin.heads_eq` with `ops := gOps N ops`), **`bRB_hh`** (`CBBRB.IsBWinRB`, at most
  `eI`), **`bURB_hh`** (`CBBURB.IsBUWinRB`, at most `eI`), **`cen_hh`** (`CBStg.IsCenWin`, `0`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the guard at count `length`, bound `2` keeps `[0, 1]` (`fxG_in`); failure
fixture `fxG_out`: it drops `[0, 1, 2]`, whose count `3` exceeds the bound, so without the guard the listed heads' count
is not bounded by `N`. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBURB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (OKR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB headsRB headsRB_ok IsBWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (IsCenWin)
open scoped ENNReal

/-! ## 1. The guard on a list -/

section Gen

variable {γ : Type}

/-- **The guard**: keep `l` when its count is at most `N`, else nothing. -/
def gL (c : List γ → ℕ) (N : ℕ) (l : List γ) : List γ := if c l ≤ N then l else []

theorem gL_cnt (c : List γ → ℕ) (h0 : c [] = 0) (N : ℕ) (l : List γ) : c (gL c N l) ≤ N := by
  unfold gL
  split_ifs with h
  · exact h
  · rw [h0]
    exact Nat.zero_le _

theorem gL_of (c : List γ → ℕ) (N : ℕ) (l : List γ) (h : c l ≤ N) : gL c N l = l := ite_eq_left h

theorem gL_cases (c : List γ → ℕ) (N : ℕ) (l : List γ) : gL c N l = l ∨ gL c N l = [] := by
  unfold gL
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gL_mem (c : List γ → ℕ) (N : ℕ) (l : List γ) (x : γ) (h : x ∈ gL c N l) : x ∈ l := by
  rcases gL_cases c N l with e | e
  · rwa [e] at h
  · rw [e] at h
    exact absurd h (List.not_mem_nil)

end Gen

/-! ## 2. The guarded stage operations -/

section Ops

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (kS : Option Dig) (hk : Ks kS)

/-- **The item count of operations' lifted step heads** (the count a listed chain carries). -/
noncomputable def hdCnt (q : List Op) : ℕ :=
  ((liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps q))).flatMap (stepsF R Ks L off Wf hW hW64).items).length

theorem hdCnt_nil : hdCnt R Ks L off Wf hW hW64 kS hk [] = 0 := by
  simp only [hdCnt, Link.opsStps, List.map_nil, Link.stpHeads, liftF, List.flatMap_nil, List.length_nil]

/-- **The guarded stage operations**: an output's operations, kept only when their heads' count is at most `N`. -/
noncomputable def gOps {β : Type} (N : ℕ) (ops : β → List Op) (b : β) : List Op :=
  gL (hdCnt R Ks L off Wf hW hW64 kS hk) N (ops b)

variable {β : Type} (N : ℕ) (ops : β → List Op)

/-- **Every output's guarded count is at most `N`.** -/
theorem gOps_cnt (b : β) : hdCnt R Ks L off Wf hW hW64 kS hk (gOps R Ks L off Wf hW hW64 kS hk N ops b) ≤ N :=
  gL_cnt _ (hdCnt_nil R Ks L off Wf hW hW64 kS hk) N (ops b)

theorem gOps_of (b : β) (h : hdCnt R Ks L off Wf hW hW64 kS hk (ops b) ≤ N) :
    gOps R Ks L off Wf hW hW64 kS hk N ops b = ops b :=
  gL_of _ N (ops b) h

theorem gOps_mem (b : β) (op : Op) (h : op ∈ gOps R Ks L off Wf hW hW64 kS hk N ops b) : op ∈ ops b :=
  gL_mem _ N (ops b) op h

/-- **The squeeze premise transfers** (`CBStg.cbInSd_cover`'s `hsqA`). -/
theorem gOps_sq (b : β) (B : ℕ) (h : Link.sqN (ops b) ≤ B) :
    Link.sqN (gOps R Ks L off Wf hW hW64 kS hk N ops b) ≤ B := by
  rcases gL_cases (hdCnt R Ks L off Wf hW hW64 kS hk) N (ops b) with e | e
  · unfold gOps
    rw [e]
    exact h
  · unfold gOps
    rw [e]
    exact Nat.zero_le _

/-- The length premise transfers. -/
theorem gOps_fit (b : β) (h : ∀ op ∈ ops b, op.len ≤ L) : ∀ op ∈ gOps R Ks L off Wf hW hW64 kS hk N ops b, op.len ≤ L :=
  fun op hop => h op (gOps_mem R Ks L off Wf hW hW64 kS hk N ops b op hop)

/-- **The label premise transfers** (`CBStg.cbInSd_cover`'s `hlabA`). -/
theorem gOps_lab (Rk : List UInt8 → Bool) (b : β) (h : ∀ lb x, Op.absorb lb x ∈ ops b → Rk lb = false) :
    ∀ lb x, Op.absorb lb x ∈ gOps R Ks L off Wf hW hW64 kS hk N ops b → Rk lb = false :=
  fun lb x hm => h lb x (gOps_mem R Ks L off Wf hW hW64 kS hk N ops b _ hm)

/-- **The value premise transfers** (`CBStg.cbInSd_cover`'s `hopsA`) on an output whose operations meet the guard. -/
theorem gOps_hops (b : β) (pre : List Op) (h : ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L) ∧ ops b = pre ++ rest)
    (hc : hdCnt R Ks L off Wf hW hW64 kS hk (ops b) ≤ N) :
    ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L) ∧ gOps R Ks L off Wf hW hW64 kS hk N ops b = pre ++ rest := by
  rw [gOps_of R Ks L off Wf hW hW64 kS hk N ops b hc]
  exact h

/-- **THE COUNT IS THE NUMBER OF OPERATIONS** on well-stepped operations within `L` with no rekey-shaped item
(`BindEvJ.bindHd_take` at an empty tail). -/
theorem hdCnt_eq (hL64 : L < 2 ^ 64) (q : List Op) (hok : Link.StpOK (fun c => Wf (c + off kS)) 0 (Link.opsStps q))
    (hfit : ∀ op ∈ q, op.len ≤ L) (hnr : ∀ t ∈ opItems 0 q, ¬ rekeyShaped R t) :
    hdCnt R Ks L off Wf hW hW64 kS hk q = q.length := by
  have hmem : ∀ t ∈ Link.stpHeads 0 (Link.opsStps q), t ∈ opItems 0 q := by
    intro t ht
    have h := Link.stpHeads_mem _ 0 _ hok t ht
    rwa [Link.stpsOps_opsStps] at h
  have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take R Ks off Wf hW hW64 kS hk (Link.opsStps q) [] hok
    (fun it hit => opItems_fit L hL64 0 q hfit it (hmem it hit))
    (fun t ht => hnr t (hmem t (by rw [List.append_nil] at ht; exact ht)))
  rw [List.append_nil] at h
  have hle : (liftF R Ks L kS hk (Link.stpHeads 0 (Link.opsStps q))).length ≤ (Link.opsStps q).length := by
    have := CBHdrJ.liftF_len_le R Ks (L := L) kS hk (Link.stpHeads 0 (Link.opsStps q))
    rwa [ZK60.Lib.SegmentRun.JTower.stpHeads_length] at this
  rw [List.take_of_length_le hle, Link.stpsOps_opsStps] at h
  unfold hdCnt
  exact h

/-- **The guard is met from a length count.** -/
theorem gOps_of_len (hL64 : L < 2 ^ 64) (b : β)
    (hok : Link.StpOK (fun c => Wf (c + off kS)) 0 (Link.opsStps (ops b))) (hfit : ∀ op ∈ ops b, op.len ≤ L)
    (hnr : ∀ t ∈ opItems 0 (ops b), ¬ rekeyShaped R t) (hn : (ops b).length ≤ N) :
    gOps R Ks L off Wf hW hW64 kS hk N ops b = ops b := by
  refine gOps_of R Ks L off Wf hW hW64 kS hk N ops b ?_
  rw [hdCnt_eq R Ks L off Wf hW hW64 kS hk hL64 (ops b) hok hfit hnr]
  exact hn

end Ops

/-! ## 3. The heads bounds per kind (`CBFor2.chsW_hℓ` / `chsW_fLen`'s `hh`) -/

section Hh

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
  {off : Option Dig → UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
variable {W ι α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {w : W}

/-- **A stage window reading guarded operations has heads of at most `N` items** (at `IsStLkWin` / `IsStSDWin` with
`ops := gOps … N ops`, from their `heads_eq`). -/
theorem hh_gOps {β : Type} (kS : Option Dig) (hk : Ks kS) (N : ℕ) (f : α → β) (ops : β → List Op)
    (hh : Wd.heads w = fun a => liftF R Ks L kS hk
      (Link.stpHeads 0 (Link.opsStps (gOps R Ks L off Wf hW hW64 kS hk N ops (f a))))) :
    ∀ a, ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ N := by
  intro a
  rw [hh]
  exact gOps_cnt R Ks L off Wf hW hW64 kS hk N ops (f a)

variable {SrcC FP : Type} {J : JParams SrcC FP} {pr : JMProf J} {kB : Option Dig} {hk : Ks kB} {o : UInt64}
  {Zh : JOut → List Link.Stp} {sH sI eI : ℕ} {st : ι → QB L} {domain : List UInt8}
  {hL : (startMsg domain).length ≤ L} {εmax : ℝ≥0∞} {f : α → JOut}

/-- The bounded heads carry at most `eI` items on every output. -/
theorem headsRB_le (jo : JOut) :
    ((headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo).flatMap (stepsF R Ks L off Wf hW hW64).items).length
      ≤ eI := by
  by_cases h : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo
  · rw [headsRB_ok R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo h]
    exact h.2
  · have h0 : headsRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo = [] := by
      simp only [headsRB, h, ↓reduceIte]
    rw [h0, List.flatMap_nil, List.length_nil]
    exact Nat.zero_le _

/-- **`hh` at a bounded run-rule block window**: at most `eI` items. -/
theorem bRB_hh {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk}
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    ∀ a, ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ eI := by
  intro a
  rw [hw.heads_eq]
  exact headsRB_le (f a)

/-- **`hh` at a bounded run-rule union window**: at most `eI` items. -/
theorem bURB_hh {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk}
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    ∀ a, ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ eI := by
  intro a
  rw [hw.heads_eq]
  exact headsRB_le (f a)

end Hh

section HhCen

variable {W ι It Q D α : Type} {Wd : Wins W ι It Q D α} {w : W}

/-- **`hh` at the census window**: no heads. -/
theorem cen_hh (S : Steps It) (hw : IsCenWin Wd w) : ∀ a, ((Wd.heads w a).flatMap S.items).length ≤ 0 := by
  intro a
  rw [hw.heads_eq]
  exact le_of_eq rfl

end HhCen

/-! ## Non-vacuity -/

section NonVac

/-- The guard at count `length`, bound `2`, keeps `[0, 1]`. -/
theorem fxG_in : gL List.length 2 [(0 : ℕ), 1] = [0, 1] := by decide

/-- **Failure fixture**: the guard drops `[0, 1, 2]`, whose count `3` exceeds the bound `2`; the unguarded list's
count is not bounded by `2`. -/
theorem fxG_out : gL List.length 2 [(0 : ℕ), 1, 2] = [] ∧ ¬ ([(0 : ℕ), 1, 2].length ≤ 2) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := gL List.length 2 [(0 : ℕ), 1] = [0, 1]
  honestAccepts _ := gL List.length 2 [(0 : ℕ), 1, 2] = [] ∧ ¬ ([(0 : ℕ), 1, 2].length ≤ 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxG_in, fxG_out⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd
