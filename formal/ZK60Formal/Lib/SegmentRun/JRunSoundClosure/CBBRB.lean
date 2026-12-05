/-
D102 step 7, J7 closure B (the coordinator's 11:05:30Z ruling (b) on FINDING 9): **the run-rule block window with a
BOUNDED range** `sI ≤ |τ| < eI`, so different blocks' run-root windows never hold together and the run root is
charged one block's caps at a time (`CBForest.hF_JB` through `CBForest.hdis_of_ranges`).

* `csInB sI eI` (the bounded range), `OKRB` (`CBBR.OKR` and the heads' items at most `eI`), `headsRB`, **`IsBWinRB`**
  (data equations, the range bounded);
* the plug-in's five facts: **`bRB_round`**, `bRB_e`, **`bRB_stab`** (both only read the lower bound),
  **`bRB_cov`** (a strict prefix of the heads ends before `eI`: the next head has at least one item), **`bRB_ev`**
  (`CBBR.bR_event` on an `OKRB` output);
* **`bRB_range`**: the window's range lies in `[sI, eI)` (`CBForest.hdis_of_ranges`'s `hrg`).

At J, `eI` is the item count of block `k`'s run through `M` (`vSJ_ops_length`: `hdrLen + 16 + |slots| + 2S + 69`),
at most block `k + 1`'s `sI` (its header holds block `k`'s operations).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the bounded range at `[1, 3)` holds at two items (`fxB_in`); failure
fixture `fxB_out`: at three items it does not (the unbounded `csIn 1` does), so the bound is the new content. The
probability bound `bRB_round` is `WinCs.csW_round`'s (`WinCs.nonVacuity`: member at bound `≤ 1/64`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR
open scoped ENNReal

/-- **The bounded range**: chain prefixes of at least `s` and fewer than `e` items. -/
def csInB {It' : Type} (s e : ℕ) (its : List It') : Prop := s ≤ its.length ∧ its.length < e

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ)

/-- **The bounded window's output guard**: `OKR`, and the heads carry at most `eI` items. -/
def OKRB (jo : JOut) : Prop :=
  OKR (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI jo
    ∧ ((liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo))).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length ≤ eI

/-- **The bounded window's heads**: as `headsR`, on `OKRB` outputs. -/
noncomputable def headsRB (jo : JOut) : List (ItF R Ks L) :=
  haveI := Classical.propDecidable (OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo)
  if OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo then
    liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo))
  else []

theorem headsRB_ok (jo : JOut) (h : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo) :
    headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI jo
      = liftF R Ks L kB hk (Link.stpHeads 0 (Zh jo ++ ownStps pr jo)) := by
  unfold headsRB
  exact ite_eq_left h

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {W α : Type}

/-- **Window `w` IS a bounded run-rule block window** (data equations only): as `CBBR.IsBWinR`, range `[sI, eI)`. -/
structure IsBWinRB (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (f : α → JOut) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csInB sI eI
  St_eq : Wd.St w = gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o)
  s_eq : Wd.s w = sH
  heads_eq : Wd.heads w = fun a => headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a)
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) sk εmax (toTF R Ks L off o)

variable {R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st hinj hst domain hs hL}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **The range lies in `[sI, eI)`.** -/
theorem bRB_range (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w)
    (its : List (ItF R Ks L)) (h : Wd.inW w its) : sI ≤ its.length ∧ its.length < eI := by
  rw [hw.inW_eq] at h
  exact h

/-- **`hround` at a bounded run-rule block window** (`csW_round`; the range's lower bound). -/
theorem bRB_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax) (hrel : ∀ P, ∀ c ∈ cs P, ∀ τ, ¬ c.rel τ)
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) _ P
    τ it hin.1
    (fun hns' => csW_round (fun c => Wf (c + o)) (fun _ => hW _) cs sk hsk εmax hR hε
      (fun P k c _ _ _ _ hc _ _ _ _ hr => absurd hr (hrel P c (List.mem_of_getElem? hc) _))
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **The cap at a bounded run-rule block window.** -/
theorem bRB_e (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a bounded run-rule block window** (the range's lower bound). -/
theorem bRB_stab (hoff : off kB = o) (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a)
    (hstab0 : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = sI → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact gW_stab (chainEncB kB domain hs L hL) ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB)
    (forestJ_start kB domain hs hL (Wd.root w) hw.root_eq)
    (forest_link_rel R Ks L st hinj hst kB domain hs hL (Wd.root w))
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kB o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) cs sI hwin hstab0 H P P' τ qs hc hin.1 hq hpre hans

/-- **`hcov` at a bounded run-rule block window**: past the first `sH` heads the chain has at least `sI` items, and a
strict prefix of the heads has fewer than `eI` (the next head has at least one item). -/
theorem bRB_cov (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  rw [hw.heads_eq] at h
  dsimp only at h
  have hok : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a) := by
    by_contra hn
    have h' := h
    simp only [headsRB, hn, ↓reduceIte] at h'
    exact absurd h'.symm (by simp)
  rw [headsRB_ok R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a) hok] at h
  have hcnt := hok.1.2.2.2
  have hend := hok.2
  rw [h] at hcnt hend
  rw [List.take_append_of_le_length hsw] at hcnt
  unfold csInB
  refine ⟨?_, ?_⟩
  · rw [← hcnt]
    conv_rhs => rw [← List.take_append_drop sH pre]
    rw [List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  · rw [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at hend
    have h1 := (stepsF R Ks L off Wf hW hW64).wd_pos it
    have h2 := (stepsF R Ks L off Wf hW hW64).items_length it
    omega

/-- **`hEv` at a bounded run-rule block window** (`CBBR.bR_event` on an `OKRB` output). -/
theorem bRB_ev (hL64 : L < 2 ^ 64) (hoff : off kB = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a) (hsI : pr.hdrLen ≤ sI)
    (hw : IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax Wd f w)
    (Ap : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hok : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f (Ap.run G)))
    (hsh : Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t)
    (hE : csSt pr.W cs (fun it : ItB L => it.1)
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
      ((chainEncB kB domain hs L hL).chainFrom G [] ((headsJ pr L (f (Ap.run G))).flatMap (stBJ pr L).items))) :
    ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          (((Wd.heads w (Ap.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ap chs).runLog G).2
        (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
          ((Wd.heads w (Ap.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  dsimp only
  rw [headsRB_ok R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI _ hok]
  exact bR_event R Ks pr hL64 st hinj hst kB hk domain hs hL (Wd.root w) hw.root_eq off o hoff Wf hW hW64 hWr cs sI
    sH hwin hsI G _ (f (Ap.run G)) hok.1.1 hsh (Zh (f (Ap.run G))) hok.1.2.1 hok.1.2.2.1 hok.1.2.2.2.le hnr hE

end Plug

/-! ## Non-vacuity -/

section NonVac

/-- **The bounded range `[1, 3)` holds at two items.** -/
theorem fxB_in : csInB 1 3 [(0 : ℕ), 1] := ⟨by decide, by decide⟩

/-- **Failure fixture**: at three items the bounded range fails while the unbounded one holds. -/
theorem fxB_out : ¬ csInB 1 3 [(0 : ℕ), 1, 2] ∧ csIn 1 [(0 : ℕ), 1, 2] :=
  ⟨fun h => absurd h.2 (by decide), show 1 ≤ [(0 : ℕ), 1, 2].length by decide⟩

/-- The component's non-vacuity (gate convention): the bounded range holds inside `[1, 3)` and not past it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := csInB 1 3 [(0 : ℕ), 1]
  honestAccepts _ := ¬ csInB 1 3 [(0 : ℕ), 1, 2] ∧ csIn 1 [(0 : ℕ), 1, 2]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxB_in, fxB_out⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB
