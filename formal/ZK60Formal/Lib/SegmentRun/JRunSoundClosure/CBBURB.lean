/-
D102 step 7, J7 closure B (FINDING 8, option (a); FINDING 9, option (b); item 2): **the bounded run-rule UNION window
on a block root** (twin of `WinBU.IsBUWin` under the one run rule, with the bounded range `[sI, eI)` of
`CBBRB.IsBWinRB`), for the layered define windows: a block's `rel` window (the relation layers and the lookup helpers)
and its `io` window (one schedule).

* **`bR_start`** (generic): a run-rule window's guarded state is not escaped at any head prefix carrying at most `sI`
  items (`WinCs.csW_start_heads`; no event needed);
* **`IsBUWinRB`** (data equations: root, range `csInB sI eI`, state `∃ i < n, gSt … (cs i) …`, start `sH`, heads
  `CBBRB.headsRB`, error `∑_{i<n} csE …`); its facts **`bURB_round`** (from each schedule's round facts and
  `WinBU.union_le`), `bURB_e` (cap `n·εmax`), **`bURB_stab`**, **`bURB_cov`**, `bURB_range`;
* **`bURB_ev`**: one schedule's end-escape on block `k`'s chain under `pr.W` is the union window's event
  (`bR_start` for every schedule at the start, `CBBR.bR_event` for the escaping one at the end).

Named premises (none carries a conclusion): as `CBBRB.bRB_ev`'s, per schedule (`hwin`, `hsI`, the own-range `hWr`,
the output guard `OKRB`, the shape and label facts).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the union bound at two copies of `WinCs`'s one-round schedule
(`WinBU.bu_round`, the bound `bURB_round` instantiates), its escape set's member (`WinBU.bu_mem`, digest `0`) and the
evaluated bound `2·(1/64) < 1` (`WinBU.bu_lt_one`); the bounded range at `[1, 3)` holds at two items and fails at
three (`CBBRB.fxB_in`, failure fixture `CBBRB.fxB_out`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBRB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBU

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU (union_le bu_round bu_mem bu_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (heads_le_items bR_event)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (csInB OKRB headsRB headsRB_ok fxB_in fxB_out)
open scoped ENNReal

/-! ## 1. The start under the run rule -/

section Start

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}

/-- **A run-rule window is not escaped at a head prefix carrying at most `sI` items** (every sub-protocol starts
after `sI` entries). -/
theorem bR_start {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (kB : Option Dig) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (cs : List (QB L × Dig) → List (CSub Dig)) (sI : ℕ)
    (hwin : ∀ P, ∀ c ∈ cs P, sI < c.a) (c : ι) (G : QB L → Dig) (RL : List (QB L × Dig)) (hd : List (ItF R Ks L))
    (hcnt : (hd.flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ sI) :
    ¬ gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hd.flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  intro h
  have hl : hd.length ≤ sI := (heads_le_items _ _).trans hcnt
  have htk : hd.take sI = hd := List.take_of_length_le hl
  refine csW_start_heads (fun c => Wf (c + o)) cs (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64)
    ((forestJ R Ks L st hinj hst).toEnc c) sI hwin RL G hd (by rw [htk]; exact hcnt) ?_
  rw [htk]
  exact h.2

end Start

/-! ## 2. The bounded run-rule union window -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ)
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {W α : Type}

/-- **Window `w` IS a bounded run-rule union window** of `n` schedules `cs i` (data equations only): range
`[sI, eI)`, state some schedule's guarded state, start `sH` heads of `headsRB`, error the sum of the charges. -/
structure IsBUWinRB (n : ℕ) (cs : ℕ → List (QB L × Dig) → List (CSub Dig)) (sk : ℕ → List CSk) (εmax : ℝ≥0∞)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (f : α → JOut) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csInB sI eI
  St_eq : Wd.St w = fun P τ => ∃ i < n, gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) P τ
  s_eq : Wd.s w = sH
  heads_eq : Wd.heads w = fun a => headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a)
  e_eq : Wd.e w = fun τ it =>
    ∑ i ∈ Finset.range n, csE (fun c => Wf (c + o)) (sk i) εmax (toTF R Ks L off o) τ it

variable {R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st hinj hst domain hs hL}
variable {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk} {εmax : ℝ≥0∞}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **The range lies in `[sI, eI)`.** -/
theorem bURB_range (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w)
    (its : List (ItF R Ks L)) (h : Wd.inW w its) : sI ≤ its.length ∧ its.length < eI := by
  rw [hw.inW_eq] at h
  exact h

/-- **`hround` at a bounded run-rule union window** (each schedule's round facts, `WinBU.union_le`). -/
theorem bURB_round (hsk : ∀ i < n, ∀ P, (cs i P).map CSub.sk = sk i)
    (hR : ∀ i < n, ∀ P, ∀ c ∈ cs i P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ i < n, ∀ P, ∀ c ∈ cs i P, c.ε ≤ εmax) (hrel : ∀ i < n, ∀ P, ∀ c ∈ cs i P, ∀ τ, ¬ c.rel τ)
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  refine (union_le _ n (fun i b => gSt (RlF R Ks L kB) sI (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) P
    (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b)))).trans (Finset.sum_le_sum (fun i hi => ?_))
  have hi' := Finset.mem_range.mp hi
  exact gW_round (RlF R Ks L kB) sI (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64)
    _ P τ it hin.1
    (fun hns' => csW_round (fun c => Wf (c + o)) (fun _ => hW _) (cs i) (sk i) (hsk i hi') εmax (hR i hi')
      (hε i hi')
      (fun P k c _ _ _ _ hc _ _ _ _ hr => absurd hr (hrel i hi' P c (List.mem_of_getElem? hc) _))
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns')
    (fun h => hns ⟨i, hi', h⟩)

/-- **The cap at a bounded run-rule union window**: `n·εmax`. -/
theorem bURB_e (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    ∀ τ it, Wd.e w τ it ≤ (n : ℝ≥0∞) * εmax := by
  intro τ it
  rw [hw.e_eq]
  calc ∑ i ∈ Finset.range n, csE (fun c => Wf (c + o)) (sk i) εmax (toTF R Ks L off o) τ it
      ≤ ∑ _i ∈ Finset.range n, εmax := Finset.sum_le_sum (fun i _ => csE_le _ _ _ _ τ it)
    _ = (n : ℝ≥0∞) * εmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`hstab` at a bounded run-rule union window** (each schedule's one-key stability; the range's lower bound). -/
theorem bURB_stab (hoff : off kB = o) (hwin : ∀ i < n, ∀ P, ∀ c ∈ cs i P, sI < c.a)
    (hstab0 : ∀ i < n, ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = sI → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs i P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs i P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  have h1 := fun i (hi : i < n) => gW_stab (chainEncB kB domain hs L hL)
    ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB)
    (forestJ_start kB domain hs hL (Wd.root w) hw.root_eq)
    (forest_link_rel R Ks L st hinj hst kB domain hs hL (Wd.root w))
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kB o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) (cs i) sI (hwin i hi) (hstab0 i hi) H P P' τ qs hc hin.1 hq hpre hans
  exact ⟨exists_congr (fun i => and_congr_right (fun hi => (h1 i hi).1)),
    fun it ds => exists_congr (fun i => and_congr_right (fun hi => (h1 i hi).2 it ds))⟩

/-- **`hcov` at a bounded run-rule union window** (as `CBBRB.bRB_cov`: past the first `sH` heads the chain has at
least `sI` items; a strict prefix of the heads has fewer than `eI`). -/
theorem bURB_cov (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w) :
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

/-- **`hEv` at a bounded run-rule union window**: the end-escape of ONE schedule `j < n` on block `k`'s chain under
`pr.W`, at the run log, is the window's event. -/
theorem bURB_ev (hL64 : L < 2 ^ 64) (hoff : off kB = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hwin : ∀ i < n, ∀ P, ∀ c ∈ cs i P, sI < c.a) (hsI : pr.hdrLen ≤ sI)
    (hw : IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax Wd f w)
    (Ap : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (j : ℕ) (hj : j < n)
    (hok : OKRB (L := L) R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f (Ap.run G)))
    (hsh : Link.fullSq J.P 0 (f (Ap.run G)).2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t)
    (hE : csSt pr.W (cs j) (fun it : ItB L => it.1)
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
  refine ⟨fun hx => ?_, ⟨j, hj, (bR_event R Ks pr hL64 st hinj hst kB hk domain hs hL (Wd.root w) hw.root_eq off o
    hoff Wf hW hW64 hWr (cs j) sI sH (hwin j hj) hsI G _ (f (Ap.run G)) hok.1.1 hsh (Zh (f (Ap.run G))) hok.1.2.1
    hok.1.2.2.1 hok.1.2.2.2.le hnr hE).2⟩⟩
  obtain ⟨i, hi, h⟩ := hx
  exact bR_start R Ks st hinj hst kB off o Wf hW hW64 (cs i) sI (hwin i hi) (Wd.root w) G _ _ hok.1.2.2.2.le h

end Plug

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs

/-- The component's non-vacuity (gate convention): the union bound `bURB_round` instantiates at two copies of the
one-round schedule (`WinBU.bu_round`), its escape set's member (digest `0`), the evaluated bound `2·(1/64) < 1`, and
the bounded range holding at two items of `[1, 3)` and failing at three. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := csInB 1 3 [(0 : ℕ), 1]
  honestAccepts b := b ∈ {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1
    ∧ ¬ csInB 1 3 [(0 : ℕ), 1, 2]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, fxB_in, bu_mem, bu_round, bu_lt_one, fxB_out.1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB
