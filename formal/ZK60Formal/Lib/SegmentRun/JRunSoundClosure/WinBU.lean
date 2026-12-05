/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W16: **the union window on a block root**
(several schedules with a common start in ONE window of `RelInst.JWin`), for the layered define windows: the `nR`
relation layers of a block (one `JBW.rel` window), the IO schedule (`n = 1`), and the helper layers of LogUp.

J6's relation event is covered by `JBlockRel.cover_layersJ`: SOME layer `i < nR` wins against its define draws. The
layers cannot be joined into one schedule (the state "every sub-protocol alive" would need the later layers' vanishing,
which `hvR` gives only once the earlier layers' start claims hold), so the window's state is the DISJUNCTION of the
layers' guarded states, and its per-step error the SUM of their charges (the A1 cap `nR·ε_Rel`).

* `union_le`: the outer measure of `{b | ∃ i < n, A i b}` is at most `∑_{i<n} μ {b | A i b}`;
* **`IsBUWin`** (data equations: root, range `csIn s`, state `∃ i < n, gSt … (cs i) …`, heads `WinBF.headsF`, error
  `∑_{i<n} csE … (sk i) εmax …`), **`bUPlug_round`** (`hround`, from each schedule's round facts and the union bound),
  `bUPlug_e` (cap `n·εmax`), **`bUPlug_stab`**, `bUPlug_cov`;
* `bF_start` (every schedule after `s` entries is not escaped at the first `s` heads of `headsF`, no event needed),
  **`bUPlug_ev`** (`hEv`: one schedule's end-escape on block `k`'s chain under `pr.W` is the union window's event).

Named premises (as `WinBF`'s, per schedule; none carries a conclusion): `hoff`, `hWr`, `s ≤ hdrLen + 16`, each
schedule's window after `s` and its round facts and one-key stability.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the union bound at two copies of `WinCs`'s one-round schedule
(`bu_round`: the escape set of the union at `WinCs.tau0` and the next squeeze is at most the sum of the two charges),
its member (`bu_mem`: digest `0`), and the evaluated bound `2·(1/64) < 1` (`bu_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open scoped ENNReal

/-! ## 1. The union bound -/

/-- **The union bound** over `i < n`. -/
theorem union_le {β : Type} (μ : MeasureTheory.OuterMeasure β) (n : ℕ) (A : ℕ → β → Prop) :
    μ {b | ∃ i < n, A i b} ≤ ∑ i ∈ Finset.range n, μ {b | A i b} := by
  refine le_trans (MeasureTheory.measure_mono (fun b (hb : ∃ i < n, A i b) => ?_))
    (MeasureTheory.measure_biUnion_finset_le (Finset.range n) (fun i => {b | A i b}))
  obtain ⟨i, hi, h⟩ := hb
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h⟩

/-! ## 2. The start on a block root -/

section Start

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **A block root's window is not escaped at its first `s` heads** (every sub-protocol after `s` entries; the first
`s ≤ hdrLen + 16` heads of `headsF` are single items under the forest rule). -/
theorem bF_start (hL64 : L < 2 ^ 64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64)
    (o : UInt64) (hoff : off kB = o) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (cs : List (QB L × Dig) → List (CSub Dig)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hs16 : s ≤ pr.hdrLen + 16) (c : ι) (G : QB L → Dig) (RL : List (QB L × Dig)) (jo : JOut)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hnr : ∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr jo)), ¬ rekeyShaped R t) :
    ¬ gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) cs (toTF R Ks L off o) RL
        (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
          (((headsF R Ks pr kB hk jo).take s).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  refine gW_start ((forestJ R Ks L st hinj hst).toEnc c) (RlF R Ks L kB) _ cs _ (stepsF R Ks L off Wf hW hW64) s
    hwin RL G _ ?_
  by_cases hgood : GoodOJ pr L jo
  · rw [headsF_good R Ks pr kB hk jo hgood]
    have hok := bStpOK pr Wf o jo hgood.2.1 hsh hWr
    have hfit := hgood.2.2.2.1
    have hheads : ∀ t ∈ Link.stpHeads 0 (vSJ pr jo), ¬ rekeyShaped R t :=
      fun t ht => hnr t (Link.stpHeads_mem _ 0 _ hok t ht)
    have hfh : ∀ it ∈ Link.stpHeads 0 (vSJ pr jo), it.Ok ∧ it.len ≤ L :=
      fun it hit => opItems_fit L hL64 0 _ hfit it (Link.stpHeads_mem _ 0 _ hok it hit)
    have hsl : s ≤ (jAllOps J.P J.srcA J.srcH jo).length := by
      simp only [jAllOps, List.length_append, hgood.1, jRootOps_length]
      omega
    have e := congrArg List.length
      (flatMap_stepsF_val R Ks L off Wf hW hW64 ((liftF R Ks L kB hk (Link.stpHeads 0 (vSJ pr jo))).take s))
    rw [List.length_map] at e
    rw [e, wsMapTake, liftF_val, liftNK_take_len R L kB off o hoff Wf hW hW64 _ hheads s]
    exact (Link.heads_single L (fun c => Wf (c + o)) (fun _ => hW _) (fun _ => hW64 _) (jAllOps J.P J.srcA J.srcH jo)
      (Link.mStps pr.S jo.2.maskOpen) 0 s hsl hok hfh).le
  · unfold headsF
    rw [ite_eq_right hgood]
    simp

end Start

/-! ## 3. The union plug-in -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kB : Option Dig) (hk : Ks kB) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type}

/-- **Window `w` IS a block root's union window** of `n` schedules `cs i` (at the block prover) with a common start
`s` (data equations only): its state is some schedule's guarded state, its error the sum of their charges. -/
structure IsBUWin (n : ℕ) (cs : ℕ → List (QB L × Dig) → List (CSub Dig)) (sk : ℕ → List CSk) (εmax : ℝ≥0∞)
    (s : ℕ) (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (f : α → JOut) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s
  St_eq : Wd.St w = fun P τ => ∃ i < n, gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) P τ
  s_eq : Wd.s w = s
  heads_eq : Wd.heads w = fun a => headsF R Ks pr kB hk (f a)
  e_eq : Wd.e w = fun τ it =>
    ∑ i ∈ Finset.range n, csE (fun c => Wf (c + o)) (sk i) εmax (toTF R Ks L off o) τ it

variable {R Ks pr st hinj hst kB hk domain hs hL off o Wf hW hW64}
variable {n : ℕ} {cs : ℕ → List (QB L × Dig) → List (CSub Dig)} {sk : ℕ → List CSk} {εmax : ℝ≥0∞} {s : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {f : α → JOut} {w : W}

/-- **`hround` at a union window**: from each schedule's round facts, by the union bound. -/
theorem bUPlug_round (hsk : ∀ i < n, ∀ P, (cs i P).map CSub.sk = sk i)
    (hR : ∀ i < n, ∀ P, ∀ c ∈ cs i P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ i < n, ∀ P, ∀ c ∈ cs i P, c.ε ≤ εmax) (hrel : ∀ i < n, ∀ P, ∀ c ∈ cs i P, ∀ τ, ¬ c.rel τ)
    (hw : IsBUWin R Ks pr st kB hk domain hL off o Wf n cs sk εmax s Wd f w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  refine (union_le _ n (fun i b => gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) P
    (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b)))).trans (Finset.sum_le_sum (fun i hi => ?_))
  have hi' := Finset.mem_range.mp hi
  exact gW_round (RlF R Ks L kB) s (fun c => Wf (c + o)) (cs i) (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) _
    P τ it hin
    (fun hns' => csW_round (fun c => Wf (c + o)) (fun _ => hW _) (cs i) (sk i) (hsk i hi') εmax (hR i hi')
      (hε i hi')
      (fun P k c _ _ _ _ hc _ _ _ _ hr => absurd hr (hrel i hi' P c (List.mem_of_getElem? hc) _))
      (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns')
    (fun h => hns ⟨i, hi', h⟩)

/-- **The cap at a union window**: `n·εmax`. -/
theorem bUPlug_e (hw : IsBUWin R Ks pr st kB hk domain hL off o Wf n cs sk εmax s Wd f w) :
    ∀ τ it, Wd.e w τ it ≤ (n : ℝ≥0∞) * εmax := by
  intro τ it
  rw [hw.e_eq]
  calc ∑ i ∈ Finset.range n, csE (fun c => Wf (c + o)) (sk i) εmax (toTF R Ks L off o) τ it
      ≤ ∑ _i ∈ Finset.range n, εmax := Finset.sum_le_sum (fun i _ => csE_le _ _ _ _ τ it)
    _ = (n : ℝ≥0∞) * εmax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **`hstab` at a union window**, from each schedule's one-key stability at `s` entries of `chainEncB kB`. -/
theorem bUPlug_stab (hoff : off kB = o) (hwin : ∀ i < n, ∀ P, ∀ c ∈ cs i P, s < c.a)
    (hstab0 : ∀ i < n, ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (cs i P) (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (cs i P') (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsBUWin R Ks pr st kB hk domain hL off o Wf n cs sk εmax s Wd f w) :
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
    (fun c => Wf (c + o)) (cs i) s (hwin i hi) (hstab0 i hi) H P P' τ qs hc hin hq hpre hans
  exact ⟨exists_congr (fun i => and_congr_right (fun hi => (h1 i hi).1)),
    fun it ds => exists_congr (fun i => and_congr_right (fun hi => (h1 i hi).2 it ds))⟩

/-- **`hcov` at a union window** (`WinCs.csW_cov`). -/
theorem bUPlug_cov (hw : IsBUWin R Ks pr st kB hk domain hL off o Wf n cs sk εmax s Wd f w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s (Wd.heads w a) pre it post h hsw

/-- **`hEv` at a union window**: the end-escape of ONE schedule `j < n` on block `k`'s chain at the run log is the
union window's event (every schedule is not escaped at the start, `bF_start`; schedule `j` is escaped at the end,
`WinBF.bF_event`). -/
theorem bUPlug_ev (hL64 : L < 2 ^ 64) (hoff : off kB = o)
    (hWr : ∀ k, k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hwin : ∀ i < n, ∀ P, ∀ c ∈ cs i P, s < c.a) (hs16 : s ≤ pr.hdrLen + 16)
    (hw : IsBUWin R Ks pr st kB hk domain hL off o Wf n cs sk εmax s Wd f w) (Ap : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (j : ℕ) (hj : j < n)
    (hgood : GoodOJ pr L (f (Ap.run G)))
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
  refine ⟨fun hx => ?_, ⟨j, hj, (bF_event R Ks pr hL64 st hinj hst kB hk domain hs hL (Wd.root w) hw.root_eq off o
    hoff Wf hW hW64 hWr (cs j) s (hwin j hj) hs16 G _ (f (Ap.run G)) hgood hsh hnr hE).2⟩⟩
  obtain ⟨i, hi, h⟩ := hx
  exact bF_start R Ks pr hL64 st hinj hst kB hk off o hoff Wf hW hW64 hWr (cs i) s (hwin i hi) hs16 (Wd.root w) G _
    (f (Ap.run G)) hsh hnr h

end Plug

/-! ## Non-vacuity -/

section NonVac

/-- **The union bound at two copies of `WinCs`'s one-round schedule**, at the doomed chain `tau0` and the next
squeeze: at most the sum of the two charges (`WinCs.c1Round` for each). -/
theorem bu_round :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  (union_le _ 2 _).trans (Finset.sum_le_sum (fun _ _ => c1Round))

/-- **The union's escape set has a member**: digest `0`, through the first copy. -/
theorem bu_mem :
    (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64) ∈
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b} :=
  ⟨0, by decide, c1_set_mem⟩

/-- **The evaluated union bound is below `1`**: `2·(1/64)`. -/
theorem bu_lt_one : ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : ((2 : ℕ) : ℝ≥0∞) * csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
      ≤ ((2 : ℕ) : ℝ≥0∞) * wcE1 := by
    gcongr
    exact csE_le w1 [c1.sk] wcE1 _ tau0 (sq1 1)
  refine lt_of_le_of_lt hle ?_
  rw [wcE1, ← mul_div_assoc]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [Nat.cast_one, mul_one, one_mul]
  exact_mod_cast (by decide : (2 : ℕ) < 64)

/-- The component's non-vacuity (gate convention): the union bound at two copies of the one-round schedule, its
member, and the evaluated bound below `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] tau0
  honestAccepts b := b ∈ {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | ∃ i < 2, (fun (_ : ℕ) (b : Fin (s1.wd (sq1 1)) → Fin 64) =>
        csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))) i b}
      ≤ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ ∑ _i ∈ Finset.range 2, csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, c1_tau0_not, bu_mem, bu_round, bu_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinBU
