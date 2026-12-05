/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W2: **the window core of a sub-protocol schedule
on one root** (`CountW16Chain`'s per-position composition, pre-lift), in the form `WinRun.run_chain_sound_F` /
`RunFS.Wins` takes.

A schedule `cs P` of sub-protocols (`CSub`, reading the log `P`) on a chain `E` with steps `S` (`StepsOK`), all windows
after the first `s` entries (`s < c.a`), stable once those `s` entries are logged. Its window:

* `csIn s its := s ≤ its.length` (the chain suffix after `s` items; the run's `inW`);
* `csSt W cs toT P τ := everSt W (cs P) (τ.map (toTE toT))` (doomed at some step's end, alive now: the run's `St`);
* `csE W sk εmax toT τ it := chargeC W sk εmax (τ.map (toTE toT)) (toT it)` (the run's `e`), `csE_le` (`≤ εmax`).

Facts (each the field of `RunFS.Wins` / premise of `run_chain_sound_F` it names):
* **`csW_round`** (`hround`): from a not-escaped chain of whole steps, a uniform step escapes with probability at most
  `csE` (`CountW16Chain.codeRbr_step_pos` with `everSt_rbr_pos`, `allSt_rbr_pos`);
* **`csW_stab`** (`hstab`, step-local): on a logged chain of `E` in the window, the state is the same at two logs one
  extending the other, before and after any step (`everSt_congr_pre` from the schedule's stability at `s` entries);
* **`csW_cov`** (`hcov`): every step after the first `s` heads is in the window (each head has at least one item);
* **`csW_start`** (STARTS NOT ESCAPED): a chain of at most `s` entries is not escaped (every window is later);
  `csW_start_heads`: at the chain of the first `s` heads when those heads have at most `s` items;
* **`csW_end`** (the component event's cover): a sub-protocol entering its window doomed (`c.a`, a whole step, its
  state false, not released) with every sub-protocol alive at the chain's end is an escape at the end.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-round schedule `c1Cs` on digests `Fin 64` (one squeeze of width
one, alive iff its digest is `0`, error `1/64`, window at entry `1`): its round bound (`c1_rbr`); the empty chain `[]`
is not escaped (`c1_start`, by `csW_start`); the one-entry chain `tau0 = [(sq1 0, 0)]` is doomed and not escaped
(`c1_tau0_not`); the two-entry chain `[(sq1 0, 0), (sq1 1, 0)]` escapes (`c1_end`, by `csW_end`); `csW_round`
applied at `tau0` and the next squeeze `sq1 1` (`c1Round`) bounds the escape set, which has a member (`c1_set_mem`:
digest `0`), by `chargeC ≤ 1/64 < 1` (`c1_bound_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.CountW16Chain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs

open ZK60.Sound
open ZK60.Exec
open scoped ENNReal

/-! ## 1. The window of a schedule -/

section Core

variable {D It' : Type} [Fintype D] [Nonempty D] [DecidableEq D] {Q : Type}

/-- **The window's range**: chain prefixes of at least `s` items. -/
def csIn (s : ℕ) (its : List It') : Prop := s ≤ its.length

/-- **The window's state**: the schedule (at the log `P`) was doomed at some step's end and is alive now. -/
def csSt (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT : It' → TItem) (P : List (Q × D))
    (τ : List (It' × D)) : Prop :=
  everSt W (cs P) (τ.map (toTE toT))

/-- **The window's per-step error**: the charge of the sub-protocols whose round the step starts, capped. -/
noncomputable def csE (W : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞) (toT : It' → TItem) (τ : List (It' × D))
    (it : It') : ℝ≥0∞ :=
  chargeC W sk εmax (τ.map (toTE toT)) (toT it)

theorem csE_le (W : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞) (toT : It' → TItem) (τ : List (It' × D)) (it : It') :
    csE W sk εmax toT τ it ≤ εmax :=
  chargeC_le_max W sk εmax _ _

/-- **`hround`**: from a not-escaped chain of whole steps, a uniform step escapes with probability at most `csE`. -/
theorem csW_round (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D)) (sk : List CSk)
    (hsk : ∀ P, (cs P).map CSub.sk = sk) (εmax : ℝ≥0∞) (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε)
    (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hframe : ∀ (P : List (Q × D)) (k : ℕ) (c : CSub D) (τ : List (TItem × D)) (h : TItem) (ks : List UInt64)
      (ds : List D), (cs P)[k]? = some c → tRem W τ = some 0 → ks.length + 1 = tWd W h →
      ds.length = ks.length + 1 → ¬ subSt W c τ → c.rel (τ ++ stE h ks ds) →
        ∃ k' c', k < k' ∧ (cs P)[k']? = some c' ∧ ¬ subSt W c' τ)
    (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S) (P : List (Q × D)) (τ : List (It' × D)) (it : It')
    (hbd : ∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items) (hns : ¬ csSt W cs toT P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure {b | csSt W cs toT P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W sk εmax toT τ it := by
  have hE : CodeRbrE W (everSt W (cs P)) (chargeC W sk εmax) := by
    have h := everSt_rbr_pos W (cs P) _ (allSt_rbr_pos W hW (cs P) εmax (hR P) (hε P) (hframe P))
    rwa [hsk P] at h
  exact codeRbr_step_pos W toT S hS hE τ it hbd hns

/-- **`hstab`** (step-local): on a logged chain of `E` in the window, the state agrees at two logs, one extending the
other, before and after any step; from the schedule's stability once the first `s` entries are logged. -/
theorem csW_stab (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT : It' → TItem) (S : Steps It')
    (E : ChainEnc It' Q D) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hstab0 : ∀ (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q), E.Chain H τ qs →
      τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ ext : List (TItem × D),
          allSt W (cs P) (τ.map (toTE toT) ++ ext) ↔ allSt W (cs P') (τ.map (toTE toT) ++ ext))
    (H : Q → D) (P P' : List (Q × D)) (τ : List (It' × D)) (qs : List Q) (hc : E.Chain H τ qs)
    (hin : csIn s (τ.map Prod.fst)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P')
    (hans : ∀ e ∈ P', e.2 = H e.1) :
    (csSt W cs toT P τ ↔ csSt W cs toT P' τ)
      ∧ ∀ (it : It') (ds : List D), (csSt W cs toT P (τ ++ S.ents it ds) ↔ csSt W cs toT P' (τ ++ S.ents it ds)) := by
  have hs : s ≤ τ.length := by
    have h := hin
    unfold csIn at h
    rwa [List.length_map] at h
  have key : ∀ ext : List (It' × D), csSt W cs toT P (τ ++ ext) ↔ csSt W cs toT P' (τ ++ ext) := by
    intro ext
    obtain ⟨qs₀, hc₀, hq₀⟩ := chain_take E H hc s hs
    have hl0 : (τ.take s).length = s := by
      rw [List.length_take]
      omega
    have hsplit : (τ ++ ext).map (toTE toT) = (τ.take s).map (toTE toT) ++ ((τ.drop s ++ ext).map (toTE toT)) := by
      rw [← List.map_append, ← List.append_assoc, List.take_append_drop]
    unfold csSt
    rw [hsplit]
    exact everSt_congr_pre W (cs P) (cs P') s _ (by rw [List.length_map, hl0]) (hwin P) (hwin P')
      (hstab0 H P P' (τ.take s) qs₀ hc₀ hl0 (fun y hy => hq y (hq₀ y hy)) hpre hans) _
  refine ⟨?_, fun it ds => key _⟩
  have h := key []
  rwa [List.append_nil] at h

/-- **`hcov`**: every step after the first `s` heads lies in the window. -/
theorem csW_cov (S : Steps It') (s : ℕ) (hd pre : List It') (it : It') (post : List It')
    (_h : hd = pre ++ it :: post) (hs : s ≤ pre.length) : csIn s (pre.flatMap S.items) := by
  unfold csIn
  refine hs.trans ?_
  clear _h hs
  induction pre with
  | nil => exact Nat.zero_le _
  | cons a pre ih =>
    rw [List.flatMap_cons, List.length_append, S.items_length, List.length_cons]
    have := S.wd_pos a
    omega

/-- **STARTS NOT ESCAPED**: a chain of at most `s` entries is not escaped (every sub-protocol's window is later). -/
theorem csW_start (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT : It' → TItem) (s : ℕ)
    (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (P : List (Q × D)) (τ : List (It' × D)) (hl : τ.length ≤ s) :
    ¬ csSt W cs toT P τ := by
  rintro ⟨-, j, hj, -, h2⟩
  apply h2
  refine allSt_short W (cs P) _ (fun c hc => ?_)
  have := hwin P c hc
  have h3 : ((τ.map (toTE toT)).take j).length ≤ τ.length := by
    rw [List.length_take, List.length_map]
    exact min_le_right _ _
  omega

/-- **STARTS NOT ESCAPED at the first `s` heads** (heads of at most `s` items before the window). -/
theorem csW_start_heads (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (toT : It' → TItem) (S : Steps It')
    (E : ChainEnc It' Q D) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) (P : List (Q × D)) (H : Q → D)
    (hd : List It') (hhd : ((hd.take s).flatMap S.items).length ≤ s) :
    ¬ csSt W cs toT P (E.chainFrom H [] ((hd.take s).flatMap S.items)) :=
  csW_start W cs toT s hwin P _ (by rw [ChainEnc.chainFrom_length, List.length_nil, zero_add]; exact hhd)

/-- **The component event's cover**: a sub-protocol entering its window doomed (at a whole step, state false, not
released) while every sub-protocol is alive at the chain's end is an escape at the end. -/
theorem csW_end (W : UInt64 → ℕ) (cs : List (CSub D)) (τ : List (TItem × D))
    (hdoom : ∃ (k : ℕ) (c : CSub D), cs[k]? = some c ∧ c.a ≤ τ.length ∧ tRem W (τ.take c.a) = some 0
      ∧ ¬ c.St (τ.take c.a) [] ∧ ¬ c.rel (τ.take c.a))
    (hall : allSt W cs τ) : everSt W cs τ := by
  obtain ⟨k, c, hc, ha, hal, hst, hrel⟩ := hdoom
  refine ⟨hall, c.a, ha, hal, fun h' => ?_⟩
  rcases h' k c hc with h1 | ⟨-, h1⟩ | h1
  · rw [List.length_take, min_eq_left ha] at h1
    omega
  · rw [List.take_take, min_self, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at h1
    exact hst h1
  · exact hrel h1

end Core

/-! ## 2. Fixtures: a one-round schedule -/

section Fix

/-- All squeezes have width one. -/
def w1 : UInt64 → ℕ := fun _ => 1

theorem w1_pos : ∀ k, 0 < w1 k := fun _ => Nat.one_pos

theorem w1_le : ∀ k, w1 k ≤ 2 ^ 64 := fun _ => Nat.one_le_two_pow

/-- The code's steps over items of at most `64` bytes, widths one. -/
noncomputable def s1 : Steps (ItB 64) := stepsB 64 w1 w1_pos w1_le

/-- A squeeze item. -/
def sq1 (k : UInt64) : ItB 64 := ⟨.squeeze k, trivial, by change 47 ≤ 64; omega⟩

/-- One round, one digest, no message. -/
def wcR1 : Rounds := ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩

/-- The error `1/64`. -/
noncomputable def wcE1 : ℝ≥0∞ := ((1 : ℕ) : ℝ≥0∞) / ((64 : ℕ) : ℝ≥0∞)

/-- **One sub-protocol**: window at `1`, one round, alive iff the round's digest is `0`, never released. -/
noncomputable def c1 : CSub (Fin 64) := ⟨1, wcR1, wcE1, fun _ ptr => ∃ m, ptr = [(m, [0])], fun _ => False⟩

/-- **The one-round schedule** (the log is not read). -/
noncomputable def c1Cs : List (Unit × Fin 64) → List (CSub (Fin 64)) := fun _ => [c1]

theorem wcOfFn_one (b : Fin 1 → Fin 64) : List.ofFn b = [b 0] := by simp [List.ofFn_succ]

/-- **The round bound**: from no round read, one digest is `0` with probability `1/64`. -/
theorem c1_rbr : RbrWide c1.R.n c1.R.w c1.St c1.ε := by
  refine ⟨fun x τ m hl hns => ?_⟩
  classical
  have hl1 : τ.length < 1 := hl
  have hτ : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hτ
  show (PMF.uniformOfFintype (Fin 1 → Fin 64)).toOuterMeasure {b | ∃ m', [] ++ [(m, List.ofFn b)] = [(m', [0])]}
    ≤ wcE1
  have hset : {b : Fin 1 → Fin 64 | ∃ m', [] ++ [(m, List.ofFn b)] = [(m', [0])]} ⊆ {b | b 0 = 0} := by
    rintro b ⟨m', hm⟩
    rw [wcOfFn_one] at hm
    simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at hm
    exact hm.2
  refine (MeasureTheory.measure_mono hset).trans ?_
  rw [prob_uniform_eq_card (fun b : Fin 1 → Fin 64 => b 0 = 0)]
  have hc : (Finset.univ.filter (fun b : Fin 1 → Fin 64 => b 0 = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext b
    simp [funext_iff, Fin.forall_fin_one]
  rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
  exact le_rfl

/-- The doomed chain: one squeeze, digest `0`. -/
def tau0 : List (ItB 64 × Fin 64) := [(sq1 0, 0)]

theorem c1_cRd_nil : cRd wcR1 w1 ([] : List (TItem × Fin 64)) = some ([], none, []) := rfl

theorem c1_cRd_one : cRd wcR1 w1 [(TItem.squeeze 1, (0 : Fin 64))] = some ([([], [0])], none, []) := rfl

theorem c1_tRem : tRem w1 [(TItem.squeeze 0, (0 : Fin 64))] = some 0 := rfl

/-- **Doomed at its window**: after the one squeeze, no round is read, so `c1` is not alive. -/
theorem c1_not_all : ¬ allSt w1 [c1] [(TItem.squeeze 0, (0 : Fin 64))] := by
  intro h
  rcases h 0 c1 rfl with h1 | ⟨-, h1⟩ | h1
  · simp [c1] at h1
  · have hd : ([(TItem.squeeze 0, (0 : Fin 64))].drop c1.a) = [] := rfl
    rw [hd] at h1
    change liftC _ (cRd wcR1 w1 ([] : List (TItem × Fin 64))) at h1
    rw [c1_cRd_nil] at h1
    obtain ⟨m, hm⟩ := h1
    cases hm
  · exact h1

/-- **The window is not escaped at the doomed chain** (`csSt` needs `allSt`). -/
theorem c1_tau0_not : ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] tau0 := fun h => c1_not_all h.1

/-- **The escape**: one more squeeze with digest `0` revives `c1`, which was doomed at its window (`csW_end`). -/
theorem c1_end : csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ [(sq1 1, 0)]) := by
  unfold csSt
  have hm : (tau0 ++ [(sq1 1, 0)]).map (toTE (fun it : ItB 64 => it.1))
      = [(TItem.squeeze 0, (0 : Fin 64)), (TItem.squeeze 1, 0)] := rfl
  rw [hm]
  refine csW_end w1 [c1] _ ⟨0, c1, rfl, by decide, c1_tRem, ?_, fun h => h⟩ ?_
  · rintro ⟨m, hm⟩
    cases hm
  · intro k c hc
    have hk : k = 0 := by
      rcases k with _ | k
      · rfl
      · simp at hc
    subst hk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    refine Or.inr (Or.inl ⟨c1_tRem, ?_⟩)
    change liftC _ (cRd wcR1 w1 [(TItem.squeeze 1, (0 : Fin 64))])
    rw [c1_cRd_one]
    exact ⟨[], rfl⟩

/-- **Not escaped before the window** (`csW_start` at `s = 0`). -/
theorem c1_start : ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] ([] : List (ItB 64 × Fin 64)) :=
  csW_start w1 c1Cs _ 0 (fun _ c hc => by rw [c1Cs, List.mem_singleton] at hc; subst hc; decide) [] [] le_rfl

theorem c1_stepsOK : StepsOK w1 (fun it : ItB 64 => it.1) s1 := stepsB_ok 64 w1 w1_pos w1_le

theorem c1_hbd : ∃ hs : List (ItB 64), tau0.map Prod.fst = hs.flatMap s1.items := ⟨[sq1 0], rfl⟩

/-- **`csW_round` at the doomed chain `tau0` and the next squeeze**: the escape set's probability is at most the
step's charge. -/
theorem c1Round :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  csW_round w1 w1_pos c1Cs [c1.sk] (fun _ => rfl) wcE1 (fun _ c hc => by
      rw [c1Cs, List.mem_singleton] at hc; subst hc; exact c1_rbr)
    (fun _ c hc => by rw [c1Cs, List.mem_singleton] at hc; subst hc; exact le_rfl)
    (fun _ _ c _ _ _ _ hc _ _ _ _ hrel => by
      rw [c1Cs] at hc
      have hm := List.mem_of_getElem? hc
      rw [List.mem_singleton] at hm
      subst hm
      exact absurd hrel id)
    _ s1 c1_stepsOK [] tau0 (sq1 1) c1_hbd c1_tau0_not

/-- **The escape set has a member**: the digest `0`. -/
theorem c1_set_mem :
    (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64) ∈
      {b | csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))} := by
  have he : s1.ents (sq1 1) (List.ofFn (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64)) = [(sq1 1, 0)] := rfl
  show csSt w1 c1Cs _ [] (tau0 ++ s1.ents (sq1 1) (List.ofFn (fun _ => 0 : Fin (s1.wd (sq1 1)) → Fin 64)))
  rw [he]
  exact c1_end

/-- **The evaluated bound is below `1`**: the charge is at most `1/64`. -/
theorem c1_bound_lt_one : csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1 := by
  refine lt_of_le_of_lt (csE_le w1 [c1.sk] wcE1 _ tau0 (sq1 1)) ?_
  rw [wcE1]
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  exact Nat.cast_lt.mpr (by decide)

/-- The component's non-vacuity (gate convention): at the one-round schedule, the doomed chain is not escaped
(`c1_tau0_not`) and not escaped before the window (`c1_start`), `csW_round` bounds its escape set (`c1Round`), which has
a member (`c1_set_mem`), at a charge below `1` (`c1_bound_lt_one`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ csSt w1 c1Cs (fun it : ItB 64 => it.1) [] ([] : List (ItB 64 × Fin 64))
  honestAccepts b := b ∈ {b | csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
      {b | csSt w1 c1Cs (fun it : ItB 64 => it.1) [] (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 [c1.sk] wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, c1_start⟩, c1_set_mem, c1Round, c1_bound_lt_one⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
