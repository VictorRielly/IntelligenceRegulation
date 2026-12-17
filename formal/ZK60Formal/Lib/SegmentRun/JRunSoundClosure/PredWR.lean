/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane: **the widened prediction bad event** of the
coordinator's ruling on the reduction lane's `hroot` proposal (the single permitted widening of `PredW.PredW`): the
digest set also holds the root `rt` reads off the log prefix (at S: the root decoded from the prover's output, which
the prover's part of the log determines). Outside it, the replay answers that root only where the prover's log does,
so `PreWG.preWC_good`'s input `hroot` holds for EVERY replay.

* **`outOfLog A P`**: the output of `A` read off a log (follow `A`'s questions along `P`'s answers);
  **`outOfLog_append`**: on `A`'s own log followed by anything, it is `A`'s output;
* **`rtOf A rootOf P`** `:= (outOfLog A P).bind rootOf` (the root read off a log prefix);
* **`PredWR qa rt Lg`** `:= FreshHit (digsP qa ∪ rt) Lg`; **`predW_le_predWR`** (`PredW` implies it);
  **`predWR_card`** (at most `2·qa + 1` digests);
* **`predWR_prob_le_256`**: for a computation of at most `qa + qp` queries,
  `Pr[PredWR] ≤ (qa + qp)·(2·qa + 1) / 2^256`; **`predWR_units`**: at `1 ≤ qa` and `qa + qp ≤ 2^126` this is at most
  `qa·uJ` (ONE UNIT PER QUERY; the constant's fixed part and per-query term are unchanged);
* **`rootAns_good`**: outside `PredWR`, every appended answer equal to a root `rt` reads off every extension of the
  prefix is a prefix answer; **`preWC_goodR`**: `PreWG.preWC_good` with `hroot` discharged, for any prover, any replay
  and any root reader `rt` with `rt (prover log ++ Y) = some r`.

No premise carries a conclusion: the event is a property of the log; the bound holds for every bounded computation;
`hrt` is a fact about the reader (at S: `outOfLog_append`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the event has a member (a one-entry log whose fresh answer is the root
the reader names, with no prover digest), and the evaluated bound at `qa = qp = 1` is below `1`; failure control: the
empty log is not a member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PreWG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EpsUnS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredW (digs2 digsP PredW digsP_card)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)

/-! ## 1. The output read off a log -/

section Out

variable {Q D : Type} [DecidableEq Q]

/-- **The output of `A` read off a log**: follow `A`'s questions along the log's answers. -/
def outOfLog {α : Type} : OC Q D α → List (Q × D) → Option α
  | .ret a, _ => some a
  | .ask _ _, [] => none
  | .ask i c, e :: P => if e.1 = i then outOfLog (c e.2) P else none

/-- **On `A`'s own log followed by anything, it is `A`'s output.** -/
theorem outOfLog_append {α : Type} (G : Q → D) (A : OC Q D α) (X : List (Q × D)) :
    outOfLog A ((A.runLog G).2 ++ X) = some (A.run G) := by
  induction A with
  | ret a => rfl
  | ask i c ih =>
    show outOfLog (.ask i c) ((i, G i) :: (((c (G i)).runLog G).2 ++ X)) = some ((c (G i)).run G)
    simp only [outOfLog, ite_true]
    exact ih (G i)

/-- **The root read off a log prefix**: `rootOf` of the output of `A` read off it. -/
def rtOf {α : Type} (A : OC Q D α) (rootOf : α → Option D) (P : List (Q × D)) : Option D :=
  (outOfLog A P).bind rootOf

theorem rtOf_append {α : Type} (G : Q → D) (A : OC Q D α) (rootOf : α → Option D) (X : List (Q × D)) :
    rtOf A rootOf ((A.runLog G).2 ++ X) = rootOf (A.run G) := by
  unfold rtOf
  rw [outOfLog_append, Option.bind_some]

end Out

/-! ## 2. The widened event and its bound -/

section Ev

variable {L : ℕ}

/-- **THE WIDENED PREDICTION BAD EVENT**: a query, asked the first time, is answered by a digest of the prover's part
or by the root `rt` reads off the log before it. -/
def PredWR (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (Lg : List (QB L × Dig)) : Prop :=
  FreshHit (fun P => digsP qa P ∪ (rt P).toFinset) Lg

/-- **`PredW` implies the widened event.** -/
theorem predW_le_predWR (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (Lg : List (QB L × Dig))
    (h : PredW qa Lg) : PredWR qa rt Lg := by
  obtain ⟨t, e, h1, h2, h3⟩ := h
  exact ⟨t, e, h1, h2, Finset.mem_union_left _ h3⟩

/-- **At most `2·qa + 1` digests.** -/
theorem predWR_card (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (P : List (QB L × Dig)) :
    (digsP qa P ∪ (rt P).toFinset).card ≤ 2 * qa + 1 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := digsP_card qa P
  have h2 : (rt P).toFinset.card ≤ 1 := by
    cases rt P <;> simp
  omega

/-- **ITS BOUND**: `Pr[PredWR] ≤ (qa + qp)·(2·qa + 1) / 2^256` for a computation of at most `qa + qp` queries. -/
theorem predWR_prob_le_256 {α : Type} (A : OC (QB L) Dig α) (qa qp : ℕ) (hA : A.Bounded (qa + qp))
    (rt : List (QB L × Dig) → Option Dig) :
    prH (fun G => PredWR qa rt (A.runLog G).2) ≤ (((qa + qp) * (2 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have h := freshHit_prob_le A (qa + qp) hA (fun P => digsP qa P ∪ (rt P).toFinset) (fun _ => 2 * qa + 1)
    (fun P => predWR_card qa rt P)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  have hdig : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  rw [hdig] at h
  exact_mod_cast h

/-- **ONE UNIT PER QUERY**: at `1 ≤ qa` and `qa + qp ≤ 2^126`, `(qa + qp)·(2·qa + 1) / 2^256 ≤ qa·uJ`. -/
theorem predWR_units (qa qp : ℕ) (hqa : 1 ≤ qa) (h : qa + qp ≤ 2 ^ 126) :
    (((qa + qp) * (2 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ (qa : ℝ≥0∞) * uJ := by
  have h' : qa + (qa + 2 * qp) ≤ 2 ^ 127 := by
    have : (2 : ℕ) ^ 127 = 2 * 2 ^ 126 := by norm_num
    omega
  have hn : (qa + qp) * (2 * qa + 1) ≤ (qa + (qa + 2 * qp)) * (2 * qa) := by
    have e : (qa + (qa + 2 * qp)) * (2 * qa) = (qa + qp) * (2 * qa) + (qa + qp) * (2 * qa) := by ring
    rw [e, Nat.mul_add, Nat.mul_one]
    have : qa + qp ≤ (qa + qp) * (2 * qa) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine le_trans ?_ (EpsUnS.predW_units qa (qa + 2 * qp) h')
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hn) _

end Ev

/-! ## 3. Outside the widened event the replay answers the root only where the prover does -/

section Good

variable {L : ℕ}

/-- **On `¬ PredWR`, an appended answer equal to the root the reader names on every extension of the prefix is a
prefix answer** (for an oracle-consistent log). -/
theorem rootAns_good (G : QB L → Dig) (P X : List (QB L × Dig)) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig)
    (r : Dig) (hG : ∀ e ∈ P ++ X, e.2 = G e.1) (hrt : ∀ Y, rt (P ++ Y) = some r) (hnp : ¬ PredWR qa rt (P ++ X))
    (e : QB L × Dig) (he : e ∈ X) (her : e.2 = r) : ∃ e' ∈ P, e'.2 = r := by
  have hmem : e.1 ∈ (P ++ X).map Prod.fst := List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
  obtain ⟨t0, e0, h0, h01, hfresh⟩ := exists_first hmem
  have he0 : e0 ∈ P ++ X := List.mem_of_getElem? h0
  have hans : e0.2 = r := by
    rw [hG e0 he0, h01, ← hG e (List.mem_append_right _ he), her]
  by_cases ht : t0 < P.length
  · refine ⟨e0, ?_, hans⟩
    rw [List.getElem?_append_left ht] at h0
    exact List.mem_of_getElem? h0
  · exfalso
    apply hnp
    refine ⟨t0, e0, h0, by rw [h01]; exact hfresh, ?_⟩
    have htk : (P ++ X).take t0 = P ++ X.take (t0 - P.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    show e0.2 ∈ digsP qa _ ∪ (rt _).toFinset
    rw [htk, hrt, hans]
    exact Finset.mem_union_right _ (Option.mem_toFinset.mpr rfl)

variable (tags : Role → MTag) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)

/-- **THE GUARDED `hPreW` WITH `hroot` DISCHARGED** (the widened event): for a prover `Adv` whose log has at most `qa`
entries, a replay `Rp` and a root reader `rt` naming `r` on every extension of the prover's log, outside
`PredWR qa rt` on the combined log, the W2 table at `r` read on the combined log is the one read on the prover's
log. -/
theorem preWC_goodR {α β : Type} (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L)
    (Adv : OC (QB L) Dig α) (Rp : α → OC (QB L) Dig β) (qa : ℕ) (G : QB L → Dig)
    (hP : (Adv.runLog G).2.length ≤ qa) (rt : List (QB L × Dig) → Option Dig) (r : Dig)
    (hrt : ∀ Y, rt ((Adv.runLog G).2 ++ Y) = some r)
    (hnp : ¬ PredWR qa rt ((Adv.bind Rp).runLog G).2) :
    Vw2AS tags L h64 U ro depth k rows nw hr ((Adv.bind Rp).runLog G).2 r
      = Vw2AS tags L h64 U ro depth k rows nw hr (Adv.runLog G).2 r := by
  have hlog := OC.runLog_bind G Adv Rp
  have hG : ∀ e ∈ (Adv.runLog G).2 ++ ((Rp (Adv.run G)).runLog G).2, e.2 = G e.1 := by
    rw [← hlog]
    exact PreWG.runLog_ans G _
  rw [hlog] at hnp ⊢
  refine PreWG.vw2AS_append_good tags h64 U ro depth k rows nw hr G _ _ r qa hP hG
    (fun h => hnp (predW_le_predWR qa rt _ h)) ?_
  intro e he her
  exact rootAns_good G _ _ qa rt r hG hrt hnp e (List.mem_of_mem_take he) her

end Good

/-! ## Non-vacuity -/

section NonVac

/-- The node-shaped query bytes of `PredW`'s fixture. -/
def rFxLog : List (QB 64 × Dig) := [((none, PredW.predFxBytes), zeroDig)]

/-- The reader naming the zero digest on every prefix. -/
def rFxRt : List (QB 64 × Dig) → Option Dig := fun _ => some zeroDig

theorem rFx_member : PredWR 0 rFxRt rFxLog := by
  refine ⟨0, ((none, PredW.predFxBytes), zeroDig), rfl, by simp, ?_⟩
  exact Finset.mem_union_right _ (Option.mem_toFinset.mpr rfl)

theorem rFx_empty : ¬ PredWR (L := 64) 0 rFxRt [] := by
  rintro ⟨t, e, h, -, -⟩
  simp at h

theorem rFx_bound_lt : ((((1 + 1) * (2 * 1 + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1 := by
  rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  norm_num

/-- Honest: the event has a member (its fresh answer is the reader's root, with no prover digest) and the evaluated
bound at `qa = qp = 1` is below `1`; control: the empty log is not a member. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := PredWR 0 rFxRt rFxLog ∧ ((((n + n) * (2 * n + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1
    ∧ ¬ PredWR (L := 64) 0 rFxRt []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, rFx_member, rFx_bound_lt, rFx_empty⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR
