/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane: **the prediction bad event of the coordinator's
ruling on FINDING red-W, option (a)** (the census's W2 table read at the first later root is unchanged by the replay
outside this event).

* `digs2 e` (the 32-byte digests at offsets `0` and `32` of a query's bytes: the two children of a node-shaped query),
  `digsP qa P` (those of the first `qa` entries of a log: the prover's part when the prover asks at most `qa`
  queries), `digsP_card` (at most `2·qa`);
* **`PredW qa Lg`**: some entry of the log asks, the first time, a question whose answer is a digest of the prover's
  part (`Sound.FreshHit` at `digsP qa`): a later query answers a digest the prover's log already contains;
* **`predW_prob_le`**: for a computation making at most `qa + qp` queries,
  `Pr[PredW] ≤ (qa + qp)·(2·qa) / |Dig|` (`Sound.freshHit_prob_le`), and **`predW_prob_le_256`** with `|Dig| = 2^256`.
  At `qa + qp < 2^102` this is below `(qa + qp)·2^-153`, under one unit of `2^-128` per query; the constant's fixed part
  and per-query term each take at most `+1` unit.

No premise carries a conclusion: the event is a property of the log and the bound holds for every bounded computation.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the event has a member (a two-entry log whose second, fresh, answer is
the first entry's leading digest), and the evaluated bound at `qa = qp = 1` is below `1`; failure control: the empty
log is not a member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.SoundRO
import ZK60Formal.ExecSumcheckFS
import ZK60Formal.ExecMerkle
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PredW

open ZK60 ZK60.Sound ZK60.Exec
open scoped ENNReal

variable {L : ℕ}

/-- The digests at offsets `0` and `32` of a query's bytes (a node-shaped query's two children). -/
def digs2 (e : QB L × Dig) : List Dig :=
  (digOf? (e.1.2.1.take 32)).toList ++ (digOf? ((e.1.2.1.drop 32).take 32)).toList

theorem digs2_length (e : QB L × Dig) : (digs2 e).length ≤ 2 := by
  unfold digs2
  rw [List.length_append]
  have h1 : (digOf? (e.1.2.1.take 32)).toList.length ≤ 1 := by
    cases digOf? (e.1.2.1.take 32) <;> simp
  have h2 : (digOf? ((e.1.2.1.drop 32).take 32)).toList.length ≤ 1 := by
    cases digOf? ((e.1.2.1.drop 32).take 32) <;> simp
  omega

/-- The digests of the prover's part: those of the first `qa` entries. -/
def digsP (qa : ℕ) (P : List (QB L × Dig)) : Finset Dig := ((P.take qa).flatMap digs2).toFinset

theorem flatMap_digs2_length : ∀ P : List (QB L × Dig), (P.flatMap digs2).length ≤ 2 * P.length
  | [] => by simp
  | e :: P => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := digs2_length e
    have h2 := flatMap_digs2_length P
    omega

/-- **At most `2·qa` digests.** -/
theorem digsP_card (qa : ℕ) (P : List (QB L × Dig)) : (digsP qa P).card ≤ 2 * qa := by
  unfold digsP
  refine (List.toFinset_card_le _).trans ((flatMap_digs2_length _).trans ?_)
  have := List.length_take_le qa P
  omega

/-- **THE PREDICTION BAD EVENT**: a query, asked the first time, is answered by a digest of the prover's part. -/
def PredW (qa : ℕ) (Lg : List (QB L × Dig)) : Prop := FreshHit (digsP qa) Lg

/-- **ITS BOUND**: `Pr[PredW] ≤ (qa + qp)·(2·qa) / |Dig|` for a computation of at most `qa + qp` queries. -/
theorem predW_prob_le {α : Type} (A : OC (QB L) Dig α) (qa qp : ℕ) (hA : A.Bounded (qa + qp)) :
    prH (fun G => PredW qa (A.runLog G).2)
      ≤ (((qa + qp) * (2 * qa) : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
  have h := freshHit_prob_le A (qa + qp) hA (digsP qa) (fun _ => 2 * qa) (fun P => digsP_card qa P)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

/-- **The bound with `|Dig| = 2^256`.** -/
theorem predW_prob_le_256 {α : Type} (A : OC (QB L) Dig α) (qa qp : ℕ) (hA : A.Bounded (qa + qp)) :
    prH (fun G => PredW qa (A.runLog G).2) ≤ (((qa + qp) * (2 * qa) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have hdig : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  have h := predW_prob_le A qa qp hA
  rw [hdig] at h
  exact_mod_cast h

/-! ## Non-vacuity -/

section NonVac

/-- The zero digest's 64-byte node-shaped query bytes. -/
def predFxBytes : {l : List UInt8 // l.length ≤ 64} := ⟨zeroDig.toList ++ zeroDig.toList, by simp⟩

/-- A two-entry log: a node-shaped query, then a fresh question answered by its leading digest. -/
def predFxLog : List (QB 64 × Dig) := [((none, predFxBytes), zeroDig), ((some zeroDig, predFxBytes), zeroDig)]

theorem predFx_member : PredW 1 predFxLog := by
  refine ⟨1, ((some zeroDig, predFxBytes), zeroDig), rfl, ?_, ?_⟩
  · simp [predFxLog]
  · unfold digsP
    rw [List.mem_toFinset]
    decide

theorem predFx_empty : ¬ PredW (L := 64) 1 [] := by
  rintro ⟨t, e, h, -, -⟩
  simp at h

theorem predFx_bound_lt : ((((1 + 1) * (2 * 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1 := by
  rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  norm_num

/-- Honest: the event has a member and the evaluated bound at `qa = qp = 1` is below `1`; control: the empty log is
not a member. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := PredW n predFxLog ∧ ((((n + n) * (2 * n) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1
    ∧ ¬ PredW (L := 64) n []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, predFx_member, predFx_bound_lt, predFx_empty⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.PredW
