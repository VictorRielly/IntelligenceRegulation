/-
Profile J v2 (D109), lane J7b, the coordinator's ruling of about 15:36Z on the census guard (item 2, the census claim
terms' reader `SBLr.ancTs` outside the guard): **the widened prediction event `PredWR'`**, the single prediction event
of the final theorem (it replaces `PredWR.PredWR`).

The census reader cuts the log at the first absorb of the outer anchor (`LaterFamJ.absAny`: the digest of the absorbed
DATA, at byte `48 + |label|` of `absorbMsg`, outside `PredW.digs2`'s first 64 bytes). So the digest set also holds the
absorbed-data digest of each of the prover's first `qa` queries:

* `digs3 e := digs2 e ++ (absAny e.1).toList` (at most 3), **`digsP' qa P`** (those of the first `qa` entries, at most
  `3·qa`), **`PredWR' qa rt Lg`** `:= FreshHit (digsP' qa ∪ rt) Lg`;
* **`predWR_le_predWR'`** (the old event implies the new at the same log), **`predWR'_card`** (`≤ 3·qa + 1`);
* **`predWR'_prob_le_256`**: `Pr[PredWR'] ≤ (qa + qp)·(3·qa + 1) / 2^256` for a computation of at most `qa + qp`
  queries; **`predWR'_units`**: at `1 ≤ qa` and `qa + qp ≤ 2^126` it is at most `qa·uJ` (ONE UNIT PER QUERY, as
  `PredWR.predWR_units`; at `qa = 0` the unit form needs `1 ≤ qa`, the same edge as there);
* prefix monotonicity: **`freshHit_prefix`**, **`predWR'_prefix`** (`PredWR` on a log implies `PredWR'` on every
  extension) and **`bindRbC_prefix`** (the log of `A.bind PreOC` is a prefix of the census replay's
  `A.bind (RbC PreOC kJ J)`), so ONE census guard on the census replay's log pays the first-rung guard as well.

No premise carries a conclusion; the event is a property of the log, the bound holds for every bounded computation.
The constant is unchanged (still one unit per query, inside the existing prediction budget).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the event has a member (a fresh answer equal to the absorbed-data digest
of a prover query: a member of `PredWR'` that is NOT a member of `PredWR` with no reader root, so the widening is
load-bearing), and the evaluated bound at `qa = qp = 1` is below `1`; failure control: the empty log is no member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PredWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredW (digs2 digs2_length digsP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)

/-! ## 1. The widened digest set -/

section Ev

variable {L : ℕ}

/-- The digests a query names: its first two 32-byte words and, for an absorb, the absorbed data's digest. -/
def digs3 (e : QB L × Dig) : List Dig := digs2 e ++ (absAny e.1).toList

theorem digs3_length (e : QB L × Dig) : (digs3 e).length ≤ 3 := by
  unfold digs3
  rw [List.length_append]
  have h1 := digs2_length e
  have h2 : (absAny e.1).toList.length ≤ 1 := by cases absAny e.1 <;> simp
  omega

/-- **The digests of the prover's part, widened**: those of the first `qa` entries. -/
def digsP' (qa : ℕ) (P : List (QB L × Dig)) : Finset Dig := ((P.take qa).flatMap digs3).toFinset

theorem flatMap_digs3_length : ∀ P : List (QB L × Dig), (P.flatMap digs3).length ≤ 3 * P.length
  | [] => by simp
  | e :: P => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := digs3_length e
    have h2 := flatMap_digs3_length P
    omega

theorem digsP'_card (qa : ℕ) (P : List (QB L × Dig)) : (digsP' qa P).card ≤ 3 * qa := by
  unfold digsP'
  refine (List.toFinset_card_le _).trans ((flatMap_digs3_length _).trans ?_)
  have := List.length_take_le qa P
  omega

theorem digsP_sub (qa : ℕ) (P : List (QB L × Dig)) : digsP qa P ⊆ digsP' qa P := by
  intro d hd
  unfold digsP at hd
  unfold digsP'
  rw [List.mem_toFinset, List.mem_flatMap] at hd ⊢
  obtain ⟨e, he, hd⟩ := hd
  exact ⟨e, he, List.mem_append_left _ hd⟩

/-- **THE WIDENED PREDICTION BAD EVENT**: a query, asked the first time, is answered by a digest the prover's part
names (its first two words or its absorbed data) or by the root `rt` reads off the log before it. -/
def PredWR' (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (Lg : List (QB L × Dig)) : Prop :=
  FreshHit (fun P => digsP' qa P ∪ (rt P).toFinset) Lg

/-- **`PredWR` implies the widened event** at the same log. -/
theorem predWR_le_predWR' (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (Lg : List (QB L × Dig))
    (h : PredWR qa rt Lg) : PredWR' qa rt Lg := by
  obtain ⟨t, e, h1, h2, h3⟩ := h
  refine ⟨t, e, h1, h2, ?_⟩
  rcases Finset.mem_union.mp h3 with h | h
  · exact Finset.mem_union_left _ (digsP_sub qa _ h)
  · exact Finset.mem_union_right _ h

/-- **At most `3·qa + 1` digests.** -/
theorem predWR'_card (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) (P : List (QB L × Dig)) :
    (digsP' qa P ∪ (rt P).toFinset).card ≤ 3 * qa + 1 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := digsP'_card qa P
  have h2 : (rt P).toFinset.card ≤ 1 := by
    cases rt P <;> simp
  omega

/-- **ITS BOUND**: `Pr[PredWR'] ≤ (qa + qp)·(3·qa + 1) / 2^256` for a computation of at most `qa + qp` queries. -/
theorem predWR'_prob_le_256 {α : Type} (A : OC (QB L) Dig α) (qa qp : ℕ) (hA : A.Bounded (qa + qp))
    (rt : List (QB L × Dig) → Option Dig) :
    prH (fun G => PredWR' qa rt (A.runLog G).2) ≤ (((qa + qp) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have h := freshHit_prob_le A (qa + qp) hA (fun P => digsP' qa P ∪ (rt P).toFinset) (fun _ => 3 * qa + 1)
    (fun P => predWR'_card qa rt P)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  have hdig : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  rw [hdig] at h
  exact_mod_cast h

/-- **ONE UNIT PER QUERY**: at `1 ≤ qa` and `qa + qp ≤ 2^126`, `(qa + qp)·(3·qa + 1) / 2^256 ≤ qa·uJ`. -/
theorem predWR'_units (qa qp : ℕ) (hqa : 1 ≤ qa) (h : qa + qp ≤ 2 ^ 126) :
    (((qa + qp) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ (qa : ℝ≥0∞) * uJ := by
  have h' : qa + (qa + 2 * qp) ≤ 2 ^ 127 := by
    have : (2 : ℕ) ^ 127 = 2 * 2 ^ 126 := by norm_num
    omega
  have hn : (qa + qp) * (3 * qa + 1) ≤ (qa + (qa + 2 * qp)) * (2 * qa) := by
    have e : (qa + (qa + 2 * qp)) * (2 * qa) = (qa + qp) * (4 * qa) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  refine le_trans ?_ (EpsUnS.predW_units qa (qa + 2 * qp) h')
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hn) _

end Ev

/-! ## 2. Prefix monotonicity -/

section Pfx

variable {Q D : Type}

/-- **A fresh hit stays one on every extension of the log.** -/
theorem freshHit_prefix (F : List (Q × D) → Finset D) {Lg Lg' : List (Q × D)} (h : FreshHit F Lg)
    (hp : Lg <+: Lg') : FreshHit F Lg' := by
  obtain ⟨X, rfl⟩ := hp
  obtain ⟨t, e, h1, h2, h3⟩ := h
  have ht : t < Lg.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h1
    cases h1
  have htk : (Lg ++ X).take t = Lg.take t := List.take_append_of_le_length ht.le
  refine ⟨t, e, by rw [List.getElem?_append_left ht]; exact h1, by rw [htk]; exact h2, by rw [htk]; exact h3⟩

variable {L : ℕ}

/-- **`PredWR` on a log implies `PredWR'` on every extension.** -/
theorem predWR'_prefix (qa : ℕ) (rt : List (QB L × Dig) → Option Dig) {Lg Lg' : List (QB L × Dig)}
    (h : PredWR qa rt Lg) (hp : Lg <+: Lg') : PredWR' qa rt Lg' :=
  freshHit_prefix _ (predWR_le_predWR' qa rt Lg h) hp

/-- **The first-rung replay's log is a prefix of the census replay's.** -/
theorem bindRbC_prefix {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (kJ : Dig)
    (J : JointGeo) (G : QB L → Dig) :
    ((A.bind PreOC).runLog G).2 <+: ((A.bind (RbC PreOC kJ J)).runLog G).2 := by
  rw [OC.runLog_bind, OC.runLog_bind]
  unfold RbC
  rw [OC.runLog_bind]
  exact ⟨_, by rw [List.append_assoc]⟩

/-- **THE ONE CENSUS GUARD PAYS THE FIRST-RUNG GUARD**: `PredWR` on the first-rung replay's log implies `PredWR'` on
the census replay's. -/
theorem predWR_census {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (kJ : Dig)
    (J : JointGeo) (G : QB L → Dig) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig)
    (h : PredWR qa rt ((A.bind PreOC).runLog G).2) : PredWR' qa rt ((A.bind (RbC PreOC kJ J)).runLog G).2 :=
  predWR'_prefix qa rt h (bindRbC_prefix A PreOC kJ J G)

end Pfx

/-! ## Non-vacuity -/

section NonVac

/-- An absorb query under no key whose data is the zero digest: `absAny` names it (start state zero, empty label). -/
def wFxMsg : List UInt8 := absorbMsg zeroDig [] zeroDig.toList

theorem wFxMsg_len : wFxMsg.length ≤ 128 := by decide +kernel

def wFxQ : QB 128 := (none, ⟨wFxMsg, wFxMsg_len⟩)

/-- A prover query naming the zero digest as absorbed data, then a fresh query answered the zero digest. -/
def wFxLog : List (QB 128 × Dig) := [(wFxQ, ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.digOfNat 1), ((none, ⟨[], by decide⟩), zeroDig)]

theorem wFx_abs : absAny wFxQ = some zeroDig := by decide +kernel

/-- The reader naming no root. -/
def wFxRt : List (QB 128 × Dig) → Option Dig := fun _ => none

theorem wFx_member : PredWR' 1 wFxRt wFxLog := by
  refine ⟨1, ((none, ⟨[], by decide⟩), zeroDig), rfl, by decide +kernel, ?_⟩
  refine Finset.mem_union_left _ ?_
  show zeroDig ∈ (((wFxLog.take 1).take 1).flatMap digs3).toFinset
  rw [List.mem_toFinset]
  refine List.mem_flatMap.mpr ⟨(wFxQ, ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.digOfNat 1), by simp [wFxLog], List.mem_append_right _ ?_⟩
  rw [wFx_abs]
  simp

theorem wFx_empty : ¬ PredWR' (L := 128) 1 wFxRt [] := by
  rintro ⟨t, e, h, -, -⟩
  simp at h

theorem wFx_bound_lt : ((((1 + 1) * (3 * 1 + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1 := by
  rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  norm_num

/-- Honest: the widened event has a member (a fresh answer equal to a prover query's absorbed-data digest) and the
evaluated bound at `qa = qp = 1` is below `1`; control: the empty log is no member. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := PredWR' n wFxRt wFxLog ∧ ((((n + n) * (3 * n + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) < 1
    ∧ ¬ PredWR' (L := 128) n wFxRt []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, wFx_member, wFx_bound_lt, wFx_empty⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw
