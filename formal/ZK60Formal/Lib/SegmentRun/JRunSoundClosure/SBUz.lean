/-
Profile J v2 (D109), lane J7b, the coordinator's census-guard ruling (ONE census guard `Xc`, paid once): **the
census guard and its charge inside the existing census slot**.

* **`XcZ PreOC kJ J A qa rt G`**: the census guard, `PredWR' qa rt` on the census replay's log `A.bind (RbC PreOC kJ
  J)` or a collision in that log;
* **`noColl_prob`**: `Pr[¬ NoCollL (log of X)] ≤ collBound q` for a computation of at most `q` queries
  (`SoundRO.collision_prob_le`);
* **`xcZ_prob_le`**: `Pr[XcZ] ≤ (qa + qp)(3qa + 1)/2^256 + collBound (qa + qp)` with `qp := qPre + 1200`
  (`SBPw.predWR'_prob_le_256`, `noColl_prob`, `SBRb.RbC_bounded`);
* **`xcB_small`**: at `1 ≤ qa < 2^100` and `qp ≤ 2^26` the guard's term is at most `qa·uJ`;
* **`cenZ_quad_large`**: above `2^63` queries the later rungs' four quadratic terms and the guard's term together are
  at most `qa·uJ`;
* **`cenZ_units`**: the later rungs' window bound (`SBXo.hLaterJ_ASLZn` at `nX = 0`) plus the guard's term is at most
  `qa·capLJ·uJ + (bLJ + 18)·uJ + qa·uJ`, the later part of the census slot `εCenJ qa + qa·uJ` UNCHANGED (for every
  `1 ≤ qa < 2^100`, replay `qp ≤ 2^26`, `nV ≤ 2^62`, `TV ≤ qa + 2^63`).

So the one census guard fits in the census slot's existing `qa·uJ` term: below `2^64` queries that term is not used by
`ConstJT.laterJ_units`; above `2^63` it carries the quadratic terms with room to spare (`100·qa² ≤ qa·2^128`). The
constant is unchanged; `1 ≤ qa` is the accepted adversary-budget premise (the census-guard ruling).

No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-entry log whose distinct questions share an answer is a collision
(a member of the guard's second event) and the evaluated collision bound at two queries is below `1`; failure control:
the empty log has no collision.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QUnitsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz

open ZK60 ZK60.Sound ZK60.Exec ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPw (PredWR' predWR'_prob_le_256)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC RbC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ laterJ_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QRangeJ (digDiv_le_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QUnitsJ (frac4)

/-! ## 1. The census guard and its probability -/

section Guard

variable {L : ℕ}

/-- **A collision in a computation's log has probability at most `collBound q`.** -/
theorem noColl_prob {α : Type} (X : OC (QB L) Dig α) (q : ℕ) (hX : X.Bounded q) :
    prH (fun G : QB L → Dig => ¬ NoCollL (X.runLog G).2) ≤ collBound q Dig := by
  refine le_trans (jprH_mono ?_) (collision_prob_le X q hX)
  intro G h
  unfold NoCollL at h
  push Not at h
  obtain ⟨a, ha, b, hb, hab, heq⟩ := h
  have h1 := OC.runLog_answer G X a ha
  have h2 := OC.runLog_answer G X b hb
  refine ⟨a.1, List.mem_map.mpr ⟨a, ha, rfl⟩, b.1, List.mem_map.mpr ⟨b, hb, rfl⟩, hab, ?_⟩
  rw [← h1, ← h2, heq]

variable {σ : Type}

/-- **THE ONE CENSUS GUARD**: the widened prediction event on the census replay's log, or a collision in it. -/
def XcZ (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (kJ : Dig)
    (J : JointGeo) (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (rt : List (QB L × Dig) → Option Dig)
    (G : QB L → Dig) : Prop :=
  PredWR' qa rt ((A.bind (RbC PreOC kJ J)).runLog G).2 ∨ ¬ NoCollL ((A.bind (RbC PreOC kJ J)).runLog G).2

/-- **ITS PROBABILITY**: `(qa + qp)(3qa + 1)/2^256 + collBound (qa + qp)`, `qp = qPre + 1200`. -/
theorem xcZ_prob_le (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (kJ : Dig) (J : JointGeo) (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (qPre : ℕ) (hPre : ∀ b, (PreOC b).Bounded qPre) (rt : List (QB L × Dig) → Option Dig) :
    prH (XcZ PreOC kJ J A qa rt)
      ≤ (((qa + (qPre + 1200)) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 + collBound (qa + (qPre + 1200)) Dig := by
  have hB : (A.bind (RbC PreOC kJ J)).Bounded (qa + (qPre + 1200)) :=
    OC.Bounded.bind hA (RbC_bounded PreOC kJ J qPre hPre)
  refine le_trans (jprH_or _ _) (add_le_add ?_ ?_)
  · exact predWR'_prob_le_256 (A.bind (RbC PreOC kJ J)) qa (qPre + 1200) hB rt
  · exact noColl_prob (A.bind (RbC PreOC kJ J)) (qa + (qPre + 1200)) hB

end Guard

/-! ## 2. The guard's term inside the census slot -/

section Units

theorem card_dig_eq : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp

theorem div256_eq (n : ℕ) : (n : ℝ≥0∞) / 2 ^ 256 = (n : ℝ≥0∞) / Fintype.card Dig := by
  rw [card_dig_eq]
  norm_num

/-- **The guard's term is at most one unit per query** (`1 ≤ qa < 2^100`, replay `qp ≤ 2^26`). -/
theorem xcB_small (qa qp : ℕ) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hqp : qp ≤ 2 ^ 26) :
    (((qa + qp) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 + collBound (qa + qp) Dig ≤ (qa : ℝ≥0∞) * uJ := by
  have hc : collBound (qa + qp) Dig = (((qa + qp) * (qa + qp - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
  rw [div256_eq, hc, ENNReal.div_add_div_same, ← Nat.cast_add]
  refine digDiv_le_units ?_
  have hx1 : qa + qp ≤ 2 ^ 101 := by omega
  have hx2 : qa + qp ≤ qa * (2 ^ 26 + 1) := by
    have : qa * (2 ^ 26 + 1) = qa * 2 ^ 26 + qa := by ring
    rw [this]
    have : 2 ^ 26 ≤ qa * 2 ^ 26 := Nat.le_mul_of_pos_left _ h1
    omega
  have h3 : 3 * qa + 1 ≤ 4 * qa := by omega
  have ha : (qa + qp) * (3 * qa + 1) ≤ 2 ^ 101 * (4 * qa) := Nat.mul_le_mul hx1 h3
  have hb : (qa + qp) * (qa + qp - 1) / 2 ≤ (qa * (2 ^ 26 + 1)) * 2 ^ 101 :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans (Nat.mul_le_mul hx2 hx1))
  calc (qa + qp) * (3 * qa + 1) + (qa + qp) * (qa + qp - 1) / 2
      ≤ 2 ^ 101 * (4 * qa) + (qa * (2 ^ 26 + 1)) * 2 ^ 101 := Nat.add_le_add ha hb
    _ = qa * (2 ^ 103 + 2 ^ 127 + 2 ^ 101) := by ring
    _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left _ (by norm_num)

/-- **Above `2^63` queries** the later rungs' four quadratic terms and the guard's term are at most `qa·uJ`
together (`100·qa² ≤ qa·2^128`). -/
theorem cenZ_quad_large (qa qp nV TV : ℕ) (hqa : qa < 2 ^ 100) (hbig : 2 ^ 63 < qa) (hqp : qp ≤ 2 ^ 26)
    (hnV : nV ≤ 2 ^ 62) (hTV : TV ≤ qa + 2 ^ 63) :
    collBound (qa + (qp + nV)) Dig + collBound (qa + (qp + nV) + 1) Dig
        + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig)
        + ((((qa + qp) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 + collBound (qa + qp) Dig)
      ≤ (qa : ℝ≥0∞) * uJ := by
  have hcolT : collBound TV Dig = ((TV * (TV - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
  have hcol1 : collBound (qa + (qp + nV)) Dig
      = (((qa + (qp + nV)) * (qa + (qp + nV) - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
  have hcol2 : collBound (qa + (qp + nV) + 1) Dig
      = (((qa + (qp + nV) + 1) * (qa + (qp + nV) + 1 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
  have hcolX : collBound (qa + qp) Dig = (((qa + qp) * (qa + qp - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig := rfl
  rw [hcolT, hcol1, hcol2, frac4, hcolX, div256_eq, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
    ← Nat.cast_add, ← Nat.cast_add]
  refine digDiv_le_units ?_
  have hn1 : qa + (qp + nV) + 1 ≤ 2 * qa := by omega
  have hTV2 : TV ≤ 2 * qa := by omega
  have hx : qa + qp ≤ 2 * qa := by omega
  have h3 : 3 * qa + 1 ≤ 4 * qa := by omega
  have hsqT : TV * TV ≤ 4 * (qa * qa) := by
    calc TV * TV ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hTV2 hTV2
      _ = 4 * (qa * qa) := by ring
  have hsq1 : (qa + (qp + nV) + 1) * (qa + (qp + nV) + 1) ≤ 4 * (qa * qa) := by
    calc (qa + (qp + nV) + 1) * (qa + (qp + nV) + 1) ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hn1 hn1
      _ = 4 * (qa * qa) := by ring
  have ha : (qa + (qp + nV)) * (qa + (qp + nV) - 1) / 2 ≤ 4 * (qa * qa) :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (Nat.le_succ _) ((Nat.sub_le _ 1).trans (Nat.le_succ _))).trans
      hsq1)
  have hb : (qa + (qp + nV) + 1) * (qa + (qp + nV) + 1 - 1) / 2 ≤ 4 * (qa * qa) :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans hsq1)
  have hc : TV * (TV - 1) / 2 ≤ 4 * (qa * qa) :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans hsqT)
  have hTVq : 2 * TV ≤ 4 * (qa * qa) := by
    have h1 : 1 ≤ qa := by omega
    calc 2 * TV ≤ 2 * (2 * qa) := Nat.mul_le_mul_left 2 hTV2
      _ = 4 * (qa * 1) := by ring
      _ ≤ 4 * (qa * qa) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left qa h1)
  have hd : 2 * TV * TV + (1 + 1) * TV ≤ 3 * (4 * (qa * qa)) + 4 * (qa * qa) := by
    nlinarith [hsqT, hTVq]
  have he : (qa + qp) * (3 * qa + 1) ≤ 8 * (qa * qa) := by
    calc (qa + qp) * (3 * qa + 1) ≤ (2 * qa) * (4 * qa) := Nat.mul_le_mul hx h3
      _ = 8 * (qa * qa) := by ring
  have hf : (qa + qp) * (qa + qp - 1) / 2 ≤ 4 * (qa * qa) :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul (le_refl _) (Nat.sub_le _ 1)).trans
      ((Nat.mul_le_mul hx hx).trans (by ring_nf; exact le_refl _)))
  calc (qa + (qp + nV)) * (qa + (qp + nV) - 1) / 2 + (qa + (qp + nV) + 1) * (qa + (qp + nV) + 1 - 1) / 2
        + 4 * (TV * (TV - 1) / 2 + (2 * TV * TV + (1 + 1) * TV))
        + ((qa + qp) * (3 * qa + 1) + (qa + qp) * (qa + qp - 1) / 2)
      ≤ 4 * (qa * qa) + 4 * (qa * qa) + 4 * (4 * (qa * qa) + (3 * (4 * (qa * qa)) + 4 * (qa * qa)))
        + (8 * (qa * qa) + 4 * (qa * qa)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left 4 (Nat.add_le_add hc hd)))
          (Nat.add_le_add he hf)
    _ = 100 * (qa * qa) := by ring
    _ ≤ qa * 2 ^ 128 := by
        calc 100 * (qa * qa) = qa * (100 * qa) := by ring
          _ ≤ qa * 2 ^ 128 := Nat.mul_le_mul_left qa (by omega)

theorem shuf1 (a b c d e f : ℝ≥0∞) : a + b + c + d + e + f = (a + b + c + d) + (f + e) := by ring

theorem shuf2 (a b c d e f : ℝ≥0∞) : a + b + c + d + e + f = (a + b) + (c + d + e + f) := by ring

/-- **THE LATER PART OF THE CENSUS SLOT, GUARD INCLUDED**: `SBXo.hLaterJ_ASLZn`'s bound at `nX = 0` plus the guard's
term is at most `qa·capLJ·uJ + (bLJ + 18)·uJ + qa·uJ`, for `1 ≤ qa < 2^100`, `qp ≤ 2^26`, `nV ≤ 2^62` and
`TV ≤ qa + 2^63` (the shared `T`). -/
theorem cenZ_units (qa qp nV TV : ℕ) (h1 : 1 ≤ qa) (hqa : qa < 2 ^ 100) (hqp : qp ≤ 2 ^ 26) (hnV : nV ≤ 2 ^ 62)
    (hTV : TV ≤ qa + 2 ^ 63) (εmax B : ℝ≥0∞) (hcap : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ)
    (hB : B ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ) :
    (((qa : ℝ≥0∞) * εmax + ((0 : ℕ) : ℝ≥0∞) * εmax + B + collBound (qa + qp + nV) Dig
          + collBound (qa + qp + nV + 1) Dig)
        + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ℝ≥0∞) / Fintype.card Dig))
      + ((((qa + qp) * (3 * qa + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 + collBound (qa + qp) Dig)
      ≤ (qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ := by
  rw [Nat.cast_zero, zero_mul, add_zero, Nat.add_assoc qa qp nV]
  by_cases hsmall : qa + (qp + nV) + 1 ≤ 2 ^ 64 ∧ TV ≤ 2 ^ 64
  · refine le_trans (le_of_eq (shuf1 _ _ _ _ _ _)) ?_
    exact (laterJ_units qa (qp + nV) TV hsmall.1 hsmall.2 εmax B _ hcap hB).trans
      (add_le_add le_rfl (xcB_small qa qp h1 hqa hqp))
  · have hbig : 2 ^ 63 < qa := by
      rcases not_and_or.mp hsmall with h | h <;> omega
    have hlin : (qa : ℝ≥0∞) * εmax + B
        ≤ (qa : ℝ≥0∞) * ((capLJ : ℕ) : ℝ≥0∞) * uJ + ((bLJ + 18 : ℕ) : ℝ≥0∞) * uJ := by
      rw [mul_assoc]
      refine add_le_add (mul_le_mul_right hcap _) (hB.trans (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _))
    refine le_trans (le_of_eq (shuf2 _ _ _ _ _ _)) ?_
    exact add_le_add hlin (cenZ_quad_large qa qp nV TV hqa hbig hqp hnV hTV)

end Units

/-! ## Non-vacuity -/

section NonVac

/-- Two distinct questions (no key, key zero) answered alike: a collision. -/
def zQ1 : QB 128 := (none, ⟨[], by decide⟩)

def zQ2 : QB 128 := (some zeroDig, ⟨[], by decide⟩)

def zLog : List (QB 128 × Dig) := [(zQ1, zeroDig), (zQ2, zeroDig)]

theorem zLog_coll : ¬ NoCollL zLog := by
  intro h
  refine h (zQ1, zeroDig) (by simp [zLog]) (zQ2, zeroDig) (by simp [zLog]) ?_ rfl
  intro he
  have h1 : zQ1.1 = zQ2.1 := by rw [show zQ1 = zQ2 from he]
  simp [zQ1, zQ2] at h1

theorem nil_noColl : NoCollL ([] : List (QB 128 × Dig)) := by
  intro a ha
  simp at ha

theorem coll2_lt : collBound 2 Dig < 1 := by
  show (((2 * (2 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig) < 1
  rw [card_dig_eq, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  norm_num

/-- Honest: a log with two distinct questions answered alike is a collision (the guard's second event has a member)
and the collision bound at two queries is below `1`; control: the empty log has no collision. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := ¬ NoCollL zLog ∧ collBound n Dig < 1 ∧ NoCollL ([] : List (QB 128 × Dig))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, zLog_coll, coll2_lt, nil_noColl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBUz
