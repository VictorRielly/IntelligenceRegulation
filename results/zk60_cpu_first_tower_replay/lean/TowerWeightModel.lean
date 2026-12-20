import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWeights

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 125000

namespace TowerWeights

open ZK60.Exec (Fp Fp2)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Shp evalPt generatorWeights powSeq vadd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
  (accW powSeq_length powSeq_canon vadd_length vadd_canon replicate_canon)

def lane (imaginary : Bool) (w : Fp2) : Fp := if imaginary then w.c1 else w.c0

private theorem lane_mul_base (imaginary : Bool) (w : Fp2) (z : Fp) :
    lane imaginary (w.mulBase z) = (lane imaginary w).mul z := by
  cases imaginary <;> simp only [lane, Bool.false_eq_true, ↓reduceIte, Fp2.mulBase]

private theorem lane_add (imaginary : Bool) (u v : Fp2) :
    lane imaginary (u.add v) = (lane imaginary u).add (lane imaginary v) := by
  cases imaginary <;> simp only [lane, Bool.false_eq_true, ↓reduceIte, Fp2.add]

private theorem lane_canon (imaginary : Bool) (w : Fp2) (h : w.Canon) :
    (lane imaginary w).Canon := by
  cases imaginary with
  | false => exact h.1
  | true => exact h.2

theorem pow_seq_lane (imaginary : Bool) (len i : Nat) (w : Fp2) (z : Fp) (within : i < len) :
    (lane imaginary ((powSeq w z len).getD i Fp2.zero)).toGF =
      (lane imaginary w).toGF * z.toGF ^ i := by
  induction i generalizing len w with
  | zero =>
    cases len with
    | zero => exact False.elim (Nat.not_lt_zero _ within)
    | succ n =>
      change (lane imaginary w).toGF = (lane imaginary w).toGF * z.toGF ^ 0
      exact (mul_one _).symm
  | succ i ih =>
    cases len with
    | zero => exact False.elim (Nat.not_lt_zero _ within)
    | succ n =>
      change (lane imaginary ((powSeq (w.mulBase z) z n).getD i Fp2.zero)).toGF = _
      rw [ih n (w.mulBase z) (Nat.lt_of_succ_lt_succ within), lane_mul_base, Fp.toGF_mul, mul_assoc]
      exact congrArg ((lane imaginary w).toGF * ·) (pow_succ' z.toGF i).symm

private theorem vadd_at (a b : List Fp2) (i : Nat) (left : i < a.length) (right : i < b.length) :
    (vadd a b).getD i Fp2.zero = (a.getD i Fp2.zero).add (b.getD i Fp2.zero) := by
  unfold vadd
  have both : i < (List.zipWith Fp2.add a b).length := by rw [List.length_zipWith]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem both, List.getElem?_eq_getElem left,
    List.getElem?_eq_getElem right, Option.getD_some]
  exact List.getElem_zipWith

/-- Every message column in the model sums the selected lane of each ordered power sequence. -/
theorem acc_lane (imaginary : Bool) (len i : Nat) (inside : i < len)
    (zv : Nat × Fp2 × Fp2 → Fp × Fp2) (samples : List (Nat × Fp2 × Fp2))
    (inputs : ∀ p ∈ samples, (zv p).2.Canon)
    (initial : List Fp2) (size : initial.length = len)
    (initialCanon : ∀ w ∈ initial, w.Canon) :
    (lane imaginary ((accW len zv samples initial).getD i Fp2.zero)).toGF =
      (lane imaginary (initial.getD i Fp2.zero)).toGF +
      (samples.map fun p => (lane imaginary (zv p).2).toGF * (zv p).1.toGF ^ i).sum := by
  induction samples generalizing initial with
  | nil => simp [accW]
  | cons p rest ih =>
    let ps := powSeq (zv p).2 (zv p).1 len
    have psLength : ps.length = len := powSeq_length _ _ _
    have psCanon : ∀ w ∈ ps, w.Canon :=
      powSeq_canon _ _ _ (inputs p List.mem_cons_self)
    have nextLen : (vadd initial ps).length = len := by rw [vadd_length, size, psLength, Nat.min_self]
    have aBounds : i < initial.length := by rwa [size]
    have bBounds : i < ps.length := by rwa [psLength]
    have firstCanon : (initial.getD i Fp2.zero).Canon := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem aBounds, Option.getD_some]
      exact initialCanon _ (List.getElem_mem _)
    have secondCanon : (ps.getD i Fp2.zero).Canon := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bBounds, Option.getD_some]
      exact psCanon _ (List.getElem_mem _)
    change (lane imaginary ((accW len zv rest (vadd initial ps)).getD i Fp2.zero)).toGF = _
    rw [ih (fun p hp => inputs p (List.mem_cons_of_mem _ hp)) (vadd initial ps) nextLen (vadd_canon _ _),
      vadd_at initial ps i aBounds bBounds, lane_add,
      Fp.toGF_add _ _ (lane_canon _ _ firstCanon) (lane_canon _ _ secondCanon)]
    simp only [ps, pow_seq_lane _ _ _ _ _ inside, List.map_cons, List.sum_cons, add_assoc]

def modelMessage (s : Shp) (samples : List (Nat × Fp2 × Fp2)) : List Fp2 :=
  accW s.width (fun p => (evalPt s.codeLog p.1, p.2.1)) samples (List.replicate s.width Fp2.zero)

theorem model_message_lane (s : Shp) (samples : List (Nat × Fp2 × Fp2)) (imaginary : Bool)
    (i : Nat) (inside : i < s.width) (inputs : ∀ p ∈ samples, p.2.1.Canon) :
    (lane imaginary ((modelMessage s samples).getD i Fp2.zero)).toGF =
      (samples.map fun p => (lane imaginary p.2.1).toGF * (evalPt s.codeLog p.1).toGF ^ i).sum := by
  have startAt : (List.replicate s.width Fp2.zero).getD i Fp2.zero = Fp2.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp only [inside, ↓reduceIte, Option.getD_some]
  have zero : (lane imaginary Fp2.zero).toGF = 0 := by
    have zeroFp : Fp.zero.toGF = 0 := (Fp.toGF_zero_iff _ (by decide)).mpr rfl
    cases imaginary <;> exact zeroFp
  rw [modelMessage, acc_lane imaginary _ i inside _ _ inputs _ List.length_replicate (replicate_canon _),
    startAt, zero, zero_add]

theorem model_message_shape (s : Shp) (samples : List (Nat × Fp2 × Fp2)) :
    (modelMessage s samples).length = s.width ∧ ∀ w ∈ modelMessage s samples, w.Canon := by
  have run (input : List (Nat × Fp2 × Fp2)) (initial : List Fp2)
      (size : initial.length = s.width) (safe : ∀ w ∈ initial, w.Canon) :
      (accW s.width (fun p => (evalPt s.codeLog p.1, p.2.1)) input initial).length = s.width ∧
        ∀ w ∈ accW s.width (fun p => (evalPt s.codeLog p.1, p.2.1)) input initial, w.Canon := by
    induction input generalizing initial with
    | nil => exact ⟨size, safe⟩
    | cons p rest ih =>
      apply ih
      · rw [vadd_length, size, powSeq_length, Nat.min_self]
      · exact vadd_canon _ _
  exact run samples _ List.length_replicate (replicate_canon _)

theorem generator_weights_message (nttLog : Nat) (s next : Shp) (maskWords : Nat)
    (samples : List (Nat × Fp2 × Fp2)) (weights : List Fp2)
    (ran : generatorWeights nttLog s maskWords next samples = some weights) :
    weights.take s.width = modelMessage s samples := by
  have width := (model_message_shape s samples).1
  unfold generatorWeights at ran
  dsimp only at ran
  split at ran
  · cases ran
    simp only [List.append_assoc]
    change ((modelMessage s samples) ++ _).take s.width = _
    exact List.take_left' width
  · simp at ran

#print axioms model_message_lane
#print axioms generator_weights_message

end TowerWeights
