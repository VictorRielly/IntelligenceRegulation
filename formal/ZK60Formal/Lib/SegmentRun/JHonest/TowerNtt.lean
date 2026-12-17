/-
Honest completeness of the B6b tower, part 1: the radix-two coset encoder.

The prover commits each physical row through `ProverCommit.encodeCoeffRow`: the coefficients of
`m(z) + (z^n − 1)·p(z)` are twisted by the coset generator and transformed by the natural-order radix-two
transform `ProverCommit.evalRadix`. The verifier reads an opened column against powers of the evaluation point
`evalPt codeLog pos = 7·ω^pos` (`generatorWeights`, `generatorAt`). This file proves that the two agree.

* `twoAdicRoot_toGF`: the code's two-adic root of order `2^k` is `rootGF k` (`k ≤ 32`).
* `evalRadix_spec`: `evalRadix l w xs` is the transform `Σ_j xs_j·w^(i·j)` whenever `w^(2^(l−1)) = −1`.
* `encodeCoeffRow_at`: the committed word at a position is `m(z) + (z^n − 1)·p(z)` at `z = evalPt codeLog pos`,
  for every code log up to 32, a message of exactly `n = width` words and at most `n` pad words that fit the domain.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
import ZK60Formal.ExecOpeningCode

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerNtt

open Finset
open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open private vget canonicalArray read_canon radix_canon from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. The two-adic root -/

/-- **The code's two-adic root is `rootGF k`** (`(7^((p − 1)/2^32))^(2^(32 − k)) = 7^((p − 1)/2^k)`). -/
theorem twoAdicRoot_toGF {k : ℕ} (hk : k ≤ 32) : (twoAdicRoot k).toGF = rootGF k := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - k))).toNat = 2 ^ (32 - k) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 32 k)) (by norm_num)
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, gP_div_two_pow hk,
    show 2 ^ (32 - k) * 4294967295 = 4294967295 * 2 ^ (32 - k) from Nat.mul_comm _ _, pow_mul,
    show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

/-- The root of order `2^l` squares to `−1` at half its order. -/
theorem rootGF_half {l : ℕ} (hl : 1 ≤ l) (hk : l ≤ 32) : rootGF l ^ (2 ^ (l - 1)) = -1 := by
  have hp := (rootGF_isPrimitiveRoot hk).pow_of_dvd (p := 2 ^ (l - 1)) (by positivity)
    (pow_dvd_pow 2 (Nat.sub_le l 1))
  have h2 : 2 ^ l / 2 ^ (l - 1) = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
  rw [h2] at hp
  exact hp.eq_neg_one_of_two_right

/-- **The evaluation point** `evalPt codeLog pos` is `7·ω^pos` in `GF`. -/
theorem evalPt_toGF {k : ℕ} (hk : k ≤ 32) (pos : ℕ) (hpos : pos < 2 ^ k) :
    (evalPt k pos).toGF = 7 * rootGF k ^ pos := by
  have hp : pos < 2 ^ 64 := lt_of_lt_of_le hpos (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [evalPt, Fp.toGF_mul, Fp.toGF_pow, twoAdicRoot_toGF hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp,
    show cosetGen = seven from rfl, seven_toGF]

/-! ## 2. The power-and-push accumulator both loops use -/

/-- One step: multiply the running power by `c`, push `f j` times the old power. -/
def powPush (c : Fp) (f : ℕ → Fp) (st : Fp × Array Fp) (j : ℕ) : Fp × Array Fp :=
  (st.1.mul c, st.2.push ((f j).mul st.1))

/-- The accumulator after `n` steps. -/
def powPushRun (c : Fp) (f : ℕ → Fp) (n : ℕ) : Fp × Array Fp :=
  (List.range n).foldl (powPush c f) (Fp.one, #[])

theorem powPushRun_succ (c : Fp) (f : ℕ → Fp) (n : ℕ) :
    powPushRun c f (n + 1) = powPush c f (powPushRun c f n) n := by
  unfold powPushRun
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vget_push_lt (xs : Array Fp) (x : Fp) (i : ℕ) (hi : i < xs.size) :
    vget (xs.push x) i = vget xs i := by
  unfold vget
  rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

private theorem vget_push_size (xs : Array Fp) (x : Fp) : vget (xs.push x) xs.size = x := by
  unfold vget
  rw [Array.getElem?_push_size]
  rfl

theorem powPushRun_spec (c : Fp) (f : ℕ → Fp) (n : ℕ) :
    (powPushRun c f n).1.toGF = c.toGF ^ n ∧ (powPushRun c f n).2.size = n ∧
      canonicalArray (powPushRun c f n).2 ∧
      ∀ i < n, (vget (powPushRun c f n).2 i).toGF = (f i).toGF * c.toGF ^ i := by
  induction n with
  | zero =>
    refine ⟨by simp [powPushRun, Fp.one_toGF], rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    intro x hx
    simp [powPushRun] at hx
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [powPushRun_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((powPushRun c f n).1.mul c).toGF = _
      rw [Fp.toGF_mul, h1, pow_succ]
    · show ((powPushRun c f n).2.push _).size = n + 1
      rw [Array.size_push, h2]
    · intro x hx
      rcases Array.mem_push.mp hx with hm | hm
      · exact h3 x hm
      · subst hm
        exact Fp.mul_canon _ _
    · intro i hi
      show (vget ((powPushRun c f n).2.push ((f n).mul (powPushRun c f n).1)) i).toGF = _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [vget_push_lt _ _ _ (by omega), h4 i hlt]
      · subst heq
        have hs := vget_push_size (powPushRun c f i).2 ((f i).mul (powPushRun c f i).1)
        rw [h2] at hs
        rw [hs, Fp.toGF_mul, h1]

/-! ## 3. `evalRadix` is the transform -/

private theorem sum_range_two_mul (f : ℕ → GF) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ f (2 * m + 1), sum_range_succ f (2 * m), ih,
      sum_range_succ (fun j => f (2 * j) + f (2 * j + 1)) m]
    ring

private theorem vget_map_toArray (f : ℕ → Fp) (m j : ℕ) (hj : j < m) :
    vget ((List.range m).map f).toArray j = f j := by
  unfold vget
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem vget_split (fa fb : ℕ → Fp) (m i : ℕ) (hi : i < 2 * m) :
    vget (((List.range m).map fa) ++ ((List.range m).map fb)).toArray i =
      if i < m then fa i else fb (i - m) := by
  unfold vget
  rw [List.getElem?_toArray]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_range h]
    rfl
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map, List.length_map, List.length_range,
      List.getElem?_range (by omega)]
    rfl

private theorem canonical_map_toArray (m : ℕ) (f : ℕ → Fp) (hf : ∀ i, (f i).Canon) :
    canonicalArray ((List.range m).map f).toArray := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hw)
  exact hf i

/-- `evalRadix (l + 1)` in the accumulator's terms. -/
theorem evalRadix_succ (l : ℕ) (w : Fp) (xs : Array Fp) :
    evalRadix (l + 1) w xs =
      ((List.range (2 ^ l)).map (fun i =>
          (vget (evalRadix l (w.mul w) ((List.range (2 ^ l)).map (fun i => vget xs (2 * i))).toArray) i).add
            (vget (powPushRun w (vget (evalRadix l (w.mul w)
              ((List.range (2 ^ l)).map (fun i => vget xs (2 * i + 1))).toArray)) (2 ^ l)).2 i)) ++
        (List.range (2 ^ l)).map (fun i =>
          (vget (evalRadix l (w.mul w) ((List.range (2 ^ l)).map (fun i => vget xs (2 * i))).toArray) i).sub
            (vget (powPushRun w (vget (evalRadix l (w.mul w)
              ((List.range (2 ^ l)).map (fun i => vget xs (2 * i + 1))).toArray)) (2 ^ l)).2 i))).toArray := by
  rw [evalRadix]
  rfl

private theorem pow_even (wg : GF) (i j : ℕ) : (wg * wg) ^ (i * j) = wg ^ (i * (2 * j)) := by
  rw [← sq, ← pow_mul, show 2 * (i * j) = i * (2 * j) by ring]

private theorem pow_odd (wg : GF) (i j : ℕ) : (wg * wg) ^ (i * j) * wg ^ i = wg ^ (i * (2 * j + 1)) := by
  rw [pow_even, ← pow_add, show i * (2 * j) + i = i * (2 * j + 1) by ring]

private theorem pow_shift_even (wg : GF) (m i j : ℕ) (hw : wg ^ m = -1) :
    wg ^ ((m + i) * (2 * j)) = wg ^ (i * (2 * j)) := by
  rw [show (m + i) * (2 * j) = m * (2 * j) + i * (2 * j) by ring, pow_add, pow_mul wg m (2 * j), hw,
    pow_mul (-1 : GF) 2 j, neg_one_sq, one_pow, one_mul]

private theorem pow_shift_odd (wg : GF) (m i j : ℕ) (hw : wg ^ m = -1) :
    wg ^ ((m + i) * (2 * j + 1)) = -wg ^ (i * (2 * j + 1)) := by
  rw [show (m + i) * (2 * j + 1) = m * (2 * j) + (m + i * (2 * j + 1)) by ring, pow_add, pow_add,
    pow_mul wg m (2 * j), hw, pow_mul (-1 : GF) 2 j, neg_one_sq, one_pow, one_mul]
  ring

/-- **`evalRadix` computes the transform**: at every output index `i < 2^l`, `Σ_{j < 2^l} xs_j·w^(i·j)`, whenever
`w^(2^(l−1)) = −1`. -/
theorem evalRadix_spec (l : ℕ) : ∀ (w : Fp) (xs : Array Fp), canonicalArray xs →
    (1 ≤ l → w.toGF ^ (2 ^ (l - 1)) = -1) →
    ∀ i < 2 ^ l, (vget (evalRadix l w xs) i).toGF =
      ∑ j ∈ range (2 ^ l), (vget xs j).toGF * w.toGF ^ (i * j) := by
  induction l with
  | zero =>
    intro w xs _ _ i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [evalRadix, vget]
  | succ l ih =>
    intro w xs hxs hw i hi
    have hwl : w.toGF ^ (2 ^ l) = -1 := by simpa using hw (by omega)
    have hw2 : 1 ≤ l → (w.mul w).toGF ^ (2 ^ (l - 1)) = -1 := by
      intro hl
      rw [Fp.toGF_mul, ← sq, ← pow_mul]
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel, ← pow_succ']
      exact hwl
    set ev := ((List.range (2 ^ l)).map (fun i => vget xs (2 * i))).toArray with hev
    set od := ((List.range (2 ^ l)).map (fun i => vget xs (2 * i + 1))).toArray with hod
    have hevc : canonicalArray ev := canonical_map_toArray _ _ (fun j => read_canon _ hxs _)
    have hodc : canonicalArray od := canonical_map_toArray _ _ (fun j => read_canon _ hxs _)
    set lft := evalRadix l (w.mul w) ev with hlft
    set rgt := evalRadix l (w.mul w) od with hrgt
    have hlc : canonicalArray lft := radix_canon _ _ _ hevc
    obtain ⟨_, _, htc, hts⟩ := powPushRun_spec w (vget rgt) (2 ^ l)
    have hL : ∀ i < 2 ^ l, (vget lft i).toGF =
        ∑ j ∈ range (2 ^ l), (vget xs (2 * j)).toGF * w.toGF ^ (i * (2 * j)) := by
      intro i hi
      rw [hlft, ih (w.mul w) ev hevc hw2 i hi]
      refine sum_congr rfl (fun j hj => ?_)
      rw [hev, vget_map_toArray _ _ _ (mem_range.mp hj), Fp.toGF_mul, pow_even]
    have hR : ∀ i < 2 ^ l, (vget (powPushRun w (vget rgt) (2 ^ l)).2 i).toGF =
        ∑ j ∈ range (2 ^ l), (vget xs (2 * j + 1)).toGF * w.toGF ^ (i * (2 * j + 1)) := by
      intro i hi
      rw [hts i hi, hrgt, ih (w.mul w) od hodc hw2 i hi, sum_mul]
      refine sum_congr rfl (fun j hj => ?_)
      rw [hod, vget_map_toArray _ _ _ (mem_range.mp hj), Fp.toGF_mul, mul_assoc, pow_odd]
    rw [evalRadix_succ, ← hev, ← hod, ← hlft, ← hrgt,
      vget_split _ _ _ _ (by rw [pow_succ] at hi; omega),
      show 2 ^ (l + 1) = 2 * 2 ^ l by ring, sum_range_two_mul, sum_add_distrib]
    split_ifs with h
    · rw [Fp.toGF_add _ _ (read_canon _ hlc _) (read_canon _ htc _), hL i h, hR i h]
    · have hi' : i - 2 ^ l < 2 ^ l := by rw [pow_succ] at hi; omega
      rw [Fp.toGF_sub _ _ (read_canon _ hlc _) (read_canon _ htc _), hL _ hi', hR _ hi', sub_eq_add_neg,
        ← sum_neg_distrib]
      have hi2 : i = 2 ^ l + (i - 2 ^ l) := by omega
      congr 1
      · refine sum_congr rfl (fun j _ => ?_)
        conv_rhs => rw [hi2, pow_shift_even _ _ _ _ hwl]
      · refine sum_congr rfl (fun j _ => ?_)
        conv_rhs => rw [hi2, pow_shift_odd _ _ _ _ hwl]
        ring

/-! ## 4. The committed word at a position -/

/-- The coefficient `encodeCoeffRow` twists at index `j`: `m_j − p_j` below the width, `p_(j − width)` above. -/
def coefAt (g : Shp) (m p : List Fp) (j : ℕ) : Fp :=
  if j < g.width then (vget m.toArray j).sub (vget p.toArray j) else vget p.toArray (j - g.width)

theorem encodeCoeffRow_eq (g : Shp) (m p : List Fp) :
    encodeCoeffRow g m p =
      evalRadix g.codeLog (twoAdicRoot g.codeLog) (powPushRun cosetGen (coefAt g m p) g.domain).2 := by
  rw [encodeCoeffRow]
  rfl

/-- `Σ_{j < |c|} c_j·z^j` over `GF`. -/
def polyAt (z : GF) (c : List Fp) : GF := ∑ j ∈ range c.length, (c.getD j Fp.zero).toGF * z ^ j

private theorem vget_toArray (c : List Fp) (j : ℕ) : vget c.toArray j = c.getD j Fp.zero := by
  unfold vget
  rw [List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem getD_canon (c : List Fp) (hc : ∀ x ∈ c, x.Canon) (j : ℕ) : (c.getD j Fp.zero).Canon := by
  rw [List.getD_eq_getElem?_getD]
  cases h : c[j]? with
  | none => exact (by decide : Fp.zero.Canon)
  | some v => exact hc v (List.mem_of_getElem? h)

private theorem getD_zero_of_ge (c : List Fp) (j : ℕ) (hj : c.length ≤ j) : (c.getD j Fp.zero).toGF = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  simp [Fp.toGF, Fp.zero]

private theorem polyAt_extend (z : GF) (c : List Fp) (N : ℕ) (hN : c.length ≤ N) :
    ∑ j ∈ range N, (c.getD j Fp.zero).toGF * z ^ j = polyAt z c := by
  unfold polyAt
  obtain ⟨d, rfl⟩ : ∃ d, N = c.length + d := ⟨N - c.length, by omega⟩
  rw [sum_range_add]
  have h0 : ∑ x ∈ range d, (c.getD (c.length + x) Fp.zero).toGF * z ^ (c.length + x) = 0 :=
    sum_eq_zero (fun x _ => by rw [getD_zero_of_ge _ _ (by omega), zero_mul])
  rw [h0, add_zero]

/-- **The committed word at a position** is `m(z) + (z^n − 1)·p(z)` at `z = evalPt codeLog pos`. -/
theorem encodeCoeffRow_at (g : Shp) (m p : List Fp) (hm : ∀ x ∈ m, x.Canon) (hp : ∀ x ∈ p, x.Canon)
    (hml : m.length = g.width) (hpl : p.length ≤ g.width) (hD : g.width + p.length ≤ g.domain)
    (hcl : g.codeLog ≤ 32) (pos : ℕ) (hpos : pos < g.domain) :
    ((encodeCoeffRow g m p)[pos]?.getD Fp.zero).toGF =
      polyAt (evalPt g.codeLog pos).toGF m +
        ((evalPt g.codeLog pos).toGF ^ g.width - 1) * polyAt (evalPt g.codeLog pos).toGF p := by
  obtain ⟨_, _, hcc, hcs⟩ := powPushRun_spec cosetGen (coefAt g m p) g.domain
  have hroot : 1 ≤ g.codeLog → (twoAdicRoot g.codeLog).toGF ^ (2 ^ (g.codeLog - 1)) = -1 := by
    intro h1
    rw [twoAdicRoot_toGF hcl]
    exact rootGF_half h1 hcl
  have hspec := evalRadix_spec g.codeLog (twoAdicRoot g.codeLog) _ hcc hroot pos hpos
  change (vget (encodeCoeffRow g m p) pos).toGF = _
  rw [encodeCoeffRow_eq, hspec, evalPt_toGF hcl pos hpos, twoAdicRoot_toGF hcl]
  have hterm : ∀ j ∈ range (2 ^ g.codeLog),
      (vget (powPushRun cosetGen (coefAt g m p) g.domain).2 j).toGF * rootGF g.codeLog ^ (pos * j) =
        (coefAt g m p j).toGF * (7 * rootGF g.codeLog ^ pos) ^ j := by
    intro j hj
    rw [hcs j (mem_range.mp hj), show cosetGen = seven from rfl, seven_toGF, mul_pow, ← pow_mul,
      Nat.mul_comm pos j]
    ring
  rw [sum_congr rfl hterm]
  set z := 7 * rootGF g.codeLog ^ pos
  have hD' : 2 ^ g.codeLog = g.width + (g.domain - g.width) := by unfold Shp.domain at hD ⊢; omega
  rw [hD', sum_range_add]
  have hlo : ∑ j ∈ range g.width, (coefAt g m p j).toGF * z ^ j =
      ∑ j ∈ range g.width, (m.getD j Fp.zero).toGF * z ^ j -
        ∑ j ∈ range g.width, (p.getD j Fp.zero).toGF * z ^ j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun j hj => ?_)
    rw [coefAt, if_pos (mem_range.mp hj), vget_toArray, vget_toArray,
      Fp.toGF_sub _ _ (getD_canon _ hm _) (getD_canon _ hp _)]
    ring
  have hhi : ∑ j ∈ range (g.domain - g.width), (coefAt g m p (g.width + j)).toGF * z ^ (g.width + j) =
      z ^ g.width * ∑ j ∈ range (g.domain - g.width), (p.getD j Fp.zero).toGF * z ^ j := by
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [coefAt, if_neg (by omega), Nat.add_sub_cancel_left, vget_toArray, pow_add]
    ring
  rw [hlo, hhi, polyAt_extend z p g.width hpl, polyAt_extend z p _ (by omega),
    polyAt_extend z m g.width hml.le]
  ring

/-! ## 5. Non-vacuity: the theorem's premises hold at a concrete row -/

private def toy : Shp := ⟨.a, 1, 2, 1, 1, 3⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp × List Fp
  premises mp := (∀ x ∈ mp.1, x.Canon) ∧ (∀ x ∈ mp.2, x.Canon) ∧ mp.1.length = toy.width ∧
    mp.2.length ≤ toy.width ∧ toy.width + mp.2.length ≤ toy.domain ∧ toy.codeLog ≤ 32
  honestAccepts mp := ((encodeCoeffRow toy mp.1 mp.2)[3]?.getD Fp.zero).toGF =
    polyAt (evalPt toy.codeLog 3).toGF mp.1 +
      ((evalPt toy.codeLog 3).toGF ^ toy.width - 1) * polyAt (evalPt toy.codeLog 3).toGF mp.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hprem : nonVacuitySpec.premises ([Fp.new 3, Fp.new 5], [Fp.new 7]) := by
    refine ⟨?_, ?_, rfl, by decide, by decide, by decide⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact Fp.new_canon _
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact Fp.new_canon _
  exact ⟨_, hprem, encodeCoeffRow_at toy _ _ hprem.1 hprem.2.1 hprem.2.2.1 hprem.2.2.2.1 hprem.2.2.2.2.1
    hprem.2.2.2.2.2 3 (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.TowerNtt
