/-
The machine arithmetic of two integer folds, as theorems: the Rust adds and multiplies in `i64` and `i128`, which wrap
silently (two's complement) in a release build without overflow checks. `ExecEmbFoldLimb.lean` and
`ExecWeightFoldDeferred.lean` model those loops in `ℤ` and prove range bounds; this file models the loops with a
wrap after every operation and proves, FROM those bounds, that the wrapping loops compute the same integers, hence
the same words.

* §1 the machine model `iwWrap` (wrapping to `n` bits) and its lemmas; the general fold lemma `iw_foldl_eq` (used by
  both parts);
* §2 the embedding fold (`classify.rs` lines 905–928) as the machine runs it: `iwEmbSums_eq`, `iwEmbRecomb_eq`,
  `iwEmbRow_eq`, `iwEmbFold_eq`;
* §3 the weight folds (`mle.rs` lines 245–280 and 295–319) as the machine runs them: `iwWfSums_eq`,
  `iwWfDeferredOut_eq`, `iwWfFoldRows_eq`, `iwWfFoldCols_eq`, and the bound test `iwWfBound_test`.

Still assumed about the machine, not proved here: that the release build wraps (no overflow checks) and that `iwWrap`
is what `+`, `*` and `<<` compute; the exact casts `i64::from(i16)`, `i64::from(u32)`, `i128::from(i64)`, `u64 as
i128`, `i64 as i128`, `usize as u128`; `unsigned_abs` as `Int.natAbs`.
-/
import ZK60Formal.ExecEmbFoldLimb
import ZK60Formal.ExecWeightFoldDeferred

set_option autoImplicit false

namespace ZK60.Exec

/-! ## 1. The machine model -/

/-- **Two's-complement wrapping to `n` bits**: the unique value in `[-2^(n-1), 2^(n-1))` congruent to `x` modulo
`2^n` (`iwWrap_range`, `iwWrap_modEq`). This is the semantics of Rust's `wrapping_add` and `wrapping_mul` on `i64`
(`n = 64`) and `i128` (`n = 128`), which is what `+`, `*`, `+=` and `<<` by a constant (`x << k` is
`x.wrapping_mul(2^k)` for `k < n`) compute in a release build without overflow checks. Written with `emod`, so that
it evaluates. -/
def iwWrap (n : ℕ) (x : ℤ) : ℤ := (x + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)

theorem iwWrap_succ (m : ℕ) (x : ℤ) : iwWrap (m + 1) x = (x + 2 ^ m) % (2 * 2 ^ m) - 2 ^ m := by
  unfold iwWrap
  rw [Nat.add_sub_cancel, pow_succ']

/-- `iwWrap` is the identity on `[-2^(n-1), 2^(n-1))`. -/
theorem iwWrap_of_range (m : ℕ) (x : ℤ) (h1 : -2 ^ m ≤ x) (h2 : x < 2 ^ m) : iwWrap (m + 1) x = x := by
  rw [iwWrap_succ, Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

/-- The value of `iwWrap` always lies in `[-2^(n-1), 2^(n-1))`. -/
theorem iwWrap_range (m : ℕ) (x : ℤ) : -2 ^ m ≤ iwWrap (m + 1) x ∧ iwWrap (m + 1) x < 2 ^ m := by
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  have h0 := Int.emod_nonneg (x + 2 ^ m) (show (2 * 2 ^ m : ℤ) ≠ 0 by positivity)
  have h1 := Int.emod_lt_of_pos (x + 2 ^ m) (show (0 : ℤ) < 2 * 2 ^ m by positivity)
  rw [iwWrap_succ]
  constructor <;> linarith

/-- `iwWrap n x` is congruent to `x` modulo `2^n` (every `n`). -/
theorem iwWrap_modEq (n : ℕ) (x : ℤ) : iwWrap n x ≡ x [ZMOD 2 ^ n] := by
  have h := (Int.mod_modEq (x + 2 ^ (n - 1)) (2 ^ n)).sub_right (2 ^ (n - 1))
  rw [add_sub_cancel_right] at h
  exact h

/-- `i64` operations do not wrap inside `[-2^63, 2^63)`. -/
theorem iwWrap_i64 (x : ℤ) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : iwWrap 64 x = x := iwWrap_of_range 63 x h1 h2

/-- `i128` operations do not wrap inside `[-2^127, 2^127)`. -/
theorem iwWrap_i128 (x : ℤ) (h1 : -2 ^ 127 ≤ x) (h2 : x < 2 ^ 127) : iwWrap 128 x = x := iwWrap_of_range 127 x h1 h2

theorem iw_take_succ_foldl {σ α : Type} (f : σ → α → σ) (init : σ) (L : List α) (k : ℕ) (hk : k < L.length) :
    (L.take (k + 1)).foldl f init = f ((L.take k).foldl f init) L[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- **A fold whose step wraps is the unwrapped fold** when, at every prefix state of the unwrapped fold, the machine
step `g` and the model step `f` agree on the next element (for a wrapping step: when every value the step computes
from an in-range prefix state is in range). -/
theorem iw_foldl_eq {σ α : Type} (f g : σ → α → σ) : ∀ (L : List α) (init : σ),
    (∀ (k : ℕ) (hk : k < L.length), g ((L.take k).foldl f init) L[k] = f ((L.take k).foldl f init) L[k]) →
    L.foldl g init = L.foldl f init
  | [], _, _ => by rw [List.foldl_nil, List.foldl_nil]
  | p :: L, init, h => by
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at h0
    rw [List.foldl_cons, List.foldl_cons, h0]
    refine iw_foldl_eq f g L (f init p) (fun k hk => ?_)
    have hs := h (k + 1) (by simp only [List.length_cons]; omega)
    simp only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] at hs
    exact hs

end ZK60.Exec

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec
open ZK60.Circuit (gP GF)

/-! ## 2. The embedding fold as the machine runs it -/

/-- **One step of the row loop in `i64`** (`classify.rs` lines 922–924): `*a += w * b` for the four accumulators,
the product wrapping, then the sum wrapping (line 923). -/
def iwEmbStep (s : ℤ × ℤ × ℤ × ℤ) (p : ℤ × (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  (iwWrap 64 (s.1 + iwWrap 64 (p.1 * p.2.1)), iwWrap 64 (s.2.1 + iwWrap 64 (p.1 * p.2.2.1)),
   iwWrap 64 (s.2.2.1 + iwWrap 64 (p.1 * p.2.2.2.1)), iwWrap 64 (s.2.2.2 + iwWrap 64 (p.1 * p.2.2.2.2)))

/-- **The row loop in `i64`** (lines 919–925): from `[0i64; 4]`, over the row zipped with the limbs. -/
def iwEmbSums (row : List ℤ) (limbs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  (row.zip limbs).foldl iwEmbStep (0, 0, 0, 0)

/-- **The `i128` recombination** (line 912): `(i128::from(hi) << 32) + i128::from(lo)`, the shift wrapping, then the
sum wrapping. -/
def iwEmbRecomb (hi lo : ℤ) : ℤ := iwWrap 128 (iwWrap 128 (hi * 2 ^ 32) + lo)

/-- `reduce` (lines 911–915) on the machine's `i128` value. -/
def iwEmbReduce (hi lo : ℤ) : Fp :=
  let s := iwEmbRecomb hi lo
  let m := Fp.fromU128 s.natAbs
  if s < 0 then Fp.zero.sub m else m

/-- The limb form of one row (lines 905–928) with the machine sums and the machine recombination. -/
def iwEmbRow (d : ℕ) (e : List Fp2) (row : List ℤ) : Fp2 :=
  let s := iwEmbSums row ((e.take d).map embLimbsOf)
  ⟨iwEmbReduce s.1 s.2.1, iwEmbReduce s.2.2.1 s.2.2.2⟩

theorem iwEmbStep_eq (s : ℤ × ℤ × ℤ × ℤ) (p : ℤ × (ℤ × ℤ × ℤ × ℤ)) (hw : ZK60.Block.i16 p.1)
    (hl : ∃ c, p.2 = embLimbsOf c)
    (hn : (-2 ^ 63 ≤ (embLimbStep s p).1 ∧ (embLimbStep s p).1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbStep s p).2.1 ∧ (embLimbStep s p).2.1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbStep s p).2.2.1 ∧ (embLimbStep s p).2.2.1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbStep s p).2.2.2 ∧ (embLimbStep s p).2.2.2 < 2 ^ 63)) :
    iwEmbStep s p = embLimbStep s p := by
  obtain ⟨c, hc⟩ := hl
  have t1 := embLimb_term_bound p.1 p.2.1 hw (by rw [hc]; exact embLimbHi_bound _)
  have t2 := embLimb_term_bound p.1 p.2.2.1 hw (by rw [hc]; exact embLimbLo_bound _)
  have t3 := embLimb_term_bound p.1 p.2.2.2.1 hw (by rw [hc]; exact embLimbHi_bound _)
  have t4 := embLimb_term_bound p.1 p.2.2.2.2 hw (by rw [hc]; exact embLimbLo_bound _)
  unfold embLimbStep at hn
  unfold iwEmbStep embLimbStep
  rw [iwWrap_i64 (p.1 * p.2.1) (by linarith [t1.1]) (by linarith [t1.2]),
    iwWrap_i64 (p.1 * p.2.2.1) (by linarith [t2.1]) (by linarith [t2.2]),
    iwWrap_i64 (p.1 * p.2.2.2.1) (by linarith [t3.1]) (by linarith [t3.2]),
    iwWrap_i64 (p.1 * p.2.2.2.2) (by linarith [t4.1]) (by linarith [t4.2]),
    iwWrap_i64 _ hn.1.1 hn.1.2, iwWrap_i64 _ hn.2.1.1 hn.2.1.2, iwWrap_i64 _ hn.2.2.1.1 hn.2.2.1.2,
    iwWrap_i64 _ hn.2.2.2.1 hn.2.2.2.2]

/-- **THE `i64` LOOP IS THE INTEGER LOOP** (lines 919–925): for a row of `int16` words and `d < 2^16`, the wrapping
sums over `e[..d]` equal `embLimbSums`. From `embLimb_term_bound` (each product) and `embLimbSums_partial_bound`
(every prefix state, at `k + 1`). -/
theorem iwEmbSums_eq (d : ℕ) (e : List Fp2) (row : List ℤ) (hd : d < 2 ^ 16) (hrow : ∀ w ∈ row, ZK60.Block.i16 w) :
    iwEmbSums row ((e.take d).map embLimbsOf) = embLimbSums row ((e.take d).map embLimbsOf) := by
  unfold iwEmbSums embLimbSums
  apply iw_foldl_eq
  intro k hk
  have hz := List.of_mem_zip (List.getElem_mem hk)
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hz.2
  have hb := embLimbSums_partial_bound d e row hd hrow (k + 1)
  rw [iw_take_succ_foldl _ _ _ k hk] at hb
  exact iwEmbStep_eq _ _ (hrow _ hz.1) ⟨c, hc.symm⟩ hb

/-- **THE `i128` RECOMBINATION IS EXACT** (line 912): for two values in the `i64` range, the wrapping shift and sum
give `hi * 2^32 + lo`. From `embLimbReduce_arg_bound`. -/
theorem iwEmbRecomb_eq (hi lo : ℤ) (hh : -2 ^ 63 ≤ hi ∧ hi < 2 ^ 63) (hl : -2 ^ 63 ≤ lo ∧ lo < 2 ^ 63) :
    iwEmbRecomb hi lo = hi * 2 ^ 32 + lo := by
  have hA := embLimbReduce_arg_bound hi lo hh hl
  unfold iwEmbRecomb
  rw [iwWrap_i128 (hi * 2 ^ 32) hA.1.1 hA.1.2, iwWrap_i128 (hi * 2 ^ 32 + lo) hA.2.1.1 hA.2.1.2]

theorem iwEmbReduce_eq (hi lo : ℤ) (hh : -2 ^ 63 ≤ hi ∧ hi < 2 ^ 63) (hl : -2 ^ 63 ≤ lo ∧ lo < 2 ^ 63) :
    iwEmbReduce hi lo = embLimbReduce hi lo := by
  unfold iwEmbReduce embLimbReduce
  rw [iwEmbRecomb_eq hi lo hh hl]

/-- **One row as the machine runs it is the model's row** (lines 905–928), for a row of `int16` words and
`d < 2^16`. -/
theorem iwEmbRow_eq (d : ℕ) (e : List Fp2) (row : List ℤ) (hd : d < 2 ^ 16) (hrow : ∀ w ∈ row, ZK60.Block.i16 w) :
    iwEmbRow d e row = embLimbRow d e row := by
  have hb : (-2 ^ 63 ≤ (embLimbSums row ((e.take d).map embLimbsOf)).1
        ∧ (embLimbSums row ((e.take d).map embLimbsOf)).1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbSums row ((e.take d).map embLimbsOf)).2.1
        ∧ (embLimbSums row ((e.take d).map embLimbsOf)).2.1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbSums row ((e.take d).map embLimbsOf)).2.2.1
        ∧ (embLimbSums row ((e.take d).map embLimbsOf)).2.2.1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ (embLimbSums row ((e.take d).map embLimbsOf)).2.2.2
        ∧ (embLimbSums row ((e.take d).map embLimbsOf)).2.2.2 < 2 ^ 63) := by
    have h := embLimbSums_partial_bound d e row hd hrow (row.zip ((e.take d).map embLimbsOf)).length
    rw [List.take_of_length_le (le_refl _)] at h
    exact h
  unfold iwEmbRow embLimbRow
  dsimp only
  rw [iwEmbSums_eq d e row hd hrow, iwEmbReduce_eq _ _ hb.1 hb.2.1, iwEmbReduce_eq _ _ hb.2.2.1 hb.2.2.2]

open ZK60.TokenRun
open ZK60.RunShape.Shield (shieldS0)

/-- **`emb_fold` as the machine runs it** (lines 896–934): `embFoldLimb` with the machine row in the limb branch. -/
def iwEmbFold (on : Bool) (P : InPublic shieldS0) (r : List Fp2) : List Fp2 :=
  let e := eqTableMsb r
  let d := 3072
  if on = true ∧ d < 2 ^ 16 ∧ d ≤ e.length then
    List.ofFn (fun v : Fin P.V => iwEmbRow d e (embRowZ P v))
  else
    List.ofFn (fun v : Fin P.V => embSkipFold (embRowZ P v) e)

theorem iwEmbFold_eq_limb (on : Bool) (P : InPublic shieldS0) (hP : P.Valid) (r : List Fp2) :
    iwEmbFold on P r = embFoldLimb on P r := by
  have h1 : (fun v : Fin P.V => iwEmbRow 3072 (eqTableMsb r) (embRowZ P v))
      = fun v : Fin P.V => embLimbRow 3072 (eqTableMsb r) (embRowZ P v) :=
    funext fun v => iwEmbRow_eq 3072 _ _ (by norm_num) (embRowZ_i16 P hP v)
  have key : ∀ (c : Prop) [Decidable c],
      (if c then List.ofFn (fun v : Fin P.V => iwEmbRow 3072 (eqTableMsb r) (embRowZ P v))
        else List.ofFn (fun v : Fin P.V => embSkipFold (embRowZ P v) (eqTableMsb r)))
        = (if c then List.ofFn (fun v : Fin P.V => embLimbRow 3072 (eqTableMsb r) (embRowZ P v))
          else List.ofFn (fun v : Fin P.V => embSkipFold (embRowZ P v) (eqTableMsb r))) := by
    intro c _
    rw [h1]
  exact key _

/-- **THE MACHINE TABLE IS `embFoldL`**, the switch on or off and for every point `r`, from `P.Valid` alone
(through `embFoldLimb_eq`). -/
theorem iwEmbFold_eq (on : Bool) (P : InPublic shieldS0) (hP : P.Valid) (r : List Fp2) :
    iwEmbFold on P r = embFoldL P r :=
  (iwEmbFold_eq_limb on P hP r).trans (embFoldLimb_eq on P hP r)

end ZK60.ProtocolClassify

namespace ZK60.Exec

/-! ## 3. The weight folds as the machine runs them -/

/-- **One step of the `i128` accumulation** (`mle.rs` lines 270–272 and 313–315): `if v == 0 { continue; }`, else
`sum.0 += wi.c0.0 as i128 * v; sum.1 += wi.c1.0 as i128 * v`, each product wrapping, then each sum wrapping. -/
def iwWfStep (s : ℤ × ℤ) (p : ℤ × Fp2) : ℤ × ℤ :=
  if p.1 = 0 then s
  else (iwWrap 128 (s.1 + iwWrap 128 ((p.2.c0.v.toNat : ℤ) * p.1)),
        iwWrap 128 (s.2 + iwWrap 128 ((p.2.c1.v.toNat : ℤ) * p.1)))

/-- The machine sums of one output, from `(0i128, 0i128)` (lines 265 and 310). -/
def iwWfSums (L : List (ℤ × Fp2)) : ℤ × ℤ := L.foldl iwWfStep (0, 0)

/-- The deferred form of one output (lines 276 and 317) on the machine sums. -/
def iwWfDeferredOut (L : List (ℤ × Fp2)) : Fp2 := ⟨wfReduce (iwWfSums L).1, wfReduce (iwWfSums L).2⟩

/-- `fold_rows_i8` (lines 157–180) with the deferred branch on the machine sums. -/
def iwWfFoldRows (on : Bool) (m : List ℤ) (rows cols : ℕ) (w : List Fp2) : List Fp2 :=
  if on = true ∧ rows ≤ wfBound then
    (List.range cols).map fun j => iwWfDeferredOut (wfRowsCol m cols w.length w j)
  else
    (List.range cols).map fun j => wfFieldOut (wfRowsCol m cols rows w j)

/-- `fold_cols_i8` (lines 182–200) with the deferred branch on the machine sums. -/
def iwWfFoldCols (on : Bool) (m : List ℤ) (rows cols : ℕ) (c : List Fp2) : List Fp2 :=
  if on = true ∧ cols ≤ wfBound then
    (List.range rows).map fun i => iwWfDeferredOut (wfColsRow m cols i c)
  else
    (List.range rows).map fun i => wfFieldOut (wfColsRow m cols i c)

theorem iwWfStep_eq (s : ℤ × ℤ) (p : ℤ × Fp2) (hv : -128 ≤ p.1 ∧ p.1 ≤ 128)
    (hn : (-2 ^ 127 ≤ (wfDefStep s p).1 ∧ (wfDefStep s p).1 < 2 ^ 127)
      ∧ (-2 ^ 127 ≤ (wfDefStep s p).2 ∧ (wfDefStep s p).2 < 2 ^ 127)) :
    iwWfStep s p = wfDefStep s p := by
  by_cases h0 : p.1 = 0
  · unfold iwWfStep wfDefStep
    rw [wf_if_pos h0, wf_if_pos h0]
  · have e : wfDefStep s p = (s.1 + (p.2.c0.v.toNat : ℤ) * p.1, s.2 + (p.2.c1.v.toNat : ℤ) * p.1) := by
      unfold wfDefStep
      rw [wf_if_neg h0]
    rw [e] at hn
    have t0 := wf_term_bound p.2.c0.v p.1 hv
    have t1 := wf_term_bound p.2.c1.v p.1 hv
    rw [e]
    unfold iwWfStep
    rw [wf_if_neg h0, iwWrap_i128 _ t0.2.2.1 t0.2.2.2, iwWrap_i128 _ t1.2.2.1 t1.2.2.2,
      iwWrap_i128 _ hn.1.1 hn.1.2, iwWrap_i128 _ hn.2.1 hn.2.2]

/-- **THE `i128` LOOP IS THE INTEGER LOOP** (lines 266–274 and 311–316): for values `|v| ≤ 128` and at most `wfBound`
pairs, the wrapping sums equal `wfDefSums`. From `wf_term_bound` (each product) and `wf_partial_bound` (every prefix
state, at `k + 1`). -/
theorem iwWfSums_eq (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) (hn : L.length ≤ wfBound) :
    iwWfSums L = wfDefSums L := by
  unfold iwWfSums wfDefSums
  apply iw_foldl_eq
  intro k hk
  have hb := wf_partial_bound L hv hn (k + 1)
  rw [iw_take_succ_foldl _ _ _ k hk] at hb
  exact iwWfStep_eq _ _ (hv _ (List.getElem_mem hk)) hb

/-- **One output as the machine runs it is the model's deferred output**, under the hypotheses of `wf_out_eq`. -/
theorem iwWfDeferredOut_eq (L : List (ℤ × Fp2)) (hv : ∀ p ∈ L, -128 ≤ p.1 ∧ p.1 ≤ 128) (hn : L.length ≤ wfBound) :
    iwWfDeferredOut L = wfDeferredOut L := by
  unfold iwWfDeferredOut wfDeferredOut
  rw [iwWfSums_eq L hv hn]

theorem iwWfFoldRows_eq_model (on : Bool) (m : List ℤ) (rows cols : ℕ) (w : List Fp2)
    (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128) (hw : w.length = rows) :
    iwWfFoldRows on m rows cols w = wfFoldRows on m rows cols w := by
  have hval : ∀ n j, ∀ p ∈ wfRowsCol m cols n w j, -128 ≤ p.1 ∧ p.1 ≤ 128 := by
    intro n j p hp
    unfold wfRowsCol at hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases h : m[i * cols + j]? with
    | none => simp
    | some v => exact hm v (List.mem_of_getElem? h)
  have hlen : ∀ n j, (wfRowsCol m cols n w j).length = n := fun n j => by
    unfold wfRowsCol
    rw [List.length_map, List.length_range]
  unfold iwWfFoldRows wfFoldRows
  by_cases hb : on = true ∧ rows ≤ wfBound
  · rw [wf_if_pos hb, wf_if_pos hb]
    have hf : (fun j => iwWfDeferredOut (wfRowsCol m cols w.length w j))
        = (fun j => wfDeferredOut (wfRowsCol m cols w.length w j)) :=
      funext fun j => iwWfDeferredOut_eq _ (hval _ j) (by rw [hlen, hw]; exact hb.2)
    exact congrArg (fun f => List.map f (List.range cols)) hf
  · rw [wf_if_neg hb, wf_if_neg hb]

/-- **`fold_rows_i8` as the machine runs it, switch on, is the model's `fold_rows_i8` with the switch off**, under
the hypotheses of `wf_foldRows_eq`. -/
theorem iwWfFoldRows_eq (m : List ℤ) (rows cols : ℕ) (w : List Fp2) (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128)
    (hw : w.length = rows) :
    iwWfFoldRows true m rows cols w = wfFoldRows false m rows cols w :=
  (iwWfFoldRows_eq_model true m rows cols w hm hw).trans (wf_foldRows_eq m rows cols w hm hw)

theorem iwWfFoldCols_eq_model (on : Bool) (m : List ℤ) (rows cols : ℕ) (c : List Fp2)
    (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128) :
    iwWfFoldCols on m rows cols c = wfFoldCols on m rows cols c := by
  have hrow : ∀ i, ∀ p ∈ wfColsRow m cols i c, -128 ≤ p.1 ∧ p.1 ≤ 128 := fun i p hp =>
    hm _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.of_mem_zip hp).1))
  have hlen : ∀ i, (wfColsRow m cols i c).length ≤ cols := fun i => by
    unfold wfColsRow
    rw [List.length_zip]
    exact le_trans (Nat.min_le_left _ _) (List.length_take_le _ _)
  unfold iwWfFoldCols wfFoldCols
  by_cases hb : on = true ∧ cols ≤ wfBound
  · rw [wf_if_pos hb, wf_if_pos hb]
    have hf : (fun i => iwWfDeferredOut (wfColsRow m cols i c)) = (fun i => wfDeferredOut (wfColsRow m cols i c)) :=
      funext fun i => iwWfDeferredOut_eq _ (hrow i) (le_trans (hlen i) hb.2)
    exact congrArg (fun f => List.map f (List.range rows)) hf
  · rw [wf_if_neg hb, wf_if_neg hb]

/-- **`fold_cols_i8` as the machine runs it, switch on, is the model's `fold_cols_i8` with the switch off**, under
the hypotheses of `wf_foldCols_eq`. -/
theorem iwWfFoldCols_eq (m : List ℤ) (rows cols : ℕ) (c : List Fp2) (hm : ∀ v ∈ m, -128 ≤ v ∧ v ≤ 128) :
    iwWfFoldCols true m rows cols c = wfFoldCols false m rows cols c :=
  (iwWfFoldCols_eq_model true m rows cols c hm).trans (wf_foldCols_eq m rows cols c hm)

/-- **The bound test does not wrap** (lines 250 and 300): `u64::MAX as u128 * max_abs as u128` with `max_abs = 128`
is below `2^128`, so the `u128` product (here reduced mod `2^128`) is the integer product, and
`i128::MAX as u128 / product` is `wfBound` (`u128` division does not wrap). -/
theorem iwWfBound_test :
    (2 ^ 64 - 1) * 128 < 2 ^ 128 ∧ (2 ^ 127 - 1) / ((2 ^ 64 - 1) * 128 % 2 ^ 128) = wfBound := by
  have h : ((2 : ℕ) ^ 64 - 1) * 128 < 2 ^ 128 := by norm_num
  refine ⟨h, ?_⟩
  unfold wfBound
  rw [Nat.mod_eq_of_lt h]

end ZK60.Exec

#print axioms ZK60.ProtocolClassify.iwEmbSums_eq
#print axioms ZK60.ProtocolClassify.iwEmbRecomb_eq
#print axioms ZK60.ProtocolClassify.iwEmbReduce_eq
#print axioms ZK60.ProtocolClassify.iwEmbRow_eq
#print axioms ZK60.ProtocolClassify.iwEmbFold_eq_limb
#print axioms ZK60.ProtocolClassify.iwEmbFold_eq
#print axioms ZK60.Exec.iwWfSums_eq
#print axioms ZK60.Exec.iwWfDeferredOut_eq
#print axioms ZK60.Exec.iwWfFoldRows_eq_model
#print axioms ZK60.Exec.iwWfFoldRows_eq
#print axioms ZK60.Exec.iwWfFoldCols_eq_model
#print axioms ZK60.Exec.iwWfFoldCols_eq
#print axioms ZK60.Exec.iwWfBound_test
