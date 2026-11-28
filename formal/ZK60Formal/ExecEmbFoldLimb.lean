/-
D63 (the classifier's first stage, IN-C), the [A26] embedding fold in integer limbs:
`hashline/src/private_block/token_io/classify.rs`'s `emb_fold` (lines 896–934) in its default configuration
(`a26_emb_on()`, on unless `HL_A26_EMB=0`), executable, and proved to give the SAME WORDS as
`RunStgShieldEmbFold.lean`'s `embFoldL` (the per-word field fold that names stage IN-C's fold in the Lean model),
switch on or off (read 2026-11-28; nothing there is changed).

What is mirrored, on `ExecField.lean`'s `Fp` / `Fp2`:
* `split` (line 906; `embLimbHi`, `embLimbLo`): a 64-bit word's high and low 32-bit halves, as integers;
* the limbs of the first `d` eq entries (lines 907–910; `embLimbsOf` over `e.take d`), `[h0, l0, h1, l1]`;
* the row loop (lines 919–925; `embLimbStep`, `embLimbSums`): four accumulators, `s[j] += w * l[j]`, over the row
  zipped with the limbs. The code adds in `i64`; the model adds in `ℤ`, and `embLimbSums_partial_bound` proves that no
  partial sum leaves `[-2^63, 2^63)`, so the two are the same;
* `reduce` (lines 911–915; `embLimbReduce`): `(hi << 32) + lo` in `i128` (`embLimbReduce_arg_bound`: no wrap),
  `Fp::from_u128` of the absolute value, `ZERO.sub` of it when the integer is negative;
* the other form (line 932; `embSkipFold`): the per-word field fold with its zero skip;
* `emb_fold` itself (`embFoldLimb`): the test `a26_emb_on() && self.d < 1 << 16 && e.len() >= self.d` with the switch
  as a `Bool` argument and `d = 3072` (the width of `InPublic shieldS0`'s embedding rows), the limb form for every
  token when the test holds, the other form otherwise. The parallel iterator over the tokens is `List.ofFn` (each
  entry is computed from its own row only; `collect` keeps the order).

What is proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `embLimb_term_bound`, **`embLimbSums_partial_bound`**, `embLimbReduce_arg_bound`: the integer steps never wrap
  (`int16` row words, any 64-bit eq words, `d < 2^16`);
* **`embLimbRow_eq`**: one row's limb value EQUALS `mleSumBase` of the row's `from_i64` words against `e`, as `Fp2`
  words, for `int16` words, `d < 2^16` and at most `d` words; no hypothesis on `e`;
* `embSkipFold_eq` (the zero skip changes no word); `embLimb_pad` and `embRowL_split` (the Lean row's `1024` zero
  padding words change nothing);
* **`embFoldLimb_eq`**: `embFoldLimb on P r = embFoldL P r` for both settings of the switch and every `r`, from
  `P.Valid` alone.

Not done here: no theorem of the tree is restated on `embFoldLimb`. Stage IN-C's verifier takes the fold as a
parameter and the run-level theorems name `embFoldL`; `embFoldLimb_eq` says the two are the same list of words.
-/
import ZK60Formal.RunStgShieldEmbFold
import ZK60Formal.ExecOpeningSparse

set_option autoImplicit false

namespace ZK60.ProtocolClassify

open ZK60 ZK60.Exec
open ZK60.Circuit (gP GF)

/-! ## 1. The limb form of one row -/

/-- `split`'s high limb (`classify.rs` line 906): `i64::from((x >> 32) as u32)`, as an integer. -/
def embLimbHi (x : UInt64) : ℤ := ((x >>> 32).toNat : ℤ)

/-- `split`'s low limb (line 906): `i64::from(x as u32)`, the word mod `2^32`, as an integer. -/
def embLimbLo (x : UInt64) : ℤ := ((x.toNat % 2 ^ 32 : ℕ) : ℤ)

/-- One eq entry's four limbs (lines 907–910): `[h0, l0, h1, l1]` of `c.c0` and `c.c1`. -/
def embLimbsOf (c : Fp2) : ℤ × ℤ × ℤ × ℤ := (embLimbHi c.c0.v, embLimbLo c.c0.v, embLimbHi c.c1.v, embLimbLo c.c1.v)

/-- One step of the row loop (lines 920–925): for the word `w` and the limbs `l`, `s[j] += w * l[j]` for the four
accumulators in order. -/
def embLimbStep (s : ℤ × ℤ × ℤ × ℤ) (p : ℤ × (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  (s.1 + p.1 * p.2.1, s.2.1 + p.1 * p.2.2.1, s.2.2.1 + p.1 * p.2.2.2.1, s.2.2.2 + p.1 * p.2.2.2.2)

/-- The row loop (lines 919–925): from `[0; 4]`, over the row's words zipped with the limbs, in order.

The Rust adds in `i64` (which wraps silently in a release build); this model adds in `ℤ`. The two agree because no
partial sum leaves `[-2^63, 2^63)`: `embLimbSums_partial_bound` (item 2), on the row's `int16` words and fewer than
`2^16` terms. -/
def embLimbSums (row : List ℤ) (limbs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  (row.zip limbs).foldl embLimbStep (0, 0, 0, 0)

/-- `reduce` (lines 911–915): `s = (hi << 32) + lo` (in `i128`; here `hi * 2^32 + lo` in `ℤ`, the same value by
`embLimbReduce_arg_bound`), `m = Fp::from_u128(s.unsigned_abs())`, and `ZERO.sub(m)` when `s < 0`. -/
def embLimbReduce (hi lo : ℤ) : Fp :=
  let s := hi * 2 ^ 32 + lo
  let m := Fp.fromU128 s.natAbs
  if s < 0 then Fp.zero.sub m else m

/-- **The limb form for one row** (lines 905–928, the body of the `map` for one token `v`): the limbs of the first
`d` eq entries (`e[..d]`, here `e.take d`), the four sums over the row, and `Fp2::new(reduce(s[0], s[1]),
reduce(s[2], s[3]))`. -/
def embLimbRow (d : ℕ) (e : List Fp2) (row : List ℤ) : Fp2 :=
  let s := embLimbSums row ((e.take d).map embLimbsOf)
  ⟨embLimbReduce s.1 s.2.1, embLimbReduce s.2.2.1 s.2.2.2⟩

/-- **The per-word field fold with its zero skip** (line 932, the form taken with the switch off or when the guard at
line 905 fails): from `Fp2::ZERO`, over the row zipped with `e`, `a` for a zero word, else
`a.add(c.mul_base(Fp::from_i64(w)))`. -/
def embSkipFold (row : List ℤ) (e : List Fp2) : Fp2 :=
  (row.zip e).foldl (fun a p => if p.1 = 0 then a else a.add (p.2.mulBase (Fp.fromI64 p.1))) Fp2.zero

/-! ## 2. No overflow -/

theorem embLimbStep_foldl : ∀ (L : List (ℤ × (ℤ × ℤ × ℤ × ℤ))) (acc : ℤ × ℤ × ℤ × ℤ),
    L.foldl embLimbStep acc
      = (acc.1 + (L.map fun p => p.1 * p.2.1).sum, acc.2.1 + (L.map fun p => p.1 * p.2.2.1).sum,
         acc.2.2.1 + (L.map fun p => p.1 * p.2.2.2.1).sum, acc.2.2.2 + (L.map fun p => p.1 * p.2.2.2.2).sum)
  | [], acc => by simp
  | p :: L, acc => by
    rw [List.foldl_cons, embLimbStep_foldl L]
    simp only [embLimbStep, List.map_cons, List.sum_cons, add_assoc]

theorem embLimbHi_bound (x : UInt64) : 0 ≤ embLimbHi x ∧ embLimbHi x < 2 ^ 32 := by
  have hx := x.toNat_lt
  have h : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  unfold embLimbHi
  rw [h]
  omega

theorem embLimbLo_bound (x : UInt64) : 0 ≤ embLimbLo x ∧ embLimbLo x < 2 ^ 32 := by
  unfold embLimbLo
  omega

/-- `hi·2^32 + lo` of a word's two limbs is the word. -/
theorem embLimbHi_limbLo (x : UInt64) : embLimbHi x * 2 ^ 32 + embLimbLo x = (x.toNat : ℤ) := by
  have h : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  unfold embLimbHi embLimbLo
  rw [h]
  omega

/-- **Each product `w * limb`** (line 923) of an `int16` word and a limb in `[0, 2^32)` lies in `[-2^47, 2^47]`. -/
theorem embLimb_term_bound (w l : ℤ) (hw : ZK60.Block.i16 w) (hl : 0 ≤ l ∧ l < 2 ^ 32) :
    -2 ^ 47 ≤ w * l ∧ w * l ≤ 2 ^ 47 := by
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hl1, hl2⟩ := hl
  constructor
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ w + 2 ^ 15 by linarith) hl1]
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 ^ 15 - w by linarith) hl1]

theorem embLimb_sum_bound {β : Type} (g : β → ℤ) : ∀ (L : List (ℤ × β)),
    (∀ p ∈ L, ZK60.Block.i16 p.1 ∧ 0 ≤ g p.2 ∧ g p.2 < 2 ^ 32) →
      -((L.length : ℤ) * 2 ^ 47) ≤ (L.map fun p => p.1 * g p.2).sum
        ∧ (L.map fun p => p.1 * g p.2).sum ≤ (L.length : ℤ) * 2 ^ 47
  | [], _ => by simp
  | p :: L, h => by
    have ih := embLimb_sum_bound g L (fun q hq => h q (List.mem_cons_of_mem p hq))
    obtain ⟨hw, hg⟩ := h p List.mem_cons_self
    have ht := embLimb_term_bound p.1 (g p.2) hw hg
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith [ih.1, ih.2, ht.1, ht.2]

/-- A sum of at most `2^16 - 1` terms in `[-2^47, 2^47]` lies in `[-2^63, 2^63)`. -/
theorem embLimb_sum_i64 {β : Type} (g : β → ℤ) (L : List (ℤ × β)) (hn : L.length < 2 ^ 16)
    (h : ∀ p ∈ L, ZK60.Block.i16 p.1 ∧ 0 ≤ g p.2 ∧ g p.2 < 2 ^ 32) :
    -2 ^ 63 ≤ (L.map fun p => p.1 * g p.2).sum ∧ (L.map fun p => p.1 * g p.2).sum < 2 ^ 63 := by
  have hb := embLimb_sum_bound g L h
  have hn' : (L.length : ℤ) ≤ 65535 := by exact_mod_cast (show L.length ≤ 65535 by omega)
  constructor <;> nlinarith [hb.1, hb.2]

/-- **No `i64` accumulator ever wraps** (lines 919–925): for `d < 2^16` and a row of `int16` words, after the first
`k` pairs of the loop (every `k`: every partial sum, not only the last), each of the four accumulators lies in
`[-2^63, 2^63)`. Each single `+=` changes one accumulator, so every intermediate state is of this form. -/
theorem embLimbSums_partial_bound (d : ℕ) (e : List Fp2) (row : List ℤ) (hd : d < 2 ^ 16)
    (hrow : ∀ w ∈ row, ZK60.Block.i16 w) (k : ℕ) :
    let s := ((row.zip ((e.take d).map embLimbsOf)).take k).foldl embLimbStep (0, 0, 0, 0)
    (-2 ^ 63 ≤ s.1 ∧ s.1 < 2 ^ 63) ∧ (-2 ^ 63 ≤ s.2.1 ∧ s.2.1 < 2 ^ 63)
      ∧ (-2 ^ 63 ≤ s.2.2.1 ∧ s.2.2.1 < 2 ^ 63) ∧ (-2 ^ 63 ≤ s.2.2.2 ∧ s.2.2.2 < 2 ^ 63) := by
  intro s
  have hs : s = _ := embLimbStep_foldl _ _
  set L := (row.zip ((e.take d).map embLimbsOf)).take k with hL
  have hlen : L.length < 2 ^ 16 := by
    have h1 : L.length ≤ (row.zip ((e.take d).map embLimbsOf)).length := by
      rw [hL, List.length_take]; exact Nat.min_le_right _ _
    have h2 : (row.zip ((e.take d).map embLimbsOf)).length ≤ ((e.take d).map embLimbsOf).length := by
      rw [List.length_zip]; exact Nat.min_le_right _ _
    have h3 : ((e.take d).map embLimbsOf).length ≤ d := by
      rw [List.length_map]; exact List.length_take_le _ _
    omega
  have hmem : ∀ p ∈ L, ZK60.Block.i16 p.1 ∧ ∃ c, p.2 = embLimbsOf c := by
    intro p hp
    have hz := List.of_mem_zip (List.mem_of_mem_take hp)
    refine ⟨hrow _ hz.1, ?_⟩
    obtain ⟨c, _, hc⟩ := List.mem_map.mp hz.2
    exact ⟨c, hc.symm⟩
  rw [hs]
  simp only [zero_add]
  refine ⟨embLimb_sum_i64 (fun l => l.1) L hlen (fun p hp => ?_), embLimb_sum_i64 (fun l => l.2.1) L hlen (fun p hp => ?_),
    embLimb_sum_i64 (fun l => l.2.2.1) L hlen (fun p hp => ?_), embLimb_sum_i64 (fun l => l.2.2.2) L hlen (fun p hp => ?_)⟩ <;>
  · obtain ⟨hw, c, hc⟩ := hmem p hp
    refine ⟨hw, ?_⟩
    rw [hc]
    simp only [embLimbsOf]
    first
      | exact embLimbHi_bound _
      | exact embLimbLo_bound _

/-- **The `i128` step is exact** (line 912): for sums in `[-2^63, 2^63)`, `hi << 32` and `(hi << 32) + lo` lie in
`[-2^127, 2^127)`, and the argument of `from_u128` (`unsigned_abs`) is below `2^128`. -/
theorem embLimbReduce_arg_bound (hi lo : ℤ) (hh : -2 ^ 63 ≤ hi ∧ hi < 2 ^ 63) (hl : -2 ^ 63 ≤ lo ∧ lo < 2 ^ 63) :
    (-2 ^ 127 ≤ hi * 2 ^ 32 ∧ hi * 2 ^ 32 < 2 ^ 127) ∧ (-2 ^ 127 ≤ hi * 2 ^ 32 + lo ∧ hi * 2 ^ 32 + lo < 2 ^ 127)
      ∧ (hi * 2 ^ 32 + lo).natAbs < 2 ^ 128 := by
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨h3, h4⟩ := hl
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have : ((hi * 2 ^ 32 + lo).natAbs : ℤ) < 2 ^ 128 := by
    rw [Int.natCast_natAbs, abs_lt]
    constructor <;> linarith
  exact_mod_cast this

/-! ## 3. The limb form is the per-word field fold, word for word -/

/-- The zip over `e[..d]` is the zip over `e` for a row of at most `d` words. -/
theorem embLimb_zip_take {α β : Type} : ∀ (l : List α) (e : List β) (d : ℕ), l.length ≤ d →
    l.zip (e.take d) = l.zip e
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, 0, h => by simp at h
  | _ :: l, _ :: e, d + 1, h => by
    rw [List.take_succ_cons, List.zip_cons_cons, List.zip_cons_cons,
      embLimb_zip_take l e d (by simp at h; omega)]

/-- The two limb sums of one word component recombine into the integer sum of `w * c` (`c` the raw word). -/
theorem embLimb_sum_split (u : Fp2 → UInt64) : ∀ L : List (ℤ × Fp2),
    (L.map fun p => p.1 * embLimbHi (u p.2)).sum * 2 ^ 32 + (L.map fun p => p.1 * embLimbLo (u p.2)).sum
      = (L.map fun p => p.1 * ((u p.2).toNat : ℤ)).sum
  | [] => by simp
  | p :: L => by
    have ih := embLimb_sum_split u L
    have hx := embLimbHi_limbLo (u p.2)
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih + p.1 * hx

/-- One component of the per-word fold (no zero skip): canonical, and its reading is the start's plus the integer
sum of `w * c` over the pairs (`c` the raw word of the component). -/
theorem embLimb_fold_comp (pr : Fp2 → Fp) (hadd : ∀ a b : Fp2, pr (a.add b) = (pr a).add (pr b))
    (hmul : ∀ (c : Fp2) (r : Fp), pr (c.mulBase r) = (pr c).mul r) :
    ∀ (L : List (ℤ × Fp2)) (acc : Fp2), (pr acc).Canon → (∀ p ∈ L, -2 ^ 64 < p.1 ∧ p.1 < 2 ^ 64) →
      (pr (L.foldl (fun a p => a.add (p.2.mulBase (Fp.fromI64 p.1))) acc)).Canon
        ∧ (pr (L.foldl (fun a p => a.add (p.2.mulBase (Fp.fromI64 p.1))) acc)).toGF
          = (pr acc).toGF + (((L.map fun p => p.1 * ((pr p.2).v.toNat : ℤ)).sum : ℤ) : GF)
  | [], acc, h, _ => by simp [h]
  | p :: L, acc, h, hb => by
    have hp := hb p List.mem_cons_self
    have hc : (pr (acc.add (p.2.mulBase (Fp.fromI64 p.1)))).Canon := by
      rw [hadd]; exact Fp.add_canon _ _
    obtain ⟨ih1, ih2⟩ := embLimb_fold_comp pr hadd hmul L _ hc (fun q hq => hb q (List.mem_cons_of_mem p hq))
    rw [List.foldl_cons]
    refine ⟨ih1, ?_⟩
    rw [ih2, hadd, hmul, Fp.toGF_add _ _ h (Fp.mul_canon _ _), Fp.toGF_mul, Fp.toGF_fromI64 _ hp.1 hp.2]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    rw [show (pr p.2).toGF = (((pr p.2).v.toNat : ℕ) : GF) from rfl]
    ring

/-- `reduce` gives a canonical word whose reading is the integer `hi * 2^32 + lo` (for `from_u128`'s argument below
`2^128`). -/
theorem embLimbReduce_spec (hi lo : ℤ) (h : (hi * 2 ^ 32 + lo).natAbs < 2 ^ 128) :
    (embLimbReduce hi lo).Canon ∧ (embLimbReduce hi lo).toGF = ((hi * 2 ^ 32 + lo : ℤ) : GF) := by
  have hm := Fp.toGF_reduce128 _ h
  have hz : Fp.zero.Canon := by decide
  unfold embLimbReduce Fp.fromU128
  dsimp only
  split_ifs with hs
  · refine ⟨Fp.sub_canon _ _ hz (Fp.reduce128_canon _), ?_⟩
    rw [Fp.toGF_sub _ _ hz (Fp.reduce128_canon _), hm]
    have e : (((hi * 2 ^ 32 + lo).natAbs : ℕ) : GF) = -((hi * 2 ^ 32 + lo : ℤ) : GF) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hs.le, Int.cast_neg]
    rw [e]
    simp [Fp.toGF, Fp.zero]
  · refine ⟨Fp.reduce128_canon _, ?_⟩
    rw [hm, ← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hs)]

theorem embLimb_fp2_ext {a b : Fp} {X : Fp2} (h0 : a = X.c0) (h1 : b = X.c1) : (⟨a, b⟩ : Fp2) = X := by
  cases X
  simp only at h0 h1
  rw [h0, h1]

/-- **THE LIMB FORM IS THE PER-WORD FIELD FOLD, AS `Fp2` WORDS** (one row): for a row of `int16` words, `d < 2^16`
and at most `d` words, the limb form over `e[..d]` equals `mle::eval_mle_base`'s sum (`mleSumBase`) of the row's
`from_i64` words against `e`. No hypothesis on `e`: neither its length nor the canonicity of its words (the limbs
split the raw words, and both sides reduce the same integer). -/
theorem embLimbRow_eq (d : ℕ) (e : List Fp2) (row : List ℤ) (hrow : ∀ w ∈ row, ZK60.Block.i16 w) (hd : d < 2 ^ 16)
    (hlen : row.length ≤ d) : embLimbRow d e row = mleSumBase (row.map Fp.fromI64) e := by
  set L := row.zip e with hL
  have hLlen : L.length < 2 ^ 16 := by
    have : L.length ≤ row.length := by rw [hL, List.length_zip]; exact Nat.min_le_left _ _
    omega
  have hw : ∀ p ∈ L, ZK60.Block.i16 p.1 := fun p hp => hrow _ (List.of_mem_zip hp).1
  have hS : embLimbSums row ((e.take d).map embLimbsOf)
      = ((L.map fun p => p.1 * embLimbHi p.2.c0.v).sum, (L.map fun p => p.1 * embLimbLo p.2.c0.v).sum,
         (L.map fun p => p.1 * embLimbHi p.2.c1.v).sum, (L.map fun p => p.1 * embLimbLo p.2.c1.v).sum) := by
    unfold embLimbSums
    rw [List.zip_map_right, embLimb_zip_take row e d hlen, ← hL, embLimbStep_foldl]
    simp [List.map_map, Function.comp_def, embLimbsOf]
  have hb : ∀ g : Fp2 → ℤ, (∀ c, 0 ≤ g c ∧ g c < 2 ^ 32) →
      -2 ^ 63 ≤ (L.map fun p => p.1 * g p.2).sum ∧ (L.map fun p => p.1 * g p.2).sum < 2 ^ 63 :=
    fun g hg => embLimb_sum_i64 g L hLlen (fun p hp => ⟨hw p hp, hg p.2⟩)
  have hA0 := embLimbReduce_arg_bound _ _ (hb (fun c => embLimbHi c.c0.v) (fun c => embLimbHi_bound _))
    (hb (fun c => embLimbLo c.c0.v) (fun c => embLimbLo_bound _))
  have hA1 := embLimbReduce_arg_bound _ _ (hb (fun c => embLimbHi c.c1.v) (fun c => embLimbHi_bound _))
    (hb (fun c => embLimbLo c.c1.v) (fun c => embLimbLo_bound _))
  have hR0 := embLimbReduce_spec _ _ hA0.2.2
  have hR1 := embLimbReduce_spec _ _ hA1.2.2
  have hs0 : (L.map fun p => p.1 * embLimbHi p.2.c0.v).sum * 2 ^ 32 + (L.map fun p => p.1 * embLimbLo p.2.c0.v).sum
      = (L.map fun p => p.1 * (p.2.c0.v.toNat : ℤ)).sum := embLimb_sum_split (fun c => c.c0.v) L
  have hs1 : (L.map fun p => p.1 * embLimbHi p.2.c1.v).sum * 2 ^ 32 + (L.map fun p => p.1 * embLimbLo p.2.c1.v).sum
      = (L.map fun p => p.1 * (p.2.c1.v.toNat : ℤ)).sum := embLimb_sum_split (fun c => c.c1.v) L
  have hR : mleSumBase (row.map Fp.fromI64) e
      = L.foldl (fun a p => a.add (p.2.mulBase (Fp.fromI64 p.1))) Fp2.zero := by
    unfold mleSumBase
    rw [List.zip_map_left, List.foldl_map, ← hL]
    rfl
  have hb64 : ∀ p ∈ L, -2 ^ 64 < p.1 ∧ p.1 < 2 ^ 64 := fun p hp => by
    obtain ⟨h1, h2⟩ := hw p hp
    constructor <;> linarith
  have hz : Fp.zero.Canon := by decide
  have hz0 : Fp.zero.toGF = 0 := by simp [Fp.zero, Fp.toGF]
  have hF0 := embLimb_fold_comp (fun a => a.c0) (fun _ _ => rfl) (fun _ _ => rfl) L Fp2.zero hz hb64
  have hF1 := embLimb_fold_comp (fun a => a.c1) (fun _ _ => rfl) (fun _ _ => rfl) L Fp2.zero hz hb64
  beta_reduce at hF0 hF1 hR0 hR1
  unfold embLimbRow
  dsimp only
  rw [hS, hR]
  apply embLimb_fp2_ext
  · refine Fp.toGF_injective hR0.1 hF0.1 ?_
    rw [hR0.2, hs0, hF0.2]
    show _ = Fp.zero.toGF + _
    rw [hz0, zero_add]
  · refine Fp.toGF_injective hR1.1 hF1.1 ?_
    rw [hR1.2, hs1, hF1.2]
    show _ = Fp.zero.toGF + _
    rw [hz0, zero_add]

theorem embLimb_fromI64_zero : Fp.fromI64 0 = Fp.zero := by decide

/-- A zero word's term changes nothing: `acc.add(c.mul_base(from_i64(0))) = acc` for a canonical `acc`. -/
theorem embLimb_skip_zero (c acc : Fp2) (w : ℤ) (h : acc.Canon) (hw : w = 0) :
    acc.add (c.mulBase (Fp.fromI64 w)) = acc := by
  subst hw
  rw [embLimb_fromI64_zero, a26_mulBase_zero, a26_add_zero acc h]

theorem embSkipFold_aux (L : List (ℤ × Fp2)) : ∀ (acc : Fp2), acc.Canon →
    L.foldl (fun a p => if p.1 = 0 then a else a.add (p.2.mulBase (Fp.fromI64 p.1))) acc
      = L.foldl (fun a p => a.add (p.2.mulBase (Fp.fromI64 p.1))) acc := by
  induction L with
  | nil => intro acc _; rw [List.foldl_nil, List.foldl_nil]
  | cons p L ih =>
    intro acc h
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hp : p.1 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), embLimb_skip_zero p.2 acc p.1 h hp]
      exact ih acc h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      exact ih _ (Fp2.canon_add _ _)

/-- **The zero skip is the same word** (line 932): a zero word's term `c.mul_base(from_i64(0))` is the zero word and
adding it to a canonical word changes nothing, so the skipping fold is `mleSumBase` of the row (no hypothesis). -/
theorem embSkipFold_eq (row : List ℤ) (e : List Fp2) : embSkipFold row e = mleSumBase (row.map Fp.fromI64) e := by
  unfold embSkipFold mleSumBase
  rw [embSkipFold_aux _ _ Fp2.canon_zero, List.zip_map_left, List.foldl_map]
  rfl

theorem embLimb_foldl_zeros : ∀ (k : ℕ) (e : List Fp2) (acc : Fp2), acc.Canon →
    ((List.replicate k Fp.zero).zip e).foldl (fun a p => a.add (p.2.mulBase p.1)) acc = acc
  | 0, _, _, _ => by simp
  | _ + 1, [], _, _ => by simp
  | k + 1, c :: e, acc, h => by
    rw [List.replicate_succ, List.zip_cons_cons, List.foldl_cons]
    dsimp only
    rw [a26_mulBase_zero, a26_add_zero acc h]
    exact embLimb_foldl_zeros k e acc h

theorem embLimb_foldl_pad (k : ℕ) : ∀ (l : List Fp) (e : List Fp2) (acc : Fp2), acc.Canon →
    ((l ++ List.replicate k Fp.zero).zip e).foldl (fun a p => a.add (p.2.mulBase p.1)) acc
      = (l.zip e).foldl (fun a p => a.add (p.2.mulBase p.1)) acc
  | [], e, acc, h => by
    rw [List.nil_append, embLimb_foldl_zeros k e acc h]
    rfl
  | _ :: _, [], _, _ => by simp
  | _ :: l, _ :: e, _, _ => by
    rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons, List.foldl_cons, List.foldl_cons]
    exact embLimb_foldl_pad k l e _ (Fp2.canon_add _ _)

/-- **Padding words are zero and change nothing** (the Lean row's `1024` padding columns against the Rust's
`d = 3072` words): for every `e`. -/
theorem embLimb_pad (l : List Fp) (k : ℕ) (e : List Fp2) :
    mleSumBase (l ++ List.replicate k Fp.zero) e = mleSumBase l e :=
  embLimb_foldl_pad k l e _ Fp2.canon_zero

/-! ## 4. The table -/

open ZK60.TokenRun
open ZK60.RunShape.Shield (shieldS0)

/-- **Row `v` of the embedding as the Rust holds it** (`emb_row(v)`, `self.d = 3072` `i16` words), as integers. -/
def embRowZ (P : InPublic shieldS0) (v : ℕ) : List ℤ :=
  List.ofFn (fun j : Fin 3072 => P.emb v ⟨j.val, j.isLt⟩)

/-- The Lean's padded row is the Rust's row in `from_i64` words, then `1024` zero words. -/
theorem embRowL_split (P : InPublic shieldS0) (v : ℕ) :
    embRowL P v = (embRowZ P v).map Fp.fromI64 ++ List.replicate 1024 Fp.zero := by
  apply List.ext_getElem
  · rw [embRowL_length, List.length_append, List.length_map, embRowZ, List.length_ofFn, List.length_replicate]
  · intro n h1 h2
    simp only [embRowL, embRowZ, List.getElem_ofFn, List.getElem_append, List.length_map, List.length_ofFn,
      List.getElem_map, List.getElem_replicate]

/-- **`ClassifierTables::emb_fold`** (lines 896–934), with the switch `on` (`a26_emb_on()`, on unless
`HL_A26_EMB=0`): `e = eq_table_msb(r)`; when `on`, `d < 2^16` and `e.len() >= d`, every token's limb form; otherwise
every token's zero-skipping per-word fold. The code maps the tokens with rayon's `into_par_iter`; each entry is
computed from its own row only, and `collect` keeps the order, which is `List.ofFn`'s. -/
def embFoldLimb (on : Bool) (P : InPublic shieldS0) (r : List Fp2) : List Fp2 :=
  let e := eqTableMsb r
  let d := 3072
  if on = true ∧ d < 2 ^ 16 ∧ d ≤ e.length then
    List.ofFn (fun v : Fin P.V => embLimbRow d e (embRowZ P v))
  else
    List.ofFn (fun v : Fin P.V => embSkipFold (embRowZ P v) e)

theorem embRowZ_i16 (P : InPublic shieldS0) (hP : P.Valid) (v : ℕ) : ∀ w ∈ embRowZ P v, ZK60.Block.i16 w := by
  intro w hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
  exact hP.emb v _

/-- **THE TABLE: `emb_fold` IS `embFoldL`**, the switch on or off and for every point `r` (no length or canonicity
hypothesis on `r`; the length test is modelled with its fallback), from `P.Valid` alone (the `int16` range). -/
theorem embFoldLimb_eq (on : Bool) (P : InPublic shieldS0) (hP : P.Valid) (r : List Fp2) :
    embFoldLimb on P r = embFoldL P r := by
  have hrow := embRowZ_i16 P hP
  have hlen : ∀ v, (embRowZ P v).length ≤ 3072 := fun v => by
    rw [embRowZ, List.length_ofFn]
  have hL : ∀ v, mleSumBase (embRowL P v) (eqTableMsb r)
      = mleSumBase ((embRowZ P v).map Fp.fromI64) (eqTableMsb r) :=
    fun v => by rw [embRowL_split, embLimb_pad]
  have hd : (3072 : ℕ) < 2 ^ 16 := by norm_num
  have h1 : (fun v : Fin P.V => embLimbRow 3072 (eqTableMsb r) (embRowZ P v))
      = fun v : Fin P.V => mleSumBase (embRowL P v) (eqTableMsb r) :=
    funext fun v => (embLimbRow_eq 3072 _ _ (hrow v) hd (hlen v)).trans (hL v).symm
  have h2 : (fun v : Fin P.V => embSkipFold (embRowZ P v) (eqTableMsb r))
      = fun v : Fin P.V => mleSumBase (embRowL P v) (eqTableMsb r) :=
    funext fun v => (embSkipFold_eq _ _).trans (hL v).symm
  have key : ∀ (c : Prop) [Decidable c],
      (if c then List.ofFn (fun v : Fin P.V => embLimbRow 3072 (eqTableMsb r) (embRowZ P v))
        else List.ofFn (fun v : Fin P.V => embSkipFold (embRowZ P v) (eqTableMsb r)))
        = List.ofFn (fun v : Fin P.V => mleSumBase (embRowL P v) (eqTableMsb r)) := by
    intro c _
    rw [h1, h2, ite_self]
  exact key _

end ZK60.ProtocolClassify

#print axioms ZK60.ProtocolClassify.embLimb_term_bound
#print axioms ZK60.ProtocolClassify.embLimbSums_partial_bound
#print axioms ZK60.ProtocolClassify.embLimbReduce_arg_bound
#print axioms ZK60.ProtocolClassify.embLimbRow_eq
#print axioms ZK60.ProtocolClassify.embSkipFold_eq
#print axioms ZK60.ProtocolClassify.embLimb_pad
#print axioms ZK60.ProtocolClassify.embRowL_split
#print axioms ZK60.ProtocolClassify.embFoldLimb_eq
