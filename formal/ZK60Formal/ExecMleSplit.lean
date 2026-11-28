/-
D63 step L6 / L9 (the executable verifier), the [A26] split evaluation: `zkp-core/src/mle.rs`'s `SplitEq` (lines 86–117),
executable, and proved to give the SAME WORD as `eval_mle_ext` (`ExecMle.lean`'s `evalMleExt`), so that the verifier's
arm of `run_slot` (`hashline/src/private_block/argument.rs` lines 2261–2268) in its default configuration
(`a26_mle_on()`, on unless `HL_A26_MLE=0`) computes the terminal value `ExecBlockVerify.lean`'s `tabVal` models.

What is mirrored (read 2026-11-28; nothing there is changed), on `ExecField.lean`'s `Fp2`:
* `SplitEq::new(r)`: `n = r.len()`, `lo_log = n / 2` (Nat division), `hi = eq_table_msb(&r[..n - lo_log])`,
  `lo = eq_table_msb(&r[n - lo_log..])` (`SplitEq.new`: `take` / `drop` at `n - n / 2`);
* `SplitEq::eval_ext(v)`: `w = lo.len()`, the assertion `v.len() == hi.len() * w` and rayon's `par_chunks(w)`
  assertion `w != 0`, both as a refusal (`none`, as `evalMleExt` does it; for `SplitEq.new` the second never fires,
  `w = 2^(n/2)`); `v.par_chunks(w)` (`chunks w v`: consecutive slices of `w` words, the last one shorter; under the
  first assertion all have length `w`) zipped with `hi`; per pair `(row, h)` the inner sequential fold
  `row.iter().zip(lo).fold(ZERO, |a, (x, e)| a.add(x.mul(*e)))` (`splitRow`, the operand order `x.mul(e)` kept), times
  `h` as `inner.mul(*h)`; the outer sum from `ZERO`. The code sums the outer terms with rayon's `reduce`, in a tree;
  the Lean mirror sums left to right (`splitSum`), as `ExecMle.lean`'s header does for `eval_mle_ext`: both add
  canonical words (`add`'s output is always canonical) whose values in the field are the same terms, so by
  associativity and `Fp2.toK_injective` they are the same word.

What is proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `toK_eqTableMsb_append`: the factorisation of the eq table over the two halves of the variables;
* `toK_splitSum`: the split sum reads, in any field `K ⊇ GF` with `U² = 7`, as `eval_mle_ext`'s sum;
* **`splitEq_evalExt`**: for every point `r` of canonical words (every length, `0` and `1` included) and every `v`,
  `(SplitEq.new r).evalExt v = evalMleExt v r` as `Option Fp2`: the same refusal and the same word;
* **`tabValSplit_mapError`**, **`tabValsSplit_mapError`**: `run_slot`'s terminal values with the split evaluation
  (`tabValSplit`, `tabValsSplit`) are `tabVal`'s / `tabVals`'s on canonical `rho`, refusal for refusal (only the
  refusal text of the public-table arm differs).
-/
import ZK60Formal.ExecMle
import ZK60Formal.ExecBlockVerify

namespace ZK60.Exec

open ZK60.Circuit (gP GF)
open ZK60.Sound
open Finset

/-! ## `SplitEq` -/

/-- `slice::par_chunks(w)` (for `w > 0`): consecutive slices of `w` entries, the last one shorter. (`w = 0` is rayon's
panic; `SplitEq.evalExt` refuses it before chunking.) -/
def chunks {α : Type} (w : ℕ) (l : List α) : List (List α) :=
  if _h : 0 < w ∧ l ≠ [] then l.take w :: chunks w (l.drop w) else []
termination_by l.length
decreasing_by
  obtain ⟨hw, hl⟩ := _h
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [List.length_drop, List.length_cons]
    omega

/-- **`mle::SplitEq`**: the two half eq tables of a point. -/
structure SplitEq where
  hi : List Fp2
  lo : List Fp2

/-- **`SplitEq::new`**: `lo_log = n / 2`, `hi = eq_table_msb(&r[..n - lo_log])`, `lo = eq_table_msb(&r[n - lo_log..])`. -/
def SplitEq.new (r : List Fp2) : SplitEq :=
  let n := r.length
  let loLog := n / 2
  ⟨eqTableMsb (r.take (n - loLog)), eqTableMsb (r.drop (n - loLog))⟩

/-- `eval_ext`'s inner fold over one chunk: `row.iter().zip(lo).fold(ZERO, |a, (x, e)| a.add(x.mul(*e)))`. -/
def splitRow (lo row : List Fp2) : Fp2 := (row.zip lo).foldl (fun a p => a.add (p.1.mul p.2)) Fp2.zero

/-- `eval_ext`'s outer sum: the chunks of `lo.len()` zipped with `hi`, each `inner.mul(*h)`, summed from `ZERO`
(rayon's `reduce` in the code, left to right here: the same word, see the header). -/
def splitSum (hi lo v : List Fp2) : Fp2 :=
  ((chunks lo.length v).zip hi).foldl (fun a p => a.add ((splitRow lo p.1).mul p.2)) Fp2.zero

/-- **`SplitEq::eval_ext`**, its length assertion (and `par_chunks`' nonzero chunk size) as a refusal. -/
def SplitEq.evalExt (s : SplitEq) (v : List Fp2) : Option Fp2 :=
  if v.length = s.hi.length * s.lo.length ∧ 0 < s.lo.length then some (splitSum s.hi s.lo v) else none

/-! ## Index and list helpers -/

theorem chunks_spec {α : Type} (w : ℕ) (hw : 0 < w) :
    ∀ (k : ℕ) (v : List α), v.length = k * w →
      (chunks w v).length = k ∧ ∀ i < k, (chunks w v).getD i [] = (v.drop (i * w)).take w
  | 0, v, hv => by
    have : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
    subst this
    rw [chunks]
    simp
  | k + 1, v, hv => by
    have hne : v ≠ [] := by
      intro h
      subst h
      rw [add_mul, one_mul] at hv
      simp at hv
      omega
    have hd : (v.drop w).length = k * w := by
      rw [List.length_drop, hv, add_mul, one_mul]
      omega
    obtain ⟨ih1, ih2⟩ := chunks_spec w hw k (v.drop w) hd
    rw [chunks, dite_eq_left ⟨hw, hne⟩]
    refine ⟨by simp [ih1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, ih2 i (by omega), List.drop_drop]
      congr 2
      ring

theorem getD_take_drop {α : Type} (v : List α) (s w j : ℕ) (d : α) (hj : j < w) :
    ((v.drop s).take w).getD j d = v.getD (s + j) d := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (f : ℕ → M) (w : ℕ) :
    ∀ k, ∑ x ∈ range (k * w), f x = ∑ i ∈ range k, ∑ j ∈ range w, f (i * w + j)
  | 0 => by simp
  | k + 1 => by
    rw [add_mul, one_mul, Finset.sum_range_add, sum_range_mul_split f w k, Finset.sum_range_succ]

theorem bit_add_low (j i p k : ℕ) (hk : k < p) : (j + 2 ^ p * i) / 2 ^ k % 2 = j / 2 ^ k % 2 := by
  have e : 2 ^ p = 2 ^ k * (2 * 2 ^ (p - k - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [e, show 2 ^ k * (2 * 2 ^ (p - k - 1)) * i = 2 ^ k * (2 * (2 ^ (p - k - 1) * i)) by ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]

theorem bit_add_high (j i p k : ℕ) (hj : j < 2 ^ p) : (j + 2 ^ p * i) / 2 ^ (p + k) % 2 = i / 2 ^ k % 2 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p), Nat.div_eq_of_lt hj, zero_add]

theorem idx_add_lt (j i p q : ℕ) (hj : j < 2 ^ p) (hi : i < 2 ^ q) : j + 2 ^ p * i < 2 ^ (p + q) := by
  have h1 : 2 ^ p * (i + 1) ≤ 2 ^ p * 2 ^ q := Nat.mul_le_mul_left _ hi
  rw [mul_add, mul_one] at h1
  rw [pow_add]
  omega

section Split

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **`eq_table` over a concatenated point**: entry `j + 2^|p|·i` of `eq_table(p ++ q)` is entry `j` of `eq_table(p)`
times entry `i` of `eq_table(q)` (bit 0 the least significant). -/
theorem toK_eqTable_append (hU : U ^ 2 = algebraMap GF K 7) (p q : List Fp2) (hp : ∀ a ∈ p, a.Canon)
    (hq : ∀ a ∈ q, a.Canon) (j i : ℕ) (hj : j < 2 ^ p.length) (hi : i < 2 ^ q.length) :
    ((eqTable (p ++ q)).getD (j + 2 ^ p.length * i) Fp2.zero).toK U
      = ((eqTable p).getD j Fp2.zero).toK U * ((eqTable q).getD i Fp2.zero).toK U := by
  have hpq : ∀ a ∈ p ++ q, a.Canon := fun a ha => (List.mem_append.mp ha).elim (hp a) (hq a)
  have hidx : j + 2 ^ p.length * i < 2 ^ (p ++ q).length := by
    rw [List.length_append]
    exact idx_add_lt j i _ _ hj hi
  rw [(toK_eqTable U hU (p ++ q) hpq).2 _ hidx, (toK_eqTable U hU p hp).2 j hj, (toK_eqTable U hU q hq).2 i hi,
    List.length_append, Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [getD_append_lt _ _ _ _ hk', bit_add_low j i _ k hk']
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [getD_append_ge _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, bit_add_high j i _ k hj]

/-- **The eq polynomial factors over the two halves of the variables**: entry `i·2^|t| + j` of `eq_table_msb(s ++ t)`
is entry `i` of `eq_table_msb(s)` times entry `j` of `eq_table_msb(t)`. -/
theorem toK_eqTableMsb_append (hU : U ^ 2 = algebraMap GF K 7) (s t : List Fp2) (hs : ∀ a ∈ s, a.Canon)
    (ht : ∀ a ∈ t, a.Canon) (i j : ℕ) (hi : i < 2 ^ s.length) (hj : j < 2 ^ t.length) :
    ((eqTableMsb (s ++ t)).getD (i * 2 ^ t.length + j) Fp2.zero).toK U
      = ((eqTableMsb s).getD i Fp2.zero).toK U * ((eqTableMsb t).getD j Fp2.zero).toK U := by
  unfold eqTableMsb
  rw [List.reverse_append, show i * 2 ^ t.length + j = j + 2 ^ t.reverse.length * i by
      rw [List.length_reverse]; ring,
    toK_eqTable_append U hU t.reverse s.reverse (fun a ha => ht a (List.mem_reverse.mp ha))
      (fun a ha => hs a (List.mem_reverse.mp ha)) j i (by rwa [List.length_reverse]) (by rwa [List.length_reverse]),
    mul_comm]

theorem toK_splitRow (hU : U ^ 2 = algebraMap GF K 7) (lo c : List Fp2) (hc : c.length = lo.length) :
    (splitRow lo c).toK U = ∑ j ∈ range c.length, (c.getD j Fp2.zero).toK U * (lo.getD j Fp2.zero).toK U := by
  unfold splitRow
  rw [toK_foldl_add U (fun p : Fp2 × Fp2 => p.1.mul p.2) _ _ Fp2.canon_zero (fun p _ => Fp2.canon_mul _ _),
    Fp2.toK_zero, zero_add, list_sum_zip_map (fun x e => (Fp2.mul x e).toK U) Fp2.zero Fp2.zero c lo hc]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fp2.toK_mul U hU]

/-- **The split sum is `eval_mle_ext`'s sum**, read in `K`, on two canonical halves of the point. -/
theorem toK_splitSum (hU : U ^ 2 = algebraMap GF K 7) (rh rl v : List Fp2) (hrh : ∀ a ∈ rh, a.Canon)
    (hrl : ∀ a ∈ rl, a.Canon) (hv : v.length = 2 ^ rh.length * 2 ^ rl.length) :
    (splitSum (eqTableMsb rh) (eqTableMsb rl) v).toK U = (mleSumExt v (eqTableMsb (rh ++ rl))).toK U := by
  obtain ⟨hH, _⟩ := toK_eqTableMsb U hU rh hrh
  obtain ⟨hL, _⟩ := toK_eqTableMsb U hU rl hrl
  have hrr : ∀ a ∈ rh ++ rl, a.Canon := fun a ha => (List.mem_append.mp ha).elim (hrh a) (hrl a)
  obtain ⟨hE, _⟩ := toK_eqTableMsb U hU (rh ++ rl) hrr
  obtain ⟨hcl, hcg⟩ := chunks_spec (2 ^ rl.length) (Nat.two_pow_pos _) (2 ^ rh.length) v hv
  have hR : (mleSumExt v (eqTableMsb (rh ++ rl))).toK U
      = ∑ i ∈ range (2 ^ rh.length), ∑ j ∈ range (2 ^ rl.length),
          ((eqTableMsb rh).getD i Fp2.zero).toK U * ((eqTableMsb rl).getD j Fp2.zero).toK U
            * (v.getD (i * 2 ^ rl.length + j) Fp2.zero).toK U := by
    unfold mleSumExt
    rw [toK_foldl_add U (fun p : Fp2 × Fp2 => p.2.mul p.1) _ _ Fp2.canon_zero (fun p _ => Fp2.canon_mul _ _),
      Fp2.toK_zero, zero_add,
      list_sum_zip_map (fun a e => (Fp2.mul e a).toK U) Fp2.zero Fp2.zero v _
        (by rw [hv, hE, List.length_append, pow_add]),
      hv, sum_range_mul_split]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
    rw [Fp2.toK_mul U hU, toK_eqTableMsb_append U hU rh rl hrh hrl i j (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj)]
  rw [hR]
  unfold splitSum
  rw [hL, toK_foldl_add U (fun p : List Fp2 × Fp2 => (splitRow (eqTableMsb rl) p.1).mul p.2) _ _ Fp2.canon_zero
      (fun p _ => Fp2.canon_mul _ _),
    Fp2.toK_zero, zero_add,
    list_sum_zip_map (fun c h => ((splitRow (eqTableMsb rl) c).mul h).toK U) [] Fp2.zero _ _ (by rw [hcl, hH]), hcl]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hlen : ((v.drop (i * 2 ^ rl.length)).take (2 ^ rl.length)).length = 2 ^ rl.length := by
    have h1 : (i + 1) * 2 ^ rl.length ≤ 2 ^ rh.length * 2 ^ rl.length := Nat.mul_le_mul_right _ hi'
    rw [add_mul, one_mul] at h1
    rw [List.length_take, List.length_drop, hv]
    omega
  rw [Fp2.toK_mul U hU, hcg i hi', toK_splitRow U hU _ _ (by rw [hlen, hL]), hlen, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [getD_take_drop _ _ _ _ _ (Finset.mem_range.mp hj)]
  ring

end Split

theorem canon_splitSum (hi lo v : List Fp2) : (splitSum hi lo v).Canon := by
  unfold splitSum
  exact canon_foldl_add (fun p : List Fp2 × Fp2 => (splitRow lo p.1).mul p.2) _ _ Fp2.canon_zero

theorem canon_mleSumExt (v eq : List Fp2) : (mleSumExt v eq).Canon := by
  unfold mleSumExt
  exact canon_foldl_add (fun p : Fp2 × Fp2 => p.2.mul p.1) _ _ Fp2.canon_zero

open Polynomial in
/-- The split evaluation built from two canonical halves is `eval_mle_ext` at their concatenation, word for word
(in `K = GF[u]/(u² − 7)`, the field `ExecField.lean`'s `toK_bijective` uses). -/
theorem evalExt_halves (rh rl v : List Fp2) (hrh : ∀ a ∈ rh, a.Canon) (hrl : ∀ a ∈ rl, a.Canon) :
    SplitEq.evalExt ⟨eqTableMsb rh, eqTableMsb rl⟩ v = evalMleExt v (rh ++ rl) := by
  have : Fact (Irreducible (X ^ 2 - C 7 : GF[X])) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb => seven_not_square b (by rw [← hb]; ring))⟩
  have hU := (ZK60.Hiding.adjoinRoot_finrank (F := GF) (κ := 7) seven_not_square).2
  have hrr : ∀ a ∈ rh ++ rl, a.Canon := fun a ha => (List.mem_append.mp ha).elim (hrh a) (hrl a)
  obtain ⟨hH, _⟩ := toK_eqTableMsb _ hU rh hrh
  obtain ⟨hL, _⟩ := toK_eqTableMsb _ hU rl hrl
  unfold SplitEq.evalExt evalMleExt
  simp only [hH, hL, List.length_append, pow_add]
  by_cases hv : v.length = 2 ^ rh.length * 2 ^ rl.length
  · rw [ite_eq_left ⟨hv, Nat.two_pow_pos _⟩, ite_eq_left hv]
    congr 1
    exact Fp2.toK_injective _ hU (canon_splitSum _ _ _) (canon_mleSumExt _ _)
      (toK_splitSum _ hU rh rl v hrh hrl hv)
  · rw [ite_eq_right (fun h => hv h.1), ite_eq_right hv]

/-- **[A26] `SplitEq::new(r).eval_ext(v)` is `eval_mle_ext(v, r)`**: for every point of canonical words (every length)
and every `v`, the same refusal (`v.len() = 2^|r|` against `v.len() = hi.len()·lo.len()`) and the same word. -/
theorem splitEq_evalExt (r v : List Fp2) (hr : ∀ a ∈ r, a.Canon) : (SplitEq.new r).evalExt v = evalMleExt v r := by
  have h := evalExt_halves (r.take (r.length - r.length / 2)) (r.drop (r.length - r.length / 2)) v
    (fun a ha => hr a (List.mem_of_mem_take ha)) (fun a ha => hr a (List.mem_of_mem_drop ha))
  rw [List.take_append_drop] at h
  exact h

namespace Block

/-- `run_slot`'s terminal value of one table in the default configuration (`a26_mle_on()`): `tabVal` with the public
table evaluated through `SplitEq::new(&rho).eval_ext(v)`. The code builds the `SplitEq` once per slot (when a public
table is present); here it is built per table, the same value (a function of `rho` alone). -/
def tabValSplit (sel : Fp2) (rho terms : List Fp2) : Tab → ℕ → Except String (Fp2 × ℕ)
  | .eq point start, k =>
    if start + point.length ≤ rho.length then
      match eqPoint point ((rho.drop start).take point.length) with
      | some v => .ok (sel.mul v, k)
      | none => .error "panic: eq_point lengths"
    else .error "panic: rho slice out of range"
  | .pub v, k =>
    match (SplitEq.new rho).evalExt v with
    | some x => .ok (sel.mul x, k)
    | none => .error "panic: SplitEq::eval_ext length"
  | .priv _, k => .ok (terms.getD k Fp2.zero, k + 1)

def tabValsSplit (sel : Fp2) (rho terms : List Fp2) : List Tab → ℕ → Except String (List Fp2)
  | [], _ => .ok []
  | t :: ts, k =>
    match tabValSplit sel rho terms t k with
    | .error e => .error e
    | .ok (v, k') =>
      match tabValsSplit sel rho terms ts k' with
      | .error e => .error e
      | .ok vs => .ok (v :: vs)

/-- **The split terminal value is `tabVal`'s** on canonical `rho`: the same value when either accepts, a refusal
exactly when the other refuses (the refusal text forgotten: only the public-table arm's text differs). -/
theorem tabValSplit_mapError (sel : Fp2) (rho terms : List Fp2) (hr : ∀ a ∈ rho, a.Canon) (t : Tab) (k : ℕ) :
    (tabValSplit sel rho terms t k).mapError (fun _ => ()) = (tabVal sel rho terms t k).mapError (fun _ => ()) := by
  cases t with
  | eq point start => rfl
  | pub v =>
    simp only [tabValSplit, tabVal, splitEq_evalExt rho v hr]
    cases evalMleExt v rho <;> rfl
  | priv p => rfl

/-- **The split terminal values are `tabVals`'** on canonical `rho`, refusal for refusal. -/
theorem tabValsSplit_mapError (sel : Fp2) (rho terms : List Fp2) (hr : ∀ a ∈ rho, a.Canon) :
    ∀ (ts : List Tab) (k : ℕ),
      (tabValsSplit sel rho terms ts k).mapError (fun _ => ()) = (tabVals sel rho terms ts k).mapError (fun _ => ())
  | [], _ => rfl
  | t :: ts, k => by
    have h := tabValSplit_mapError sel rho terms hr t k
    simp only [tabValsSplit, tabVals]
    cases h1 : tabValSplit sel rho terms t k with
    | error e =>
      cases h2 : tabVal sel rho terms t k with
      | error e' => rfl
      | ok q => rw [h1, h2] at h; simp [Except.mapError] at h
    | ok p =>
      cases h2 : tabVal sel rho terms t k with
      | error e' => rw [h1, h2] at h; simp [Except.mapError] at h
      | ok q =>
        rw [h1, h2] at h
        have hpq : p = q := by simpa [Except.mapError] using h
        subst hpq
        obtain ⟨v, k'⟩ := p
        have ih := tabValsSplit_mapError sel rho terms hr ts k'
        simp only
        cases h3 : tabValsSplit sel rho terms ts k' with
        | error e =>
          cases h4 : tabVals sel rho terms ts k' with
          | error e' => rfl
          | ok ws => rw [h3, h4] at ih; simp [Except.mapError] at ih
        | ok vs =>
          cases h4 : tabVals sel rho terms ts k' with
          | error e' => rw [h3, h4] at ih; simp [Except.mapError] at ih
          | ok ws =>
            rw [h3, h4] at ih
            have hvw : vs = ws := by simpa [Except.mapError] using ih
            rw [hvw]

end Block

end ZK60.Exec

#print axioms ZK60.Exec.splitEq_evalExt
#print axioms ZK60.Exec.Block.tabValSplit_mapError
#print axioms ZK60.Exec.Block.tabValsSplit_mapError
