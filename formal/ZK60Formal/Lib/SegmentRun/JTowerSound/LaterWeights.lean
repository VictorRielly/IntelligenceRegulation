/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L4: **the executable's outgoing
weights read in `K`**, the shared algebra of the weights identity (`hW` of `LaterRung.rung_hand`/`base_hand`, J5's open
item). Stated for ANY rung (Neon ruling 2026-12-05T06:53:00Z): the first rung's end uses the same lemmas for
`eqW`, `generatorWeights` and `maskTargetAdd`, with its own `add_terms` lemma.

The currency is `dotK U l y = Σ_{n < |l|} l[n]·y n` (`l` a weight list read in `K ⊇ GF` with `U² = 7`, `y` the next
message's cells read in `K`): the outgoing claim on a message is `dotK` of the outgoing weights.

**What is proved** (every premise explicit; canonicity premises only on inputs the code does not itself canonicalise):
* row weights: `eqP ρ k r = Π_{j<k} bitW (ρ j) (bit k−1−j of r)` (top bit first), `eqP_lo`, `eqP_hi` (the top bit
  split), `prod_rowBits` (the model's `binLaterRung.L` at `rowBits k r` is `eqP`), **`eqW_eqP`** (`eqW point idx` read
  in `K` is `eqP` at the point);
* list algebra: `dotK_cons`, `dotK_append`, `dotK_replicate`, `dotK_vadd`, **`dotK_addPrefix`**, `dotK_powSeq`,
  `dotK_accW` (the `generator_weights` accumulation);
* **`dotK_generatorWeights`**: `generator_weights`' list has the next rung's `cells` entries, all canonical, and its
  claim on `y` is `Σ_{(p,a,u)} a·enc(msg part of y)(z_p) + u·enc(U part of y)(z_p)` with `encCo` the coefficient-form
  encoder (`Σ_{i<m} zⁱ·c_i + dz·Σ_{j<P} zʲ·pad_j`, `dz` the code's `zⁿ − 1`, `divK_eq`);
* **`dotK_maskTargetAdd`**: `add_mask_target`'s claim is `sc·uPre(y, ρ, k)` (the model's `uEv`);
* **`dotK_laterWeights`**, `laterWeights_canon`: the outgoing weights' claim is `dotK w y + sc·(ε·dotK coeff y +
  uPre(y shifted to the U words, ρ, k))`;
* the fold: `advance_canon`, **`foldRounds_coeff`** (the fold rounds' coefficients are `shrink` folded at the drawn
  points), `shrink_toK`, **`foldl_shrink_toK`** (`k` shrinks give `Σ_{r<2^k} eqP ρ k r · v[r·w + i]`),
  `getD_append_zeros`, **`coeff_padded_toK`** (on `padded` weights: `Σ_{r<rows} eqP ρ k r · w[r·width + i]`).

Fixtures (`nonVacuity`): over `GF`, `eqP` at one bit takes both values (`1` on row 0, `0` on row 1 at `ρ = 0`), and
`dotK` of the one-entry list `[1]` on `y ≡ 1` is `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstExecSpec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterWeights

open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Row weights -/

section Bits

variable {K : Type} [Field K]

/-- **The row weight of row `r` on `k` bits** at the challenges `ρ`: `Π_{j<k} bitW (ρ j) (bit k−1−j of r)`, the top
bit first (`eq(ρ, r)`, `wide_claim.rs:259-264`). -/
def eqP (ρ : ℕ → K) (k r : ℕ) : K := ∏ j ∈ range k, bitW (ρ j) (decide (r / 2 ^ (k - j - 1) % 2 = 1))

/-- The bits of row `r` on `k` bits, top bit first (the model's row index). -/
def rowBits (k r : ℕ) : Fin k → Bool := fun j => decide (r / 2 ^ (k - j - 1) % 2 = 1)

/-- **The model's row weight is `eqP`**: `binLaterRung`'s `L ρ (rowBits k r)`. -/
theorem prod_rowBits (ρ : ℕ → K) (k r : ℕ) : ∏ j : Fin k, bitW (ρ j) (rowBits k r j) = eqP ρ k r :=
  Fin.prod_univ_eq_prod_range (fun j => bitW (ρ j) (decide (r / 2 ^ (k - j - 1) % 2 = 1))) k

/-- A row of the bottom half: top bit `0`. -/
theorem eqP_lo (ρ : ℕ → K) (k r : ℕ) (hr : r < 2 ^ k) :
    eqP ρ (k + 1) r = (1 - ρ 0) * eqP (fun j => ρ (j + 1)) k r := by
  unfold eqP
  rw [prod_range_succ', mul_comm]
  congr 1
  · rw [show k + 1 - 0 - 1 = k by omega, Nat.div_eq_of_lt hr]
    simp [bitW]
  · refine prod_congr rfl fun j _ => ?_
    rw [show k + 1 - (j + 1) - 1 = k - j - 1 by omega]

/-- A row of the top half: top bit `1`. -/
theorem eqP_hi (ρ : ℕ → K) (k r : ℕ) (hr : r < 2 ^ k) :
    eqP ρ (k + 1) (2 ^ k + r) = ρ 0 * eqP (fun j => ρ (j + 1)) k r := by
  unfold eqP
  rw [prod_range_succ', mul_comm]
  congr 1
  · have h1 : (2 ^ k + r) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right r (Nat.two_pow_pos k), Nat.div_eq_of_lt hr]
    rw [show k + 1 - 0 - 1 = k by omega, h1]
    simp [bitW]
  · refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show k + 1 - (j + 1) - 1 = k - j - 1 by omega]
    have hk : 2 ^ k = 2 ^ (k - j - 1) * (2 * 2 ^ j) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hk, Nat.add_comm (2 ^ (k - j - 1) * (2 * 2 ^ j)) r, Nat.add_mul_div_left r (2 * 2 ^ j) (Nat.two_pow_pos _),
      Nat.add_mul_mod_self_left]

/-- A product over `zipIdx` as a product over positions. -/
theorem prod_map_zipIdx {α : Type} (g : α × ℕ → K) (d : α) :
    ∀ (l : List α) (n : ℕ), ((l.zipIdx n).map g).prod = ∏ j ∈ range l.length, g (l.getD j d, n + j)
  | [], n => by simp
  | x :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, prod_map_zipIdx g d l (n + 1), List.length_cons,
      prod_range_succ', mul_comm (g (x, n))]
    congr 1
    · refine prod_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ, show n + (j + 1) = n + 1 + j by omega]

variable [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`eqW` read in `K` is `eqP`** at the point (`point[0]` weighs the top bit). -/
theorem eqW_eqP (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (idx : ℕ) :
    (eqW point idx).toK U = eqP (fun j => (point.getD j Fp2.zero).toK U) point.length idx := by
  rw [eqW_toK U hU point hp idx, prod_map_zipIdx _ Fp2.zero point 0]
  unfold eqP
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.zero_add, Nat.shiftRight_eq_div_pow]

end Bits

/-! ## 2. Weight lists read in `K` -/

section Dot

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **A weight list's claim on a cell reading `y`**: `Σ_{n < |l|} l[n]·y n`, read in `K`. -/
def dotK (l : List Fp2) (y : ℕ → K) : K := ∑ n ∈ range l.length, (l.getD n Fp2.zero).toK U * y n

/-- The code's coefficient-form encoder at a point `z` with vanishing factor `dz` (`generator_at`): `m` message
coefficients `c`, then `P` pads. -/
def encCo (z dz : K) (m P : ℕ) (c pd : ℕ → K) : K :=
  ∑ i ∈ range m, z ^ i * c i + dz * ∑ j ∈ range P, z ^ j * pd j

theorem dotK_nil (y : ℕ → K) : dotK U [] y = 0 := by simp [dotK]

theorem dotK_cons (a : Fp2) (l : List Fp2) (y : ℕ → K) :
    dotK U (a :: l) y = a.toK U * y 0 + dotK U l (fun n => y (n + 1)) := by
  unfold dotK
  rw [List.length_cons, sum_range_succ', add_comm]
  congr 1

theorem dotK_append (a b : List Fp2) (y : ℕ → K) :
    dotK U (a ++ b) y = dotK U a y + dotK U b (fun n => y (a.length + n)) := by
  unfold dotK
  rw [List.length_append, sum_range_add]
  congr 1
  · exact sum_congr rfl fun n hn => by rw [getD_append_left' a b _ (mem_range.mp hn)]
  · exact sum_congr rfl fun n _ => by rw [getD_append_right']

theorem dotK_replicate (m : ℕ) (y : ℕ → K) : dotK U (List.replicate m Fp2.zero) y = 0 := by
  refine sum_eq_zero fun n _ => ?_
  have h : (List.replicate m Fp2.zero).getD n Fp2.zero = Fp2.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  rw [h, toK_zero, zero_mul]

theorem replicate_canon (m : ℕ) : ∀ x ∈ List.replicate m Fp2.zero, x.Canon := fun _ hx =>
  (List.eq_of_mem_replicate hx) ▸ canon_zero

theorem vadd_length (a b : List Fp2) : (vadd a b).length = min a.length b.length := List.length_zipWith

theorem vadd_canon : ∀ (a b : List Fp2), ∀ x ∈ vadd a b, x.Canon
  | [], _, x, hx => by simp [vadd] at hx
  | _ :: _, [], x, hx => by simp [vadd] at hx
  | w :: a, z :: b, x, hx => by
    have hx2 : x ∈ w.add z :: vadd a b := hx
    rcases List.mem_cons.mp hx2 with rfl | hx'
    · exact canon_add _ _
    · exact vadd_canon a b x hx'

/-- **`vadd` adds the claims** (equal lengths, canonical words). -/
theorem dotK_vadd : ∀ (a b : List Fp2), a.length = b.length → (∀ x ∈ a, x.Canon) → (∀ x ∈ b, x.Canon) →
    ∀ y : ℕ → K, dotK U (vadd a b) y = dotK U a y + dotK U b y
  | [], [], _, _, _, y => by simp [vadd, dotK]
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, z :: b, h, ha, hb, y => by
    have hl : a.length = b.length := by simpa using h
    rw [show vadd (x :: a) (z :: b) = x.add z :: vadd a b from rfl, dotK_cons, dotK_cons, dotK_cons,
      dotK_vadd a b hl (fun w hw => ha w (List.mem_cons_of_mem _ hw)) (fun w hw => hb w (List.mem_cons_of_mem _ hw)),
      Fp2.toK_add U _ _ (ha x List.mem_cons_self) (hb z List.mem_cons_self)]
    ring

/-- **`add_prefix` adds the claims**: the prefix's claim joins the list's (`d` no longer than `w`, canonical words). -/
theorem dotK_addPrefix (w d : List Fp2) (hdw : d.length ≤ w.length) (hw : ∀ x ∈ w, x.Canon)
    (hd : ∀ x ∈ d, x.Canon) (y : ℕ → K) :
    dotK U (TowerExec.addPrefix w d) y = dotK U w y + dotK U d y := by
  have ht : (w.take d.length).length = d.length := by rw [List.length_take]; omega
  have hv : (vadd (w.take d.length) d).length = d.length := by rw [vadd_length, ht, Nat.min_self]
  conv_rhs => rw [← List.take_append_drop d.length w]
  rw [TowerExec.addPrefix, dotK_append, dotK_append, hv, ht,
    dotK_vadd U _ _ ht (fun x hx => hw x (List.mem_of_mem_take hx)) hd]
  ring

theorem addPrefix_canon (w d : List Fp2) (hw : ∀ x ∈ w, x.Canon) : ∀ x ∈ TowerExec.addPrefix w d, x.Canon := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact vadd_canon _ _ x h
  · exact hw x (List.mem_of_mem_drop h)

theorem powSeq_length (z : Fp) : ∀ (v : Fp2) (k : ℕ), (powSeq v z k).length = k
  | _, 0 => rfl
  | v, k + 1 => by rw [powSeq, List.length_cons, powSeq_length z _ k]

theorem powSeq_canon (z : Fp) : ∀ (v : Fp2) (k : ℕ), v.Canon → ∀ x ∈ powSeq v z k, x.Canon
  | _, 0, _, x, hx => by simp [powSeq] at hx
  | v, k + 1, hv, x, hx => by
    rw [powSeq] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv
    · exact powSeq_canon z _ k (canon_mulBase _ _) x hx'

/-- **`v, v·z, …` read in `K`**: its claim is `v·Σ_{j<k} zʲ·y j`. -/
theorem dotK_powSeq (z : Fp) : ∀ (k : ℕ) (v : Fp2) (y : ℕ → K),
    dotK U (powSeq v z k) y = v.toK U * ∑ j ∈ range k, algebraMap GF K z.toGF ^ j * y j
  | 0, v, y => by simp [powSeq, dotK]
  | k + 1, v, y => by
    rw [powSeq, dotK_cons, dotK_powSeq z k, Fp2.toK_mulBase]
    have hs : ∑ j ∈ range k, algebraMap GF K z.toGF ^ (j + 1) * y (j + 1)
        = algebraMap GF K z.toGF * ∑ j ∈ range k, algebraMap GF K z.toGF ^ j * y (j + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_range_succ', hs]
    ring

/-- `generator_weights`' accumulation of one part: `Σ_p powSeq (v p) (z p) k`, from `s`. -/
def accW (k : ℕ) (zv : ℕ × Fp2 × Fp2 → Fp × Fp2) (ps : List (ℕ × Fp2 × Fp2)) (s : List Fp2) : List Fp2 :=
  ps.foldl (fun s p => vadd s (powSeq (zv p).2 (zv p).1 k)) s

/-- **The accumulation read in `K`**: `k` canonical entries, and its claim is `Σ_p v_p·Σ_{j<k} z_pʲ·y j` on top of the
start's. -/
theorem dotK_accW (k : ℕ) (zv : ℕ × Fp2 × Fp2 → Fp × Fp2) :
    ∀ (ps : List (ℕ × Fp2 × Fp2)) (s : List Fp2), (∀ p ∈ ps, (zv p).2.Canon) → s.length = k →
      (∀ x ∈ s, x.Canon) →
      (accW k zv ps s).length = k ∧ (∀ x ∈ accW k zv ps s, x.Canon) ∧ ∀ y : ℕ → K, dotK U (accW k zv ps s) y
        = dotK U s y + (ps.map fun p => (zv p).2.toK U * ∑ j ∈ range k, algebraMap GF K (zv p).1.toGF ^ j * y j).sum
  | [], s, _, hl, hc => ⟨hl, hc, fun y => by simp [accW]⟩
  | p :: ps, s, hp, hl, hc => by
    have hpl : (powSeq (zv p).2 (zv p).1 k).length = k := powSeq_length _ _ _
    have hpc := powSeq_canon (zv p).1 (zv p).2 k (hp p List.mem_cons_self)
    have hl' : (vadd s (powSeq (zv p).2 (zv p).1 k)).length = k := by rw [vadd_length, hl, hpl, Nat.min_self]
    obtain ⟨ih1, ih2, ih3⟩ := dotK_accW k zv ps (vadd s (powSeq (zv p).2 (zv p).1 k))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hl' (vadd_canon _ _)
    refine ⟨ih1, ih2, fun y => ?_⟩
    show dotK U (accW k zv ps (vadd s (powSeq (zv p).2 (zv p).1 k))) y = _
    rw [ih3 y, dotK_vadd U _ _ (by rw [hl, hpl]) hc hpc, dotK_powSeq, List.map_cons, List.sum_cons]
    ring

/-- `generator_weights`' vanishing factor `zⁿ − 1`, as the code computes it. -/
def divK (n : ℕ) (z : Fp) : K := algebraMap GF K (((z.pow (UInt64.ofNat n)).sub Fp.one).toGF)

theorem divK_eq (n : ℕ) (z : Fp) (hn : n < 2 ^ 64) :
    divK (K := K) n z = algebraMap GF K z.toGF ^ n - 1 := by
  rw [divK, Fp.toGF_sub _ _ (Fp.pow_canon _ _) (by decide), Fp.toGF_pow, Fp.one_toGF, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hn, map_sub, map_pow, map_one]

/-- **`generator_weights` read in `K`** (`bat.rs:103-148`): `cells` canonical entries, and the claim on a cell reading
`y` is, over the batching pairs `(pos, a, u)` with `z` the position's point, `a·enc(y's message part)(z) +
u·enc(y's U part)(z)`: message words `y 0 … y (n−1)`, pads `y n …`; U words `y (n+P) …` (`maskWords` of them), U pads
`y (n+P+maskWords) …`. Premise: the draws `a`, `u` are canonical. -/
theorem dotK_generatorWeights (nttLog : ℕ) (src : Shp) (mw : ℕ) (nxt : Shp) (pairs : List (ℕ × Fp2 × Fp2))
    (ws : List Fp2) (h : generatorWeights nttLog src mw nxt pairs = some ws)
    (hpc : ∀ p ∈ pairs, p.2.1.Canon ∧ p.2.2.Canon) :
    ws.length = nxt.rows * nxt.width ∧ (∀ x ∈ ws, x.Canon) ∧ ∀ y : ℕ → K, dotK U ws y
      = (pairs.map fun p =>
          p.2.1.toK U * encCo (algebraMap GF K (evalPt src.codeLog p.1).toGF) (divK src.width (evalPt src.codeLog p.1))
            src.width src.pads y (fun j => y (src.width + j))
          + p.2.2.toK U * encCo (algebraMap GF K (evalPt src.codeLog p.1).toGF)
            (divK src.width (evalPt src.codeLog p.1)) mw src.pads (fun i => y (src.width + src.pads + i))
            (fun j => y (src.width + src.pads + mw + j))).sum := by
  unfold generatorWeights at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨-, hfit⟩, -⟩ := hg
  set n := src.width
  set P := src.pads
  set zf : ℕ × Fp2 × Fp2 → Fp := fun p => evalPt src.codeLog p.1
  have hm := dotK_accW U n (fun p => (zf p, p.2.1)) pairs (List.replicate n Fp2.zero)
    (fun p hp => (hpc p hp).1) (List.length_replicate) (replicate_canon n)
  have hp := dotK_accW U P (fun p => (zf p, p.2.1.mulBase ((zf p).pow (UInt64.ofNat n) |>.sub Fp.one))) pairs
    (List.replicate P Fp2.zero) (fun _ _ => canon_mulBase _ _) (List.length_replicate) (replicate_canon P)
  have hu := dotK_accW U mw (fun p => (zf p, p.2.2)) pairs (List.replicate mw Fp2.zero)
    (fun p hp => (hpc p hp).2) (List.length_replicate) (replicate_canon mw)
  have hup := dotK_accW U P (fun p => (zf p, p.2.2.mulBase ((zf p).pow (UInt64.ofNat n) |>.sub Fp.one))) pairs
    (List.replicate P Fp2.zero) (fun _ _ => canon_mulBase _ _) (List.length_replicate) (replicate_canon P)
  have hws : ws = accW n (fun p => (zf p, p.2.1)) pairs (List.replicate n Fp2.zero)
      ++ accW P (fun p => (zf p, p.2.1.mulBase ((zf p).pow (UInt64.ofNat n) |>.sub Fp.one))) pairs
        (List.replicate P Fp2.zero)
      ++ accW mw (fun p => (zf p, p.2.2)) pairs (List.replicate mw Fp2.zero)
      ++ accW P (fun p => (zf p, p.2.2.mulBase ((zf p).pow (UInt64.ofNat n) |>.sub Fp.one))) pairs
        (List.replicate P Fp2.zero)
      ++ List.replicate (nxt.rows * nxt.width - (n + P + mw + P)) Fp2.zero := (Option.some.inj h).symm
  subst hws
  refine ⟨?_, ?_, fun y => ?_⟩
  · simp only [List.length_append, hm.1, hp.1, hu.1, hup.1, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hm.2.1 x hx
    · exact hp.2.1 x hx
    · exact hu.2.1 x hx
    · exact hup.2.1 x hx
    · exact replicate_canon _ x hx
  · rw [dotK_append, dotK_append, dotK_append, dotK_append, dotK_replicate, hm.2.2, hp.2.2, hu.2.2, hup.2.2,
      dotK_replicate, dotK_replicate, dotK_replicate, dotK_replicate]
    simp only [List.length_append, hm.1, hp.1, hu.1, zero_add, add_zero]
    rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [encCo, Fp2.toK_mulBase, divK]
    ring

/-- **`add_mask_target`'s pairs read in `K`** (the tail after the scalar). -/
theorem dotK_flatMask (hU : U ^ 2 = algebraMap GF K 7) (sc : Fp2) : ∀ (pt : List Fp2) (y : ℕ → K),
    dotK U (pt.flatMap fun x => [sc.mul x, sc.mul (x.mul x)]) y
      = sc.toK U * ∑ j ∈ range pt.length,
          (pt.getD j Fp2.zero).toK U * (y (2 * j) + y (2 * j + 1) * (pt.getD j Fp2.zero).toK U)
  | [], y => by simp [dotK]
  | x :: pt, y => by
    have h2 : dotK U [sc.mul x, sc.mul (x.mul x)] y = sc.toK U * (x.toK U * (y 0 + y 1 * x.toK U)) := by
      rw [dotK_cons, dotK_cons, dotK_nil, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      ring
    have hy : (fun n => y ([sc.mul x, sc.mul (x.mul x)].length + n)) = fun n => y (n + 2) :=
      funext fun n => by rw [Nat.add_comm]; rfl
    rw [List.flatMap_cons, dotK_append, h2, hy, dotK_flatMask hU sc pt (fun n => y (n + 2)), List.length_cons,
      sum_range_succ']
    have hs : ∑ j ∈ range pt.length, ((x :: pt).getD (j + 1) Fp2.zero).toK U
          * (y (2 * (j + 1)) + y (2 * (j + 1) + 1) * ((x :: pt).getD (j + 1) Fp2.zero).toK U)
        = ∑ j ∈ range pt.length, (pt.getD j Fp2.zero).toK U
          * (y (2 * j + 2) + y (2 * j + 1 + 2) * (pt.getD j Fp2.zero).toK U) :=
      sum_congr rfl fun j _ => by
        rw [List.getD_cons_succ, show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
    rw [hs, List.getD_cons_zero]
    simp only [Nat.mul_zero, Nat.zero_add]
    ring

/-- **`add_mask_target` read in `K`** (`bat.rs:150-156`): its claim on `y` is `sc·uPre(y, ρ, k)` with `ρ` the point
read in `K` and `k` its length (the model's `uEv` at U's words `y`). -/
theorem dotK_maskTargetAdd (hU : U ^ 2 = algebraMap GF K 7) (point : List Fp2) (sc : Fp2) (y : ℕ → K) :
    dotK U (maskTargetAdd point sc) y
      = sc.toK U * uPre y (fun j => (point.getD j Fp2.zero).toK U) point.length := by
  rw [maskTargetAdd, dotK_cons, dotK_flatMask U hU, uPre, mul_add]

theorem maskTargetAdd_length (point : List Fp2) (sc : Fp2) :
    (maskTargetAdd point sc).length = 1 + 2 * point.length := by
  have h : ∀ l : List Fp2, (l.flatMap fun x => [sc.mul x, sc.mul (x.mul x)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      ring
  unfold maskTargetAdd
  rw [List.length_cons, h]
  ring

theorem maskTargetAdd_canon (point : List Fp2) (sc : Fp2) (hsc : sc.Canon) :
    ∀ x ∈ maskTargetAdd point sc, x.Canon := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hsc
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hx'
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Fp2.canon_mul _ _
    · rw [List.mem_singleton] at ha'
      rw [ha']
      exact Fp2.canon_mul _ _

/-- **The outgoing weights read in `K`** (`tower.rs:221-232`): their claim on `y` is the generator weights' claim,
plus `sc·ε` times the folded coefficients' claim on the data cells, plus `sc·uPre` on the U words (from cell
`width + pads`). Premises: geometry (the coefficients and the mask fit), canonical inputs. -/
theorem dotK_laterWeights (hU : U ^ 2 = algebraMap GF K 7) (s : Shp) (w coeff point : List Fp2) (sc eps : Fp2)
    (hw : ∀ x ∈ w, x.Canon) (hcw : coeff.length ≤ w.length)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ w.length) (hsc : sc.Canon) (y : ℕ → K) :
    dotK U (laterWeights s w coeff point sc eps) y = dotK U w y
      + sc.toK U * (eps.toK U * dotK U coeff y
        + uPre (fun j => y (s.width + s.pads + j)) (fun j => (point.getD j Fp2.zero).toK U) point.length) := by
  set d := coeff.map fun c => c.mul (sc.mul eps)
  have hdl : d.length = coeff.length := List.length_map _
  have hdc : ∀ x ∈ d, x.Canon := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact Fp2.canon_mul _ _
  set w1 := TowerExec.addPrefix w d
  have hw1l : w1.length = w.length := by
    show (vadd (w.take d.length) d ++ w.drop d.length).length = w.length
    rw [List.length_append, vadd_length, List.length_take, List.length_drop]
    omega
  have hw1c : ∀ x ∈ w1, x.Canon := addPrefix_canon w d hw
  have hd : dotK U d y = (sc.toK U * eps.toK U) * dotK U coeff y := by
    unfold dotK
    rw [hdl, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.mp hn
    have hg : d.getD n Fp2.zero = (coeff.getD n Fp2.zero).mul (sc.mul eps) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hn']
      rfl
    rw [hg, Fp2.toK_mul U hU, Fp2.toK_mul U hU]
    ring
  have htl : (w1.take (s.width + s.pads)).length = s.width + s.pads := by rw [List.length_take]; omega
  have hdrop : ∀ x ∈ w1.drop (s.width + s.pads), x.Canon := fun x hx => hw1c x (List.mem_of_mem_drop hx)
  have hml : (maskTargetAdd point sc).length ≤ (w1.drop (s.width + s.pads)).length := by
    rw [maskTargetAdd_length, List.length_drop]
    omega
  show dotK U (w1.take (s.width + s.pads) ++ TowerExec.addPrefix (w1.drop (s.width + s.pads))
    (maskTargetAdd point sc)) y = _
  have hsplit : dotK U w1 y = dotK U (w1.take (s.width + s.pads)) y
      + dotK U (w1.drop (s.width + s.pads)) (fun n => y (s.width + s.pads + n)) := by
    conv_lhs => rw [← List.take_append_drop (s.width + s.pads) w1]
    rw [dotK_append, htl]
  have hw1 : dotK U w1 y = dotK U w y + dotK U d y := dotK_addPrefix U w d (by rw [hdl]; exact hcw) hw hdc y
  rw [dotK_append, dotK_addPrefix U _ _ hml hdrop (maskTargetAdd_canon point sc hsc), htl, ← add_assoc, ← hsplit,
    hw1, hd, dotK_maskTargetAdd U hU]
  ring

theorem laterWeights_canon (s : Shp) (w coeff point : List Fp2) (sc eps : Fp2) (hw : ∀ x ∈ w, x.Canon) :
    ∀ x ∈ laterWeights s w coeff point sc eps, x.Canon := by
  intro x hx
  have hw1 := addPrefix_canon w (coeff.map fun c => c.mul (sc.mul eps)) hw
  rcases List.mem_append.mp hx with h | h
  · exact hw1 x (List.mem_of_mem_take h)
  · exact addPrefix_canon _ _ (fun z hz => hw1 z (List.mem_of_mem_drop hz)) x h

end Dot

/-! ## 3. The fold of the incoming weights -/

section Fold

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **`advance` draws a canonical point** (it refuses a non-canonical draw). -/
theorem advance_canon (H : HIn → Dig) (m : Fp2 × Fp2) (T : Fp2) (t : Tr) (x T' : Fp2) (t' : Tr)
    (h : advance H m T t = some (x, T', t')) : x.Canon := by
  unfold advance at h
  dsimp only at h
  split_ifs at h with hm hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  exact (canon_iff _).mp hx

/-- **The fold rounds' coefficients are `shrink` folded at the drawn points** (canonical), one point per round. -/
theorem foldRounds_coeff (H : HIn → Dig) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (T : Fp2) (t : Tr) (c : List Fp2) (pt' : List Fp2) (T' : Fp2) (t' : Tr)
      (c' : List Fp2), foldRounds H ms pt T t c = some (pt', T', t', c') →
      ∃ xs : List Fp2, pt' = pt ++ xs ∧ xs.length = ms.length ∧ (∀ x ∈ xs, x.Canon) ∧ c' = xs.foldl shrink c
  | [], pt, T, t, c, pt', T', t', c', h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp, rfl⟩
  | m :: ms, pt, T, t, c, pt', T', t', c', h => by
    simp only [foldRounds] at h
    rcases ha : advance H m T t with _ | ⟨x, T1, t1⟩
    · rw [ha] at h
      exact absurd h (by simp)
    rw [ha] at h
    obtain ⟨xs, rfl, hl, hc, rfl⟩ := foldRounds_coeff H ms (pt ++ [x]) T1 t1 _ pt' T' t' c' h
    refine ⟨x :: xs, by simp, by simp [hl], ?_, rfl⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact advance_canon H m T t _ T1 t1 ha
    · exact hc z hz'

theorem getD_of_lt (l : List Fp2) {i : ℕ} (h : i < l.length) : l.getD i Fp2.zero = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

include hU in
/-- **One `shrink` read in `K`** (`row_fold.rs:639-646`): on `2m` canonical words, `m` canonical words, entry `i` the
line `(1 − x)·v_i + x·v_{m+i}`. -/
theorem shrink_toK (v : List Fp2) (x : Fp2) (m : ℕ) (hl : v.length = 2 * m) (hv : ∀ a ∈ v, a.Canon) :
    (shrink v x).length = m ∧ (∀ a ∈ shrink v x, a.Canon) ∧ ∀ i < m,
      ((shrink v x).getD i Fp2.zero).toK U
        = (1 - x.toK U) * (v.getD i Fp2.zero).toK U + x.toK U * (v.getD (m + i) Fp2.zero).toK U := by
  have hh : v.length / 2 = m := by rw [hl]; omega
  have hs : shrink v x = List.zipWith (fun l r => l.add (x.mul (r.sub l))) (v.take m) (v.drop m) := by
    rw [← hh]
    rfl
  have hlen : (shrink v x).length = m := by
    rw [hs, List.length_zipWith, List.length_take, List.length_drop]
    omega
  refine ⟨hlen, fun a ha => ?_, fun i hi => ?_⟩
  · rw [hs] at ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_zipWith]
    exact canon_add _ _
  · have hi' : i < (shrink v x).length := by rw [hlen]; exact hi
    have hvi : i < v.length := by omega
    have hvm : m + i < v.length := by omega
    rw [getD_of_lt _ hi', getD_of_lt _ hvi, getD_of_lt _ hvm]
    simp only [hs, List.getElem_zipWith, List.getElem_take, List.getElem_drop]
    rw [Fp2.toK_add U _ _ (hv _ (List.getElem_mem _)) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
      Fp2.toK_sub U _ _ (hv _ (List.getElem_mem _)) (hv _ (List.getElem_mem _))]
    ring

include hU in
/-- **`k` shrinks read in `K`**: on `2^k·w` canonical words (row-major, `w` per row), entry `i < w` of the result is
`Σ_{r<2^k} eqP ρ k r · v[r·w + i]` with `ρ` the points read in `K` (the first point folds the top row bit). -/
theorem foldl_shrink_toK (w : ℕ) : ∀ (xs v : List Fp2), v.length = 2 ^ xs.length * w → (∀ a ∈ v, a.Canon) →
    (xs.foldl shrink v).length = w ∧ (∀ a ∈ xs.foldl shrink v, a.Canon) ∧ ∀ i < w,
      ((xs.foldl shrink v).getD i Fp2.zero).toK U
        = ∑ r ∈ range (2 ^ xs.length),
            eqP (fun j => (xs.getD j Fp2.zero).toK U) xs.length r * (v.getD (r * w + i) Fp2.zero).toK U
  | [], v, hl, hv => by
    refine ⟨by simpa using hl, hv, fun i _ => ?_⟩
    simp [eqP]
  | x :: xs, v, hl, hv => by
    have hl2 : v.length = 2 * (2 ^ xs.length * w) := by rw [hl, List.length_cons, pow_succ]; ring
    obtain ⟨sl, sc, sv⟩ := shrink_toK U hU v x _ hl2 hv
    obtain ⟨ih1, ih2, ih3⟩ := foldl_shrink_toK w xs (shrink v x) sl sc
    refine ⟨ih1, ih2, fun i hi => ?_⟩
    have hρ : (fun j => ((x :: xs).getD (j + 1) Fp2.zero).toK U) = fun j => (xs.getD j Fp2.zero).toK U :=
      funext fun j => by rw [List.getD_cons_succ]
    rw [List.foldl_cons, ih3 i hi, List.length_cons, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have hrw : r * w + i < 2 ^ xs.length * w := by
      calc r * w + i < r * w + w := by omega
        _ = (r + 1) * w := by ring
        _ ≤ 2 ^ xs.length * w := Nat.mul_le_mul_right _ hr'
    rw [sv (r * w + i) hrw, eqP_lo _ _ _ hr', eqP_hi _ _ _ hr', hρ,
      show (2 ^ xs.length + r) * w + i = 2 ^ xs.length * w + (r * w + i) by ring, List.getD_cons_zero]
    ring

theorem getD_append_zeros (w : List Fp2) (z n : ℕ) :
    (w ++ List.replicate z Fp2.zero).getD n Fp2.zero = w.getD n Fp2.zero := by
  by_cases h : n < w.length
  · exact getD_append_left' _ _ _ h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    split_ifs <;> rfl

include hU in
/-- **The folded coefficients of padded weights** (`padded_coefficients`, then the rounds' `shrink`s): `width`
canonical words, entry `i` the row-weighted column `Σ_{r<rows} eqP ρ k r · w[r·width + i]`, for `rows ≤ 2^k`
(`k = rowVars`) and `rows·width` canonical incoming weights. -/
theorem coeff_padded_toK (s : Shp) (wts xs : List Fp2) (hk : xs.length = s.rowVars)
    (hl : wts.length = s.rows * s.width) (hrows : s.rows ≤ 2 ^ s.rowVars) (hc : ∀ a ∈ wts, a.Canon) :
    (xs.foldl shrink (padded s wts)).length = s.width ∧ (∀ a ∈ xs.foldl shrink (padded s wts), a.Canon)
      ∧ ∀ i < s.width, ((xs.foldl shrink (padded s wts)).getD i Fp2.zero).toK U
        = ∑ r ∈ range s.rows,
            eqP (fun j => (xs.getD j Fp2.zero).toK U) xs.length r * (wts.getD (r * s.width + i) Fp2.zero).toK U := by
  have hrw : s.rows * s.width ≤ 2 ^ s.rowVars * s.width := Nat.mul_le_mul_right _ hrows
  have hpl : (padded s wts).length = 2 ^ xs.length * s.width := by
    rw [padded, List.length_append, List.length_replicate, hl, hk]
    omega
  have hpc : ∀ a ∈ padded s wts, a.Canon := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hc a h
    · exact replicate_canon _ a h
  obtain ⟨h1, h2, h3⟩ := foldl_shrink_toK U hU s.width xs (padded s wts) hpl hpc
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [h3 i hi, hk, show 2 ^ s.rowVars = s.rows + (2 ^ s.rowVars - s.rows) by omega, sum_range_add, ← hk]
  have hz : ∑ r ∈ range (2 ^ xs.length - s.rows), eqP (fun j => (xs.getD j Fp2.zero).toK U) xs.length (s.rows + r)
      * ((padded s wts).getD ((s.rows + r) * s.width + i) Fp2.zero).toK U = 0 := by
    refine sum_eq_zero fun r _ => ?_
    rw [padded, getD_append_zeros, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hl]; nlinarith)]
    rw [Option.getD_none, toK_zero, mul_zero]
  rw [hz, add_zero]
  refine sum_congr rfl fun r _ => ?_
  rw [padded, getD_append_zeros]

end Fold


/-! ## Fixtures -/

/-- Row `0` on one bit at `ρ = 0` has weight `1`. -/
theorem eqP_fix_row0 : eqP (fun _ => (0 : GF)) 1 0 = 1 := by simp [eqP, bitW]

/-- Row `1` on one bit at `ρ = 0` has weight `0`: `eqP` reads the bit. -/
theorem eqP_fix_row1 : eqP (fun _ => (0 : GF)) 1 1 = 0 := by simp [eqP, bitW]

/-- The one-entry list `[1]` on `y ≡ 1` has claim `1`. -/
theorem dotK_fix : dotK (1 : GF) [Fp2.one] (fun _ => 1) = 1 := by simp [dotK, Fp2.toK_one]

/-- The component's non-vacuity (gate convention): over `GF`, the row weight `eqP` at `ρ = 0` on one bit is `1` on
row `0` and `0` on row `1` (both values occur: the row bit is read), and `dotK` of `[1]` on `y ≡ 1` is `1`. The module
proves identities, no probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := eqP (fun _ => (0 : GF)) 1 0 = 1
  honestAccepts _ := eqP (fun _ => (0 : GF)) 1 1 = 0 ∧ dotK (1 : GF) [Fp2.one] (fun _ => 1) = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), eqP_fix_row0, eqP_fix_row1, dotK_fix⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
