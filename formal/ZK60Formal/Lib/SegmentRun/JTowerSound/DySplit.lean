/-
D102 step 7, lane J7 tower soundness, record item 2 (c), the table identity's layout half, executable side (session
21): **a data part's physical terms carry, at each physical word, the part's own weight**: `dataPart` splits the cube
`[offset, offset + 2^log)` into aligned dyadic chunks (`splitDyadic`), one term per chunk at the chunk's physical row
and column; read in `K`, the terms' contributions at physical word `φ = R·width + j` (`j < width`) add up to
`coef·eq(point, φ − offset)` inside the cube (`coef` for a point-free part) and `0` outside.

* `div_pow_add`, `mod_two_add_even`, **`eqP_split`** (the dyadic split identity: `eq(ρ, q·2^c + d)` on `a + c` bits is
  `eq(ρ[..a], q)·eq(ρ[a..], d)` for `d < 2^c`);
* `bTz_dvd` (`2^boundedTz` divides), **`chunk_props`** (`splitDyadic`'s chunk exponent `c`: `c ≤ packedLog`, the chunk
  fits the cube, `2^c` divides the cube offset and the physical word), **`chunk_lane`** (a chunk of `2^c` words at a
  multiple of `2^c`, `c ≤ packedLog`, lies in one lane: row `R`, column `j` are in it iff the word `R·width + j` is);
* `ptW` (the part's point weight in `K`), `chunk_val` (a chunk term's amount at its own point is the part's weight,
  by `eqP_split`), `chunk_term` (a chunk term's contribution at row `R`, column `j`), **`split_cover`** (the cover by induction on the fuel), `dataPart_ok` (what
  an accepting `dataPart` guarantees), **`dataPart_cover`** (the cover at the part's own call).

No premise beyond the executable's acceptance (`dataPart`'s guards). The executable's `splitDyadic`, `boundedTz`,
`termOf`, `dataPart` are private in `BlockSources.lean`; they are opened here (`open private … from`), not changed.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the unaligned two-word cube at physical word `3` of a width-`4` layout
splits into two one-word chunks on rows `0` and `1` (columns `3` and `0`), and the cover's weight at word `4` is the
coefficient (inside), at word `5` zero (outside).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.TermTab
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.DySplit

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b
open ZK60.B6b.TowerExec (termAmt WTerm TermJ eqW toK_zero guard_some_iff canon canon_iff)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP eqW_eqP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (eqP_congr)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open private termOf boundedTz splitDyadic dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Bits of a dyadic sum -/

/-- High bits: `(q·2^c + d) / 2^(e + c) = q / 2^e` for `d < 2^c`. -/
theorem div_pow_add (q d c e : ℕ) (hd : d < 2 ^ c) : (q * 2 ^ c + d) / 2 ^ (e + c) = q / 2 ^ e := by
  rw [show 2 ^ (e + c) = 2 ^ c * 2 ^ e by rw [Nat.pow_add, Nat.mul_comm], ← Nat.div_div_eq_div_mul, Nat.mul_comm q,
    Nat.mul_add_div (Nat.two_pow_pos c), Nat.div_eq_of_lt hd, Nat.add_zero]

/-- Low bits: bit `e < c` of `q·2^c + d` is bit `e` of `d`. -/
theorem mod_two_add_even (q d c e : ℕ) (he : e < c) : (q * 2 ^ c + d) / 2 ^ e % 2 = d / 2 ^ e % 2 := by
  have h2 : 2 ^ c = 2 ^ e * (2 * 2 ^ (c - e - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  have h1 : q * 2 ^ c + d = d + 2 ^ e * (2 * (q * 2 ^ (c - e - 1))) := by
    rw [h2]
    ring
  rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e), Nat.add_mul_mod_self_left]

section Split

variable {K : Type} [Field K]

/-- **The dyadic split identity**: `eq(ρ, q·2^c + d)` on `a + c` bits (top bit first) is `eq(ρ[..a], q)` on `a` bits
times `eq(ρ[a..], d)` on `c` bits, for `d < 2^c`. -/
theorem eqP_split (ρ : ℕ → K) (a c q d : ℕ) (hd : d < 2 ^ c) :
    eqP ρ (a + c) (q * 2 ^ c + d) = eqP ρ a q * eqP (fun j => ρ (a + j)) c d := by
  unfold eqP
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show a + c - j - 1 = (a - j - 1) + c by omega, div_pow_add q d c _ hd]
  · refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show a + c - (a + j) - 1 = c - j - 1 by omega, mod_two_add_even q d c _ (by omega)]

end Split

/-! ## 2. The chunks -/

/-- `2^boundedTz n x` divides `x`. -/
theorem bTz_dvd : ∀ (n x : ℕ), 2 ^ boundedTz n x ∣ x
  | 0, x => by
    rw [boundedTz, Nat.pow_zero]
    exact Nat.one_dvd x
  | n + 1, x => by
    rw [boundedTz]
    split_ifs with h
    · conv_rhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      rw [Nat.pow_add, Nat.pow_one]
      exact Nat.mul_dvd_mul_left 2 (bTz_dvd n (x / 2))
    · rw [Nat.pow_zero]
      exact Nat.one_dvd x

/-- **`splitDyadic`'s chunk exponent**: at most the packed log, the chunk fits the cube, and `2^c` divides the cube
offset `i` and the physical word `offset + i`. -/
theorem chunk_props (pl offset log i : ℕ) (hi : i < 2 ^ log) :
    min pl (min (Nat.log2 (2 ^ log - i)) (min (boundedTz pl i) (boundedTz pl (offset + i)))) ≤ pl
      ∧ i + 2 ^ min pl (min (Nat.log2 (2 ^ log - i)) (min (boundedTz pl i) (boundedTz pl (offset + i)))) ≤ 2 ^ log
      ∧ 2 ^ min pl (min (Nat.log2 (2 ^ log - i)) (min (boundedTz pl i) (boundedTz pl (offset + i)))) ∣ i
      ∧ 2 ^ min pl (min (Nat.log2 (2 ^ log - i)) (min (boundedTz pl i) (boundedTz pl (offset + i)))) ∣ offset + i := by
  generalize hc : min pl (min (Nat.log2 (2 ^ log - i)) (min (boundedTz pl i) (boundedTz pl (offset + i)))) = c
  have h1 : c ≤ Nat.log2 (2 ^ log - i) := by omega
  have h2 : c ≤ boundedTz pl i := by omega
  have h3 : c ≤ boundedTz pl (offset + i) := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hne : 2 ^ log - i ≠ 0 := by omega
    have := Nat.log2_self_le hne
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h1
    omega
  · exact (Nat.pow_dvd_pow 2 h2).trans (bTz_dvd pl i)
  · exact (Nat.pow_dvd_pow 2 h3).trans (bTz_dvd pl (offset + i))

/-- **A chunk lies in one lane**: for `2^c ∣ P`, `c ≤ pl`, `j < 2^pl`, the chunk `[P, P + 2^c)` holds the word `R·2^pl
+ j` iff `R` is the chunk's row `P / 2^pl` and `j` is in its column span. -/
theorem chunk_lane (P c pl R j : ℕ) (hc : c ≤ pl) (hP : 2 ^ c ∣ P) (hj : j < 2 ^ pl) :
    (P / 2 ^ pl = R ∧ P % 2 ^ pl ≤ j ∧ j < P % 2 ^ pl + 2 ^ c)
      ↔ (P ≤ R * 2 ^ pl + j ∧ R * 2 ^ pl + j < P + 2 ^ c) := by
  have hW0 : 0 < 2 ^ pl := Nat.two_pow_pos pl
  have hcW : 2 ^ c ∣ 2 ^ pl := Nat.pow_dvd_pow 2 hc
  have hfit : P % 2 ^ pl + 2 ^ c ≤ 2 ^ pl := by
    obtain ⟨a, ha⟩ := (Nat.dvd_mod_iff hcW).mpr hP
    obtain ⟨b, hb⟩ := hcW
    have hlt : P % 2 ^ pl < 2 ^ pl := Nat.mod_lt _ hW0
    rw [ha] at hlt ⊢
    rw [hb] at hlt ⊢
    have hab : a < b := Nat.lt_of_mul_lt_mul_left hlt
    calc 2 ^ c * a + 2 ^ c = 2 ^ c * (a + 1) := by ring
      _ ≤ 2 ^ c * b := Nat.mul_le_mul_left _ hab
  have hdm := Nat.div_add_mod P (2 ^ pl)
  rw [Nat.mul_comm] at hdm
  constructor
  · rintro ⟨rfl, h1, h2⟩
    generalize P / 2 ^ pl * 2 ^ pl = Y at hdm ⊢
    generalize P % 2 ^ pl = b at hdm h1 h2 hfit
    omega
  · rintro ⟨h1, h2⟩
    have hR : (R * 2 ^ pl + j) / 2 ^ pl = R := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hlo : P / 2 ^ pl * 2 ^ pl ≤ R * 2 ^ pl + j := le_trans (Nat.div_mul_le_self P _) h1
    have hhi : R * 2 ^ pl + j < (P / 2 ^ pl + 1) * 2 ^ pl := by
      rw [Nat.succ_mul]
      omega
    have hPR : P / 2 ^ pl = R := by
      rw [← hR]
      exact (Nat.div_eq_of_lt_le hlo hhi).symm
    refine ⟨hPR, ?_⟩
    rw [hPR] at hdm
    generalize R * 2 ^ pl = Y at hdm h1 h2 ⊢
    generalize P % 2 ^ pl = b at hdm hfit ⊢
    omega

/-! ## 3. The cover -/

section Cover

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **A part's point weight in `K`** at offset `d` on `log` bits: `eq(point, d)`, or `1` for a point-free part. -/
noncomputable def ptW : Option (List Fp2) → ℕ → ℕ → K
  | none, _, _ => 1
  | some xs, log, d => eqP (fun a => (xs.getD a Fp2.zero).toK U) log d

theorem ptW_some (xs : List Fp2) (log d : ℕ) :
    ptW U (some xs) log d = eqP (fun a => (xs.getD a Fp2.zero).toK U) log d := rfl

theorem ptW_none (log d : ℕ) : ptW U none log d = 1 := rfl

theorem dyTake_getD (xs : List Fp2) (n a : ℕ) (ha : a < n) : (xs.take n).getD a Fp2.zero = xs.getD a Fp2.zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ha, ↓reduceIte]

theorem dyDrop_getD (xs : List Fp2) (n a : ℕ) : (xs.drop n).getD a Fp2.zero = xs.getD (n + a) Fp2.zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

include hU in
/-- **One chunk's weight**: the chunk term's scaled amount on the chunk's own point, read in `K`, is the part's
weight at the word's offset from the cube start. -/
theorem chunk_val (coef : Fp2) (log c i d : ℕ) (xs : List Fp2) (hxs : xs.length = log)
    (hc : ∀ x ∈ xs, x.Canon) (hcl : c ≤ log) (hi : 2 ^ c ∣ i) (hd : d < 2 ^ c) :
    ((coef.mul (eqW (xs.take (log - c)) (i >>> c))).mul (eqW (xs.drop (log - c)) d)).toK U
      = coef.toK U * ptW U (some xs) log (i + d) := by
  have htc : ∀ x ∈ xs.take (log - c), x.Canon := fun x hx => hc x (List.mem_of_mem_take hx)
  have hdc : ∀ x ∈ xs.drop (log - c), x.Canon := fun x hx => hc x (List.mem_of_mem_drop hx)
  rw [Fp2.toK_mul U hU, Fp2.toK_mul U hU, eqW_eqP U hU _ htc, eqW_eqP U hU _ hdc, List.length_take,
    List.length_drop, hxs, Nat.min_eq_left (Nat.sub_le log c), Nat.sub_sub_self hcl]
  have hq : (i >>> c) * 2 ^ c = i := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hi]
  have key := eqP_split (fun a => (xs.getD a Fp2.zero).toK U) (log - c) c (i >>> c) d hd
  rw [Nat.sub_add_cancel hcl, hq] at key
  rw [ptW_some, key, eqP_congr (fun a => ((xs.take (log - c)).getD a Fp2.zero).toK U) (fun a => (xs.getD a Fp2.zero).toK U)
      (log - c) (i >>> c) (fun a ha => by rw [dyTake_getD xs _ a ha]),
    eqP_congr (fun a => ((xs.drop (log - c)).getD a Fp2.zero).toK U)
      (fun a => (xs.getD ((log - c) + a) Fp2.zero).toK U) c d (fun a _ => by rw [dyDrop_getD])]
  ring

theorem rawTerms_cons (base : ℕ) (m : TermJ) (l : List TermJ) :
    rawTerms base (m :: l) = (base + m.row, m.column, m.log, m.point, m.coef) :: rawTerms base l := rfl

theorem termOf_eq (g : SourceLayout) (P c : ℕ) (sc : Fp2) (p : Option (List Fp2)) :
    termOf g P c sc p = ⟨P / g.width, P % g.width, c, sc, p⟩ := rfl

/-- **One chunk term's contribution at row `R`, column `j`**: inside the chunk `[P, P + 2^c)` (the word `R·width + j`
in it) the term's amount at the word's offset from `P`, zero elsewhere. -/
theorem chunk_term (g : SourceLayout) (base P c R j : ℕ) (pt' : Option (List Fp2)) (sc : Fp2)
    (hc : c ≤ g.packedLog) (hP : 2 ^ c ∣ P) (hj : j < g.width) :
    (if base + P / g.width = base + R then
        (termAmt j (base + P / g.width, P % g.width, c, pt', sc)).toK U else 0)
      = if P ≤ R * g.width + j ∧ R * g.width + j < P + 2 ^ c then
          (match pt' with
            | some p => sc.mul (eqW p (R * g.width + j - P))
            | none => sc).toK U
        else 0 := by
  have hl := chunk_lane P c g.packedLog R j hc hP hj
  have hW : (2 : ℕ) ^ g.packedLog = g.width := rfl
  rw [hW] at hl
  unfold termAmt
  dsimp only
  by_cases hin : P ≤ R * g.width + j ∧ R * g.width + j < P + 2 ^ c
  · obtain ⟨hR, h1, h2⟩ := hl.mpr hin
    rw [ite_eq_left (by rw [hR]), ite_eq_left ⟨h1, h2⟩, ite_eq_left hin]
    have hdm := Nat.div_add_mod' P g.width
    rw [hR] at hdm
    have hd : j - P % g.width = R * g.width + j - P := by
      generalize R * g.width = Y at hdm ⊢
      generalize P % g.width = b at hdm h1 h2 ⊢
      omega
    rw [hd]
    rcases pt' with _ | p <;> rfl
  · rw [ite_eq_right hin]
    by_cases h1 : base + P / g.width = base + R
    · rw [ite_eq_left h1]
      by_cases h2 : P % g.width ≤ j ∧ j < P % g.width + 2 ^ c
      · exact absurd (hl.mp ⟨by omega, h2.1, h2.2⟩) hin
      · rw [ite_eq_right h2, toK_zero]
    · rw [ite_eq_right h1]

include hU in
/-- **The cover**: the terms `splitDyadic` makes from cube position `i` on (with enough fuel), read at row `R`, column
`j < width`, add up to the part's weight at the word `R·width + j` when it lies in `[offset + i, offset + 2^log)`, and
to zero otherwise. -/
theorem split_cover (g : SourceLayout) (base offset log : ℕ) (coef : Fp2) (pt : Option (List Fp2))
    (hpt : ∀ xs, pt = some xs → xs.length = log ∧ ∀ x ∈ xs, x.Canon) (R j : ℕ) (hj : j < g.width) (fuel : ℕ) :
    ∀ i, 2 ^ log ≤ i + fuel →
      ((rawTerms base (splitDyadic g offset log coef pt fuel i)).map fun t =>
          if t.1 = base + R then (termAmt j t).toK U else 0).sum
        = if offset + i ≤ R * g.width + j ∧ R * g.width + j < offset + 2 ^ log then
            coef.toK U * ptW U pt log (R * g.width + j - offset) else 0 := by
  induction fuel with
  | zero =>
    intro i h
    rw [splitDyadic, ite_eq_right (by omega)]
    rfl
  | succ fuel ih =>
    intro i h
    rw [splitDyadic]
    by_cases hi : i < 2 ^ log
    · rw [ite_eq_left hi]
      obtain ⟨hcp, hfit, hdi, hdp⟩ := chunk_props g.packedLog offset log i hi
      dsimp only
      generalize min g.packedLog (min (Nat.log2 (2 ^ log - i))
        (min (boundedTz g.packedLog i) (boundedTz g.packedLog (offset + i)))) = c at hcp hfit hdi hdp ⊢
      have hcl : c ≤ log := by
        by_contra hn
        have h2 : 2 ^ (log + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.pow_succ] at h2
        omega
      have hc1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have ihc := ih (i + 2 ^ c) (by omega)
      rcases pt with _ | xs
      · dsimp only
        rw [rawTerms_cons, List.map_cons, List.sum_cons, ihc, termOf_eq]
        dsimp only
        rw [chunk_term U g base (offset + i) c R j none coef hcp hdp hj]
        dsimp only
        by_cases h1 : offset + i ≤ R * g.width + j ∧ R * g.width + j < offset + i + 2 ^ c
        · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), add_zero, ptW_none, mul_one]
        · rw [ite_eq_right h1, zero_add]
          by_cases h2 : offset + (i + 2 ^ c) ≤ R * g.width + j ∧ R * g.width + j < offset + 2 ^ log
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
      · obtain ⟨hxl, hxc⟩ := hpt xs rfl
        dsimp only
        rw [rawTerms_cons, List.map_cons, List.sum_cons, ihc, termOf_eq]
        dsimp only
        rw [chunk_term U g base (offset + i) c R j _ _ hcp hdp hj]
        dsimp only
        by_cases h1 : offset + i ≤ R * g.width + j ∧ R * g.width + j < offset + i + 2 ^ c
        · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), add_zero,
            chunk_val U hU coef log c i _ xs hxl hxc hcl hdi (by omega),
            show i + (R * g.width + j - (offset + i)) = R * g.width + j - offset by omega]
        · rw [ite_eq_right h1, zero_add]
          by_cases h2 : offset + (i + 2 ^ c) ≤ R * g.width + j ∧ R * g.width + j < offset + 2 ^ log
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
      rfl

/-- **What an accepting `dataPart` guarantees**: the cube is inside the data words, an evaluated part's point has
one coordinate per cube bit, points and coefficient are canonical, and the terms are `splitDyadic`'s from `0` with
fuel `2^log`. -/
theorem dataPart_ok {g : SourceLayout} {p : Block.ZPart} {ev : Bool} {ts : List TermJ}
    (h : dataPart g p ev = some ts) :
    p.offset + 2 ^ p.logSize ≤ g.messageWords ∧ (ev = true → p.point.length = p.logSize)
      ∧ (∀ x ∈ p.point, x.Canon) ∧ p.coef.Canon
      ∧ ts = splitDyadic g p.offset p.logSize p.coef (if ev then some p.point else none) (2 ^ p.logSize) 0 := by
  unfold dataPart at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, ⟨-, hb⟩, -, hev, -, hc, rfl⟩ := h
  rw [Bool.and_eq_true, canon_iff, List.all_eq_true] at hc
  refine ⟨hb, fun he => by rw [he] at hev; exact hev, fun x hx => (canon_iff x).mp (hc.2 x hx), hc.1, rfl⟩

include hU in
/-- **The cover at a data part's own call**: an accepting `dataPart`'s terms, read at row `R`, column `j < width`,
add up to the part's weight at the word `R·width + j` inside its cube, zero outside. -/
theorem dataPart_cover {g : SourceLayout} {p : Block.ZPart} {ev : Bool} {ts : List TermJ}
    (h : dataPart g p ev = some ts) (base R j : ℕ) (hj : j < g.width) :
    ((rawTerms base ts).map fun t => if t.1 = base + R then (termAmt j t).toK U else 0).sum
      = if p.offset ≤ R * g.width + j ∧ R * g.width + j < p.offset + 2 ^ p.logSize then
          p.coef.toK U * ptW U (if ev then some p.point else none) p.logSize (R * g.width + j - p.offset)
        else 0 := by
  obtain ⟨-, hev, hpc, -, rfl⟩ := dataPart_ok h
  have hpt : ∀ xs, (if ev then some p.point else none) = some xs → xs.length = p.logSize ∧ ∀ x ∈ xs, x.Canon := by
    intro xs hx
    cases ev with
    | false => simp at hx
    | true =>
      simp only [ite_true, Option.some.injEq] at hx
      subst hx
      exact ⟨hev rfl, hpc⟩
  have hc := split_cover U hU g base p.offset p.logSize p.coef _ hpt R j hj (2 ^ p.logSize) 0 (by omega)
  rw [Nat.add_zero] at hc
  exact hc

end Cover

/-! ## Fixtures -/

/-- A width-`4` layout (`packedLog = 2`), the executable fixture's shape. -/
def dyG : SourceLayout := ⟨3, 1, 1, 2⟩

/-- **The unaligned two-word cube at physical word `3`** splits into two one-word chunks: row `0` column `3`, row `1`
column `0`. -/
theorem dySplit_fixture :
    (splitDyadic dyG 3 1 Fp2.one none 2 0).map (fun t => (t.row, t.column, t.log)) = [(0, 3, 0), (1, 0, 0)] := by
  decide +kernel

/-- The component's non-vacuity (gate convention): the executable splits the unaligned cube `[3, 5)` of a width-`4`
layout into chunks on rows `0` and `1`; by `chunk_lane` the second chunk `[4, 5)` holds row `1` column `0` (the word
`4`) and not row `1` column `1` (the word `5`, the failure case). The module proves identities, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (1, 0)
  honestAccepts x := (splitDyadic dyG 3 1 Fp2.one none 2 0).map (fun t => (t.row, t.column, t.log))
      = [(0, 3, 0), (1, 0, 0)]
    ∧ (4 / 2 ^ 2 = x.1 ∧ 4 % 2 ^ 2 ≤ x.2 ∧ x.2 < 4 % 2 ^ 2 + 2 ^ 0)
    ∧ ¬ (4 / 2 ^ 2 = x.1 ∧ 4 % 2 ^ 2 ≤ x.2 + 1 ∧ x.2 + 1 < 4 % 2 ^ 2 + 2 ^ 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1, 0), rfl, dySplit_fixture, ?_, ?_⟩
  · exact (chunk_lane 4 0 2 1 0 (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  · intro h
    have := (chunk_lane 4 0 2 1 1 (by norm_num) (by norm_num) (by norm_num)).mp h
    omega

end ZK60.Lib.SegmentRun.JTowerSound.DySplit
