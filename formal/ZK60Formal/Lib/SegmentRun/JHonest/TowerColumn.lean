/-
Honest completeness of the B6b tower, part 2: an honest opened column, as the verifier reads it.

An honest oracle is `ProverCommit.commitRowsWith` of source rows; its opening at a position carries one word per
physical lane, the lane's codeword there (`TowerNtt.encodeCoeffRow_at`). This file reads those words the way the
verifier does and states the result in `K` with the coefficient-form encoder `LaterWeights.encCo`:

* `commitRowsWith_rows`, `opening_words`: what an honest opening's words are;
* `lanePair_toK`: the two lanes of an `Fp2` row read as one `Fp2` word are the row's codeword `codeK`;
* `extColumn_genTarget`: for a later rung (W2, W3: two lanes per row and U's two lanes), `genTarget` returns
  `Σ_i rowW_i·codeK(row_i)` and U's codeword;
* `baseColumn_srcCol`: for a base-field source (one lane per row, then U's two lanes), `srcCol` returns the same.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerNtt
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWeights

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerColumn

open Finset
open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerNtt
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (encCo)
open private rowSlice lanes wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. What an honest opening carries -/

/-- An honest commitment's rows are the encoded physical lanes, at the requested shape. -/
theorem commitRowsWith_rows (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (h : commitRowsWith H tags s uWords src salts = some o) :
    o.rows = (physicalRows s uWords src).map (fun r => encodeCoeffRow s r.1 r.2) ∧ o.shape = s := by
  unfold commitRowsWith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, x, _, ho⟩ := h
  obtain rfl := Option.some.inj ho
  exact ⟨rfl, rfl⟩

/-- An opening's words are each row's entry at the position. -/
theorem opening_words (o : OracleData) (pos : ℕ) (c : Col) (h : opening o pos = some c) :
    c.words = o.rows.map (fun row => row[pos]?.getD Fp.zero) := by
  unfold opening at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, path, _, hc⟩ := h
  obtain rfl := Option.some.inj hc
  rfl

/-- **An honest opening**: it exists at every position of the domain, is authenticated against the root, and its
words are the encoded physical lanes at the position. -/
theorem honest_opening (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (pos : ℕ) (hc : commitRowsWith H tags s uWords src salts = some o)
    (hpos : pos < s.domain) :
    ∃ col, opening o pos = some col ∧ authenticate H tags s o.root pos col = true ∧
      col.words = (physicalRows s uWords src).map (fun r => (encodeCoeffRow s r.1 r.2)[pos]?.getD Fp.zero) := by
  obtain ⟨col, ho, -, ha⟩ := committed_column_verifies H tags s uWords src salts o pos hc hpos
  refine ⟨col, ho, ha, ?_⟩
  rw [opening_words o pos col ho, (commitRowsWith_rows H tags s uWords src salts o hc).1, List.map_map]
  rfl

/-! ## 2. Two lanes read as one `Fp2` word -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

theorem toK_mk (a b : Fp) : (⟨a, b⟩ : Fp2).toK U = algebraMap GF K a.toGF + U * algebraMap GF K b.toGF := rfl

/-- The position's point read in `K`. -/
def pointK (codeLog pos : ℕ) : K := algebraMap GF K (evalPt codeLog pos).toGF

/-- **A row's codeword at a position, read in `K`**: `m(z) + (z^n − 1)·p(z)` with `n = width` message words and
`pads` pad words. -/
def codeK (s : Shp) (pos : ℕ) (m p : List Fp2) : K :=
  encCo (pointK s.codeLog pos) (pointK s.codeLog pos ^ s.width - 1) s.width s.pads
    (fun i => (m.getD i Fp2.zero).toK U) (fun j => (p.getD j Fp2.zero).toK U)

private theorem getD_map_c0 (m : List Fp2) (j : ℕ) : (m.map Fp2.c0).getD j Fp.zero = (m.getD j Fp2.zero).c0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases m[j]? <;> rfl

private theorem getD_map_c1 (m : List Fp2) (j : ℕ) : (m.map Fp2.c1).getD j Fp.zero = (m.getD j Fp2.zero).c1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases m[j]? <;> rfl

private theorem map_c0_canon (m : List Fp2) (hm : ∀ x ∈ m, x.Canon) : ∀ x ∈ m.map Fp2.c0, x.Canon := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (hm y hy).1

private theorem map_c1_canon (m : List Fp2) (hm : ∀ x ∈ m, x.Canon) : ∀ x ∈ m.map Fp2.c1, x.Canon := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (hm y hy).2

private theorem alg_polyAt (z : GF) (c : List Fp) :
    algebraMap GF K (polyAt z c) =
      ∑ j ∈ range c.length, algebraMap GF K z ^ j * algebraMap GF K (c.getD j Fp.zero).toGF := by
  unfold polyAt
  rw [map_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [map_mul, map_pow, mul_comm]

private theorem sum_toK_split (Z : K) (n : ℕ) (f : ℕ → Fp2) :
    ∑ i ∈ range n, Z ^ i * (f i).toK U =
      ∑ i ∈ range n, Z ^ i * algebraMap GF K (f i).c0.toGF +
        U * ∑ i ∈ range n, Z ^ i * algebraMap GF K (f i).c1.toGF := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [show (f i).toK U = algebraMap GF K (f i).c0.toGF + U * algebraMap GF K (f i).c1.toGF from rfl]
  ring

/-- **The two lanes of an `Fp2` row, read as one word, are the row's codeword** (`codeK`). -/
theorem lanePair_toK (s : Shp) (m p : List Fp2) (hm : ∀ x ∈ m, x.Canon) (hp : ∀ x ∈ p, x.Canon)
    (hml : m.length = s.width) (hpl : p.length = s.pads) (hPW : s.pads ≤ s.width) (hD : s.width + s.pads ≤ s.domain)
    (hcl : s.codeLog ≤ 32) (pos : ℕ) (hpos : pos < s.domain) :
    (⟨(encodeCoeffRow s (m.map Fp2.c0) (p.map Fp2.c0))[pos]?.getD Fp.zero,
      (encodeCoeffRow s (m.map Fp2.c1) (p.map Fp2.c1))[pos]?.getD Fp.zero⟩ : Fp2).toK U = codeK U s pos m p := by
  have hl0 : (m.map Fp2.c0).length = s.width := by rw [List.length_map, hml]
  have hl1 : (m.map Fp2.c1).length = s.width := by rw [List.length_map, hml]
  have hq0 : (p.map Fp2.c0).length = s.pads := by rw [List.length_map, hpl]
  have hq1 : (p.map Fp2.c1).length = s.pads := by rw [List.length_map, hpl]
  rw [toK_mk, encodeCoeffRow_at s _ _ (map_c0_canon m hm) (map_c0_canon p hp) hl0 (by omega) (by omega) hcl pos hpos,
    encodeCoeffRow_at s _ _ (map_c1_canon m hm) (map_c1_canon p hp) hl1 (by omega) (by omega) hcl pos hpos]
  unfold codeK encCo
  rw [sum_toK_split U _ _ (fun i => m.getD i Fp2.zero), sum_toK_split U _ _ (fun j => p.getD j Fp2.zero)]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, alg_polyAt, hl0, hl1, hq0, hq1, getD_map_c0, getD_map_c1]
  unfold pointK
  ring

/-! ## 3. Reading a column of row pairs (W2, W3) -/

/-- `pairsOf` on lanes laid out as `[re, im]` pairs. -/
theorem pairsOf_pairs (L : List (Fp × Fp)) (rest : List Fp) :
    pairsOf (L.flatMap (fun x => [x.1, x.2]) ++ rest) = L.map (fun x => (⟨x.1, x.2⟩ : Fp2)) ++ pairsOf rest := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    rw [pairsOf, ih]

private theorem foldl_add_canon (l : List (Fp2 × Fp2)) :
    ∀ (a : Fp2), a.Canon → (l.foldl (fun s (wr : Fp2 × Fp2) => s.add (wr.2.mul wr.1)) a).Canon := by
  induction l with
  | nil => intro a ha; exact ha
  | cons x l ih => intro a _; exact ih _ (Fp2.canon_add _ _)

/-- The fold `genTarget` and `srcCol` run, on `zip (map g (range n)) (map f (range n))`, read in `K`. -/
theorem foldl_zip_range_toK (hU : U ^ 2 = algebraMap GF K 7) (g f : ℕ → Fp2) :
    ∀ (n : ℕ) (a : Fp2), a.Canon →
      ((List.zip ((List.range n).map g) ((List.range n).map f)).foldl
        (fun s (wr : Fp2 × Fp2) => s.add (wr.2.mul wr.1)) a).toK U =
        a.toK U + ∑ i ∈ range n, (g i).toK U * (f i).toK U := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [List.range_succ, List.map_append, List.map_append, List.zip_append (by simp), List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
      List.foldl_nil]
    rw [Fp2.toK_add U _ _ (foldl_add_canon _ a ha) (Fp2.canon_mul _ _), ih a ha, Fp2.toK_mul U hU,
      sum_range_succ]
    ring

/-! ## 4. The honest column of a later rung (W2, W3) -/

/-- Row `r` of a row-major vector of rows of `w` words (`ProverCommit`'s row slice). -/
def rowOf (v : List Fp2) (w r : ℕ) : List Fp2 := (v.drop (r * w)).take w

theorem rowOf_length (v : List Fp2) (w r rows : ℕ) (hl : v.length = rows * w) (hr : r < rows) :
    (rowOf v w r).length = w := by
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  unfold rowOf
  rw [List.length_take, List.length_drop, hl]
  omega

theorem rowOf_canon (v : List Fp2) (hv : ∀ x ∈ v, x.Canon) (w r : ℕ) : ∀ x ∈ rowOf v w r, x.Canon :=
  fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- U's message lane: its words, then zeros up to the width. -/
def uMsg (s : Shp) (uWords : ℕ) (u : List Fp2) : List Fp2 := u.take uWords ++ List.replicate (s.width - uWords) Fp2.zero

/-- The encoded word of a lane at a position. -/
def encAt (s : Shp) (pos : ℕ) (r : List Fp × List Fp) : Fp := (encodeCoeffRow s r.1 r.2)[pos]?.getD Fp.zero

/-- The two lanes of an `Fp2` row. -/
def lanePair (m p : List Fp2) : List (List Fp × List Fp) := [(m.map Fp2.c0, p.map Fp2.c0), (m.map Fp2.c1, p.map Fp2.c1)]

/-- The physical rows of a later rung (two lanes per row, then U's two lanes). -/
theorem physicalRows_ext (s : Shp) (hrole : s.role = .w2 ∨ s.role = .w3) (uWords : ℕ) (src : SourceRows) :
    physicalRows s uWords src =
      (List.range s.rows).flatMap (fun r => lanePair (rowOf src.data s.width r) (rowOf src.pads s.pads r)) ++
        lanePair (uMsg s uWords src.u) (src.u.drop uWords) := by
  have hm : wantMask s = true := by rcases hrole with h | h <;> simp [wantMask, h]
  have he : extRows s = true := by rcases hrole with h | h <;> simp [extRows, h]
  unfold physicalRows
  rw [if_pos hm]
  simp only [he]
  rfl

theorem pairsOf_two (a b : Fp) : pairsOf [a, b] = [⟨a, b⟩] := rfl

/-- `genTarget` on a column whose pairs leave the row index in range, with its fold written plainly. -/
theorem genTarget_eq (rowW : List Fp2) (rows : ℕ) (c : Col) (h : rows < (pairsOf c.words).length) :
    genTarget rowW rows c = some ((List.zip rowW ((pairsOf c.words).take rows)).foldl
      (fun s (wr : Fp2 × Fp2) => s.add (wr.2.mul wr.1)) Fp2.zero, (pairsOf c.words).getD rows Fp2.zero) := by
  unfold genTarget
  rw [if_pos h]

/-- **The honest column of a later rung, read by `genTarget`**: the row-weighted sum of the rows' codewords and U's
codeword, at the position's point. -/
theorem extColumn_genTarget (hU : U ^ 2 = algebraMap GF K 7) (s : Shp) (hrole : s.role = .w2 ∨ s.role = .w3)
    (uWords : ℕ) (src : SourceRows) (hdl : src.data.length = s.rows * s.width) (hpl : src.pads.length = s.rows * s.pads)
    (hul : src.u.length = uWords + s.pads) (hcan : ∀ x ∈ src.data ++ src.pads ++ src.u, x.Canon)
    (huw : uWords ≤ s.width) (hPW : s.pads ≤ s.width) (hD : s.width + s.pads ≤ s.domain) (hcl : s.codeLog ≤ 32)
    (pos : ℕ) (hpos : pos < s.domain) (col : Col)
    (hw : col.words = (physicalRows s uWords src).map (encAt s pos)) (g : ℕ → Fp2) :
    ∃ fs uv, genTarget ((List.range s.rows).map g) s.rows col = some (fs, uv) ∧
      fs.toK U = ∑ i ∈ range s.rows, (g i).toK U * codeK U s pos (rowOf src.data s.width i) (rowOf src.pads s.pads i) ∧
      uv.toK U = codeK U s pos (uMsg s uWords src.u) (src.u.drop uWords) := by
  have hdc : ∀ x ∈ src.data, x.Canon := fun x hx => hcan x (by simp [hx])
  have hpc : ∀ x ∈ src.pads, x.Canon := fun x hx => hcan x (by simp [hx])
  have huc : ∀ x ∈ src.u, x.Canon := fun x hx => hcan x (by simp [hx])
  set F : ℕ → Fp × Fp := fun r =>
    (encAt s pos ((rowOf src.data s.width r).map Fp2.c0, (rowOf src.pads s.pads r).map Fp2.c0),
      encAt s pos ((rowOf src.data s.width r).map Fp2.c1, (rowOf src.pads s.pads r).map Fp2.c1)) with hF
  set u0 := encAt s pos ((uMsg s uWords src.u).map Fp2.c0, (src.u.drop uWords).map Fp2.c0)
  set u1 := encAt s pos ((uMsg s uWords src.u).map Fp2.c1, (src.u.drop uWords).map Fp2.c1)
  have hwords : col.words = ((List.range s.rows).map F).flatMap (fun x => [x.1, x.2]) ++ [u0, u1] := by
    rw [hw, physicalRows_ext s hrole, List.map_append, List.map_flatMap, List.flatMap_map]
    rfl
  have hps : pairsOf col.words = ((List.range s.rows).map F).map (fun x => (⟨x.1, x.2⟩ : Fp2)) ++ [⟨u0, u1⟩] := by
    rw [hwords, pairsOf_pairs, pairsOf_two]
  have hlen : (((List.range s.rows).map F).map (fun x => (⟨x.1, x.2⟩ : Fp2))).length = s.rows := by simp
  have hlt : s.rows < (pairsOf col.words).length := by rw [hps, List.length_append, hlen]; simp
  refine ⟨_, _, genTarget_eq _ _ col hlt, ?_, ?_⟩
  · rw [hps, List.take_left' hlen, List.map_map, foldl_zip_range_toK U hU g _ s.rows Fp2.zero Fp2.canon_zero,
      Fp2.toK_zero, zero_add]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    congr 1
    exact lanePair_toK U s _ _ (rowOf_canon _ hdc _ _) (rowOf_canon _ hpc _ _) (rowOf_length _ _ _ _ hdl hi')
      (rowOf_length _ _ _ _ hpl hi') hPW hD hcl pos hpos
  · rw [hps, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
    have hml : (uMsg s uWords src.u).length = s.width := by
      unfold uMsg
      rw [List.length_append, List.length_take, List.length_replicate, hul]
      omega
    have hmc : ∀ x ∈ uMsg s uWords src.u, x.Canon := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact huc x (List.mem_of_mem_take h)
      · rw [List.mem_replicate] at h
        rw [h.2]
        exact Fp2.canon_zero
    exact lanePair_toK U s _ _ hmc (fun x hx => huc x (List.mem_of_mem_drop hx)) hml
      (by rw [List.length_drop, hul]; omega) hPW hD hcl pos hpos

/-! ## 5. The honest column of a base-field source (J's source, A, H) -/

private theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp_all

/-- The one lane of a base-field row. -/
def laneBase (m p : List Fp2) : List Fp × List Fp := (m.map Fp2.c0, p.map Fp2.c0)

/-- The physical rows of a base-field source with U (J's source, H): one lane per row, then U's two lanes. -/
theorem physicalRows_baseU (s : Shp) (hrole : s.role = .joint ∨ s.role = .h) (uWords : ℕ) (src : SourceRows) :
    physicalRows s uWords src =
      (List.range s.rows).map (fun r => laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r)) ++
        lanePair (uMsg s uWords src.u) (src.u.drop uWords) := by
  have hm : wantMask s = true := by rcases hrole with h | h <;> simp [wantMask, h]
  have he : extRows s = false := by rcases hrole with h | h <;> simp [extRows, h]
  have hl : ∀ r, lanes false (rowSlice src.data s.width r) (rowSlice src.pads s.pads r) =
      [laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r)] := fun _ => rfl
  unfold physicalRows
  rw [if_pos hm]
  simp only [he, hl, flatMap_single]
  rfl

/-- The physical rows of A (one lane per row, no U). -/
theorem physicalRows_a (s : Shp) (hrole : s.role = .a) (uWords : ℕ) (src : SourceRows) :
    physicalRows s uWords src =
      (List.range s.rows).map (fun r => laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r)) := by
  have hm : wantMask s = false := by simp [wantMask, hrole]
  have he : extRows s = false := by simp [extRows, hrole]
  have hl : ∀ r, lanes false (rowSlice src.data s.width r) (rowSlice src.pads s.pads r) =
      [laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r)] := fun _ => rfl
  unfold physicalRows
  rw [if_neg (by simp [hm])]
  simp only [he, hl, flatMap_single]

private theorem polyAt_c1_zero (z : GF) (m : List Fp2) (hm : ∀ x ∈ m, x.c1 = Fp.zero) :
    polyAt z (m.map Fp2.c1) = 0 := by
  unfold polyAt
  refine sum_eq_zero (fun j _ => ?_)
  rw [getD_map_c1]
  have h0 : (m.getD j Fp2.zero).c1 = Fp.zero := by
    rw [List.getD_eq_getElem?_getD]
    cases h : m[j]? with
    | none => rfl
    | some v => exact hm v (List.mem_of_getElem? h)
  rw [h0]
  simp [Fp.toGF, Fp.zero]

/-- **A base-field row's one lane, read as a base word, is the row's codeword** (its imaginary parts are zero). -/
theorem laneBase_toK (s : Shp) (m p : List Fp2) (hm : ∀ x ∈ m, x.Canon) (hp : ∀ x ∈ p, x.Canon)
    (hm1 : ∀ x ∈ m, x.c1 = Fp.zero) (hp1 : ∀ x ∈ p, x.c1 = Fp.zero)
    (hml : m.length = s.width) (hpl : p.length = s.pads) (hPW : s.pads ≤ s.width) (hD : s.width + s.pads ≤ s.domain)
    (hcl : s.codeLog ≤ 32) (pos : ℕ) (hpos : pos < s.domain) :
    ptK (K := K) (encAt s pos (laneBase m p)) = codeK U s pos m p := by
  have h := lanePair_toK U s m p hm hp hml hpl hPW hD hcl pos hpos
  have hl1 : (m.map Fp2.c1).length = s.width := by rw [List.length_map, hml]
  have h1 : ((encodeCoeffRow s (m.map Fp2.c1) (p.map Fp2.c1))[pos]?.getD Fp.zero).toGF = 0 := by
    rw [encodeCoeffRow_at s _ _ (map_c1_canon m hm) (map_c1_canon p hp) hl1 (by rw [List.length_map]; omega)
      (by rw [List.length_map]; omega) hcl pos hpos, polyAt_c1_zero _ m hm1, polyAt_c1_zero _ p hp1]
    ring
  rw [toK_mk, h1, map_zero, mul_zero, add_zero] at h
  exact h

private theorem sum_zip_range (g : ℕ → Fp2) (w : ℕ → Fp) (n : ℕ) :
    ((List.zip ((List.range n).map g) ((List.range n).map w)).map
      (fun p => p.1.toK U * ptK (K := K) p.2)).sum = ∑ i ∈ range n, (g i).toK U * ptK (K := K) (w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.zip_append (by simp), List.map_append,
      List.sum_append, ih, sum_range_succ]
    simp

/-- `srcCol` on base rows followed by U's two lanes. -/
theorem srcCol_rows (g : ℕ → Fp2) (w : ℕ → Fp) (n : ℕ) (u0 u1 : Fp) :
    ∃ fs, srcCol ((List.range n).map g) n ((List.range n).map w ++ [u0, u1]) = some (fs, ⟨u0, u1⟩) ∧
      fs.toK U = ∑ i ∈ range n, (g i).toK U * ptK (K := K) (w i) := by
  have hl : ((List.range n).map w ++ [u0, u1]).length = n + 2 := by simp
  have h0 : ((List.range n).map w ++ [u0, u1]).getD n Fp.zero = u0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  have h1 : ((List.range n).map w ++ [u0, u1]).getD (n + 1) Fp.zero = u1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  have hs : srcCol ((List.range n).map g) n ((List.range n).map w ++ [u0, u1]) =
      some ((List.zip ((List.range n).map g) (((List.range n).map w ++ [u0, u1]).take n)).foldl
        (fun s (cx : Fp2 × Fp) => s.add (cx.1.mulBase cx.2)) Fp2.zero, ⟨u0, u1⟩) := by
    unfold srcCol
    rw [if_pos hl, h0, h1]
  refine ⟨_, hs, ?_⟩
  obtain ⟨-, hfs, -⟩ := srcCol_toK U _ _ _ _ _ hs
  rw [hfs, List.take_left' (by simp)]
  exact sum_zip_range U g w n

end K

/-! ## 6. Non-vacuity: `lanePair_toK`'s premises hold at a concrete row (read in `GF` itself) -/

private def toyW : Shp := ⟨.w2, 1, 2, 1, 1, 3⟩

private def fx (i : UInt64) : Fp2 := ⟨Fp.new i, Fp.new (i + 1)⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp2 × List Fp2
  premises mp := (∀ x ∈ mp.1, x.Canon) ∧ (∀ x ∈ mp.2, x.Canon) ∧ mp.1.length = toyW.width ∧
    mp.2.length = toyW.pads ∧ toyW.pads ≤ toyW.width ∧ toyW.width + toyW.pads ≤ toyW.domain ∧ toyW.codeLog ≤ 32
  honestAccepts mp :=
    (⟨(encodeCoeffRow toyW (mp.1.map Fp2.c0) (mp.2.map Fp2.c0))[5]?.getD Fp.zero,
      (encodeCoeffRow toyW (mp.1.map Fp2.c1) (mp.2.map Fp2.c1))[5]?.getD Fp.zero⟩ : Fp2).toK (0 : GF) =
      codeK (0 : GF) toyW 5 mp.1 mp.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hc : ∀ i : UInt64, (fx i).Canon := fun i => ⟨Fp.new_canon _, Fp.new_canon _⟩
  have hprem : nonVacuitySpec.premises ([fx 3, fx 5], [fx 7]) := by
    refine ⟨?_, ?_, rfl, rfl, by decide, by decide, by decide⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact hc _
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact hc _
  exact ⟨_, hprem, lanePair_toK (0 : GF) toyW _ _ hprem.1 hprem.2.1 hprem.2.2.1 hprem.2.2.2.1 hprem.2.2.2.2.1
    hprem.2.2.2.2.2.1 hprem.2.2.2.2.2.2 5 (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.TowerColumn
