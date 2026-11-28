/-
D63 step L10 (the opening verifier), the [A26] sparse column combination: `zkp-core/src/pcs.rs`'s `a26_pcs_sparse`,
`a26_supports` and `a26_combine` (lines 1167–1212) and their call sites in `verify_zk_tagged` (lines 1304–1305, 1322),
executable, and proved to give the SAME WORD as `ExecOpening.lean`'s `dotB`, so that `verify_zk_tagged` in its default
configuration (`a26_pcs_sparse()`, on unless `HL_A26_PCS_SPARSE=0`) is `pcsVerify` (read 2026-11-28; nothing there is
changed).

What is mirrored, on `ExecField.lean`'s `Fp2`:
* `a26_supports` (`a26Supports`): switch off, `vec![None; rhos.len()]` (`List.replicate`); on, per weight
  (`a26Support`) the positions `i < rho.len()` with `!rho[i].is_zero()`, increasing, kept when
  `2 * nz.len() <= rho.len()`. `Fp2::is_zero` is `c0.is_zero() && c1.is_zero()` with `Fp::is_zero` the raw test
  `self.0 == 0` (`field.rs` lines 97–99, 197): exactly `ExecField.lean`'s `Fp2.isZero` (`c0.v == 0 && c1.v == 0`).
  A non-canonical word of value zero (a limb `= p`) is NOT `is_zero`, so it stays in the support and is added like
  in the full loop; only the zero word itself is skipped (`a26_isZero_eq`). The code's `i as u32` is not modelled
  (positions are `ℕ`); it is the identity for `rows < 2^32`.
* `a26_combine` (`a26Combine`): `some ix`, the fold from `Fp2::ZERO` of `acc.add(rho[i].mul_base(col[i]))` over `ix`
  in its order (operands kept); `none`, `dotB rho col` (the model's full form; the code's `for i in 0..rows` with
  `col.len() == rows` checked before (line 1314, `colsCheck`'s `.colLen`) and `rho.len() == rows` (`zk_rhos`,
  `vec![ZERO; rows]` and `challenge_fp2_vec(rows)`) is the zipped fold of `rows` pairs).
* the call sites: the supports once, before the column loop (`pcsVerifyA26`'s `let supports`), each column's `g`-th
  combination reading `supports[g]` (`firstBadA26`'s `sup.getD g none`).

What is proved (only `propext`, `Classical.choice`, `Quot.sound`):
* **`a26Combine_support`**: for every `rho` and `col` (no length condition), `a26Combine rho col (a26Support rho) =
  dotB rho col` as words; `a26Combine_supports_getD`, the same for every position of `a26Supports`, switch on or off;
* **`firstBadA26_eq`**, **`colsCheckA26_eq`**, **`pcsVerifyA26_eq`**, **`w16r2OpenCheckA26_eq`**,
  **`w16r3OpenCheckA26_eq`**: each twin EQUALS its original (plain equality: same verdict, same refusal, same
  transcript; no refusal text to map).
-/
import ZK60Formal.ExecOpening

set_option autoImplicit false

namespace ZK60.Exec

open ZK60.Circuit (gP GF)

section A26Sparse

/-! ## `a26_supports`, `a26_combine` -/

/-- **`a26_supports`, one weight** (`pcs.rs` lines 1185–1188): `rho.iter().enumerate().filter(|(_, x)| !x.is_zero())
.map(|(i, _)| i as u32)`, the indices of the entries that are not the zero word, in increasing order; kept
(`then_some`) when `2 * nz.len() <= rho.len()`, else `none`. -/
def a26Support (rho : List Fp2) : Option (List ℕ) :=
  let nz := (List.range rho.length).filter (fun i => !(rho.getD i Fp2.zero).isZero)
  if 2 * nz.length ≤ rho.length then some nz else none

/-- **`a26_combine`** (`pcs.rs` lines 1194–1210): from `Fp2::ZERO`, over the support `acc.add(rho[i].mul_base(col[i]))`
in its listed order; with no support, the model's full form `dotB`.

An index outside a list: the Rust indexes `rho[i as usize]` and `col[i as usize]`, which PANICS out of range; the
model reads `rho.getD i Fp2.zero` and `col.getD i Fp.zero`. For a support built from the same `rho`
(`a26Support rho`) every index is `< rho.length`, so `rho` is never read out of range; `col` is read out of range only
if `col.length < rho.length`, which `verify_zk_tagged` excludes (`col.len() == rows == rho.len()`, checked at line 1314
before the combination). The model needs no such condition: an out-of-range column entry reads `Fp.zero`, its term
`rho[i].mulBase Fp.zero` is the zero word (`a26_mulBase_zero`), and `dotB`'s zip drops the same positions. -/
def a26Combine (rho : List Fp2) (col : List Fp) : Option (List ℕ) → Fp2
  | some ix => ix.foldl (fun acc i => acc.add ((rho.getD i Fp2.zero).mulBase (col.getD i Fp.zero))) Fp2.zero
  | none => dotB rho col

theorem a26_reduce128_zero : Fp.reduce128 0 = Fp.zero := by decide

theorem a26_fp_mul_zero (a : Fp) : a.mul Fp.zero = Fp.zero := by
  rw [Fp.mul]
  simpa [Fp.zero] using a26_reduce128_zero

theorem a26_fp_zero_mul (a : Fp) : Fp.zero.mul a = Fp.zero := by
  rw [Fp.mul]
  simpa [Fp.zero] using a26_reduce128_zero

theorem a26_fp_add_zero (a : Fp) (ha : a.Canon) : a.add Fp.zero = a := by
  have h : (a.add Fp.zero).v.toNat = a.v.toNat := by
    rw [Fp.add_toNat _ _ ha (by decide)]
    show (a.v.toNat + 0) % gP = a.v.toNat
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt ha
  obtain ⟨x⟩ := a
  cases hx : Fp.add ⟨x⟩ Fp.zero with
  | mk y =>
    rw [hx] at h
    simp only [Fp.mk.injEq]
    exact UInt64.toNat_inj.mp h

theorem a26_add_zero (a : Fp2) (ha : a.Canon) : a.add Fp2.zero = a := by
  obtain ⟨c0, c1⟩ := a
  show Fp2.mk (c0.add Fp.zero) (c1.add Fp.zero) = Fp2.mk c0 c1
  rw [a26_fp_add_zero c0 ha.1, a26_fp_add_zero c1 ha.2]

theorem a26_mulBase_zero (a : Fp2) : a.mulBase Fp.zero = Fp2.zero := by
  show Fp2.mk (a.c0.mul Fp.zero) (a.c1.mul Fp.zero) = Fp2.zero
  rw [a26_fp_mul_zero, a26_fp_mul_zero]; rfl

theorem a26_zero_mulBase (r : Fp) : Fp2.zero.mulBase r = Fp2.zero := by
  show Fp2.mk (Fp.zero.mul r) (Fp.zero.mul r) = Fp2.zero
  rw [a26_fp_zero_mul]; rfl

/-- `is_zero` is true exactly on the zero word. -/
theorem a26_isZero_eq (a : Fp2) (h : a.isZero = true) : a = Fp2.zero := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := a
  simp only [Fp2.isZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hx, hy⟩ := h
  subst hx; subst hy; rfl

/-- Dropping the indices whose term is the zero word does not change a fold of `add` from a canonical word. -/
theorem a26_foldl_filter (f : ℕ → Fp2) (p : ℕ → Bool) : ∀ (l : List ℕ) (acc : Fp2), acc.Canon →
    (∀ i ∈ l, p i = false → f i = Fp2.zero) →
    (l.filter p).foldl (fun acc i => acc.add (f i)) acc = l.foldl (fun acc i => acc.add (f i)) acc
  | [], _, _, _ => rfl
  | i :: l, acc, hacc, hz => by
    have hz' : ∀ j ∈ l, p j = false → f j = Fp2.zero := fun j hj => hz j (List.mem_cons_of_mem _ hj)
    by_cases hp : p i = true
    · rw [List.filter_cons_of_pos hp, List.foldl_cons, List.foldl_cons]
      exact a26_foldl_filter f p l _ (Fp2.canon_add _ _) hz'
    · have hpf : p i = false := by simpa using hp
      rw [List.filter_cons_of_neg hp, List.foldl_cons, hz i (by simp) hpf, a26_add_zero acc hacc]
      exact a26_foldl_filter f p l acc hacc hz'

/-- `dotB`'s zipped fold is the index loop over `rho`'s positions, a missing column entry read as `Fp.zero`. -/
theorem a26_foldl_zip_range : ∀ (v : List Fp2) (w : List Fp) (acc : Fp2), acc.Canon →
    (v.zip w).foldl (fun acc p => acc.add (p.1.mulBase p.2)) acc
      = (List.range v.length).foldl (fun acc i => acc.add ((v.getD i Fp2.zero).mulBase (w.getD i Fp.zero))) acc
  | [], _, acc, _ => by simp
  | a :: v, [], acc, hacc => by
    have ih := a26_foldl_zip_range v [] acc hacc
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.succ_eq_add_one, List.zip_nil_right,
      List.foldl_nil] at ih ⊢
    rw [a26_mulBase_zero, a26_add_zero acc hacc]
    exact ih
  | a :: v, b :: w, acc, hacc => by
    rw [List.zip_cons_cons, List.foldl_cons, List.length_cons, List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.succ_eq_add_one]
    exact a26_foldl_zip_range v w _ (Fp2.canon_add _ _)

/-- **The sparse combination is the full one, word for word**: for every `rho` and every `col` (no length condition),
`a26_combine` with the support `a26_supports` computes from `rho` gives the same `Fp2` word as `dotB rho col`. -/
theorem a26Combine_support (rho : List Fp2) (col : List Fp) : a26Combine rho col (a26Support rho) = dotB rho col := by
  dsimp only [a26Support]
  split
  · simp only [a26Combine]
    have hz : ∀ i ∈ List.range rho.length, (!(rho.getD i Fp2.zero).isZero) = false →
        (rho.getD i Fp2.zero).mulBase (col.getD i Fp.zero) = Fp2.zero := by
      intro i _ hp
      rw [a26_isZero_eq (rho.getD i Fp2.zero) (by simpa using hp), a26_zero_mulBase]
    rw [a26_foldl_filter (fun i => (rho.getD i Fp2.zero).mulBase (col.getD i Fp.zero)) _ _ _ Fp2.canon_zero hz,
      dotB, a26_foldl_zip_range rho col _ Fp2.canon_zero]
  · rfl

/-- **`a26_supports`** (`pcs.rs` lines 1182–1191): with the switch off, `vec![None; rhos.len()]`; on, each weight's
support (the code maps them with rayon's `par_iter`, each entry computed from its own weight only). -/
def a26Supports (sparse : Bool) (rhos : List (List Fp2)) : List (Option (List ℕ)) :=
  if sparse then rhos.map a26Support else List.replicate rhos.length none

theorem a26Combine_supports_getD (sparse : Bool) (rhos : List (List Fp2)) (col : List Fp) (i : ℕ) :
    a26Combine (rhos.getD i []) col ((a26Supports sparse rhos).getD i none) = dotB (rhos.getD i []) col := by
  unfold a26Supports
  cases sparse
  · have h : (List.replicate rhos.length (none : Option (List ℕ))).getD i none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, h]
    rfl
  · simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rhos[i]? with
    | none => rfl
    | some rho => exact a26Combine_support rho col

end A26Sparse

/-! ## The verifier with the sparse combination -/

section A26Verify

/-- `firstBad` with the combination `a26_combine(rho, col, rows, supports[g].as_deref())` (`pcs.rs` line 1322); `sup`
is the whole support list, read at the combination's absolute position `g` (the code's `supports[g]`). -/
def firstBadA26 (col : List Fp) (sup : List (Option (List ℕ))) : ℕ → List (List Fp2) → List Fp2 → Option ℕ
  | g, rho :: rhos, e :: es =>
    if a26Combine rho col (sup.getD g none) ≠ e then some g else firstBadA26 col sup (g + 1) rhos es
  | _, _, _ => none

theorem firstBadA26_eq_aux (col : List Fp) (sup : List (Option (List ℕ))) :
    ∀ (g : ℕ) (rhos : List (List Fp2)) (es : List Fp2),
      (∀ i, i < rhos.length → a26Combine (rhos.getD i []) col (sup.getD (g + i) none) = dotB (rhos.getD i []) col) →
      firstBadA26 col sup g rhos es = firstBad col g rhos es
  | _, [], es, _ => by cases es <;> rfl
  | _, _ :: _, [], _ => rfl
  | g, rho :: rhos, e :: es, h => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at h0
    have ih := firstBadA26_eq_aux col sup (g + 1) rhos es (fun i hi => by
      have hi' := h (i + 1) (by simp; omega)
      rw [show g + (i + 1) = g + 1 + i by omega] at hi'
      simpa using hi')
    rw [firstBadA26, firstBad_cons, h0, ih]

/-- **`firstBadA26` IS `firstBad`** on the supports of the same weights, with the switch on or off. -/
theorem firstBadA26_eq (sparse : Bool) (col : List Fp) (rhos : List (List Fp2)) (es : List Fp2) :
    firstBadA26 col (a26Supports sparse rhos) 0 rhos es = firstBad col 0 rhos es :=
  firstBadA26_eq_aux col _ 0 rhos es (fun i _ => by
    rw [Nat.zero_add]; exact a26Combine_supports_getD sparse rhos col i)

variable (H : HIn → Dig) (tag : MTag)

/-- `colsCheck` with `firstBadA26`; the support list `sup` is an argument, computed once before the column loop (the
code's `let supports = a26_supports(&rhos)`, line 1305), the same for every column. -/
def colsCheckA26 (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (sup : List (Option (List ℕ)))
    (evAt : ℕ → List Fp2) : List OCol → List ℕ → Option PcsErr
  | (j, col, salt, path) :: cs, wj :: ws =>
    if j ≠ wj then some (.colIndex j wj)
    else if col.length ≠ rows then some .colLen
    else if verifyPath H tag root j (saltLeaf H tag (colDigest H tag col) salt) path = false then some (.merkle j)
    else match firstBadA26 col sup 0 rhos (evAt j) with
      | some g => some (.colVec j g)
      | none => colsCheckA26 root rows rhos sup evAt cs ws
  | _, _ => none

/-- **`colsCheckA26` IS `colsCheck`** on the supports of the same weights. -/
theorem colsCheckA26_eq (sparse : Bool) (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) :
    ∀ (cs : List OCol) (ws : List ℕ),
      colsCheckA26 H tag root rows rhos (a26Supports sparse rhos) evAt cs ws = colsCheck H tag root rows rhos evAt cs ws
  | [], ws => by cases ws <;> rfl
  | _ :: _, [] => rfl
  | (j, col, salt, path) :: cs, wj :: ws => by
    rw [colsCheckA26, colsCheck_cons, firstBadA26_eq, colsCheckA26_eq sparse root rows rhos evAt cs ws]
    -- the two sides differ only in the name of the compiled match (`colsCheckA26.match_1` against `colsCheck.match_1`)
    rfl

/-- **`pcs::verify_zk_tagged` with the [A26] switch** (`sparse`: `a26_pcs_sparse()`, on by default): `pcsVerify` with
the supports computed after the column count (where the code computes them, after the clear vectors' encodings)
and `colsCheckA26`. -/
def pcsVerifyA26 (sparse : Bool) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig)
    (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) : Except PcsErr Tr :=
  if cmLogCols ≠ prm.logCols then .error .logCols
  else if prm.qPad < prm.nQ then .error .fewPads
  else match badPath (Nat.log2 prm.nn) op.columns with
  | some at_ => .error (.pathLen at_)
  | none =>
    let groups := groupZclaims claims rows prm.logCols
    if op.groupVecs.length ≠ groups.length then .error .nGroups
    else
      let r := zkRhosAux H rows groups t
      match groupCheck prm.n prm.qPad 0 (groups.map (·.1)) r.2.1 op.groupVecs with
      | some e => .error e
      | none =>
        let t1 := absorbVecs H op.groupVecs r.2.2
        if op.proxVec.length ≠ prm.n + prm.qPad then .error .proxLen
        else
          let t2 := t1.absorbFp2 H pcsProxLabel op.proxVec
          match t2.challengeIndices H prm.nQ prm.nn with
          | none => .error .indices
          | some (idx, t3) =>
            if op.columns.length ≠ idx.length then .error .nCols
            else
              let supports := a26Supports sparse r.1
              match colsCheckA26 H tag root rows r.1 supports (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec]))
                op.columns idx with
              | some e => .error e
              | none => .ok t3

/-- **`pcsVerifyA26` IS `pcsVerify`**, the switch on or off: the same verdict, the same refusal, the same transcript. -/
theorem pcsVerifyA26_eq (sparse : Bool) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) :
    pcsVerifyA26 H tag sparse prm pt ev root rows cmLogCols claims op t
      = pcsVerify H tag prm pt ev root rows cmLogCols claims op t := by
  simp only [pcsVerifyA26, pcsVerify, colsCheckA26_eq]
  rfl

end A26Verify

section A26Open

/-- W16R2's opening check with the [A26] switch. -/
def w16r2OpenCheckA26 (H : HIn → Dig) (tag : MTag) (sparse : Bool) :
    Dig → ℕ → ℕ → List ZClaim → OpeningZk → Tr → Except PcsErr Tr :=
  pcsVerifyA26 H tag sparse w16r2Prm (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280)

/-- W16R3's opening check with the [A26] switch. -/
def w16r3OpenCheckA26 (H : HIn → Dig) (tag : MTag) (sparse : Bool) :
    Dig → ℕ → ℕ → List ZClaim → OpeningZk → Tr → Except PcsErr Tr :=
  pcsVerifyA26 H tag sparse w16r2Prm (cosetPt (rootFp 15)) (colEncCoef (2 ^ 14) 280)

theorem w16r2OpenCheckA26_eq (H : HIn → Dig) (tag : MTag) (sparse : Bool) :
    w16r2OpenCheckA26 H tag sparse = w16r2OpenCheck H tag := by
  funext root rows cmLogCols claims op t
  exact pcsVerifyA26_eq H tag sparse _ _ _ root rows cmLogCols claims op t

theorem w16r3OpenCheckA26_eq (H : HIn → Dig) (tag : MTag) (sparse : Bool) :
    w16r3OpenCheckA26 H tag sparse = w16r3OpenCheck H tag := by
  funext root rows cmLogCols claims op t
  exact pcsVerifyA26_eq H tag sparse _ _ _ root rows cmLogCols claims op t

end A26Open

end ZK60.Exec

#print axioms ZK60.Exec.a26Combine_support
#print axioms ZK60.Exec.a26Combine_supports_getD
#print axioms ZK60.Exec.firstBadA26_eq
#print axioms ZK60.Exec.colsCheckA26_eq
#print axioms ZK60.Exec.pcsVerifyA26_eq
#print axioms ZK60.Exec.w16r2OpenCheckA26_eq
#print axioms ZK60.Exec.w16r3OpenCheckA26_eq
