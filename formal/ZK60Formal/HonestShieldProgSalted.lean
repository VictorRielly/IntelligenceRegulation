/-
One-query `RootProg` and `PProg` twins for the single-query salted-column leaf rule (profile J v2).

Placed beside `HonestShieldProgBase.lean` (`colDigestP`, `saltLeafP`, `rootOfP`) and `HonestShieldZKProg.lean`
(`leafLayerAux`, `buildLevelsProg`, `merkleTreeProg`, `merkleTableProg`), without modifying any existing Lean file.
Provides:
1. `leafAtSalted`, `rootOfSalted`, `pathOfSalted`, `verifyPath_honest_salted`, and `verifyColumnSalted_honest`:
   honest table commitment and verification under `saltedColLeaf H tag salt col`.
2. `saltedColLeafColP` and `saltedColLeafP`: single-query `RootProg` twins of `colDigestP` / `saltLeafP` (one `.ext`
   query of length `32 + 8 * col.length ≠ 47`, `Sep key` for every `key`, `SqLE 0`).
3. `rootOfSaltedP`: `RootProg` for `rootOfSalted` via `treeRootP` and `saltedColLeafP`.
4. `saltedLeafLayerAux`, `saltedLeafLayerPProg`, `saltedMerkleTreeProg`, `saltedMerkleTableProg`, and
   `saltedMerkleMaskTableProg_run`: pure-`.pt` (`0` `.dep` queries) bottom-up Merkle tree `PProg` twins built directly
   via `PProg.andThen` and `buildLevelsProg`, with exact `.run G` agreement with `rootOfSalted` / `pathOfSalted`,
   `PurePt (2^d + (2^d - 1))` (`PtLE`, `QLE`, `DepStrict`, `DepAbsorbed`, `∀ S, DepIn S`), and `shdP_zkPad`
   disjointness (`shdP_zkPad_ne_saltedColLeaf`).
5. Concrete positive and refusal fixtures (`saltedRootProg_fixture`, `saltedMerkleTableProg_fixture`,
   `saltedRootProg_refusal_fixture`, `Salted.nonVacuity`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.HonestShieldZKProg
import ZK60Formal.ExecMerkleSalted
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.HonestShield

open ZK60 ZK60.Exec ZK60.Sound ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun ZK60.ZKHonest

/-! ## 1. Honest table commitment under `saltedColLeaf` -/

section TableSalted

variable (H : HIn → Dig) (tag : MTag)

/-- Single-query salted leaf of column `j` of table `T`: `H(tag.leaf; T.salts j ‖ colBytes (T.cols j))`. -/
def leafAtSalted (T : Table) (j : ℕ) : Dig :=
  saltedColLeaf H tag (T.salts j) (T.cols j)

/-- Honest Merkle root over `2^depth` single-query salted leaves (internal nodes use `tag.node`, unchanged). -/
def rootOfSalted (depth : ℕ) (T : Table) : Dig :=
  ZK60.Complete.treeRoot (merkleEnc tag) H depth (leafAtSalted H tag T)

/-- Honest authentication path of column `j` in the single-query salted tree. -/
def pathOfSalted (depth : ℕ) (T : Table) (j : ℕ) : List Dig :=
  ZK60.Complete.treePath (merkleEnc tag) H depth (leafAtSalted H tag T) j

theorem pathOfSalted_length (depth : ℕ) (T : Table) (j : ℕ) :
    (pathOfSalted H tag depth T j).length = depth :=
  ZK60.Complete.treePath_length (merkleEnc tag) H depth _ j

/-- The honest path verifies against `rootOfSalted` from `saltedColLeaf`. -/
theorem verifyPath_honest_salted (depth : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth) :
    verifyPath H tag (rootOfSalted H tag depth T) j (saltedColLeaf H tag (T.salts j) (T.cols j))
      (pathOfSalted H tag depth T j) = true := by
  unfold verifyPath
  rw [decide_eq_true_eq, foldPath_eq_climb]
  exact ZK60.Complete.climb_treePath (merkleEnc tag) H depth (leafAtSalted H tag T) j hj

/-- Full executable opening check passes on honest single-query table commitments. -/
theorem verifyColumnSalted_honest (depth rows : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth)
    (hlen : (T.cols j).length = rows) :
    verifyColumnSalted H tag depth rows (rootOfSalted H tag depth T) j (T.cols j) (T.salts j)
      (pathOfSalted H tag depth T j) = true := by
  unfold verifyColumnSalted
  simp only [pathOfSalted_length, hlen, decide_true, Bool.true_and, verifyPath_honest_salted H tag depth T j hj]

end TableSalted

/-! ## 2. One-query `RootProg` twins (`saltedColLeafP`, `saltedColLeafColP`, `rootOfSaltedP`) -/

section RootProgSalted

/-- One-query `RootProg` for `saltedColLeaf H tag s col` (any salt and column, e.g. stage or tower columns). -/
def saltedColLeafColP (tag : MTag) (s : Dig) (col : List Fp) :
    RootProg (fun H => saltedColLeaf H tag s col) where
  p := .ext ⟨tag.leaf, s.toList ++ colBytes col⟩ (fun ld => .done ld)
  final_eq _ _ := rfl
  sep _ := ⟨Or.inr (saltColBytes_length_ne_47 s col), fun _ => trivial⟩
  sq _ := trivial

/-- One-query `RootProg` twin of `saltLeafP`: hashes `T.salts j ‖ colBytes (T.cols j)` under `tag.leaf` in a single
`.ext` query (`32 + 8 * len ≠ 47`, `Sep key` for all `key`, `SqLE 0`). -/
def saltedColLeafP (tag : MTag) (T : Table) (j : ℕ) :
    RootProg (fun H => leafAtSalted H tag T j) :=
  saltedColLeafColP tag (T.salts j) (T.cols j)

/-- `RootProg` twin of `rootOfP` using `saltedColLeafP` at the leaves and `treeRootP` for internal nodes. -/
def rootOfSaltedP (tag : MTag) (d : ℕ) (T : Table) :
    RootProg (fun H => rootOfSalted H tag d T) where
  p := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).p
  final_eq H t := by
    have h := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).final_eq H t
    simpa [rootOfSalted] using h
  sep := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).sep
  sq := (treeRootP tag d (v := fun H i => leafAtSalted H tag T i) (fun i => saltedColLeafP tag T i) 0).sq

end RootProgSalted

/-! ## 3. Pure-`.pt` salted `merkleTreeProg` twin (using `PProg.andThen` and `buildLevelsProg`) -/

section PProgSalted

/-- Every single-query salted leaf payload (`32 + 8 * len` bytes, divisible by `8`) is disjoint from the 49-byte
padding query `shdP_zkPad`. -/
theorem shdP_zkPad_ne_saltedColLeaf (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (idx : ℕ) (prev : Dig)
    (k : Option Dig) (s : Dig) (col : List Fp) (hl : (s.toList ++ colBytes col).length ≤ Lq) :
    shdP_zkPad Lq hL20 idx prev ≠ (k, ⟨s.toList ++ colBytes col, hl⟩) :=
  shdP_zkPad_ne_colBytes Lq hL20 idx prev k (s.toList ++ colBytes col) hl (by
    rw [saltColBytes_length]; omega)

/-- Emit `n` single-query salted leaves as pure `.pt` queries (`0` `.dep` queries) over raw column byte lists,
returning `Fin n → Dig`. Twin of `leafLayerAux`. -/
def saltedLeafLayerAux (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8), (∀ j, 32 + (colOf j).length ≤ Lq) →
      (Fin n → Dig) → PProg (QB Lq) Dig (Fin n → Dig)
  | 0, _, _, _ => .ret (fun _ => zeroDig)
  | n + 1, colOf, hcol, saltOf =>
    .pt (tag.leaf, ⟨(saltOf 0).toList ++ colOf 0, by
        rw [List.length_append, List.Vector.toList_length]; exact hcol 0⟩) fun ld =>
      (saltedLeafLayerAux Lq tag n (fun j => colOf j.succ) (fun j => hcol j.succ) (fun j => saltOf j.succ)).andThen
        fun rest => .ret (Fin.cons ld rest : Fin (n + 1) → Dig)

theorem saltedLeafLayerAux_run (Lq : ℕ) (tag : MTag) (G : QB Lq → Dig) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
      (saltOf : Fin n → Dig) (j : Fin n),
      (saltedLeafLayerAux Lq tag n colOf hcol saltOf).run G j =
        liftH G ⟨tag.leaf, (saltOf j).toList ++ colOf j⟩
  | 0, _, _, _, j => (Nat.not_lt_zero j.val j.isLt).elim
  | n + 1, colOf, hcol, saltOf, j => by
    unfold saltedLeafLayerAux
    show ((saltedLeafLayerAux Lq tag n (fun i => colOf i.succ) (fun i => hcol i.succ) (fun i => saltOf i.succ)).andThen
      (fun rest => .ret (Fin.cons (G (tag.leaf, ⟨(saltOf 0).toList ++ colOf 0,
        by rw [List.length_append, List.Vector.toList_length]; exact hcol 0⟩)) rest : Fin (n + 1) → Dig))).run G j = _
    rw [PProg.run_andThen]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [PProg.run, Fin.cons_zero]
      exact (liftH_eq G tag.leaf ((saltOf 0).toList ++ colOf 0)
        (by rw [List.length_append, List.Vector.toList_length]; exact hcol 0)).symm
    · simp only [PProg.run, Fin.cons_succ]
      exact saltedLeafLayerAux_run Lq tag G n (fun i => colOf i.succ) (fun i => hcol i.succ) (fun i => saltOf i.succ) k

/-- Every single-query salted leaf layer is `PurePt n`: at most `n` `.pt` queries, at most `n` total queries,
`DepStrict`, and `DepIn S` for every `S` (in particular `DepIn ∅`). -/
theorem saltedLeafLayerAux_purePt (Lq : ℕ) (tag : MTag) :
    ∀ (n : ℕ) (colOf : Fin n → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
      (saltOf : Fin n → Dig),
      PurePt (saltedLeafLayerAux Lq tag n colOf hcol saltOf) n
  | 0, _, _, _ => PurePt.ret _
  | n + 1, colOf, hcol, saltOf =>
    PurePt.pt _ _ fun _ =>
      ((saltedLeafLayerAux_purePt Lq tag n _ _ _).andThen fun _ => PurePt.ret _).mono (by omega)

/-- Convenience wrapper of `saltedLeafLayerAux` over `List Fp` columns. -/
def saltedLeafLayerPProg (Lq : ℕ) (tag : MTag) (n : ℕ) (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
    (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq) : PProg (QB Lq) Dig (Fin n → Dig) :=
  saltedLeafLayerAux Lq tag n (fun j => colBytes (colOf j))
    (fun j => by rw [colBytes_length]; exact hlen j) saltOf

theorem saltedLeafLayerPProg_run (Lq : ℕ) (tag : MTag) (G : QB Lq → Dig) (n : ℕ)
    (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
    (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq) (j : Fin n) :
    (saltedLeafLayerPProg Lq tag n colOf saltOf hlen).run G j =
      saltedColLeaf (liftH G) tag (saltOf j) (colOf j) :=
  saltedLeafLayerAux_run Lq tag G n _ _ saltOf j

theorem saltedLeafLayerPProg_purePt (Lq : ℕ) (tag : MTag) (n : ℕ)
    (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
    (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq) :
    PurePt (saltedLeafLayerPProg Lq tag n colOf saltOf hlen) n :=
  saltedLeafLayerAux_purePt Lq tag n _ _ saltOf

theorem saltedLeafLayerPProg_spec (Lq : ℕ) (tag : MTag) (n : ℕ)
    (colOf : Fin n → List Fp) (saltOf : Fin n → Dig)
    (hlen : ∀ j, 32 + 8 * (colOf j).length ≤ Lq) :
    let p := saltedLeafLayerPProg Lq tag n colOf saltOf hlen
    p.PtLE n ∧ p.QLE n ∧ p.DepIn ∅ := by
  have hp := saltedLeafLayerPProg_purePt Lq tag n colOf saltOf hlen
  exact ⟨hp.1, hp.2.1, hp.2.2.2 ∅⟩

/-- **Bottom-up salted Merkle tree `PProg`** (twin of `HonestShieldZKProg.merkleTreeProg`): emits each of the `2^d`
leaves as ONE `.pt` query on `(tag.leaf, salt ‖ col)`, then the `2^d - 1` internal `nodeHash` queries bottom-up via
`buildLevelsProg`, returning cached `MerkleLevels d` (`0` `.dep` queries, `2^d + (2^d - 1)` total queries). -/
def saltedMerkleTreeProg (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) : PProg (QB Lq) Dig (MerkleLevels d) :=
  (saltedLeafLayerAux Lq tag (2 ^ d) colOf hcol saltOf).andThen (buildLevelsProg Lq h64 tag d)

theorem saltedMerkleTreeProg_run (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (T : Table) (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig)
    (hcolEq : ∀ j : Fin (2 ^ d), colOf j = colBytes (T.cols j.val))
    (hsaltEq : ∀ j : Fin (2 ^ d), saltOf j = T.salts j.val) (G : QB Lq → Dig) :
    ((saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).run G).getRoot = rootOfSalted (liftH G) tag d T
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ d),
        ((saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).run G).path j hj =
          pathOfSalted (liftH G) tag d T j := by
  unfold saltedMerkleTreeProg
  rw [PProg.run_andThen]
  exact buildLevelsProg_run Lq h64 tag G d _ (leafAtSalted (liftH G) tag T) (fun j hj => by
    rw [saltedLeafLayerAux_run, hcolEq ⟨j, hj⟩, hsaltEq ⟨j, hj⟩]; rfl)

theorem saltedMerkleTreeProg_purePt (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    PurePt (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf) (2 ^ d + (2 ^ d - 1)) :=
  (saltedLeafLayerAux_purePt Lq tag (2 ^ d) colOf hcol saltOf).andThen
    (fun lv => buildLevelsProg_purePt Lq h64 tag d lv)

theorem saltedMerkleTreeProg_ptLE (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).PtLE (2 ^ d + (2 ^ d - 1)) :=
  (saltedMerkleTreeProg_purePt Lq h64 tag d colOf hcol saltOf).1

theorem saltedMerkleTreeProg_qLE (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).QLE (2 ^ d + (2 ^ d - 1)) :=
  (saltedMerkleTreeProg_purePt Lq h64 tag d colOf hcol saltOf).2.1

theorem saltedMerkleTreeProg_depStrict (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    DepStrict (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf) :=
  (saltedMerkleTreeProg_purePt Lq h64 tag d colOf hcol saltOf).2.2.1

theorem saltedMerkleTreeProg_depAbsorbed (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    DepAbsorbed (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf) :=
  (saltedMerkleTreeProg_purePt Lq h64 tag d colOf hcol saltOf).depAbsorbed

theorem saltedMerkleTreeProg_depIn (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) (S : Set (QB Lq)) :
    (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).DepIn S :=
  (saltedMerkleTreeProg_purePt Lq h64 tag d colOf hcol saltOf).2.2.2 S

theorem saltedMerkleTreeProg_depIn_empty (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (colOf : Fin (2 ^ d) → List UInt8) (hcol : ∀ j, 32 + (colOf j).length ≤ Lq)
    (saltOf : Fin (2 ^ d) → Dig) :
    (saltedMerkleTreeProg Lq h64 tag d colOf hcol saltOf).DepIn ∅ :=
  saltedMerkleTreeProg_depIn Lq h64 tag d colOf hcol saltOf ∅

/-- Convenience specialization of `saltedMerkleTreeProg` to an `HonestOpen.Table` of `rows`-entry columns
(twin of `HonestShieldZKProg.merkleTableProg`). -/
def saltedMerkleTableProg (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ) (hrows : 32 + 8 * rows ≤ Lq)
    (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) : PProg (QB Lq) Dig (MerkleLevels d) :=
  saltedMerkleTreeProg Lq h64 tag d (fun j => colBytes (T.cols j.val))
    (fun j => by rw [colBytes_length, hT j]; exact hrows) (fun j => T.salts j.val)

theorem saltedMerkleTableProg_run (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows)
    (G : QB Lq → Dig) :
    ((saltedMerkleTableProg Lq h64 tag d rows hrows T hT).run G).getRoot = rootOfSalted (liftH G) tag d T
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ d),
        ((saltedMerkleTableProg Lq h64 tag d rows hrows T hT).run G).path j hj =
          pathOfSalted (liftH G) tag d T j :=
  saltedMerkleTreeProg_run Lq h64 tag d T _ _ _ (fun _ => rfl) (fun _ => rfl) G

theorem saltedMerkleTableProg_purePt (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) :
    PurePt (saltedMerkleTableProg Lq h64 tag d rows hrows T hT) (2 ^ d + (2 ^ d - 1)) :=
  saltedMerkleTreeProg_purePt Lq h64 tag d _ _ _

theorem saltedMerkleTableProg_ptLE (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) :
    (saltedMerkleTableProg Lq h64 tag d rows hrows T hT).PtLE (2 ^ d + (2 ^ d - 1)) :=
  (saltedMerkleTableProg_purePt Lq h64 tag d rows hrows T hT).1

theorem saltedMerkleTableProg_qLE (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) :
    (saltedMerkleTableProg Lq h64 tag d rows hrows T hT).QLE (2 ^ d + (2 ^ d - 1)) :=
  (saltedMerkleTableProg_purePt Lq h64 tag d rows hrows T hT).2.1

theorem saltedMerkleTableProg_depAbsorbed (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) :
    DepAbsorbed (saltedMerkleTableProg Lq h64 tag d rows hrows T hT) :=
  (saltedMerkleTableProg_purePt Lq h64 tag d rows hrows T hT).depAbsorbed

theorem saltedMerkleTableProg_depIn_empty (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d rows : ℕ)
    (hrows : 32 + 8 * rows ≤ Lq) (T : Table) (hT : ∀ j : Fin (2 ^ d), (T.cols j.val).length = rows) :
    (saltedMerkleTableProg Lq h64 tag d rows hrows T hT).DepIn ∅ :=
  (saltedMerkleTableProg_purePt Lq h64 tag d rows hrows T hT).2.2.2 ∅

theorem saltedMerkleMaskTableProg_run (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (S : ℕ)
    (hrows : 32 + 8 * (2 * S + 4) ≤ Lq) (M : MTable) (G : QB Lq → Dig) :
    let T := mTab S (cosetPt (rootFp 12)) M
    let hT : ∀ j : Fin (2 ^ 12), (T.cols j.val).length = 2 * S + 4 := fun j => mCol_length S _ M j.val
    ((saltedMerkleTableProg Lq h64 tag 12 (2 * S + 4) hrows T hT).run G).getRoot =
        rootOfSalted (liftH G) tag 12 T
      ∧ ∀ (j : ℕ) (hj : j < 2 ^ 12),
        ((saltedMerkleTableProg Lq h64 tag 12 (2 * S + 4) hrows T hT).run G).path j hj =
          pathOfSalted (liftH G) tag 12 T j :=
  saltedMerkleTableProg_run Lq h64 tag 12 (2 * S + 4) hrows (mTab S (cosetPt (rootFp 12)) M)
    (fun j => mCol_length S _ M j.val) G

end PProgSalted

/-! ## 4. Non-vacuity and refusal fixtures -/

namespace Salted

private def fxDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def fxH (q : HIn) : Dig :=
  let k : UInt8 := match q.key with | some d => d.toList.headD 0 | none => 0
  fxDig (k * 3 + q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 19 + UInt8.ofNat q.msg.length * 5)
private def fxG : QB 64 → Dig := fun q => fxH ⟨q.1, q.2.1⟩
private def fxTag : MTag := ⟨some (fxDig 1), some (fxDig 2), some (fxDig 3)⟩
private def fxTable : Table where
  rows := [[Fp.new 3, Fp.new 5]]
  cols j := [Fp.new (UInt64.ofNat (j + 1))]
  salts j := fxDig (UInt8.ofNat (j + 10))
private def fxTr : Tr := ⟨fxDig 0, 0, some (fxDig 9)⟩

theorem saltedRootProg_fixture :
    ((saltedColLeafP fxTag fxTable 0).p.final fxH fxTr).2 = leafAtSalted fxH fxTag fxTable 0 ∧
    ((rootOfSaltedP fxTag 1 fxTable).p.final fxH fxTr).2 = rootOfSalted fxH fxTag 1 fxTable ∧
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) 0 (fxTable.cols 0) (fxTable.salts 0)
      (pathOfSalted fxH fxTag 1 fxTable 0) = true :=
  ⟨congrArg Prod.snd ((saltedColLeafP fxTag fxTable 0).final_eq fxH fxTr),
   congrArg Prod.snd ((rootOfSaltedP fxTag 1 fxTable).final_eq fxH fxTr),
   verifyColumnSalted_honest fxH fxTag 1 1 fxTable 0 (by decide) rfl⟩

/-- Concrete execution witness for `saltedMerkleTableProg`: `getRoot` and `path` match `rootOfSalted` and
`pathOfSalted` on the depth-1 table fixture. -/
theorem saltedMerkleTableProg_fixture :
    let prog := saltedMerkleTableProg 64 (by decide) fxTag 1 1 (by decide) fxTable (fun _ => rfl)
    (prog.run fxG).getRoot = rootOfSalted (liftH fxG) fxTag 1 fxTable ∧
    (prog.run fxG).path 0 (by decide) = pathOfSalted (liftH fxG) fxTag 1 fxTable 0 :=
  let h := saltedMerkleTableProg_run 64 (by decide) fxTag 1 1 (by decide) fxTable (fun _ => rfl) fxG
  ⟨h.1, h.2 0 (by decide)⟩

/-- Refusal fixture: tampered column, tampered salt, and a v1 two-step leaf are all refused against the v2 root. -/
theorem saltedRootProg_refusal_fixture :
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) 0 [Fp.new 99] (fxTable.salts 0)
      (pathOfSalted fxH fxTag 1 fxTable 0) = false ∧
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) 0 (fxTable.cols 0) (fxDig 99)
      (pathOfSalted fxH fxTag 1 fxTable 0) = false ∧
    verifyPath fxH fxTag (rootOfSalted fxH fxTag 1 fxTable) 0 (leafAt fxH fxTag fxTable 0)
      (pathOfSalted fxH fxTag 1 fxTable 0) = false := by
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j < 2
  honestAccepts j :=
    ((saltedColLeafP fxTag fxTable j).p.final fxH fxTr).2 = leafAtSalted fxH fxTag fxTable j ∧
    verifyColumnSalted fxH fxTag 1 1 (rootOfSalted fxH fxTag 1 fxTable) j (fxTable.cols j) (fxTable.salts j)
      (pathOfSalted fxH fxTag 1 fxTable j) = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), by dsimp [nonVacuitySpec]; decide, saltedRootProg_fixture.1, saltedRootProg_fixture.2.2⟩

end Salted

end ZK60.HonestShield
