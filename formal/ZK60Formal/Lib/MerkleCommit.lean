/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the seventh foundation adapter: **the salted Merkle column
commitment as a `CommitComponent`.**

`ExecMerkle.lean` mirrors the code's Merkle layer (`merkle.rs`, `pcs.rs`): the column digest, the salted leaf, the
inner node, `verify_path_keyed`, and `verify_zk_tagged`'s per-column check `verifyColumn` (the path's length is the
tree's depth, the column's length is `rows`). It proves `verifyColumn_iff` (for EVERY hash function the executable
check is `SoundMerkle.lean`'s `Opens`) and `exec_merkle_binding` (in the random-oracle model on inputs of at most `L`
bytes, two different columns at one position both passing the executable check against one root: probability at most
`collBound (q + 2(h + 2))`). Here those become one component:

* **`merkleErr q h = collBound (q + 2(h + 2)) Dig`**, `(q + 2h + 4)(q + 2h + 3)/2 / 2^256` (D103): a function of the
  query count and the depth.
* **`merkleColCommit`**: the commitment of `N` columns (`N = 2^h` in the code) with salts (the coins, any additive group read into digests by
  `saltDig`) under a hash `H` (the code's `blake3H` or any other): `commit` builds the salted tree (`colTreeRoot`, the
  root of `buildLevels`); `verify` is `verifyColumn`, `accepts` its model (`verifyColumn_iff`); the failure event is
  the binding break under the random oracle for any adversary of the parameter type `MBindAdv` (`mBindFail`), bounded
  by `merkleErr q h` (`exec_merkle_binding`); the view of an opening at the positions `J` is the opened columns and
  their salts, its public part the opened columns: the opening reveals nothing else of the message (`CoinShift` with
  the zero shift). **Not covered:** that the root and the paths hide the unopened columns (salted leaves in the
  random-oracle model) is not a coin-shift statement and is not claimed here; the protocol's hiding of the opened
  columns comes from the matrix's mask rows, not from this layer.
* **Witness** (two columns, `h = 1`, columns of `0` rows, salts in `ZMod 2`, ANY hash, the code's `blake3H` in the
  fixture): the honest opening of column `0` (its salted leaf, the sibling leaf as the path) passes the executable
  check against the committed root (`merkle_honest_accepts`, `MerkleCommit.nonVacuity`); a wrong root is refused
  (`merkle_rejects`).
* **Failure fixture** (coordinator, 2026-12-03): an adversary outputting two different columns at one position;
  `merkle_fail_fixture` applies `fail_le` to it, and `merkle_fail_bound_lt_one` evaluates `merkleErr 0 1 =
  collBound 6 Dig = 15/2^256` below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecMerkle
import ZK60Formal.Lib.CommitComponent
import ZK60Formal.FSCodecBytes
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open ZK60.Sound ZK60.Exec

/-- **The column commitment's binding error** with `q` queries at depth `h`: `collBound (q + 2(h + 2))` over the
`2^256` digests (D103). -/
noncomputable def merkleErr (q h : ℕ) : ℝ≥0∞ := collBound (q + 2 * (h + 2)) Dig

/-- **A binding adversary** on inputs of at most `L` bytes and columns of `rows` entries: a query bound and a
computation within it, outputting a root, a position and two openings. -/
structure MBindAdv (L rows : ℕ) where
  q : ℕ
  A : OC (QB L) Dig (Dig × ℕ × MerkleOpening Dig Dig (ColR rows) × MerkleOpening Dig Dig (ColR rows))
  bounded : A.Bounded q

/-- **The binding failure**: two different columns at one position both pass the executable check against one root,
under the random oracle on `QB L`. -/
noncomputable def mBindFail (tag : MTag) {L rows : ℕ} (h : ℕ) (θ : MBindAdv L rows) : ℝ≥0∞ :=
  prH (fun G : QB L → Dig => (θ.A.run G).2.2.1.col ≠ (θ.A.run G).2.2.2.col
    ∧ verifyColumn (liftH G) tag h rows (θ.A.run G).1 (θ.A.run G).2.1 (θ.A.run G).2.2.1.col.1
        (θ.A.run G).2.2.1.salt (θ.A.run G).2.2.1.path = true
    ∧ verifyColumn (liftH G) tag h rows (θ.A.run G).1 (θ.A.run G).2.1 (θ.A.run G).2.2.2.col.1
        (θ.A.run G).2.2.2.salt (θ.A.run G).2.2.2.path = true)

/-- **The root of the salted tree**: `h` levels of `hash_pair` over consecutive pairs (`build_keyed`'s levels, as
`buildLevels` builds them), then the single node. -/
def colTreeRoot (H : HIn → Dig) (tag : MTag) : ℕ → List Dig → Dig
  | 0, lv => lv.headD zeroDig
  | n + 1, lv => colTreeRoot H tag n ((List.range (lv.length / 2)).map (fun i =>
      hashPair H tag (lv.getD (2 * i) zeroDig) (lv.getD (2 * i + 1) zeroDig)))

/-- The salted leaves of `N` columns. -/
def colSaltedLeaves (H : HIn → Dig) (tag : MTag) {S : Type} (saltDig : S → Dig) {N : ℕ} (m : Fin N → List Fp)
    (c : Fin N → S) : List Dig :=
  List.ofFn (fun j => saltLeaf H tag (colDigest H tag (m j)) (saltDig (c j)))

/-- **The salted Merkle column commitment as a component.** -/
noncomputable def merkleColCommit (H : HIn → Dig) (tag : MTag) {S : Type} [AddGroup S] (saltDig : S → Dig)
    (L rows h N : ℕ) (h64 : 64 ≤ L) (hr : 8 * rows ≤ L) {Q : ℕ} (J : Fin Q → Fin N) :
    CommitComponent (Fin N → List Fp) (Fin N → S) Dig ℕ (MerkleOpening Dig Dig (List Fp))
      ((Fin Q → List Fp) × (Fin Q → S)) (Fin Q → List Fp) (MBindAdv L rows) where
  commit m c := colTreeRoot H tag h (colSaltedLeaves H tag saltDig m c)
  verify r j o := verifyColumn H tag h rows r j o.col o.salt o.path
  accepts r j o := (merkleEnc tag).Opens H h r j o ∧ o.col.length = rows
  verify_iff r j o := verifyColumn_iff H tag h rows r j o.col o.salt o.path
  failProb θ := mBindFail tag h θ
  failErr θ := merkleErr θ.q h
  fail_le θ := exec_merkle_binding tag L rows h64 hr h θ.q θ.A θ.bounded
  view m c := (fun k => m (J k), fun k => c (J k))
  pub m := fun k => m (J k)
  hides := ⟨fun m m' hp => ⟨0, fun c => by
    show (fun k => m (J k), fun k => c (J k)) = (fun k => m' (J k), fun k => (c + 0) (J k))
    rw [add_zero]
    exact Prod.ext hp rfl⟩⟩

/-! ## The witness: two columns, any hash -/

section Witness

/-- Salts in `ZMod 2`, read as the zero digest or the all-ones digest. -/
def bitSalt (s : ZMod 2) : Dig := if s = 0 then zeroDig else List.Vector.replicate 32 255

/-- **The witness commitment**: two columns (`h = 1`) of `0` rows, inputs of at most `64` bytes, the opening at
column `0`. -/
noncomputable def merkleWit (H : HIn → Dig) : CommitComponent (Fin 2 → List Fp) (Fin 2 → ZMod 2) Dig ℕ
    (MerkleOpening Dig Dig (List Fp)) ((Fin 1 → List Fp) × (Fin 1 → ZMod 2)) (Fin 1 → List Fp) (MBindAdv 64 0) :=
  merkleColCommit H MTag.legacy bitSalt 64 0 1 2 le_rfl (by norm_num) (fun _ => 0)

/-- The honest opening of column `0`: its column, its salt, the sibling's salted leaf as the path. -/
def honestOpen0 (H : HIn → Dig) (m : Fin 2 → List Fp) (c : Fin 2 → ZMod 2) :
    MerkleOpening Dig Dig (List Fp) :=
  ⟨m 0, bitSalt (c 0), [saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 1)) (bitSalt (c 1))]⟩

/-- **The honest opening passes the executable check** against the committed root, for every hash. -/
theorem merkle_honest_accepts (H : HIn → Dig) (m : Fin 2 → List Fp) (hm : (m 0).length = 0)
    (c : Fin 2 → ZMod 2) :
    (merkleWit H).verify ((merkleWit H).commit m c) 0 (honestOpen0 H m c) = true := by
  have hroot : (merkleWit H).commit m c
      = hashPair H MTag.legacy (saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 0)) (bitSalt (c 0)))
        (saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 1)) (bitSalt (c 1))) := by
    simp [merkleWit, merkleColCommit, colTreeRoot, colSaltedLeaves, List.ofFn_succ]
  rw [hroot]
  show verifyColumn H MTag.legacy 1 0
    (hashPair H MTag.legacy (saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 0)) (bitSalt (c 0)))
      (saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 1)) (bitSalt (c 1)))) 0 (m 0)
    (bitSalt (c 0)) [saltLeaf H MTag.legacy (colDigest H MTag.legacy (m 1)) (bitSalt (c 1))] = true
  simp [verifyColumn, verifyPath, foldPath, hm]

/-- **A wrong root is refused** (the constant hash `0`, the all-ones root): the acceptance predicate has content. -/
theorem merkle_rejects :
    (merkleWit (fun _ => zeroDig)).verify (List.Vector.replicate 32 255) 0 ⟨[], zeroDig, [zeroDig]⟩ = false := by
  decide

end Witness

/-! ## The failure fixture: an adversary outputting two different columns -/

section Failure

/-- Two different one-entry columns. -/
def colA : ColR 1 := ⟨[⟨0⟩], rfl⟩

def colB : ColR 1 := ⟨[⟨1⟩], rfl⟩

theorem colA_ne_colB : colA ≠ colB := by decide

/-- **The fixture adversary**: no query; the zero root, position `0`, the two different columns with empty salts and
paths. -/
def mBindAdv0 : MBindAdv 64 1 where
  q := 0
  A := .ret (zeroDig, 0, ⟨colA, zeroDig, []⟩, ⟨colB, zeroDig, []⟩)
  bounded := trivial

/-- **`fail_le` applied to the fixture adversary** (depth `1`). -/
theorem merkle_fail_fixture :
    mBindFail MTag.legacy 1 mBindAdv0 ≤ merkleErr mBindAdv0.q 1 :=
  (merkleColCommit (fun _ => zeroDig) MTag.legacy bitSalt 64 1 1 2 le_rfl (by norm_num) (fun _ : Fin 1 => 0)).fail_le
    mBindAdv0

/-- **The evaluated bound is below `1`**: `collBound 6 Dig = 15/2^256`. -/
theorem merkle_fail_bound_lt_one : merkleErr mBindAdv0.q 1 < 1 := by
  show ((((0 + 2 * (1 + 2)) * (0 + 2 * (1 + 2) - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Dig) < 1
  rw [card_Dig]
  exact ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast (by norm_num : (0 + 2 * (1 + 2)) * (0 + 2 * (1 + 2) - 1) / 2 < 2 ^ 256))

end Failure

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace MerkleCommit

/-- **Premises and honest acceptance of the column commitment**: the fixture is a hash function, two columns and
their salts; the premise: column `0` has the declared `0` rows; honest acceptance: the executable check accepts the
honest opening of column `0` against the committed root. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := (HIn → Dig) × (Fin 2 → List Fp) × (Fin 2 → ZMod 2)
  premises x := (x.2.1 0).length = 0
  honestAccepts x := (merkleWit x.1).verify ((merkleWit x.1).commit x.2.1 x.2.2) 0 (honestOpen0 x.1 x.2.1 x.2.2) = true

/-- The code's hash (`blake3H`), two empty columns, zero salts. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(blake3H, fun _ => [], fun _ => 0), rfl, merkle_honest_accepts _ _ rfl _⟩

end MerkleCommit

end ZK60.Lib
