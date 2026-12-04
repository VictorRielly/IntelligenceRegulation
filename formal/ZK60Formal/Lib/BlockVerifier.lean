/-
D102 step 5 (`ZK60_D102_LEAN_COMPONENTS.md` §4 row 5, §1.3), part 1: **the block verifier's root header as data.**

W16R2's and J's block verifiers run one slot loop after different root headers: the operations between the caller's
header (`hdrLen` entries) and slot 0. W16R2's (`rootOps`) absorbs `A`, its rows and log-columns, `M`; draws `β`, `γ`,
`α`; absorbs `H`, its rows and log-columns: ten operations. J's (`jRootOps`, `absorb_source`) absorbs three more fields
after each root: sixteen. Every transcript position the two verifiers read off the trace (721 `hdrLen + <literal>`
lines across the tree, §1.3) is one of five numbers derived from that header: the roots' absorbs (`A`, `M`, `H`), the
first LogUp challenge, and slot 0's window. Here the header is a structure and the five numbers are COMPUTED:

* `opLabel`, `skelPos`: an operation's label, and the first position of a label in a label skeleton (`Lib/Schedule`'s
  `posL`);
* **`RootHdr`**: the operations before the three LogUp squeezes (`pre`) and after them (`post`) for any core, their
  label skeletons (the same for every core), and the three root absorbs at the skeleton's positions of `labA`, `labM`
  (in `pre`) and `labH` (in `post`);
* `RootHdr.ops`, `preLen`, `postLen`, `len`, `posA`, `posM`, `posH`; `ops_length`, `ops_A`, `ops_M`, `ops_H`,
  `posA_lt`, `posM_lt`, `posA_lt_posH`, `posM_lt_posH`: the header's operations and where its roots sit;
* **`w16Hdr P`**: W16R2's root header (its positions `0, 3, 7`, its length `10`: `w16Hdr_pos`, by evaluation of the
  skeleton). J's (`jRootHdr`, positions `0, 6, 10`, length `16`) is in `JBlockFS.lean`, where J's source shapes live.

The readers and their trace lemmas, generic in the header, are `ExecBlockFS.lean`'s `tRootR`, `tSeenR`,
`tRootR_trace`, `tSeenR_trace`, `blockSlotR`, `blockSchedR`, `blockLenR` and `ExtractW16Slots.lean`'s `rootsAtR`,
`rootsAtR_trace`, `rootsAtR_append`; W16R2's and J's readers are those at the two instances.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecBlockVerify
import ZK60Formal.Lib.Schedule
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open ZK60.Exec ZK60.Exec.Block

/-- An operation's label (`none` for a squeeze). -/
def opLabel : Op → Option (List UInt8)
  | .absorb l _ => some l
  | .squeeze => none

/-- **The first position of the label `lab`** in a label skeleton (`posL`, computed). -/
def skelPos (skel : List (Option (List UInt8))) (lab : List UInt8) : ℕ := posL skel (fun o => o == some lab) 0

/-- **A block's root header**: the operations before the LogUp squeezes `β`, `γ`, `α` and after them, for any core;
their label skeletons, the same for every core; the `A`, `M` and `H` root absorbs at the skeletons' positions of their
labels. -/
structure RootHdr where
  pre : Core → List Op
  post : Core → List Op
  preSkel : List (Option (List UInt8))
  postSkel : List (Option (List UInt8))
  pre_skel : ∀ c, (pre c).map opLabel = preSkel
  post_skel : ∀ c, (post c).map opLabel = postSkel
  pre_A : ∀ c, (pre c)[skelPos preSkel labA]? = some (.absorb labA c.aRoot.toList)
  pre_M : ∀ c, (pre c)[skelPos preSkel labM]? = some (.absorb labM c.maskRoot.toList)
  post_H : ∀ c, (post c)[skelPos postSkel labH]? = some (.absorb labH c.hRoot.toList)

namespace RootHdr

variable (R : RootHdr)

/-- The header's operations: `pre`, the three LogUp squeezes, `post`. -/
def ops (c : Core) : List Op := R.pre c ++ ([.squeeze, .squeeze, .squeeze] ++ R.post c)

def preLen : ℕ := R.preSkel.length

def postLen : ℕ := R.postSkel.length

/-- **The header's length**: slot 0's window starts `len` operations after the caller's header. -/
def len : ℕ := R.preLen + 3 + R.postLen

/-- The `A` root's position. -/
def posA : ℕ := skelPos R.preSkel labA

/-- The `M` root's position. -/
def posM : ℕ := skelPos R.preSkel labM

/-- The `H` root's position. -/
def posH : ℕ := R.preLen + 3 + skelPos R.postSkel labH

theorem pre_length (c : Core) : (R.pre c).length = R.preLen := by
  rw [preLen, ← R.pre_skel c, List.length_map]

theorem post_length (c : Core) : (R.post c).length = R.postLen := by
  rw [postLen, ← R.post_skel c, List.length_map]

theorem ops_length (c : Core) : (R.ops c).length = R.len := by
  simp only [ops, List.length_append, List.length_cons, List.length_nil, R.pre_length, R.post_length, len]
  omega

theorem posA_lt (c : Core) : R.posA < (R.pre c).length := (List.getElem?_eq_some_iff.mp (R.pre_A c)).1

theorem posM_lt (c : Core) : R.posM < (R.pre c).length := (List.getElem?_eq_some_iff.mp (R.pre_M c)).1

theorem posH_lt (c : Core) : skelPos R.postSkel labH < (R.post c).length :=
  (List.getElem?_eq_some_iff.mp (R.post_H c)).1

theorem ops_A (c : Core) : (R.ops c)[R.posA]? = some (.absorb labA c.aRoot.toList) := by
  rw [ops, List.getElem?_append_left (R.posA_lt c)]
  exact R.pre_A c

theorem ops_M (c : Core) : (R.ops c)[R.posM]? = some (.absorb labM c.maskRoot.toList) := by
  rw [ops, List.getElem?_append_left (R.posM_lt c)]
  exact R.pre_M c

theorem ops_H (c : Core) : (R.ops c)[R.posH]? = some (.absorb labH c.hRoot.toList) := by
  have h1 : (R.pre c).length ≤ R.posH := by rw [R.pre_length, posH]; omega
  rw [ops, List.getElem?_append_right h1, R.pre_length,
    show R.posH - R.preLen = 3 + skelPos R.postSkel labH by rw [posH]; omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  exact R.post_H c

/-- The `A` root comes before the `H` root. -/
theorem posA_lt_posH (c : Core) : R.posA < R.posH := by
  have := R.posA_lt c
  rw [R.pre_length] at this
  rw [posH]
  omega

/-- The `M` root comes before the `H` root. -/
theorem posM_lt_posH (c : Core) : R.posM < R.posH := by
  have := R.posM_lt c
  rw [R.pre_length] at this
  rw [posH]
  omega

/-- The `H` root lies inside the header. -/
theorem posH_lt_len (c : Core) : R.posH < R.len := by
  have := R.posH_lt c
  rw [R.post_length] at this
  rw [posH, len]
  omega

end RootHdr

/-- **W16R2's root header** (`rootOps`) at `aRows`, `hRows` and `logCols`: `A`, rows, log-columns, `M`; then `H`,
rows, log-columns. -/
def w16HdrN (aRows hRows logCols : ℕ) : RootHdr where
  pre core := [.absorb labA core.aRoot.toList, .absorb labRows (le64 (UInt64.ofNat aRows)),
    .absorb labLogCols (le64 (UInt64.ofNat logCols)), .absorb labM core.maskRoot.toList]
  post core := [.absorb labH core.hRoot.toList, .absorb labRows (le64 (UInt64.ofNat hRows)),
    .absorb labLogCols (le64 (UInt64.ofNat logCols))]
  preSkel := [some labA, some labRows, some labLogCols, some labM]
  postSkel := [some labH, some labRows, some labLogCols]
  pre_skel _ := rfl
  post_skel _ := rfl
  pre_A _ := rfl
  pre_M _ := rfl
  post_H _ := rfl

/-- **W16R2's root header** of a block shape. -/
def w16Hdr (P : BlockParams) : RootHdr := w16HdrN P.aRows P.hRows P.logCols

/-- **W16R2's positions, computed from its skeleton**: `A` at `0`, `M` at `3`, `H` at `7`, the header `10` long (the
literals of `tRoot`, `rootsAt`, `blockSlot`). -/
theorem w16Hdr_pos (P : BlockParams) :
    (w16Hdr P).posA = 0 ∧ (w16Hdr P).posM = 3 ∧ (w16Hdr P).posH = 7 ∧ (w16Hdr P).preLen = 4
      ∧ (w16Hdr P).postLen = 3 ∧ (w16Hdr P).len = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A spaced root header** (D102 step 5.4): the `A` root is not the last operation of `pre`, and the `H` root is
not the last operation of the header, so LogUp's window (`hdrLen + preLen`) and the draws' windows
(`hdrLen + len + …`) lie strictly past the entries `hdrLen + posA` and `hdrLen + posH` the extracted logs are cut
at. A hypothesis of the define and LogUp knowledge theorems only; `RootHdr` itself does not require it. -/
def RootHdr.Spaced (R : RootHdr) : Prop := R.posA + 1 < R.preLen ∧ R.posH + 1 < R.len

/-- W16R2's header is spaced (`0 + 1 < 4`, `7 + 1 < 10`). -/
theorem w16Hdr_spaced (P : BlockParams) : (w16Hdr P).Spaced := by
  show 0 + 1 < 4 ∧ 7 + 1 < 10
  decide

/-- A core with zero roots and nothing else. -/
def core0 : Core := ⟨List.Vector.replicate 32 0, List.Vector.replicate 32 1, List.Vector.replicate 32 2, [],
  ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace BlockVerifier

/-- **Premises and honest reading of a root header**: the fixture is a core; the premise: W16R2's header (at one
row each and one log-column) has its computed positions; honest reading: its operations carry the core's three roots
at those positions (`ops_A`, `ops_M`, `ops_H`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Core
  premises _ := (w16HdrN 1 1 1).posA = 0 ∧ (w16HdrN 1 1 1).posM = 3 ∧ (w16HdrN 1 1 1).posH = 7
  honestAccepts c := ((w16HdrN 1 1 1).ops c)[(w16HdrN 1 1 1).posA]? = some (.absorb labA c.aRoot.toList)
    ∧ ((w16HdrN 1 1 1).ops c)[(w16HdrN 1 1 1).posM]? = some (.absorb labM c.maskRoot.toList)
    ∧ ((w16HdrN 1 1 1).ops c)[(w16HdrN 1 1 1).posH]? = some (.absorb labH c.hRoot.toList)

/-- The core `core0`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨core0, ⟨rfl, rfl, rfl⟩, (w16HdrN 1 1 1).ops_A core0, (w16HdrN 1 1 1).ops_M core0, (w16HdrN 1 1 1).ops_H core0⟩

end BlockVerifier

end ZK60.Lib
