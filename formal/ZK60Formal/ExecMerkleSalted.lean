/-
Single-query salted-column Merkle verification, model equivalence, and binding (profile J v2).

In the two-step rule (`ExecMerkle.lean`), a column leaf takes two hash queries:
  `d = H(tag.col; colBytes col)` then `leaf = H(tag.leaf; d ‖ salt)`.
In the single-query salted-column rule (`saltedColLeaf`), the salt precedes the column bytes in one keyed hash query:
  `leaf = H(tag.leaf; salt ‖ colBytes col)`.
Inner node hashing (`hashPair`) and path climbing (`foldPath` / `verifyPath`) are unchanged.

What is proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `saltColBytes_length` and `saltColBytes_length_ne_47`: the leaf payload has `32 + 8 * col.length` bytes
  (never `47`, separating it by length from 47-byte transcript squeezes).
* `splitSaltCol_append`, `saltedColLeafQ_inj`, `saltedColLeaf_binding_of_inj`, `saltedColLeaf_binding_local`,
  and `saltedColLeaf_collision`: the encoding `(salt, col) ↦ salt ‖ colBytes col` is injective via an explicit decoder,
  so under a collision-free hash function two equal leaves have equal salts and equal columns (and equal column bytes).
* `SaltedMerkleEnc`: one-query Merkle encoding model (`leafQ : S → Col → Q`, `nodeQ : D → D → Q`), with `Opens`,
  `openOC` (`h + 1` queries), `opens_collision`, and random-oracle binding (`merkle_binding` and `merkle_binding_pair`,
  probability at most `collBound (q + 2 * (h + 1)) D`).
* `saltedMerkleEnc`, `foldPath_eq_climbSalted`, `verifyColumnSalted_iff`, `saltedMerkleEncB`, `opensSaltedB_iff`,
  `exec_merkle_binding_salted`, and `exec_merkle_binding_salted_pair`: exact equivalence between the executable
  single-query column verifier `verifyColumnSalted` and `SaltedMerkleEnc.Opens`, yielding ROM binding for the
  executable verifier over `QB L` (`L ≥ 64` and `L ≥ 32 + 8 * rows`).
-/
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Set.Finite.List
import ZK60Formal.ExecMerkle
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Exec

open scoped ENNReal
open ZK60.Sound

section VerifySalted

variable (H : HIn → Dig) (tag : MTag)

/-- **Single-query salted column leaf**: `H(tag.leaf; salt ‖ colBytes col)` (salt first, 32 bytes, followed by each
canonical little-endian `Fp` word in order). -/
def saltedColLeaf (s : Dig) (col : List Fp) : Dig :=
  H ⟨tag.leaf, s.toList ++ colBytes col⟩

/-- **Executable single-query column verifier**: checks path length (`depth`), column length (`rows`), and Merkle path
from `saltedColLeaf H tag salt col` to `root`. -/
def verifyColumnSalted (depth rows : ℕ) (root : Dig) (j : ℕ) (col : List Fp) (salt : Dig) (path : List Dig) : Bool :=
  decide (path.length = depth) && decide (col.length = rows)
    && verifyPath H tag root j (saltedColLeaf H tag salt col) path

end VerifySalted

/-! ## Payload length, decoder, and leaf binding -/

theorem saltColBytes_length (s : Dig) (col : List Fp) :
    (s.toList ++ colBytes col).length = 32 + 8 * col.length := by
  simp [colBytes_length]

theorem saltColBytes_length_ne_47 (s : Dig) (col : List Fp) :
    (s.toList ++ colBytes col).length ≠ 47 := by
  rw [saltColBytes_length]
  omega

/-- Decode `salt[32] ‖ colBytes col` into `(salt, col)`. -/
def splitSaltCol (l : List UInt8) : Option (Dig × List Fp) :=
  if h : 32 ≤ l.length then
    some (⟨l.take 32, by simp [h]⟩, decCol (l.drop 32))
  else none

theorem splitSaltCol_append (s : Dig) (col : List Fp) :
    splitSaltCol (s.toList ++ colBytes col) = some (s, col) := by
  obtain ⟨s, hs⟩ := s
  show splitSaltCol (s ++ colBytes col) = some (⟨s, hs⟩, col)
  have hl : 32 ≤ (s ++ colBytes col).length := by rw [List.length_append, hs]; omega
  unfold splitSaltCol
  simp only [hl, ↓reduceDIte, Option.some.injEq]
  exact Prod.ext (Subtype.ext (List.take_left' hs)) (by rw [List.drop_left' hs, decCol_colBytes])

/-- The single-query leaf input `(tag.leaf, salt ‖ colBytes col)` determines both `salt` and `col`. -/
theorem saltedColLeafQ_inj (tag : MTag) {s₁ s₂ : Dig} {c₁ c₂ : List Fp}
    (h : (⟨tag.leaf, s₁.toList ++ colBytes c₁⟩ : HIn) = ⟨tag.leaf, s₂.toList ++ colBytes c₂⟩) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  have hm : s₁.toList ++ colBytes c₁ = s₂.toList ++ colBytes c₂ := congrArg HIn.msg h
  have hd := congrArg splitSaltCol hm
  rw [splitSaltCol_append, splitSaltCol_append] at hd
  simpa only [Option.some.injEq, Prod.mk.injEq] using hd

/-- **Leaf binding (local collision-freeness)**: if `H` does not collide on the two leaf inputs, equal v2 leaves imply
equal salts, equal columns, and equal column bytes. -/
theorem saltedColLeaf_binding_local (H : HIn → Dig) (tag : MTag) {s₁ s₂ : Dig} {c₁ c₂ : List Fp}
    (hnocoll : H ⟨tag.leaf, s₁.toList ++ colBytes c₁⟩ = H ⟨tag.leaf, s₂.toList ++ colBytes c₂⟩ →
      (⟨tag.leaf, s₁.toList ++ colBytes c₁⟩ : HIn) = ⟨tag.leaf, s₂.toList ++ colBytes c₂⟩)
    (heq : saltedColLeaf H tag s₁ c₁ = saltedColLeaf H tag s₂ c₂) :
    s₁ = s₂ ∧ c₁ = c₂ ∧ colBytes c₁ = colBytes c₂ := by
  have ⟨hs, hc⟩ := saltedColLeafQ_inj tag (hnocoll heq)
  exact ⟨hs, hc, congrArg colBytes hc⟩

/-- **Leaf binding (collision-free oracle)**: if `H` has no collisions (`Function.Injective H`), two equal v2 leaves
have equal salts, equal columns, and equal column bytes. -/
theorem saltedColLeaf_binding_of_inj (H : HIn → Dig) (tag : MTag) (hinj : Function.Injective H)
    {s₁ s₂ : Dig} {c₁ c₂ : List Fp}
    (heq : saltedColLeaf H tag s₁ c₁ = saltedColLeaf H tag s₂ c₂) :
    s₁ = s₂ ∧ c₁ = c₂ ∧ colBytes c₁ = colBytes c₂ :=
  saltedColLeaf_binding_local H tag (fun h => hinj h) heq

/-- **Deterministic leaf collision**: equal v2 leaves with differing salts or columns exhibit an explicit collision of
`H` at the two leaf inputs. -/
theorem saltedColLeaf_collision (H : HIn → Dig) (tag : MTag) {s₁ s₂ : Dig} {c₁ c₂ : List Fp}
    (hne : s₁ ≠ s₂ ∨ c₁ ≠ c₂)
    (heq : saltedColLeaf H tag s₁ c₁ = saltedColLeaf H tag s₂ c₂) :
    let q₁ : HIn := ⟨tag.leaf, s₁.toList ++ colBytes c₁⟩
    let q₂ : HIn := ⟨tag.leaf, s₂.toList ++ colBytes c₂⟩
    q₁ ≠ q₂ ∧ H q₁ = H q₂ := by
  refine ⟨fun hq => ?_, heq⟩
  have ⟨hs, hc⟩ := saltedColLeafQ_inj tag hq
  rcases hne with h | h
  · exact h hs
  · exact h hc

/-! ## Single-query salted Merkle model and ROM binding -/

/-- A single-query salted Merkle encoding: one leaf input map `leafQ s c` (salt and column together) and one inner-node
input map `nodeQ l r`, each injective via an explicit left-inverse decoder. -/
structure SaltedMerkleEnc (Q D S Col : Type) where
  leafQ : S → Col → Q
  nodeQ : D → D → Q
  leafDec : Q → Option (S × Col)
  nodeDec : Q → Option (D × D)
  leafDec_leafQ : ∀ s c, leafDec (leafQ s c) = some (s, c)
  nodeDec_nodeQ : ∀ l r, nodeDec (nodeQ l r) = some (l, r)

namespace SaltedMerkleEnc

variable {Q D S Col : Type} (M : SaltedMerkleEnc Q D S Col)

theorem leafQ_inj {s s' : S} {c c' : Col} (h : M.leafQ s c = M.leafQ s' c') : s = s' ∧ c = c' := by
  have h1 := M.leafDec_leafQ s c
  rw [h, M.leafDec_leafQ s' c'] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem nodeQ_inj {l r l' r' : D} (h : M.nodeQ l r = M.nodeQ l' r') : l = l' ∧ r = r' := by
  have h1 := M.nodeDec_nodeQ l r
  rw [h, M.nodeDec_nodeQ l' r'] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

def stepQ (j : ℕ) (cur sib : D) : Q := if j % 2 = 0 then M.nodeQ cur sib else M.nodeQ sib cur

theorem stepQ_inj {j : ℕ} {cur sib cur' sib' : D} (h : M.stepQ j cur sib = M.stepQ j cur' sib') :
    cur = cur' ∧ sib = sib' := by
  unfold stepQ at h
  split_ifs at h with hj
  · exact M.nodeQ_inj h
  · exact ⟨(M.nodeQ_inj h).2, (M.nodeQ_inj h).1⟩

def climb (H : Q → D) : ℕ → D → List D → D
  | _, cur, [] => cur
  | j, cur, sib :: rest => climb H (j / 2) (H (M.stepQ j cur sib)) rest

def climbQs (H : Q → D) : ℕ → D → List D → List Q
  | _, _, [] => []
  | j, cur, sib :: rest => M.stepQ j cur sib :: climbQs H (j / 2) (H (M.stepQ j cur sib)) rest

/-- Single-query salted leaf digest: `H(leafQ salt col)`. -/
def leafDigest (H : Q → D) (s : S) (c : Col) : D := H (M.leafQ s c)

/-- An opening verifies at position `j` against `root` at tree depth `h`. -/
def Opens (H : Q → D) (h : ℕ) (root : D) (j : ℕ) (o : MerkleOpening D S Col) : Prop :=
  o.path.length = h ∧ M.climb H j (M.leafDigest H o.salt o.col) o.path = root

/-- The verifier's `h + 1` queries for one single-query opening: the leaf query, then the node climb. -/
def openQs (H : Q → D) (j : ℕ) (o : MerkleOpening D S Col) : List Q :=
  M.leafQ o.salt o.col :: M.climbQs H j (M.leafDigest H o.salt o.col) o.path

def climbOC : ℕ → D → List D → OC Q D D
  | _, cur, [] => .ret cur
  | j, cur, sib :: rest => .ask (M.stepQ j cur sib) (fun nxt => climbOC (j / 2) nxt rest)

def openOC (j : ℕ) (o : MerkleOpening D S Col) : OC Q D D :=
  .ask (M.leafQ o.salt o.col) (fun ℓ => M.climbOC j ℓ o.path)

theorem climbOC_run (H : Q → D) (j : ℕ) (cur : D) (p : List D) :
    (M.climbOC j cur p).run H = M.climb H j cur p := by
  induction p generalizing j cur with
  | nil => rfl
  | cons sib rest ih => exact ih (j / 2) (H (M.stepQ j cur sib))

theorem climbOC_queries (H : Q → D) (j : ℕ) (cur : D) (p : List D) :
    OC.queries H (M.climbOC j cur p) = M.climbQs H j cur p := by
  induction p generalizing j cur with
  | nil => simp [climbOC, climbQs, OC.queries, OC.runLog]
  | cons sib rest ih => rw [climbOC, climbQs, OC.queries_ask, ih]

theorem climbOC_bounded (j : ℕ) (cur : D) (p : List D) : (M.climbOC j cur p).Bounded p.length := by
  induction p generalizing j cur with
  | nil => simp [climbOC, OC.Bounded]
  | cons sib rest ih =>
    simp only [climbOC, List.length_cons, OC.Bounded]
    exact fun nxt => ih (j / 2) nxt

theorem openOC_run (H : Q → D) (j : ℕ) (o : MerkleOpening D S Col) :
    (M.openOC j o).run H = M.climb H j (M.leafDigest H o.salt o.col) o.path := by
  simp only [openOC, OC.run, leafDigest]
  exact M.climbOC_run H _ _ _

theorem openOC_queries (H : Q → D) (j : ℕ) (o : MerkleOpening D S Col) :
    OC.queries H (M.openOC j o) = M.openQs H j o := by
  rw [openOC, OC.queries_ask, M.climbOC_queries]
  rfl

/-- One single-query opening costs `h + 1` queries for a path of `h` entries. -/
theorem openOC_bounded (j : ℕ) (o : MerkleOpening D S Col) : (M.openOC j o).Bounded (o.path.length + 1) := by
  show OC.Bounded (OC.ask _ _) (o.path.length + 1)
  intro ℓ
  exact M.climbOC_bounded j ℓ o.path

def checkOC (h j : ℕ) (o : MerkleOpening D S Col) : OC Q D Unit :=
  if o.path.length = h then (M.openOC j o).bind (fun _ => .ret ()) else .ret ()

theorem checkOC_bounded (h j : ℕ) (o : MerkleOpening D S Col) : (M.checkOC h j o).Bounded (h + 1) := by
  unfold checkOC
  split_ifs with hl
  · have hb := (M.openOC_bounded j o).bind
      (fun _ => (show (OC.ret () : OC Q D Unit).Bounded 0 from trivial))
    rw [hl] at hb
    simpa using hb
  · exact trivial

theorem checkOC_queries (H : Q → D) {h j : ℕ} {o : MerkleOpening D S Col} (hl : o.path.length = h) :
    OC.queries H (M.checkOC h j o) = M.openQs H j o := by
  unfold checkOC
  rw [ite_eq_left hl, OC.queries_bind, M.openOC_queries]
  simp [OC.queries, OC.runLog]

theorem climb_collision (H : Q → D) (p₁ : List D) :
    ∀ (p₂ : List D) (j : ℕ) (x₁ x₂ : D), p₁.length = p₂.length → x₁ ≠ x₂ →
      M.climb H j x₁ p₁ = M.climb H j x₂ p₂ →
      ∃ a ∈ M.climbQs H j x₁ p₁, ∃ b ∈ M.climbQs H j x₂ p₂, a ≠ b ∧ H a = H b := by
  induction p₁ with
  | nil =>
    intro p₂ j x₁ x₂ hl hx h
    cases p₂ with
    | nil => exact absurd (by simpa [climb] using h) hx
    | cons _ _ => simp at hl
  | cons s₁ r₁ ih =>
    intro p₂ j x₁ x₂ hl hx h
    cases p₂ with
    | nil => simp at hl
    | cons s₂ r₂ =>
      by_cases hH : H (M.stepQ j x₁ s₁) = H (M.stepQ j x₂ s₂)
      · exact ⟨M.stepQ j x₁ s₁, List.mem_cons_self, M.stepQ j x₂ s₂, List.mem_cons_self,
          fun he => hx (M.stepQ_inj he).1, hH⟩
      · obtain ⟨a, ha, b, hb, hab, hHab⟩ := ih r₂ (j / 2) _ _ (by simpa using hl) hH h
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, hHab⟩

/-- **Two single-query openings of one root with differing `(salt, col)` collide deterministically** among the
verifier's `2(h + 1)` queries. -/
theorem opens_collision_pair (H : Q → D) {h : ℕ} {root : D} {j : ℕ} {o₁ o₂ : MerkleOpening D S Col}
    (hne : o₁.salt ≠ o₂.salt ∨ o₁.col ≠ o₂.col)
    (h₁ : M.Opens H h root j o₁) (h₂ : M.Opens H h root j o₂) :
    ∃ a ∈ M.openQs H j o₁, ∃ b ∈ M.openQs H j o₂, a ≠ b ∧ H a = H b := by
  by_cases hℓ : M.leafDigest H o₁.salt o₁.col = M.leafDigest H o₂.salt o₂.col
  · refine ⟨M.leafQ o₁.salt o₁.col, by simp [openQs], M.leafQ o₂.salt o₂.col, by simp [openQs], ?_, hℓ⟩
    intro hq
    have ⟨hs, hc⟩ := M.leafQ_inj hq
    rcases hne with hne | hne
    · exact hne hs
    · exact hne hc
  · obtain ⟨a, ha, b, hb, hab, hH⟩ :=
      M.climb_collision H o₁.path o₂.path j _ _ (h₁.1.trans h₂.1.symm) hℓ (h₁.2.trans h₂.2.symm)
    exact ⟨a, by simp [openQs, ha], b, by simp [openQs, hb], hab, hH⟩

theorem opens_collision (H : Q → D) {h : ℕ} {root : D} {j : ℕ} {o₁ o₂ : MerkleOpening D S Col}
    (hc : o₁.col ≠ o₂.col) (h₁ : M.Opens H h root j o₁) (h₂ : M.Opens H h root j o₂) :
    ∃ a ∈ M.openQs H j o₁, ∃ b ∈ M.openQs H j o₂, a ≠ b ∧ H a = H b :=
  M.opens_collision_pair H (Or.inr hc) h₁ h₂

variable [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **Random-oracle binding on `(salt, col)`** for the single-query Merkle encoding: probability at most
`collBound (q + 2 * (h + 1)) D`. -/
theorem merkle_binding_pair (h q : ℕ) (A : OC Q D (D × ℕ × MerkleOpening D S Col × MerkleOpening D S Col))
    (hA : A.Bounded q) :
    prH (fun H => ((A.run H).2.2.1.salt ≠ (A.run H).2.2.2.salt ∨ (A.run H).2.2.1.col ≠ (A.run H).2.2.2.col)
        ∧ M.Opens H h (A.run H).1 (A.run H).2.1 (A.run H).2.2.1
        ∧ M.Opens H h (A.run H).1 (A.run H).2.1 (A.run H).2.2.2)
      ≤ collBound (q + 2 * (h + 1)) D := by
  classical
  let B : OC Q D (D × ℕ × MerkleOpening D S Col × MerkleOpening D S Col) :=
    A.bind (fun o => (M.checkOC h o.2.1 o.2.2.1).bind
      (fun _ => (M.checkOC h o.2.1 o.2.2.2).bind (fun _ => .ret o)))
  have hB : B.Bounded (q + 2 * (h + 1)) := by
    have hb := hA.bind (fun o => (M.checkOC_bounded h o.2.1 o.2.2.1).bind
      (fun _ => (M.checkOC_bounded h o.2.1 o.2.2.2).bind
        (fun _ => (show (OC.ret o : OC Q D _).Bounded 0 from trivial))))
    exact hb.mono (by omega)
  refine le_trans (MeasureTheory.measure_mono ?_) (collision_prob_le B _ hB)
  rintro H ⟨hne, h₁, h₂⟩
  obtain ⟨a, ha, b, hb, hab, hH⟩ := M.opens_collision_pair H hne h₁ h₂
  have hq : OC.queries H B = OC.queries H A
      ++ (M.openQs H (A.run H).2.1 (A.run H).2.2.1 ++ (M.openQs H (A.run H).2.1 (A.run H).2.2.2 ++ [])) := by
    simp only [B, OC.queries_bind, M.checkOC_queries H h₁.1, M.checkOC_queries H h₂.1]
    simp [OC.queries, OC.runLog]
  refine ⟨a, ?_, b, ?_, hab, hH⟩
  · rw [hq]; simp [ha]
  · rw [hq]; simp [hb]

/-- **Random-oracle binding on differing columns** for the single-query Merkle encoding. -/
theorem merkle_binding (h q : ℕ) (A : OC Q D (D × ℕ × MerkleOpening D S Col × MerkleOpening D S Col))
    (hA : A.Bounded q) :
    prH (fun H => (A.run H).2.2.1.col ≠ (A.run H).2.2.2.col
        ∧ M.Opens H h (A.run H).1 (A.run H).2.1 (A.run H).2.2.1
        ∧ M.Opens H h (A.run H).1 (A.run H).2.1 (A.run H).2.2.2)
      ≤ collBound (q + 2 * (h + 1)) D := by
  refine le_trans (MeasureTheory.measure_mono ?_) (M.merkle_binding_pair h q A hA)
  rintro H ⟨hc, h₁, h₂⟩
  exact ⟨Or.inr hc, h₁, h₂⟩

end SaltedMerkleEnc

/-! ## Concrete single-query encodings and equality-to-model theorems -/

/-- The code's single-query commitment encodings as a `SaltedMerkleEnc`. -/
def saltedMerkleEnc (tag : MTag) : SaltedMerkleEnc HIn Dig Dig (List Fp) where
  leafQ s c := ⟨tag.leaf, s.toList ++ colBytes c⟩
  nodeQ l r := ⟨tag.node, l.toList ++ r.toList⟩
  leafDec q := splitSaltCol q.msg
  nodeDec q := splitDig q.msg
  leafDec_leafQ s c := splitSaltCol_append s c
  nodeDec_nodeQ l r := splitDig_append l r

theorem foldPath_eq_climbSalted (H : HIn → Dig) (tag : MTag) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      foldPath H tag cur idx path = (saltedMerkleEnc tag).climb H idx cur path
  | [], _, _ => rfl
  | sib :: rest, cur, idx => by
    rw [foldPath, SaltedMerkleEnc.climb, foldPath_eq_climbSalted H tag rest, Nat.shiftRight_eq_div_pow, pow_one]
    congr 1
    unfold SaltedMerkleEnc.stepQ
    by_cases h : idx % 2 = 0
    · have h' : idx &&& 1 = 0 := (and_one_eq_zero_iff idx).mpr h
      simp only [h, h', ↓reduceIte]; rfl
    · have h' : ¬ idx &&& 1 = 0 := fun h' => h ((and_one_eq_zero_iff idx).mp h')
      simp only [h, h', ↓reduceIte]; rfl

theorem climbSalted_eq_climb (H : HIn → Dig) (tag : MTag) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      (saltedMerkleEnc tag).climb H idx cur path = (merkleEnc tag).climb H idx cur path := by
  intro path cur idx
  rw [← foldPath_eq_climbSalted, foldPath_eq_climb]

/-- **The executable single-query column verifier is `SaltedMerkleEnc.Opens`**, for every hash function. -/
theorem verifyColumnSalted_iff (H : HIn → Dig) (tag : MTag) (depth rows : ℕ) (root : Dig) (j : ℕ)
    (col : List Fp) (salt : Dig) (path : List Dig) :
    verifyColumnSalted H tag depth rows root j col salt path = true
      ↔ (saltedMerkleEnc tag).Opens H depth root j ⟨col, salt, path⟩ ∧ col.length = rows := by
  unfold verifyColumnSalted verifyPath SaltedMerkleEnc.Opens
  rw [foldPath_eq_climbSalted]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- The bounded single-query encodings into `QB L`, for `L ≥ 64` and `L ≥ 32 + 8 * rows`. -/
def saltedMerkleEncB (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) :
    SaltedMerkleEnc (QB L) Dig Dig (ColR rows) where
  leafQ s c := (tag.leaf, ⟨s.toList ++ colBytes c.1, by rw [saltColBytes_length, c.2]; exact hr⟩)
  nodeQ l r := (tag.node, ⟨l.toList ++ r.toList, by rw [digPair_length]; exact h64⟩)
  leafDec q :=
    match splitSaltCol q.2.1 with
    | some (s, c) => if h : c.length = rows then some (s, ⟨c, h⟩) else none
    | none => none
  nodeDec q := splitDig q.2.1
  leafDec_leafQ s c := by
    obtain ⟨c, hc⟩ := c
    simp only [splitSaltCol_append, hc, ↓reduceDIte]
  nodeDec_nodeQ l r := splitDig_append l r

theorem climbSaltedB_eq (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) (G : QB L → Dig) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      (saltedMerkleEncB tag L rows h64 hr).climb G idx cur path
        = (saltedMerkleEnc tag).climb (liftH G) idx cur path
  | [], _, _ => rfl
  | sib :: rest, cur, idx => by
    rw [SaltedMerkleEnc.climb, SaltedMerkleEnc.climb, climbSaltedB_eq tag L rows h64 hr G rest]
    congr 1
    unfold SaltedMerkleEnc.stepQ
    split_ifs
    · exact (liftH_eq G _ _ _).symm
    · exact (liftH_eq G _ _ _).symm

/-- On columns of `rows` entries, the bounded encoding's `Opens` is `verifyColumnSalted` under `liftH G`. -/
theorem opensSaltedB_iff (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L) (G : QB L → Dig)
    (depth : ℕ) (root : Dig) (j : ℕ) (o : MerkleOpening Dig Dig (ColR rows)) :
    (saltedMerkleEncB tag L rows h64 hr).Opens G depth root j o
      ↔ verifyColumnSalted (liftH G) tag depth rows root j o.col.1 o.salt o.path = true := by
  rw [verifyColumnSalted_iff]
  unfold SaltedMerkleEnc.Opens SaltedMerkleEnc.leafDigest
  rw [climbSaltedB_eq]
  have hleaf : G ((saltedMerkleEncB tag L rows h64 hr).leafQ o.salt o.col)
      = (liftH G) ((saltedMerkleEnc tag).leafQ o.salt o.col.1) := by
    exact (liftH_eq G tag.leaf (o.salt.toList ++ colBytes o.col.1)
      (by rw [saltColBytes_length, o.col.2]; exact hr)).symm
  rw [hleaf]
  exact ⟨fun h => ⟨h, o.col.2⟩, fun h => h.1⟩

/-- **ROM binding on `(salt, col)` for `verifyColumnSalted`**: probability at most `collBound (q + 2 * (h + 1)) Dig`. -/
theorem exec_merkle_binding_salted_pair (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L)
    (h q : ℕ)
    (A : OC (QB L) Dig (Dig × ℕ × MerkleOpening Dig Dig (ColR rows) × MerkleOpening Dig Dig (ColR rows)))
    (hA : A.Bounded q) :
    prH (fun G : QB L → Dig =>
        ((A.run G).2.2.1.salt ≠ (A.run G).2.2.2.salt ∨ (A.run G).2.2.1.col ≠ (A.run G).2.2.2.col)
        ∧ verifyColumnSalted (liftH G) tag h rows (A.run G).1 (A.run G).2.1 (A.run G).2.2.1.col.1
            (A.run G).2.2.1.salt (A.run G).2.2.1.path = true
        ∧ verifyColumnSalted (liftH G) tag h rows (A.run G).1 (A.run G).2.1 (A.run G).2.2.2.col.1
            (A.run G).2.2.2.salt (A.run G).2.2.2.path = true)
      ≤ collBound (q + 2 * (h + 1)) Dig := by
  classical
  refine le_trans (MeasureTheory.measure_mono ?_)
    ((saltedMerkleEncB tag L rows h64 hr).merkle_binding_pair h q A hA)
  rintro G ⟨hne, h1, h2⟩
  exact ⟨hne, (opensSaltedB_iff tag L rows h64 hr G h _ _ _).mpr h1,
    (opensSaltedB_iff tag L rows h64 hr G h _ _ _).mpr h2⟩

/-- **ROM binding on differing columns for `verifyColumnSalted`**: twin of `exec_merkle_binding`. -/
theorem exec_merkle_binding_salted (tag : MTag) (L rows : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * rows ≤ L)
    (h q : ℕ)
    (A : OC (QB L) Dig (Dig × ℕ × MerkleOpening Dig Dig (ColR rows) × MerkleOpening Dig Dig (ColR rows)))
    (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => (A.run G).2.2.1.col ≠ (A.run G).2.2.2.col
        ∧ verifyColumnSalted (liftH G) tag h rows (A.run G).1 (A.run G).2.1 (A.run G).2.2.1.col.1
            (A.run G).2.2.1.salt (A.run G).2.2.1.path = true
        ∧ verifyColumnSalted (liftH G) tag h rows (A.run G).1 (A.run G).2.1 (A.run G).2.2.2.col.1
            (A.run G).2.2.2.salt (A.run G).2.2.2.path = true)
      ≤ collBound (q + 2 * (h + 1)) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_) (exec_merkle_binding_salted_pair tag L rows h64 hr h q A hA)
  rintro G ⟨hc, h1, h2⟩
  exact ⟨Or.inr hc, h1, h2⟩

/-! ## Non-vacuity and negative controls -/

namespace Salted

private def digOfByte (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩

private def fxHash (q : HIn) : Dig :=
  let k : UInt8 := match q.key with | some d => d.toList.headD 0 | none => 0
  digOfByte (k * 3 + q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31 + UInt8.ofNat q.msg.length * 13)

private def fxTag : MTag := ⟨some (digOfByte 1), some (digOfByte 2), some (digOfByte 3)⟩

private def fxCol0 : List Fp := [Fp.new 3, Fp.new 5]
private def fxCol1 : List Fp := [Fp.new 11, Fp.new 13]
private def fxSalt0 : Dig := digOfByte 17
private def fxSalt1 : Dig := digOfByte 29
private def fxLeaf0 : Dig := saltedColLeaf fxHash fxTag fxSalt0 fxCol0
private def fxLeaf1 : Dig := saltedColLeaf fxHash fxTag fxSalt1 fxCol1
private def fxRoot : Dig := hashPair fxHash fxTag fxLeaf0 fxLeaf1

/-- Honest fixture verifies, while tampering the salt, word, or switching to v1 two-step leaf is refused. -/
theorem salted_fixture_checks :
    verifyColumnSalted fxHash fxTag 1 2 fxRoot 0 fxCol0 fxSalt0 [fxLeaf1] = true ∧
    verifyColumnSalted fxHash fxTag 1 2 fxRoot 1 fxCol1 fxSalt1 [fxLeaf0] = true ∧
    verifyColumnSalted fxHash fxTag 1 2 fxRoot 0 fxCol0 fxSalt1 [fxLeaf1] = false ∧
    verifyColumnSalted fxHash fxTag 1 2 fxRoot 0 fxCol1 fxSalt0 [fxLeaf1] = false ∧
    verifyColumn fxHash fxTag 1 2 fxRoot 0 fxCol0 fxSalt0 [fxLeaf1] = false := by
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises useValidSalt := useValidSalt = true
  honestAccepts useValidSalt :=
    let s := if useValidSalt then fxSalt0 else fxSalt1
    verifyColumnSalted fxHash fxTag 1 2 fxRoot 0 fxCol0 s [fxLeaf1] = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, salted_fixture_checks.1⟩

end Salted

end ZK60.Exec
