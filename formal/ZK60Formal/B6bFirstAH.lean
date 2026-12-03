/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 4, item (f) of Audit J (finding 3): **TWO
Merkle extractions for the first rung's two source roots**, one per role tag.

`B6bFirstExtract.lean`'s `firstAH_extract_fail` passed ONE `MerkleEnc` for both roots `[rA, rH]`. In the code the two
commitments are keyed by different role tags and have different column lengths: A is `"source-a"`, `a.rows` lanes
(36 at the /2 block), H is `"source-h"`, `h.rows + 2` lanes (42: H's rows and U's two lanes); `native.rs:146-171`
(`Role::tag`), `:278-285` (`physical_rows`), `:542-562` (`authenticate`), `:1520-1534` (the old columns, A's against
A's root under A's tag, H's against H's root under H's tag); `B6bTowerExec.lean`'s `authenticate` and `Shp.lanes`,
`B6bFirstExec.lean`'s `oldCols`. J's source has one root and its own tag (`"source-joint-classifier-boundary"`,
`rows + 2` lanes; `joint.rs:168-192`).

**What is proved.**
* `EvFirstAH`, **`firstAH_extract_fail2`**: for ANY two Merkle encodings `MA`, `MH` on one oracle (any column types,
  no separation between them assumed), the event "an opening verifies against A's root under `MA` (or H's under `MH`),
  all its queries were asked, and it is not the column extracted from the prover's log cut at that root's first
  absorption" has probability at most `2·(collBound T + (2T² + 2T)/|D|)`: two calls of `extract_fail_run`, one root
  each. Nothing about the two tags is assumed: the union bound does not need domain separation between them.
* `firstA_opened_eq_extracted`, `firstH_opened_eq_extracted`: outside that event, every such opening IS the extracted
  column.
* **`authenticate_opensV`**: a column the executable `authenticate` accepts, with the role's tag `tags s.role`, is
  `Opens` of `merkleEncV (tags s.role)` at depth `codeLog` (`opensV_of_exec`), its length the role's lanes.
* **`firstAH_code_extract_fail`**, **`firstA_auth_eq_extracted`**, **`firstH_auth_eq_extracted`**: the code's
  instance, `MA = merkleEncV (tags .a)`, `MH = merkleEncV (tags .h)` on `QB L`: the failure bound, and outside it every
  A column (H column) the executable check accepts against A's (H's) root under A's (H's) tag is the extracted one.
* `firstJ_extract_fail`, `firstJ_auth_eq_extracted`: J's source root, one extraction under `tags .joint`.

**Not here.** The extracted columns assembled into the bind's table `V` and U's row `u` (item (c)), and the tie of the
extracted table to `xtE`'s planes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstExtract
import ZK60Formal.B6bFirstExec
import ZK60Formal.ExtractInstW16

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Sound
open ZK60.Exec
open scoped ENNReal

/-! ## Two encodings, two roots -/

section Two

variable {Q D SA SH CA CH : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D] [DecidableEq D]

/-- **The first rung's extraction failure, one encoding per root**: an opening against A's root under `MA`, or against
H's root under `MH`, all of whose queries the run asked, that is not the extracted column. -/
def EvFirstAH (MA : MerkleEnc Q D SA CA) (MH : MerkleEnc Q D SH CH) (absOf : Q → Option D) {α β : Type}
    (A : OC Q D α) (rA rH : α → D) (V : α → OC Q D β) (H : Q → D) : Prop :=
  (∃ (h j : ℕ) (o : MerkleOpening D SA CA), MA.Opens H h (rA (A.run H)) j o
      ∧ (∀ v ∈ MA.openQs H j o, v ∈ OC.queries H (A.bind V))
      ∧ MA.extractCol (cutAt absOf (rA (A.run H)) (A.runLog H).2) h j (rA (A.run H)) ≠ some o.col)
    ∨ (∃ (h j : ℕ) (o : MerkleOpening D SH CH), MH.Opens H h (rH (A.run H)) j o
      ∧ (∀ v ∈ MH.openQs H j o, v ∈ OC.queries H (A.bind V))
      ∧ MH.extractCol (cutAt absOf (rH (A.run H)) (A.runLog H).2) h j (rH (A.run H)) ≠ some o.col)

/-- One root's extraction failure (`extract_fail_run` with the one root). -/
theorem first_one_extract_fail (M : MerkleEnc Q D SA CA) (absOf : Q → Option D) {α β : Type} (A : OC Q D α)
    (r : α → D) (V : α → OC Q D β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (fun H => ∃ (h j : ℕ) (o : MerkleOpening D SA CA), M.Opens H h (r (A.run H)) j o
        ∧ (∀ v ∈ M.openQs H j o, v ∈ OC.queries H (A.bind V))
        ∧ M.extractCol (cutAt absOf (r (A.run H)) (A.runLog H).2) h j (r (A.run H)) ≠ some o.col)
      ≤ collBound T D + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card D := by
  refine le_trans ?_ (extract_fail_run M absOf A (fun a => [r a]) 1 (fun _ => by simp) V T hCm)
  unfold prH
  refine MeasureTheory.measure_mono (fun H hH => ?_)
  obtain ⟨h, j, o, h1, h2, h3⟩ := hH
  exact ⟨r (A.run H), List.mem_singleton_self _, h, j, o, h1, h2, h3⟩

/-- **Two extractions, one per root and encoding**: at most `2·(collBound T + (2T² + 2T)/|D|)`. -/
theorem firstAH_extract_fail2 (MA : MerkleEnc Q D SA CA) (MH : MerkleEnc Q D SH CH) (absOf : Q → Option D)
    {α β : Type} (A : OC Q D α) (rA rH : α → D) (V : α → OC Q D β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (EvFirstAH MA MH absOf A rA rH V)
      ≤ 2 * (collBound T D + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card D) := by
  rw [two_mul]
  have hu : prH (EvFirstAH MA MH absOf A rA rH V)
      ≤ prH (fun H => ∃ (h j : ℕ) (o : MerkleOpening D SA CA), MA.Opens H h (rA (A.run H)) j o
          ∧ (∀ v ∈ MA.openQs H j o, v ∈ OC.queries H (A.bind V))
          ∧ MA.extractCol (cutAt absOf (rA (A.run H)) (A.runLog H).2) h j (rA (A.run H)) ≠ some o.col)
        + prH (fun H => ∃ (h j : ℕ) (o : MerkleOpening D SH CH), MH.Opens H h (rH (A.run H)) j o
          ∧ (∀ v ∈ MH.openQs H j o, v ∈ OC.queries H (A.bind V))
          ∧ MH.extractCol (cutAt absOf (rH (A.run H)) (A.runLog H).2) h j (rH (A.run H)) ≠ some o.col) := by
    unfold prH EvFirstAH
    exact MeasureTheory.measure_union_le _ _
  exact hu.trans (add_le_add (first_one_extract_fail MA absOf A rA V T hCm)
    (first_one_extract_fail MH absOf A rH V T hCm))

/-- Outside the event, an opening against A's root is the extracted column. -/
theorem firstA_opened_eq_extracted (MA : MerkleEnc Q D SA CA) (MH : MerkleEnc Q D SH CH) (absOf : Q → Option D)
    {α β : Type} (A : OC Q D α) (rA rH : α → D) (V : α → OC Q D β) (H : Q → D)
    (hX : ¬ EvFirstAH MA MH absOf A rA rH V H) {h j : ℕ} {o : MerkleOpening D SA CA}
    (hop : MA.Opens H h (rA (A.run H)) j o) (hq : ∀ v ∈ MA.openQs H j o, v ∈ OC.queries H (A.bind V)) :
    MA.extractCol (cutAt absOf (rA (A.run H)) (A.runLog H).2) h j (rA (A.run H)) = some o.col := by
  by_contra hne
  exact hX (Or.inl ⟨h, j, o, hop, hq, hne⟩)

/-- Outside the event, an opening against H's root is the extracted column. -/
theorem firstH_opened_eq_extracted (MA : MerkleEnc Q D SA CA) (MH : MerkleEnc Q D SH CH) (absOf : Q → Option D)
    {α β : Type} (A : OC Q D α) (rA rH : α → D) (V : α → OC Q D β) (H : Q → D)
    (hX : ¬ EvFirstAH MA MH absOf A rA rH V H) {h j : ℕ} {o : MerkleOpening D SH CH}
    (hop : MH.Opens H h (rH (A.run H)) j o) (hq : ∀ v ∈ MH.openQs H j o, v ∈ OC.queries H (A.bind V)) :
    MH.extractCol (cutAt absOf (rH (A.run H)) (A.runLog H).2) h j (rH (A.run H)) = some o.col := by
  by_contra hne
  exact hX (Or.inr ⟨h, j, o, hop, hq, hne⟩)

end Two

/-! ## The code's instance: the role tags and `authenticate` -/

section Code

open ZK60.Exec.Link
open ZK60.B6b.TowerExec

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **A column the executable check accepts is `Opens`** of the role's encoding (`authenticate`, `native.rs:542-562`):
depth `codeLog`, the role's lanes. -/
theorem authenticate_opensV (G : QB L → Dig) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s root pos c = true) :
    ∃ hc : 8 * c.words.length ≤ L,
      (merkleEncV (tags s.role) L h64).Opens G s.codeLog root pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩ := by
  unfold authenticate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hv⟩ := h
  unfold verifyColumn at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hpl, -⟩, hvp⟩ := hv
  have hc : 8 * c.words.length ≤ L := by rw [hlen]; exact hL
  exact ⟨hc, opensV_of_exec (tags s.role) L h64 G s.codeLog root pos c.words hc c.salt c.path hpl hvp⟩

variable {α β : Type}

/-- **The code's two extractions** (`MA` under A's tag, `MH` under H's): at most
`2·(collBound T + (2T² + 2T)/|Dig|)`. -/
theorem firstAH_code_extract_fail (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rA rH : α → Dig)
    (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64) absOf A rA rH V)
      ≤ 2 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig) :=
  firstAH_extract_fail2 _ _ absOf A rA rH V T hCm

/-- **Outside the code's failure event, an A column the executable check accepts against A's root under A's tag is
the extracted one.** -/
theorem firstA_auth_eq_extracted (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rA rH : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64) absOf A rA rH V G)
    (s : Shp) (hs : s.role = .a) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rA (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L, ∀ v ∈ (merkleEncV (tags .a) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      (merkleEncV (tags .a) L h64).extractCol (cutAt absOf (rA (A.run G)) (A.runLog G).2) s.codeLog pos
        (rA (A.run G)) = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, hop⟩ := authenticate_opensV tags L h64 G s _ pos c hL h
  rw [hs] at hop
  exact ⟨hc, firstA_opened_eq_extracted _ _ absOf A rA rH V G hX hop (hq hc)⟩

/-- **Outside the code's failure event, an H column the executable check accepts against H's root under H's tag is
the extracted one.** -/
theorem firstH_auth_eq_extracted (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rA rH : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ EvFirstAH (merkleEncV (tags .a) L h64) (merkleEncV (tags .h) L h64) absOf A rA rH V G)
    (s : Shp) (hs : s.role = .h) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rH (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L, ∀ v ∈ (merkleEncV (tags .h) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
      v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      (merkleEncV (tags .h) L h64).extractCol (cutAt absOf (rH (A.run G)) (A.runLog G).2) s.codeLog pos
        (rH (A.run G)) = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, hop⟩ := authenticate_opensV tags L h64 G s _ pos c hL h
  rw [hs] at hop
  exact ⟨hc, firstH_opened_eq_extracted _ _ absOf A rA rH V G hX hop (hq hc)⟩

/-- **J's source root, one extraction under J's tag** (`tags .joint`). -/
theorem firstJ_extract_fail (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rJ : α → Dig)
    (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (fun G => ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .joint) L h64).Opens G h
          (rJ (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .joint) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .joint) L h64).extractCol (cutAt absOf (rJ (A.run G)) (A.runLog G).2) h j (rJ (A.run G))
          ≠ some o.col)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card Dig :=
  first_one_extract_fail _ absOf A rJ V T hCm

/-- **Outside J's failure event, a column the executable check accepts against J's root under J's tag is the
extracted one.** -/
theorem firstJ_auth_eq_extracted (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rJ : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .joint) L h64).Opens G h
          (rJ (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .joint) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .joint) L h64).extractCol (cutAt absOf (rJ (A.run G)) (A.runLog G).2) h j (rJ (A.run G))
          ≠ some o.col)
    (s : Shp) (hs : s.role = .joint) (pos : ℕ) (c : Col) (hL : 8 * s.lanes ≤ L)
    (h : authenticate (liftH G) tags s (rJ (A.run G)) pos c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .joint) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    ∃ hc : 8 * c.words.length ≤ L,
      (merkleEncV (tags .joint) L h64).extractCol (cutAt absOf (rJ (A.run G)) (A.runLog G).2) s.codeLog pos
        (rJ (A.run G)) = some ⟨c.words, hc⟩ := by
  obtain ⟨hc, hop⟩ := authenticate_opensV tags L h64 G s _ pos c hL h
  rw [hs] at hop
  by_contra hne
  exact hX ⟨s.codeLog, pos, _, hop, hq hc, fun h' => hne ⟨hc, h'⟩⟩

end Code

end ZK60.J.Blk
