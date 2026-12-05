/-
D102 step 7, lane J7 closure, item 2: **the layout maps `ρA`, `ρH` at J's installed instance** (the datum `AHJ4.jcCoefJ`
takes): where J's compact /2 source table places each cell of a block's A and H messages.

The slot reads a block's A (H) message through the LEGACY view (`BlockSources.legacyWord`: rows of `2^14` words; the
data rows, then the virtual constant mask rows, two per sampled pair). J commits the PACKED words
(`BlockSources.packedWords`: the data words in place, then each pair's two words, then filler) as rows of `2^20`
words (`shieldA`: 36 rows, `shieldH`: 40), and its claim map `mapShieldClaims` sends a legacy data offset `f` to the
physical word `f` and a virtual mask row `r` to the physical word `messageWords + r` (`oneSite`'s `atRe`, `atRe + 1`),
the physical word `φ` to row `φ / 2^20`, column `φ % 2^20` (`termOf`); the tower batches A's terms at row base `0`
and H's at base `A.rows` (`produceBlockTower`'s `claimBatch … [(0, claims.a), (G.a.rows, claims.h)]`).

* `jcBits`, **`jcRowIdx_bits`**: row bits, top bit first, inverse to `rowIdx` below `2^k`;
* `jcPhys` (the physical word of a legacy flat index), `jcFlat` (a legacy cell's flat index; the `Q` pad columns,
  which every claim weighs `0` (`Link.cwK`), read the cell of the same column mod `2^14`), **`jcLay g base kr Q`** (the
  layout: row bits of `base + φ / width`, column `φ % width`);
* **`jcPhys_word`**: on any source words with the packer's data length, the packed word at `jcPhys g f` IS the legacy
  word at `f` for every legacy index of the data rows and of the virtual rows of the pairs present;
* `jcPhys_lt`, `jcUsed_le_cap`: such a physical word is inside the packed capacity;
* **`jcLay_read`**: reading the packed table through `jcLay` (row `rowIdx − base`, column) is the legacy view: the
  packed word at `(rowIdx (ρ i s).1 − base)·width + (ρ i s).2` is `legacyWord g v (jcFlat g i s)`, and the row is
  below `base + g.rows`;
* **`jcLayA`/`jcLayH`, `jcInst_layA`/`jcInst_layH`**: J's installed `ρA := jcLay shieldA 0 kr Q`, `ρH := jcLay
  shieldH 36 kr Q` (A's 36 packed rows then H's 40, `kr ≥ 7`), over the legacy rows `2280 + 2·111 = 2502` and
  `2516 + 2·44 = 2604`; every cell's read-through is the legacy word.

No premise added: the source words' data and pair counts are the packer's own guards (`packSource`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcInst_rows` (36 / 40 packed rows, A's base `0`, H's `36`, together
`76 ≤ 2^7`); failure fixture `jcPhys_mask_ne`: the virtual mask row `1` is NOT at its legacy flat index (the layout is
not the identity: `jcPhys shieldA (messageWords + 2^14) = messageWords + 1 ≠ messageWords + 2^14`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
import ZK60Formal.B6bFirstTable
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4

open ZK60.Exec
open ZK60.B6b.TowerExec (rowIdx)
open ZK60.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. Row bits -/

/-- **Row bits of `r`**, top bit first (bit `k − 1 − j` at `j`). -/
def jcBits (k r : ℕ) : Fin k → Bool := fun j => r.testBit (k - 1 - j)

/-- **`rowIdx` inverts the row bits** below `2^k`. -/
theorem jcRowIdx_bits : ∀ (k r : ℕ), rowIdx k (jcBits k r) = r % 2 ^ k
  | 0, r => by rw [rowIdx, pow_zero, Nat.mod_one]
  | k + 1, r => by
    rw [rowIdx]
    have ht : Fin.tail (jcBits (k + 1) r) = jcBits k r := by
      funext j
      simp only [Fin.tail, jcBits, Fin.val_succ]
      congr 1
      omega
    have h0 : jcBits (k + 1) r 0 = r.testBit k := by
      simp [jcBits]
    rw [ht, jcRowIdx_bits k r, h0, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ k) with h | h
    · have hb : r.testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, h]
        decide
      rw [hb, h]
      simp
    · have hb : r.testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, h]
        decide
      rw [hb, h]
      simp only [ite_true, mul_one]
      omega

theorem jcRowIdx_bits_lt (k r : ℕ) (hr : r < 2 ^ k) : rowIdx k (jcBits k r) = r := by
  rw [jcRowIdx_bits, Nat.mod_eq_of_lt hr]

/-! ## 2. The physical word of a legacy index -/

/-- **J's physical word of the legacy flat index `f`**: a data word stays in place, the virtual mask row `r` (any of
its columns) is the physical word `messageWords + r` (`mapShieldClaims`'s `atRe`/`atRe + 1`). -/
def jcPhys (g : SourceLayout) (f : ℕ) : ℕ :=
  if f < g.messageWords then f else g.messageWords + (f - g.messageWords) / g.legacyWidth

/-- **The packed word at `jcPhys g f` is the legacy word at `f`**, for every index of the data rows and of the virtual
rows of the pairs present, on any source words with the packer's data length. -/
theorem jcPhys_word (g : SourceLayout) (v : SourceWords) (hLen : v.data.length = g.messageWords) (f : ℕ)
    (hf : f < g.messageWords + 2 * v.pairs.length * g.legacyWidth) :
    (packedWords v)[jcPhys g f]? = legacyWord g v f := by
  unfold jcPhys
  split_ifs with h
  · exact sourceData_same g v f hLen h
  · have hw : 0 < g.legacyWidth := Nat.two_pow_pos _
    have hdm := Nat.div_add_mod (f - g.messageWords) g.legacyWidth
    have hcol : (f - g.messageWords) % g.legacyWidth < g.legacyWidth := Nat.mod_lt _ hw
    generalize hr : (f - g.messageWords) / g.legacyWidth = r at hdm ⊢
    generalize hc : (f - g.messageWords) % g.legacyWidth = col at hdm hcol
    have hf' : f = g.messageWords + r * g.legacyWidth + col := by
      rw [Nat.mul_comm r]
      omega
    have hr2 : r < 2 * v.pairs.length := by
      by_contra hn
      have : 2 * v.pairs.length * g.legacyWidth ≤ r * g.legacyWidth := Nat.mul_le_mul_right _ (by omega)
      omega
    have hi : r / 2 < v.pairs.length := by omega
    obtain ⟨h0, h1⟩ := packedPair_at g v (r / 2) hLen hi
    rw [hf', legacyWord_atMaskRow g v r col hcol, List.getElem?_eq_getElem hi]
    rcases Nat.mod_two_eq_zero_or_one r with he | he
    · have hrr : g.messageWords + r = g.messageWords + 2 * (r / 2) := by omega
      rw [hrr, h0, he]
      rfl
    · have hrr : g.messageWords + r = g.messageWords + 2 * (r / 2) + 1 := by omega
      rw [hrr, h1, he]
      rfl

/-- The used words fit the packed capacity. -/
theorem jcUsed_le_cap (g : SourceLayout) : g.used ≤ g.capacity := by
  have hw : 0 < g.width := Nat.two_pow_pos _
  have hdm := Nat.div_add_mod (g.used + g.width - 1) g.width
  have hm := Nat.mod_lt (g.used + g.width - 1) hw
  show g.used ≤ (g.used + g.width - 1) / g.width * g.width
  rw [Nat.mul_comm]
  omega

/-- A physical word of the data rows or of the virtual rows of the `count` pairs is inside the used words. -/
theorem jcPhys_lt (g : SourceLayout) (f : ℕ) (hf : f < g.messageWords + 2 * g.count * g.legacyWidth) :
    jcPhys g f < g.used := by
  have hw : 0 < g.legacyWidth := Nat.two_pow_pos _
  unfold jcPhys SourceLayout.used
  split_ifs with h
  · omega
  · have : (f - g.messageWords) / g.legacyWidth < 2 * g.count := by
      rw [Nat.div_lt_iff_lt_mul hw]
      omega
    omega

/-! ## 3. The layout -/

/-- **A legacy cell's flat index**: row `i`, column `s` mod `2^legacyLog` (the `Q` pad columns weigh `0` in every
claim, `Link.cwK`). -/
def jcFlat (g : SourceLayout) {rows Q : ℕ} (i : Fin rows) (s : Fin (2 ^ g.legacyLog + Q)) : ℕ :=
  i.val * g.legacyWidth + s.val % g.legacyWidth

/-- **J's layout of a block source** at row base `base`: legacy cell `(i, s)` sits at row `base + φ / width`, column
`φ % width`, `φ := jcPhys g (jcFlat g i s)`. -/
def jcLay (g : SourceLayout) (base kr : ℕ) {rows : ℕ} (Q : ℕ) :
    Fin rows → Fin (2 ^ g.legacyLog + Q) → (Fin kr → Bool) × Fin (2 ^ g.packedLog) :=
  fun i s => (jcBits kr (base + jcPhys g (jcFlat g i s) / g.width),
    ⟨jcPhys g (jcFlat g i s) % g.width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

/-- **Reading the packed table through `jcLay` is the legacy view**: for every legacy cell of the data rows and of the
virtual rows of the pairs present, the packed word at row `rowIdx (ρ i s).1 − base`, column `(ρ i s).2` is the legacy
word at the cell's flat index, and that row is below `base + g.rows` (inside the packed source). -/
theorem jcLay_read (g : SourceLayout) (base kr : ℕ) {rows : ℕ} (Q : ℕ) (hkr : base + g.rows ≤ 2 ^ kr)
    (hrows : rows ≤ g.dataRows + 2 * g.count) (v : SourceWords) (hLen : v.data.length = g.messageWords)
    (hP : v.pairs.length = g.count) (i : Fin rows) (s : Fin (2 ^ g.legacyLog + Q)) :
    base ≤ rowIdx kr (jcLay g base kr Q i s).1 ∧ rowIdx kr (jcLay g base kr Q i s).1 < base + g.rows
      ∧ (packedWords v)[(rowIdx kr (jcLay g base kr Q i s).1 - base) * g.width + (jcLay g base kr Q i s).2.val]?
        = legacyWord g v (jcFlat g i s) := by
  have hw : 0 < g.width := Nat.two_pow_pos _
  have hlw : 0 < g.legacyWidth := Nat.two_pow_pos _
  have hs : s.val % g.legacyWidth < g.legacyWidth := Nat.mod_lt _ hlw
  have hfl : jcFlat g i s < g.messageWords + 2 * g.count * g.legacyWidth := by
    have hi : i.val + 1 ≤ g.dataRows + 2 * g.count := by omega
    have h1 := Nat.mul_le_mul_right g.legacyWidth hi
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h1
    unfold jcFlat SourceLayout.messageWords
    omega
  have hlt := jcPhys_lt g _ hfl
  have hcap := jcUsed_le_cap g
  have hq : jcPhys g (jcFlat g i s) / g.width < g.rows := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact lt_of_lt_of_le hlt hcap
  have hr : rowIdx kr (jcLay g base kr Q i s).1 = base + jcPhys g (jcFlat g i s) / g.width :=
    jcRowIdx_bits_lt kr (base + jcPhys g (jcFlat g i s) / g.width) (by omega)
  refine ⟨by rw [hr]; exact Nat.le_add_right _ _, by rw [hr]; omega, ?_⟩
  rw [hr, Nat.add_sub_cancel_left]
  show (packedWords v)[jcPhys g (jcFlat g i s) / g.width * g.width + jcPhys g (jcFlat g i s) % g.width]? = _
  rw [Nat.div_add_mod' (jcPhys g (jcFlat g i s)) g.width]
  exact jcPhys_word g v hLen _ (by rw [hP]; exact hfl)

/-! ## 4. At J's installed instance -/

/-- **J's installed `ρA`**: A's packed rows at base `0`. -/
def jcLayA (kr Q : ℕ) {rows : ℕ} : Fin rows → Fin (2 ^ 14 + Q) → (Fin kr → Bool) × Fin (2 ^ 20) :=
  jcLay shieldA 0 kr Q

/-- **J's installed `ρH`**: H's packed rows after A's `36`. -/
def jcLayH (kr Q : ℕ) {rows : ℕ} : Fin rows → Fin (2 ^ 14 + Q) → (Fin kr → Bool) × Fin (2 ^ 20) :=
  jcLay shieldH 36 kr Q

/-- J's packed geometry: A's `36` and H's `40` rows, `76 ≤ 2^7`; legacy rows `2502` and `2604`. -/
theorem jcInst_rows : shieldA.rows = 36 ∧ shieldH.rows = 40 ∧ 0 + shieldA.rows + shieldH.rows ≤ 2 ^ 7
    ∧ shieldA.dataRows + 2 * shieldA.count = 2502 ∧ shieldH.dataRows + 2 * shieldH.count = 2604 := by
  refine ⟨shieldPackedDimensions.1, shieldPackedDimensions.2, ?_, rfl, rfl⟩
  rw [shieldPackedDimensions.1, shieldPackedDimensions.2]
  norm_num

/-- **`ρA` at installed J**: on every A source the packer accepts the shape of (`2280·2^14` data words, `111`
pairs), every legacy cell of A's `2502` rows read through `jcLayA` is the legacy word, from a row below `36`. -/
theorem jcInst_layA (kr Q : ℕ) (hkr : 7 ≤ kr) {rows : ℕ} (hrows : rows ≤ 2502) (v : SourceWords)
    (hLen : v.data.length = shieldA.messageWords) (hP : v.pairs.length = shieldA.count) (i : Fin rows)
    (s : Fin (2 ^ 14 + Q)) :
    rowIdx kr (jcLayA kr Q i s).1 < 36
      ∧ (packedWords v)[rowIdx kr (jcLayA kr Q i s).1 * 2 ^ 20 + (jcLayA kr Q i s).2.val]?
        = legacyWord shieldA v (jcFlat shieldA i s) := by
  have hk : 0 + shieldA.rows ≤ 2 ^ kr := by
    rw [shieldPackedDimensions.1]
    calc 0 + 36 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ kr := Nat.pow_le_pow_right (by norm_num) hkr
  obtain ⟨-, h2, h3⟩ := jcLay_read shieldA 0 kr Q hk (by rw [jcInst_rows.2.2.2.1]; exact hrows) v hLen hP i s
  rw [shieldPackedDimensions.1, Nat.zero_add] at h2
  rw [Nat.sub_zero] at h3
  exact ⟨h2, h3⟩

/-- **`ρH` at installed J**: on every H source of the packer's shape (`2516·2^14` data words, `44` pairs), every
legacy cell of H's `2604` rows read through `jcLayH` is the legacy word, from a row in `[36, 76)`. -/
theorem jcInst_layH (kr Q : ℕ) (hkr : 7 ≤ kr) {rows : ℕ} (hrows : rows ≤ 2604) (v : SourceWords)
    (hLen : v.data.length = shieldH.messageWords) (hP : v.pairs.length = shieldH.count) (i : Fin rows)
    (s : Fin (2 ^ 14 + Q)) :
    36 ≤ rowIdx kr (jcLayH kr Q i s).1 ∧ rowIdx kr (jcLayH kr Q i s).1 < 76
      ∧ (packedWords v)[(rowIdx kr (jcLayH kr Q i s).1 - 36) * 2 ^ 20 + (jcLayH kr Q i s).2.val]?
        = legacyWord shieldH v (jcFlat shieldH i s) := by
  have hk : 36 + shieldH.rows ≤ 2 ^ kr := by
    rw [shieldPackedDimensions.2]
    calc 36 + 40 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ kr := Nat.pow_le_pow_right (by norm_num) hkr
  obtain ⟨h1, h2, h3⟩ := jcLay_read shieldH 36 kr Q hk (by rw [jcInst_rows.2.2.2.2]; exact hrows) v hLen hP i s
  rw [shieldPackedDimensions.2] at h2
  exact ⟨h1, h2, h3⟩

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: the virtual mask row `1`'s cells are NOT at their legacy flat index (the layout is not the
identity off the data rows). -/
theorem jcPhys_mask_ne :
    jcPhys shieldA (shieldA.messageWords + 2 ^ 14) = shieldA.messageWords + 1
      ∧ shieldA.messageWords + 1 ≠ shieldA.messageWords + 2 ^ 14 := by
  refine ⟨?_, by norm_num⟩
  have hn : ¬ (shieldA.messageWords + 2 ^ 14 < shieldA.messageWords) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  unfold jcPhys
  simp only [hn, ↓reduceIte]
  show shieldA.messageWords + (shieldA.messageWords + 2 ^ 14 - shieldA.messageWords) / 2 ^ 14 = _
  rw [Nat.add_sub_cancel_left, Nat.div_self (by norm_num)]

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (36, 40)
  honestAccepts x := shieldA.rows = x.1 ∧ shieldH.rows = x.2 ∧ x.1 + x.2 ≤ 2 ^ 7
    ∧ jcPhys shieldA (shieldA.messageWords + 2 ^ 14) ≠ shieldA.messageWords + 2 ^ 14

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(36, 40), rfl, shieldPackedDimensions.1, shieldPackedDimensions.2, by norm_num, by
    rw [jcPhys_mask_ne.1]
    exact jcPhys_mask_ne.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4
