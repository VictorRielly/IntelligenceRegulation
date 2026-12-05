/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W23: **the `Lk` window's cap and the stage
windows' caps fixed at J's installed parameters**.

* **`Lk` at J.** J's block lookups are W16R2's `export_u1` lists (the closure lane's assembly instantiates the index
  types `SgIxU1`, `PrIxU1`, `TbIxU1`, `AsmJ` / `AsmJR`), whose sizes `BlockW16U1LookBase` fixes: `5,767,168` single
  lookups, `14,565,376` pairs, `262,144` table entries (`card_sgIxU1`, `card_prIxU1`, `card_tbIxU1`), so LogUp's escape
  count is at most `2^26` (`he_u1`). Here: **`lkSqR_u1_e`** (the `Lk` window's one squeeze run at ANY root header, any
  lookup reader and multiplicities over those index types has `e ≤ 2^26`, `WinBF.sqFacts`'s `he` at `emax = 2^26`),
  **`lkSqR_u1_rbr`** (its round bound, `sqFacts`'s `hR`, from `lkSqR_rbr` and `hN_u1`), `scEps_mono`, **`jLkCap`**
  `= scEps (2^26)`, `jLkCap_pos`, `jLkCap_lt_one`, and **`sum_jbwCapJU1`**: a block root's caps at J,
  `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + scEps (2^26) + scEps 1`. `2^26` is the least power of two this count
  allows: `lkN_u1_gt` (the lookups alone exceed `2^25`), failure fixture `lkE_u1_not_2pow25`.
* **The stage caps.** IN-C's window (`WinStS.IsStSWin` at `dg = sshDgI`, `e = shdP_eI`, J's installed
  `P0 = shdP_P0in …`, `Stages.InstJ`): define escape counts `≤ 2` (`sshDgI_le2`), LogUp's `2^19`, slot degrees `≤ 4`
  (`InstJ.jcsj_inc_deg`), so `emax = 2^19`: **`stInC_he`**, **`stInC_hd`** (`WinStS.stSPlug_round`'s `he`, `hd`),
  cap `scEps (2^19)` (`WinStS.stSPlug_e`). OUT-C's (`dg = sshDgO`, `e = shdP_eO`, `P0 = shdU1_P0out …`): define
  escape counts `≤ 12` (`sshDgO_le12`), LogUp's `2^16`, slot degrees `≤ 5` (`InstJ.jcsj_outc_deg`), so `emax = 2^16`:
  **`stOutC_he`**, **`stOutC_hd`**, cap `scEps (2^16)`. `stCap_pos`, `stCap_lt_one`: both caps strictly between `0`
  and `1`.

No new probability bound (caps and escape counts only). Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the `Lk` cap and
both stage caps are strictly between `0` and `1`, the lookups exceed `2^25` (so the `Lk` count is not met at `2^25`),
and the stage define degrees `2` (IN-C slot `0`) and `12` (OUT-C slot `5`) are attained.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCapJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinStS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ
import ZK60Formal.BlockW16U1LookBase
import ZK60Formal.LookupW16FS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapLS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1 card_sgIxU1 card_prIxU1 hN_u1 he_u1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ (jbwCapJ sum_jbwCapJ)
open ZK60.ProtocolClassify (sshDgI sshDegI sshDgO sshDegO shdP_eI shdP_eO StgVw stgDefsV stgDefSqV stgLkSqV)
open scoped ENNReal

/-! ## 1. `Lk` at J: the `export_u1` lookup lists -/

section Lk

variable {K : Type} [Field K] [Algebra GF K] [DecidableEq K] {L : ℕ}

/-- **The `Lk` window's squeeze run at J's lookup lists has escape count at most `2^26`** (`sqFacts`'s `he`). -/
theorem lkSqR_u1_e (R : ZK60.Lib.RootHdr) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Alk : List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : TbIxU1 → Tup K)
    (mlk : List (QB L × Dig) → TbIxU1 → K) :
    ∀ sx ∈ [lkSqR R hdrLen absOf Alk T mlk], sx.e ≤ 2 ^ 26 := by
  intro sx hsx
  rw [List.mem_singleton] at hsx
  subst hsx
  exact he_u1 T

/-- **The `Lk` window's squeeze run at J's lookup lists has its round bound** (`sqFacts`'s `hR`). -/
theorem lkSqR_u1_rbr [Fintype K] (R : ZK60.Lib.RootHdr) (hdrLen : ℕ) (absOf : QB L → Option (List UInt8))
    (Alk : List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : TbIxU1 → Tup K)
    (mlk : List (QB L × Dig) → TbIxU1 → K) :
    ∀ sx ∈ [lkSqR R hdrLen absOf Alk T mlk], sx.Rbr := by
  intro sx hsx
  rw [List.mem_singleton] at hsx
  subst hsx
  exact lkSqR_rbr R hdrLen absOf Alk T mlk (hN_u1 (K := K))

end Lk

/-- The per-position cap is monotone in the escape count. -/
theorem scEps_mono {a b : ℕ} (h : a ≤ b) : scEps a ≤ scEps b :=
  ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ h)) _

/-- **The `Lk` window's cap at J**: `scEps (2^26)`. -/
noncomputable def jLkCap : ℝ≥0∞ := scEps (2 ^ 26)

theorem jLkCap_pos : (0 : ℝ≥0∞) < jLkCap := by
  unfold jLkCap scEps
  refine ENNReal.div_pos_iff.mpr ⟨?_, ENNReal.natCast_ne_top _⟩
  exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 2)).ne'

theorem jLkCap_lt_one : jLkCap < 1 := by
  unfold jLkCap scEps
  refine ENNReal.div_lt_of_lt_mul ?_
  rw [one_mul]
  rw [card_dig, Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast (show 2 ^ 26 * fibC < 2 ^ 128 * 2 ^ 128 by unfold fibC; norm_num [gP])

/-- **The lookups alone exceed `2^25`** (`5,767,168 + 2·14,565,376 = 34,897,920`). -/
theorem lkN_u1_gt : 2 ^ 25 < Fintype.card SgIxU1 + 2 * Fintype.card PrIxU1 := by
  rw [card_sgIxU1, card_prIxU1]
  norm_num

/-- **Failure fixture**: `2^25` does not bound LogUp's escape count at J, at any table. -/
theorem lkE_u1_not_2pow25 {K : Type} [DecidableEq K] (T : TbIxU1 → Tup K) :
    ¬ Fintype.card SgIxU1 + 2 * Fintype.card PrIxU1 + 2 * (Finset.univ.image T).card ≤ 2 ^ 25 := by
  have h := lkN_u1_gt
  omega

/-- **A block root's caps at J with the `Lk` cap fixed**: `ε_F + ε_L + ε_M + scEps 5 + 5·scEps 80 + scEps (2^26) +
scEps 1`. -/
theorem sum_jbwCapJU1 (εF εL εM : ℝ≥0∞) :
    ∑ j, jbwCapJ εF εL εM jLkCap j = εF + εL + εM + scEps 5 + 5 * scEps 80 + scEps (2 ^ 26) + scEps 1 :=
  sum_jbwCapJ εF εL εM jLkCap

/-! ## 2. The stage windows' caps at J -/

/-- IN-C's define escape counts are at most `2`. -/
theorem sshDgI_le2 (k : ℕ) : sshDgI k ≤ 2 := by
  rcases k with _ | _ | _ | k <;> simp [sshDgI, sshDegI]

/-- OUT-C's define escape counts are at most `12`. -/
theorem sshDgO_le12 (k : ℕ) : sshDgO k ≤ 12 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [sshDgO, sshDegO]

section St

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C's window list at `dg = sshDgI`, `e = shdP_eI` has escape counts at most `2^19`** (`stSPlug_round`'s
`he`). -/
theorem stInC_he (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) :
    ∀ sx ∈ WinStP.stSxs kS domain hs hL P0 m hdrLen Φ sshDgI shdP_eI Λ, sx.e ≤ 2 ^ 19 := by
  intro sx hsx
  rcases List.mem_append.mp hsx with h | h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
    show sshDgI k ≤ 2 ^ 19
    exact le_trans (sshDgI_le2 k) (by norm_num)
  · rw [List.mem_singleton] at h
    subst h
    show shdP_eI ≤ 2 ^ 19
    exact le_rfl

/-- **OUT-C's window list at `dg = sshDgO`, `e = shdP_eO` has escape counts at most `2^16`.** -/
theorem stOutC_he (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) :
    ∀ sx ∈ WinStP.stSxs kS domain hs hL P0 m hdrLen Φ sshDgO shdP_eO Λ, sx.e ≤ 2 ^ 16 := by
  intro sx hsx
  rcases List.mem_append.mp hsx with h | h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
    show sshDgO k ≤ 2 ^ 16
    exact le_trans (sshDgO_le12 k) (by norm_num)
  · rw [List.mem_singleton] at h
    subst h
    show shdP_eO ≤ 2 ^ 16
    exact le_rfl

end St

section StJ

open ZK60.ProtocolClassify (shdP_P0in embFoldL shdU1_P0out)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InstJ (jcsj_inc_deg jcsj_outc_deg)

variable (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **IN-C's slot degrees at J's installed `P0` are below `p` and at most `2^19`** (`stSPlug_round`'s `hd`). -/
theorem stInC_hd (embDigest : Dig) (bInRow : ℕ) :
    ∀ k, k < (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow).geom.slots.length →
      (slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 < gP
        ∧ (slotShape (shdP_P0in tag Rp embDigest (embFoldL Rp.inp) bInRow) k).2.2 ≤ 2 ^ 19 := by
  intro k hk
  obtain ⟨h1, h2⟩ := jcsj_inc_deg tag Rp embDigest bInRow k hk
  exact ⟨h1, le_trans h2 (by norm_num)⟩

/-- **OUT-C's slot degrees at J's installed `P0` are below `p` and at most `2^16`.** -/
theorem stOutC_hd (wDigest : Dig) (bOutRow : ℕ) :
    ∀ k, k < (shdU1_P0out tag Rp wDigest bOutRow).geom.slots.length →
      (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 < gP
        ∧ (slotShape (shdU1_P0out tag Rp wDigest bOutRow) k).2.2 ≤ 2 ^ 16 := by
  intro k hk
  obtain ⟨h1, h2⟩ := jcsj_outc_deg tag Rp wDigest bOutRow k hk
  exact ⟨h1, le_trans h2 (by norm_num)⟩

end StJ

/-- **Both stage caps are positive.** -/
theorem stCap_pos : (0 : ℝ≥0∞) < scEps (2 ^ 19) ∧ (0 : ℝ≥0∞) < scEps (2 ^ 16) := by
  constructor <;>
  · unfold scEps
    refine ENNReal.div_pos_iff.mpr ⟨?_, ENNReal.natCast_ne_top _⟩
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 2)).ne'

/-- **Both stage caps are below `1`** (the larger is below `jLkCap < 1`). -/
theorem stCap_lt_one : scEps (2 ^ 19) < 1 ∧ scEps (2 ^ 16) < 1 :=
  ⟨lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one,
    lt_of_le_of_lt (scEps_mono (by norm_num)) jLkCap_lt_one⟩

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): the `Lk` cap and both stage caps are strictly between `0` and `1`,
the lookups exceed `2^25`, and the define escape counts `2` (IN-C slot `0`) and `12` (OUT-C slot `5`) are attained. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (0, 5)
  honestAccepts x := sshDgI x.1 = 2 ∧ sshDgO x.2 = 12
    ∧ (0 : ℝ≥0∞) < jLkCap ∧ jLkCap < 1 ∧ 2 ^ 25 < Fintype.card SgIxU1 + 2 * Fintype.card PrIxU1
    ∧ (0 : ℝ≥0∞) < scEps (2 ^ 19) ∧ scEps (2 ^ 19) < 1 ∧ (0 : ℝ≥0∞) < scEps (2 ^ 16) ∧ scEps (2 ^ 16) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 5), rfl, rfl, rfl, jLkCap_pos, jLkCap_lt_one, lkN_u1_gt, stCap_pos.1, stCap_lt_one.1, stCap_pos.2,
    stCap_lt_one.2⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapLS
