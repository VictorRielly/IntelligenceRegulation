/-
D63 Item (7), Wave 3B-part1 (`HonestShieldU1ZKBase.lean`):
W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`, depth `15`, `Q = 280`,
`A = 2504` rows, `H = 2606` rows) ZK base accounting, conservative `T = 2^20` error budget,
concrete 84-PCS Level-1 / 28-segment Level-2 geometry, visibility spec, and zero-rounding-loss
weighted-budget & ENNReal rate discharges.

What this file defines and proves (only standard Lean foundations `propext`, `Classical.choice`,
`Quot.sound`; all proofs complete):
1. **Exact W16R2 112-tree & 28-segment accounting**:
   - `shdU1_zkTrees_*` (`1` TE + `4` stage + `79` depth-15 block/boundary + `28` M = `112` trees),
     `shdU1_zkLeaves = 2,770,944`, `shdU1_zkNodes = 2,770,832`, `shdU1_zkMainTrPts = 182,219`,
     `shdU1_zkPosTagPts = 58`, `shdU1_zkTrPts = 182,277`, `shdU1_zkPts = 5,724,053`,
     `shdU1_zkDeps = 2,770,946`, `shdU1_zkQueries = 8,494,999`, `shdU1_zkResT = 2^20 = 1,048,576`,
     `shdU1_zkResPts = 6,590,352`.
   - `shdU1_zkProg_counts`, `shdU1_zkProg_ptLE_res`, per-segment/per-tree piecewise accounting
     (`shdU1_segTrees`, `shdU1_segLeaves`, `shdU1_segNodes`, `shdU1_segMainTrPts`, `shdU1_treeDepth`,
     `sum_fin112_u1_leaves`, `sum_fin112_u1_nodes`, `shdU1_wholeRun_accounting`).
2. **Conservative W16R2 ZK error budget (`shdU1RunErrRes`, `T = 2^20` reserve)**:
   - `shdU1RunRes_δp`, `shdU1RunRes_δh`, `shdU1RunRes_ωp`, `shdU1RunRes_ωh`, `shdU1RunRes_εc`,
     `shdU1RunErrRes`.
   - **`shdU1RunErrRes_le_r13`** (monotone dominance by `shdRunErrRes`), yielding 1-line proofs of
     **`shdU1RunErrRes_cap_86`**, **`shdU1RunErrRes_hzk`**, **`shdU1RunErrRes_half_cap_85`**, and
     **`shdU1RunErrRes_add_rng_le_target`**.
3. **Concrete W16R2 84-PCS Level-1 specification (`shdU1_L1Spec`) & two-level `hHV`**:
   - `shdU1_bndSpec`, `shdU1_blkASpec`, `shdU1_blkHSpec`, `shdU1_L1Spec` (reusing R13's identical
     `shdP_teSpec`, `shdP_incASpec`, `shdP_incHSpec`, `shdP_outcASpec`, `shdP_outcHSpec`, and `shdP_L2Spec`).
   - `shdU1_L1_rowCounts_and_maskRanks`, `shdU1_slots_eq_r13`, `dvd_512_shdU1ViewCoins`, and
     **`shdU1_full_twoLevel_hHV`**.
4. **W16R2 visibility spec (`ShdU1RunVisSpec`), `shdU1_zk_of_prog_res`, and exact `shdU1RunErrRes`
   weighted-budget & ENNReal rate discharges**:
   - `ShdU1RunVisSpec` (`.vis`, `.hvisG`, `.hvis`, `.hrefG`), `shdU1_zk_of_prog_res`, `shdU1_zkPad_notMem_depSet`.
   - Zero-rounding-loss weights `shdU1Kf`, `shdU1KUf`, `shdU1Km`, `shdU1KUm`, `shdU1Wp`, `shdU1Wpa`,
     `shdU1Kc` with `shdU1Km_ge`, `shdU1KUm_ge`, `shdU1KG`, `shdU1_hwb_of_kCount`, `shdU1_hwba_of_kCount`,
     `hKw_of_shdU1QKind`, `hKc_of_shdU1Pairs`, `hUw_of_u1HiddenLeaves`, and the five ENNReal rate
     inequalities `shdU1_hrδp`, `shdU1_hrωp`, `shdU1_hrεc`, `shdU1_hrδh`, `shdU1_hrωh`.
-/
import ZK60Formal.HonestShieldZKCount
import ZK60Formal.RunShieldU1OpenShell

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open scoped ENNReal
open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.Hiding ZK60.ZKW16 ZK60.ZKCount
open ZK60.ZKHybrid ZK60.ZKLinks ZK60.ZKHonest ZK60.HonestClassify ZK60.HonestOpen
open ZK60.ProtocolClassify ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.Exec.Slot.W16R2 (Kind kindOf nSlots)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.ProtocolClassify.RunShapeP (classifyProtocolP)

/-! ## 1. Exact W16R2 112-tree & 28-segment counts and piecewise accounting -/

section ShdU1Counts

/-- Tree counts for the 28-segment W16R2 Shieldstral `export_u1` run (`1` `TE` at depth 11, `4` stage
`TA/TH` at depth 14, `79` block `TA/TH` + boundary `B_0..26` at depth 15, `28` `M` trees at depth 12 = `112`). -/
def shdU1_zkTrees_ep : ℕ := 1
def shdU1_zkTrees_stg : ℕ := 4
def shdU1_zkTrees_blk : ℕ := 79
def shdU1_zkTrees_mask : ℕ := 28
def shdU1_zkTrees_total : ℕ := shdU1_zkTrees_ep + shdU1_zkTrees_stg + shdU1_zkTrees_blk + shdU1_zkTrees_mask

/-- Total salted leaves (`L = 2,770,944`) and internal nodes (`N = 2,770,832`) across all 112 W16R2 trees. -/
def shdU1_zkLeaves : ℕ :=
  shdU1_zkTrees_ep * 2 ^ 11 + shdU1_zkTrees_stg * 2 ^ 14
    + shdU1_zkTrees_blk * 2 ^ 15 + shdU1_zkTrees_mask * 2 ^ 12

def shdU1_zkNodes : ℕ :=
  shdU1_zkTrees_ep * (2 ^ 11 - 1) + shdU1_zkTrees_stg * (2 ^ 14 - 1)
    + shdU1_zkTrees_blk * (2 ^ 15 - 1) + shdU1_zkTrees_mask * (2 ^ 12 - 1)

/-- Main transcript `.pt`s (`7` header + `605` IN-C + `26 * 6,954` blocks + `803` OUT-C = `182,219`),
deduped `posTag` `.pt`s (`29 * 2 = 58`), total transcript `.pt`s (`182,277`), total `.pt`s (`5,724,053`),
total `.dep`s (`2,770,946`), total `QLE` (`8,494,999`), and conservative `T = 2^20` reserve (`6,590,352`). -/
def shdU1_zkMainTrPts : ℕ := 7 + 605 + 26 * 6954 + 803
def shdU1_zkPosTagPts : ℕ := 29 * 2
def shdU1_zkTrPts : ℕ := shdU1_zkMainTrPts + shdU1_zkPosTagPts
def shdU1_zkPts : ℕ := shdU1_zkLeaves + shdU1_zkNodes + shdU1_zkTrPts
def shdU1_zkDeps : ℕ := 2 + shdU1_zkLeaves
def shdU1_zkQueries : ℕ := shdU1_zkPts + shdU1_zkDeps
def shdU1_zkResT : ℕ := 2 ^ 20
def shdU1_zkResPts : ℕ := shdU1_zkResT + shdU1_zkLeaves + shdU1_zkNodes

/-- **Exact 112-tree + 28-segment W16R2 Shieldstral `export_u1` budget arithmetic** verifying that the
deduplicated `PProg` fits cleanly inside the `T = 2^20` reserve (`shdU1_zkResPts = 6,590,352`). -/
theorem shdU1_zkProg_counts :
    shdU1_zkTrees_total = 112 ∧ shdU1_zkLeaves = 2770944 ∧ shdU1_zkNodes = 2770832
      ∧ shdU1_zkMainTrPts = 182219 ∧ shdU1_zkPosTagPts = 58 ∧ shdU1_zkTrPts = 182277
      ∧ shdU1_zkPts = 5724053 ∧ shdU1_zkDeps = 2770946 ∧ shdU1_zkQueries = 8494999
      ∧ shdU1_zkResPts = 6590352 ∧ shdU1_zkTrPts ≤ 2 ^ 20
      ∧ shdU1_zkPts ≤ shdU1_zkResPts ∧ shdU1_zkResPts < 2 ^ 64 := by
  have hT : shdU1_zkTrees_total = 112 := by
    unfold shdU1_zkTrees_total shdU1_zkTrees_ep shdU1_zkTrees_stg shdU1_zkTrees_blk shdU1_zkTrees_mask; norm_num
  have hL : shdU1_zkLeaves = 2770944 := by
    unfold shdU1_zkLeaves shdU1_zkTrees_ep shdU1_zkTrees_stg shdU1_zkTrees_blk shdU1_zkTrees_mask; norm_num
  have hN : shdU1_zkNodes = 2770832 := by
    unfold shdU1_zkNodes shdU1_zkTrees_ep shdU1_zkTrees_stg shdU1_zkTrees_blk shdU1_zkTrees_mask; norm_num
  have hM : shdU1_zkMainTrPts = 182219 := by unfold shdU1_zkMainTrPts; norm_num
  have hP : shdU1_zkPosTagPts = 58 := by unfold shdU1_zkPosTagPts; norm_num
  have hTr : shdU1_zkTrPts = 182277 := by unfold shdU1_zkTrPts; rw [hM, hP]
  have hPts : shdU1_zkPts = 5724053 := by unfold shdU1_zkPts; rw [hL, hN, hTr]
  have hDeps : shdU1_zkDeps = 2770946 := by unfold shdU1_zkDeps; rw [hL]
  have hQ : shdU1_zkQueries = 8494999 := by unfold shdU1_zkQueries; rw [hPts, hDeps]
  have hRes : shdU1_zkResPts = 6590352 := by unfold shdU1_zkResPts shdU1_zkResT; rw [hL, hN]; norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  exact ⟨hT, hL, hN, hM, hP, hTr, hPts, hDeps, hQ, hRes, by omega, by omega, by omega⟩

theorem shdU1_zkProg_ptLE_res {Q D α : Type} {p : PProg Q D α} (hp : p.PtLE shdU1_zkPts) :
    p.PtLE shdU1_zkResPts :=
  ptLE_mono p hp shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.2.2.1

/-- Per-segment Merkle tree count (`IN-C`: 5, each `Blk_k`: 4, `OUT-C`: 3; identical to R13). -/
def shdU1_segTrees (s : Fin 28) : ℕ := shdP_segTrees s

/-- Per-segment salted-leaf count (`IN-C`: `2^11 + 2*2^14 + 2^12 + 2^15 = 71,680`,
each `Blk_k`: `3*2^15 + 2^12 = 102,400`, `OUT-C`: `2*2^14 + 2^12 = 36,864`). -/
def shdU1_segLeaves (s : Fin 28) : ℕ :=
  if s.val = 0 then 71680 else if s.val = 27 then 36864 else 102400

/-- Per-segment internal-node count (`leaves - trees`: `IN-C`: `71,675`, `Blk_k`: `102,396`, `OUT-C`: `36,861`). -/
def shdU1_segNodes (s : Fin 28) : ℕ :=
  if s.val = 0 then 71675 else if s.val = 27 then 36861 else 102396

/-- Per-segment main transcript `.pt` count (`IN-C`: `605`, each `Blk_k`: `6,954`, `OUT-C`: `803`). -/
def shdU1_segMainTrPts (s : Fin 28) : ℕ :=
  if s.val = 0 then 605 else if s.val = 27 then 803 else 6954

/-- Per-tree Merkle depth across all 112 W16R2 trees (`0 ↦ 11`, `1..4 ↦ 14`, `5..83 ↦ 15`, `84..111 ↦ 12`). -/
def shdU1_treeDepth (t : Fin 112) : ℕ :=
  if t.val < 1 then 11
  else if t.val < 5 then 14
  else if t.val < 84 then 15
  else 12

private theorem sum_range_const_piecewise_u1 (f : ℕ → ℕ) (a b c d : ℕ)
    (h1 : ∀ i, i < 1 → f i = a)
    (h2 : ∀ i, 1 ≤ i → i < 5 → f i = b)
    (h3 : ∀ i, 5 ≤ i → i < 84 → f i = c)
    (h4 : ∀ i, 84 ≤ i → i < 112 → f i = d) :
    ∑ i ∈ Finset.range 112, f i = 1 * a + 4 * b + 79 * c + 28 * d := by
  have hs1 : ∑ i ∈ Finset.range 112, f i = ∑ i ∈ Finset.range 84, f i + ∑ i ∈ Finset.range 28, f (84 + i) :=
    Finset.sum_range_add f 84 28
  have hs2 : ∑ i ∈ Finset.range 84, f i = ∑ i ∈ Finset.range 5, f i + ∑ i ∈ Finset.range 79, f (5 + i) :=
    Finset.sum_range_add f 5 79
  have hs3 : ∑ i ∈ Finset.range 5, f i = ∑ i ∈ Finset.range 1, f i + ∑ i ∈ Finset.range 4, f (1 + i) :=
    Finset.sum_range_add f 1 4
  have hc1 : ∑ i ∈ Finset.range 1, f i = 1 * a := by
    rw [Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi), Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc2 : ∑ i ∈ Finset.range 4, f (1 + i) = 4 * b := by
    rw [Finset.sum_congr rfl fun i hi => h2 (1 + i) (by omega) (by have := Finset.mem_range.mp hi; omega),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc3 : ∑ i ∈ Finset.range 79, f (5 + i) = 79 * c := by
    rw [Finset.sum_congr rfl fun i hi => h3 (5 + i) (by omega) (by have := Finset.mem_range.mp hi; omega),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc4 : ∑ i ∈ Finset.range 28, f (84 + i) = 28 * d := by
    rw [Finset.sum_congr rfl fun i hi => h4 (84 + i) (by omega) (by have := Finset.mem_range.mp hi; omega),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hs1, hs2, hs3, hc1, hc2, hc3, hc4]

/-- Exact 112-tree leaf sum `∑_{t : Fin 112} 2 ^ shdU1_treeDepth t = shdU1_zkLeaves = 2,770,944`. -/
theorem sum_fin112_u1_leaves : ∑ t : Fin 112, 2 ^ shdU1_treeDepth t = shdU1_zkLeaves := by
  let g : ℕ → ℕ := fun i =>
    2 ^ (if i < 1 then 11 else if i < 5 then 14 else if i < 84 then 15 else 12)
  have heq : ∑ t : Fin 112, 2 ^ shdU1_treeDepth t = ∑ i ∈ Finset.range 112, g i :=
    Fin.sum_univ_eq_sum_range g 112
  rw [heq, sum_range_const_piecewise_u1 g (2 ^ 11) (2 ^ 14) (2 ^ 15) (2 ^ 12)
    (fun i hi => by dsimp only [g]; rw [ite_eq_left hi])
    (fun i h1 h2 => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_left h2])
    (fun i h1 h2 => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_right (by omega : ¬ i < 5), ite_eq_left h2])
    (fun i h1 _ => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_right (by omega : ¬ i < 5),
      ite_eq_right (by omega : ¬ i < 84)])]
  rw [shdU1_zkProg_counts.2.1]; norm_num

/-- Exact 112-tree internal-node sum `∑_{t : Fin 112} (2 ^ shdU1_treeDepth t - 1) = shdU1_zkNodes = 2,770,832`. -/
theorem sum_fin112_u1_nodes : ∑ t : Fin 112, (2 ^ shdU1_treeDepth t - 1) = shdU1_zkNodes := by
  let g : ℕ → ℕ := fun i =>
    2 ^ (if i < 1 then 11 else if i < 5 then 14 else if i < 84 then 15 else 12) - 1
  have heq : ∑ t : Fin 112, (2 ^ shdU1_treeDepth t - 1) = ∑ i ∈ Finset.range 112, g i :=
    Fin.sum_univ_eq_sum_range g 112
  rw [heq, sum_range_const_piecewise_u1 g (2 ^ 11 - 1) (2 ^ 14 - 1) (2 ^ 15 - 1) (2 ^ 12 - 1)
    (fun i hi => by dsimp only [g]; rw [ite_eq_left hi])
    (fun i h1 h2 => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_left h2])
    (fun i h1 h2 => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_right (by omega : ¬ i < 5), ite_eq_left h2])
    (fun i h1 _ => by dsimp only [g]; rw [ite_eq_right (by omega : ¬ i < 1), ite_eq_right (by omega : ¬ i < 5),
      ite_eq_right (by omega : ¬ i < 84)])]
  rw [shdU1_zkProg_counts.2.2.1]; norm_num

/-- **Exact whole-run 28-segment & 112-tree accounting theorem for W16R2 Shieldstral `export_u1`**:
verifies every per-segment sum against `shdU1_zkProg_counts` and the `T = 2^20` conservative reserve
(reusing `HonestShield.sum_fin28_piecewise`, O(1) kernel work). -/
theorem shdU1_wholeRun_accounting :
    (∑ s : Fin 28, shdU1_segTrees s = shdU1_zkTrees_total)
    ∧ (∑ s : Fin 28, shdU1_segLeaves s = shdU1_zkLeaves)
    ∧ (∑ s : Fin 28, shdU1_segNodes s = shdU1_zkNodes)
    ∧ (7 + ∑ s : Fin 28, shdU1_segMainTrPts s = shdU1_zkMainTrPts)
    ∧ (∑ _b : Fin 29, (2 : ℕ) = shdU1_zkPosTagPts)
    ∧ (2 + shdU1_zkTrPts = 182279)
    ∧ (2 + shdU1_zkTrPts ≤ shdU1_zkResT)
    ∧ (shdU1_zkResT + shdU1_zkLeaves + shdU1_zkNodes = 6590352)
    ∧ (shdU1_zkLeaves + shdU1_zkNodes + shdU1_zkTrPts ≤ shdU1_zkResPts) := by
  obtain ⟨hT0, hL0, hN0, hM0, hP0, hTr0, -, -, -, hRes0, -, -, -⟩ := shdU1_zkProg_counts
  have hResT : shdU1_zkResT = 1048576 := by unfold shdU1_zkResT; norm_num
  have hT := sum_fin28_piecewise 5 3 4
  have hL := sum_fin28_piecewise 71680 36864 102400
  have hN := sum_fin28_piecewise 71675 36861 102396
  have hM := sum_fin28_piecewise 605 803 6954
  have hP : ∑ _b : Fin 29, (2 : ℕ) = 58 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ s : Fin 28, if s.val = 0 then 5 else if s.val = 27 then 3 else 4) = shdU1_zkTrees_total
    rw [hT, hT0]
  · change (∑ s : Fin 28, if s.val = 0 then 71680 else if s.val = 27 then 36864 else 102400) = shdU1_zkLeaves
    rw [hL, hL0]
  · change (∑ s : Fin 28, if s.val = 0 then 71675 else if s.val = 27 then 36861 else 102396) = shdU1_zkNodes
    rw [hN, hN0]
  · change 7 + (∑ s : Fin 28, if s.val = 0 then 605 else if s.val = 27 then 803 else 6954) = shdU1_zkMainTrPts
    rw [hM, hM0]
  · rw [hP, hP0]
  · rw [hTr0]
  · rw [hTr0, hResT]; norm_num
  · rw [hResT, hL0, hN0]
  · rw [hL0, hN0, hTr0, hRes0]; norm_num

end ShdU1Counts

/-! ## 2. W16R2 conservative ZK error budget (`shdU1RunErrRes`, `T = 2^20` reserve) -/

section ShdU1RunReserve

/-- Per-query before-request rate with `T = 2^20` reserve (`T = 1,048,576`, `L = 2,770,944`, `N = 2,770,832`). -/
noncomputable def shdU1RunRes_δp : ℝ≥0∞ :=
  ((1048576 + 2770944 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + (2770832 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512

/-- Per-query after-request rate (`2 * (L * 2^-256 + shdU1RunRes_δp)`). -/
noncomputable def shdU1RunRes_δh : ℝ≥0∞ :=
  2 * ((2770944 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + shdU1RunRes_δp)

/-- Per-receipt prover-query weight before request (`T^2 + L^2` at `2^-256` + `N^2` at `2^-512`). -/
noncomputable def shdU1RunRes_ωp : ℝ≥0∞ :=
  ((1048576 * 1048576 + 2770944 * 2770944 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256
    + ((2770832 * 2770832 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512

/-- Per-receipt prover-query weight after request (`2 * (L^2 * 2^-256 + shdU1RunRes_ωp)`). -/
noncomputable def shdU1RunRes_ωh : ℝ≥0∞ :=
  2 * (((2770944 * 2770944 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + shdU1RunRes_ωp)

/-- Point-collision / dep-hit rate (`pts = T + L + N = 1,048,576 + 2,770,944 + 2,770,832 = 6,590,352`). -/
noncomputable def shdU1RunRes_εc : ℝ≥0∞ :=
  ((6590352 * 6590352 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256

/-- Conservative W16R2 Shieldstral `export_u1` refusing-prover ZK error function (`T = 2^20` reserve). -/
noncomputable def shdU1RunErrRes (q R : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ range R, wStep shdU1RunRes_δp shdU1RunRes_ωp shdU1RunRes_δh shdU1RunRes_ωh shdU1RunRes_εc q R j

/-- **Monotonicity dominance**: W16R2's half-depth-15 tree counts strictly reduce every per-step term
below R13's `shdRunErrRes` (`2,770,944 ≤ 5,359,616`, `2,770,832 ≤ 5,359,504`, `6,590,352 ≤ 11,767,696`). -/
theorem shdU1RunErrRes_le_r13 (q R : ℕ) : shdU1RunErrRes q R ≤ shdRunErrRes q R := by
  have hδp : shdU1RunRes_δp ≤ shdRunRes_δp := by
    unfold shdU1RunRes_δp shdRunRes_δp
    exact add_le_add (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _)
      (mul_le_mul_left (by norm_num) _)
  have hδh : shdU1RunRes_δh ≤ shdRunRes_δh := by
    unfold shdU1RunRes_δh shdRunRes_δh
    exact mul_le_mul_right (add_le_add (mul_le_mul_left (by norm_num) _) hδp) _
  have hωp : shdU1RunRes_ωp ≤ shdRunRes_ωp := by
    unfold shdU1RunRes_ωp shdRunRes_ωp
    exact add_le_add (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _)
      (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _)
  have hωh : shdU1RunRes_ωh ≤ shdRunRes_ωh := by
    unfold shdU1RunRes_ωh shdRunRes_ωh
    exact mul_le_mul_right (add_le_add (mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _) hωp) _
  have hεc : shdU1RunRes_εc ≤ shdRunRes_εc := by
    unfold shdU1RunRes_εc shdRunRes_εc
    exact mul_le_mul_left (Nat.cast_le.mpr (by norm_num)) _
  unfold shdU1RunErrRes shdRunErrRes
  refine Finset.sum_le_sum fun j _ => ?_
  unfold wStep
  gcongr

/-- **Conservative W16R2 Shieldstral ZK budget (`T = 2^20` reserve) meets `εzkTarget` up to `R ≤ 2^86`**. -/
theorem shdU1RunErrRes_cap_86 (q R : ℕ) (hR : R ≤ 2 ^ 86) : shdU1RunErrRes q R ≤ εzkTarget q R :=
  (shdU1RunErrRes_le_r13 q R).trans (shdRunErrRes_cap_86 q R hR)

/-- Numeric `hzk` discharge for `shdU1RunErrRes` at `ProductionReadyL`'s `q, R' ≤ 2^64` range. -/
theorem shdU1RunErrRes_hzk (q R' : ℕ) (hq : q ≤ 2 ^ 64) (hR' : R' ≤ 2 ^ 64) :
    shdU1RunErrRes q R' ≤ εzkTarget q R' :=
  (shdU1RunErrRes_le_r13 q R').trans (shdRunErrRes_hzk q R' hq hR')

/-- **Half-target W16R2 Shieldstral ZK budget (`R ≤ 2^85`)** reserving half of `εzkTarget` for OS-RNG transfer. -/
theorem shdU1RunErrRes_half_cap_85 (q R : ℕ) (hR : R ≤ 2 ^ 85) :
    shdU1RunErrRes q R ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121 :=
  (shdU1RunErrRes_le_r13 q R).trans (shdRunErrRes_half_cap_85 q R hR)

/-- **Budget combination for `NativeOsRngIndist` at `εzkTarget`** (`shdU1RunErrRes + εrng ≤ εzkTarget`). -/
theorem shdU1RunErrRes_add_rng_le_target {εrng : ℕ → ℕ → ℝ≥0∞}
    (hεrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      εrng q R' ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121)
    (q R' : ℕ) (hq : q ≤ 2 ^ 64) (hR' : R' ≤ 2 ^ 64) :
    shdU1RunErrRes q R' + εrng q R' ≤ εzkTarget q R' :=
  (add_le_add (shdU1RunErrRes_le_r13 q R') le_rfl).trans (shdRunErrRes_add_rng_le_target hεrng q R' hq hR')

end ShdU1RunReserve

/-! ## 3. Concrete W16R2 84-PCS Level-1 specification (`shdU1_L1Spec`) & two-level `hHV` -/

section ConcreteU1Geometry

/-- W16R2 internal boundary PCS table specification (`B_0..26`: `n = 16384`, `Q = 280`, `32` data rows,
`2` site pairs, `2` prox rows; `38` total rows, `2^15 = 32768` columns). -/
def shdU1_bndSpec : PcsTableSpec where
  n := 2 ^ 14
  Q := 280
  Dat := Fin 32
  Γ := Fin 2
  Salt := Fin (2 ^ 15) → Dig

/-- W16R2 block `A` table specification (`2504` rows = `2280` data + `2*111` site mask + `2` prox, `2^15` cols). -/
def shdU1_blkASpec : PcsTableSpec where
  n := 2 ^ 14
  Q := 280
  Dat := Fin 2280
  Γ := Fin 111
  Salt := Fin (2 ^ 15) → Dig

/-- W16R2 block `H` table specification (`2606` rows = `2514` data + `2` zero-sum `U` + `2*44` site mask + `2` prox,
`2^15` cols). -/
def shdU1_blkHSpec : PcsTableSpec where
  n := 2 ^ 14
  Q := 280
  Dat := Fin 2514
  Γ := Fin 44
  Salt := Fin (2 ^ 15) → Dig

/-- Complete 84-PCS-table Level-1 specification for W16R2 Shieldstral `export_u1` (`TE` + `27` W16R2 boundaries
+ `28` `(A, H)` pairs, reusing R13's identical `TE`, Stage IN-C, and Stage OUT-C specs). -/
def shdU1_L1Spec : ShdL1Spec where
  te := shdP_teSpec
  bnd := fun _ => shdU1_bndSpec
  ah := fun s =>
    if s.val = 0 then ⟨shdP_incASpec, shdP_incHSpec⟩
    else if s.val = 27 then ⟨shdP_outcASpec, shdP_outcHSpec⟩
    else ⟨shdU1_blkASpec, shdU1_blkHSpec⟩

/-- **Exact row counts, hiding mask ranks, and column-byte fit (`8 * rows ≤ 2^20`) across all 84 W16R2 PCS tables**
(`TE: 6`, `B_k: 38`, `IN-C A: 41 / H: 76`, `Blk A: 2504 / H: 2606`, `OUT-C A: 76 / H: 38`). -/
theorem shdU1_L1_rowCounts_and_maskRanks :
    (shdU1_L1Spec.te.stdRows = 6 ∧ shdU1_L1Spec.te.maskRank = 4 ∧ 8 * shdU1_L1Spec.te.stdRows ≤ 2 ^ 20)
    ∧ (∀ k : Fin 27, (shdU1_L1Spec.bnd k).stdRows = 38 ∧ (shdU1_L1Spec.bnd k).maskRank = 6
        ∧ 8 * (shdU1_L1Spec.bnd k).stdRows ≤ 2 ^ 20)
    ∧ (∀ s : Fin 28,
        if s.val = 0 then
          (shdU1_L1Spec.ah s).A.stdRows = 41 ∧ (shdU1_L1Spec.ah s).A.maskRank = 8
            ∧ (shdU1_L1Spec.ah s).H.hRows = 76 ∧ (shdU1_L1Spec.ah s).H.hMaskRank = 10
        else if s.val = 27 then
          (shdU1_L1Spec.ah s).A.stdRows = 76 ∧ (shdU1_L1Spec.ah s).A.maskRank = 60
            ∧ (shdU1_L1Spec.ah s).H.hRows = 38 ∧ (shdU1_L1Spec.ah s).H.hMaskRank = 22
        else
          (shdU1_L1Spec.ah s).A.stdRows = 2504 ∧ (shdU1_L1Spec.ah s).A.maskRank = 224
            ∧ (shdU1_L1Spec.ah s).H.hRows = 2606 ∧ (shdU1_L1Spec.ah s).H.hMaskRank = 92)
    ∧ (∀ s : Fin 28, 8 * (shdU1_L1Spec.ah s).A.stdRows ≤ 2 ^ 20 ∧ 8 * (shdU1_L1Spec.ah s).H.hRows ≤ 2 ^ 20) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [shdU1_L1Spec, shdP_teSpec, PcsTableSpec.stdRows, PcsTableSpec.maskRank]
    simp only [Fintype.card_fin]
    norm_num
  · intro _
    dsimp only [shdU1_L1Spec, shdU1_bndSpec, PcsTableSpec.stdRows, PcsTableSpec.maskRank]
    simp only [Fintype.card_fin]
    norm_num
  · intro s
    by_cases h0 : s.val = 0
    · simp only [ite_eq_left h0, shdU1_L1Spec, shdP_incASpec, shdP_incHSpec,
        PcsTableSpec.stdRows, PcsTableSpec.maskRank, PcsTableSpec.hRows, PcsTableSpec.hMaskRank,
        Fintype.card_fin]
      norm_num
    · by_cases h27 : s.val = 27
      · simp only [ite_eq_right h0, ite_eq_left h27, shdU1_L1Spec, shdP_outcASpec, shdP_outcHSpec,
          PcsTableSpec.stdRows, PcsTableSpec.maskRank, PcsTableSpec.hRows, PcsTableSpec.hMaskRank,
          Fintype.card_fin]
        norm_num
      · simp only [ite_eq_right h0, ite_eq_right h27, shdU1_L1Spec, shdU1_blkASpec, shdU1_blkHSpec,
          PcsTableSpec.stdRows, PcsTableSpec.maskRank, PcsTableSpec.hRows, PcsTableSpec.hMaskRank,
          Fintype.card_fin]
        norm_num
  · intro s
    by_cases h0 : s.val = 0
    · simp only [shdU1_L1Spec, ite_eq_left h0, shdP_incASpec, shdP_incHSpec,
        PcsTableSpec.stdRows, PcsTableSpec.hRows, Fintype.card_fin]
      norm_num
    · by_cases h27 : s.val = 27
      · simp only [shdU1_L1Spec, ite_eq_right h0, ite_eq_left h27, shdP_outcASpec, shdP_outcHSpec,
          PcsTableSpec.stdRows, PcsTableSpec.hRows, Fintype.card_fin]
        norm_num
      · simp only [shdU1_L1Spec, ite_eq_right h0, ite_eq_right h27, shdU1_blkASpec, shdU1_blkHSpec,
          PcsTableSpec.stdRows, PcsTableSpec.hRows, Fintype.card_fin]
        norm_num

/-- W16R2 and R13 share the exact same 23-slot shape list by `rfl`, so `shdP_L2Spec` applies verbatim. -/
theorem shdU1_slots_eq_r13 : Exec.Block.W16R2.shieldSlots = Exec.Block.R13.shieldSlots := rfl

/-- The concrete two-level W16R2 Shieldstral view-coin space satisfies `2^512 ∣ |ShdViewCoins|`. -/
theorem dvd_512_shdU1ViewCoins :
    2 ^ 512 ∣ Fintype.card (ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec) := by
  refine dvd_512_shdViewCoins_gen GF shdP_K shdU1_L1Spec shdP_L2Spec ?_
  have he : shdU1_L1Spec.te.Salt ≃ (Fin (2 ^ 11) → Dig) :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr he, Fintype.card_fun, Fintype.card_fin, card_dig_eq, ← pow_mul]
  exact pow_dvd_pow 2 (show 512 ≤ 256 * 2 ^ 11 by norm_num)

/-- **Concrete W16R2 Shieldstral `export_u1` full-run two-level `hHV` specialization** at
`(shdU1_L1Spec, shdP_L2Spec)`. -/
theorem shdU1_full_twoLevel_hHV {S : ZK60.Block.BlockShape} {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    (R : ClassifyRunPublicP S) (Lq k : ℕ)
    (prog : {x // (classifyModelP R).admissible x} → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (G : (Fin k → Dig) → Prop)
    (π : Coins → ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec)
    (hπ : (PMF.uniformOfFintype Coins).map π = PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec))
    (ks : ℕ → (v : Fin k → Dig) → ¬ G v → ShdL1OpenK)
    (qs : ℕ → (v : Fin k → Dig) → ¬ G v → (Fin 28 → ℕ))
    (hc : ℕ → (v : Fin k → Dig) → ¬ G v → ShdHostCoeffs shdP_K)
    (D1 : (verdict : ℕ) → (v : Fin k → Dig) → (hg : ¬ G v) →
      ShdL1Data GF shdP_K (AdmAt R verdict) shdU1_L1Spec (ks verdict v hg))
    (D2 : (verdict : ℕ) → (v : Fin k → Dig) → (hg : ¬ G v) → (s : Fin 28) →
      ShdSegL2Data GF shdP_K (AdmAt R verdict) (ShdL1Coins GF shdU1_L1Spec)
        (ShdL1View GF shdP_K shdU1_L1Spec (ks verdict v hg))
        (D1 verdict v hg).view (shdSegKind s) (shdSegHosts (hc verdict v hg) s) shdP_U (7 : GF)
        (shdP_L2Spec s) (qs verdict v hg s))
    (Rc : (verdict : ℕ) → (v : Fin k → Dig) → (hg : ¬ G v) →
      ShdView GF shdP_K shdU1_L1Spec shdP_L2Spec (ks verdict v hg) (qs verdict v hg) → ClsStmt Hdr × ClsReceipt)
    (hout : ∀ (verdict : ℕ) (y : AdmAt R verdict) (c : Coins) (v : Fin k → Dig) (hg : ¬ G v),
      PProg.outOf (prog y.1 c) v =
        Rc verdict v hg ((D1 verdict v hg).view y (π c).1, fun s => (D2 verdict v hg s).view y (π c).1 ((π c).2 s))) :
    ∀ x x' : {x // (classifyModelP R).admissible x},
      (classifySpecP R x.1).getD 0 = (classifySpecP R x'.1).getD 0 →
      ∀ v : Fin k → Dig, ¬ G v →
        (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (prog x c) v)
          = (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (prog x' c) v) :=
  shdP_twoLevel_hHV R Lq k prog G shdU1_L1Spec shdP_L2Spec π hπ ks qs hc D1 D2 Rc hout

end ConcreteU1Geometry

/-! ## 4. W16R2 visibility spec (`ShdU1RunVisSpec`), `shdU1_zk_of_prog_res`, and exact rate discharges -/

section ShdU1VisAndRates

/-- `shdP_zkPad` is disjoint from `ShdRunDepSet` at W16R2's `shdU1_runDomain` (`length = 73 ≠ 37`). -/
theorem shdU1_zkPad_notMem_depSet (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    (shape : List UInt8) (idx : ℕ) (prev : Dig) :
    shdP_zkPad Lq hL20 idx prev ∉ ShdRunDepSet Lq tag key shdU1_runDomain shape :=
  shdP_zkPad_notMem_depSet Lq hL20 tag key shdU1_runDomain shape
    (by rw [shdU1_runDomain_length]; norm_num) idx prev

/-- **Full-run simulator visibility specification** for a W16R2 Shieldstral `PProg` at `k = shdU1_zkResPts`:
splits every non-refused (`¬ G v`) point index `i` into visible internal Merkle nodes, visible transcript / pad
points, and opened Merkle leaves, leaving ONLY unopened Merkle leaves hidden when `¬ G v`. -/
structure ShdU1RunVisSpec {X Coins Hdr : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (prog : X → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)) (refused : ClsStmt Hdr) where
  G : (Fin shdU1_zkResPts → Dig) → Prop
  isVisibleAt : (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → Prop
  vp : ClsStmt Hdr × ClsReceipt → (QB Lq → Dig) → (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → QB Lq
  hvis_ok : ∀ x c H v i, ¬ G v → isVisibleAt v i →
    PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i = vp (PProg.outOf (prog x c) v) H v i
  href : ∀ x c v, G v → PProg.outOf (prog x c) v = (refused, [])

/-- Effective visibility predicate `¬ G v ∧ isVisibleAt v i` satisfying `hvisG`, `hvis`, `hrefG`. -/
def ShdU1RunVisSpec.vis {X Coins Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {prog : X → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)} {refused : ClsStmt Hdr}
    (V : ShdU1RunVisSpec Lq hL20 prog refused) (v : Fin shdU1_zkResPts → Dig) (i : Fin shdU1_zkResPts) : Prop :=
  ¬ V.G v ∧ V.isVisibleAt v i

theorem ShdU1RunVisSpec.hvisG {X Coins Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {prog : X → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)} {refused : ClsStmt Hdr}
    (V : ShdU1RunVisSpec Lq hL20 prog refused) :
    ∀ v i, V.G v → ¬ V.vis v i :=
  fun _ _ hg hv => hv.1 hg

theorem ShdU1RunVisSpec.hvis {X Coins Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {prog : X → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)} {refused : ClsStmt Hdr}
    (V : ShdU1RunVisSpec Lq hL20 prog refused) :
    ∀ x c H v i, V.vis v i →
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i = V.vp (PProg.outOf (prog x c) v) H v i :=
  fun x c H v i hv => V.hvis_ok x c H v i hv.1 hv.2

theorem ShdU1RunVisSpec.hrefG {X Coins Hdr : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
    {prog : X → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt)} {refused : ClsStmt Hdr}
    (V : ShdU1RunVisSpec Lq hL20 prog refused) :
    ∀ x c v, V.G v → PProg.outOf (prog x c) v = (refused, []) :=
  V.href

open Classical in
/-- **Direct bridge into `RunShieldOpenShell.classifyP_zk_of_prog_model` at `shdU1RunErrRes`**:
discharges `hres` via `DepAbsorbed`, lifts `PtLE shdU1_zkPts` to `shdU1_zkResPts = 6,590,352`, and wires
`shdP_zkPad` and `ShdRunDepSet` directly into the W16R2 `T = 2^20` budget. -/
theorem shdU1_zk_of_prog_res {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tag : MTag) (key : Option Dig)
    (domain shape : List UInt8) (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt)
    (prog : {x // (classifyModelP R).admissible x} → Coins → PProg (QB Lq) Dig (ClsStmt Hdr × ClsReceipt))
    (hprog : ∀ H (x : {x // (classifyModelP R).admissible x}) c,
      (prog x c).run H = (classifyProtocolP R Lq V P Cin h64 hr base).prove H () x.1 c)
    (hk : ∀ x c, (prog x c).PtLE shdU1_zkPts)
    (habs : ∀ x c, DepAbsorbed (prog x c))
    (hq : ∀ x c, (prog x c).QLE shdU1_zkQueries)
    (hdep : ∀ x c, (prog x c).DepIn (ShdRunDepSet Lq tag key domain shape))
    (vis : (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → Prop)
    (vp : ClsStmt Hdr × ClsReceipt → (QB Lq → Dig) → (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → QB Lq)
    (hvis : ∀ x c H v i, vis v i →
      PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i = vp (PProg.outOf (prog x c) v) H v i)
    (G : (Fin shdU1_zkResPts → Dig) → Prop) (hvisG : ∀ v i, G v → ¬ vis v i)
    (hrefG : ∀ x c v, G v → PProg.outOf (prog x c) v = (P.refused, []))
    (hHV : ∀ x x' : {x // (classifyModelP R).admissible x},
      (classifySpecP R x.1).getD 0 = (classifySpecP R x'.1).getD 0 → ∀ v : Fin shdU1_zkResPts → Dig, ¬ G v →
        (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (prog x c) v)
          = (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (prog x' c) v))
    (Kf KUf : QB Lq → ℕ) (Km KUm Wp Wpa Kc : ℕ)
    (hKm : ∀ z, Kf z ≤ Km) (hKUm : ∀ z, KUf z ≤ KUm)
    (hwb : ∀ x c, WB Kf (prog x c).oc Wp) (hwba : ∀ x c, WB KUf (prog x c).oc Wpa)
    (hKw : ∀ x (H : QB Lq → Dig) z, (Finset.univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      ∃ i, PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i = z)).card ≤ Kf z)
    (hKc : ∀ x (H : QB Lq → Dig), (Finset.univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      ¬ Function.Injective (PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2)
        ∨ ∃ i, PProg.ptsOf (shdP_zkPad Lq hL20) (prog x s.1) H s.2 i
          ∈ ShdRunDepSet Lq tag key domain shape)).card ≤ Kc)
    (hKG : ∀ z, Kf z ≤ Fintype.card (Fin shdU1_zkResPts → Dig) * KUf z)
    (hUw : ∀ x (H : QB Lq → Dig) (v : Fin shdU1_zkResPts → Dig), ¬ G v →
      ∀ (Zs : (ClsStmt Hdr × ClsReceipt) → Finset (QB Lq)) (Wt : ℕ), (∀ o, ∑ z ∈ Zs o, KUf z ≤ Wt) →
      (Finset.univ.filter (fun c => ∃ i, ¬ vis v i
        ∧ PProg.ptsOf (shdP_zkPad Lq hL20) (prog x c) H v i ∈ Zs (PProg.outOf (prog x c) v))).card ≤ Wt)
    (hrδp : (Km : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_δp)
    (hrωp : (Wp : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_ωp)
    (hrεc : (Kc : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_εc)
    (hrδh : ((2 * KUm : ℕ) : ℝ≥0∞) / Fintype.card Coins ≤ shdU1RunRes_δh)
    (hrωh : ((2 * Wpa : ℕ) : ℝ≥0∞) / Fintype.card Coins ≤ shdU1RunRes_ωh) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr base) shdU1RunErrRes :=
  classifyP_zk_of_prog_model R Lq V P Cin h64 hr base prog hprog shdU1_zkResPts
    (fun x c => shdU1_zkProg_ptLE_res (hk x c))
    (fun x c H' v => hres_of_depAbsorbed (habs x c) H' v)
    shdU1_zkQueries hq (shdP_zkPad Lq hL20)
    (fun _ _ => ShdRunDepSet Lq tag key domain shape) hdep
    vis vp hvis G hvisG hrefG hHV Kf KUf Km KUm Wp Wpa Kc hKm hKUm hwb hwba hKw hKc hKG hUw
    shdU1RunRes_δp shdU1RunRes_ωp shdU1RunRes_δh shdU1RunRes_ωh shdU1RunRes_εc hrδp hrωp hrεc hrδh hrωh

/-! ### Exact W16R2 zero-rounding-loss weights and ENNReal rate discharges -/

/-- Exact value-vector space cardinality `|Fin shdU1_zkResPts → Dig|`. -/
def shdU1NV : ℕ := Fintype.card (Fin shdU1_zkResPts → Dig)

theorem shdU1NV_pos : 0 < shdU1NV := Fintype.card_pos

/-- Per-query before-request hit weight `shdU1Kf` matching `shdU1RunErrRes` (`0` on `.dep` `colDigest`). -/
def shdU1Kf (Coins : Type) [Fintype Coins] {Lq : ℕ} (tag : MTag) (key : Option Dig) (z : QB Lq) : ℕ :=
  match shdQKind tag key z with
  | .tr   => shdU1_zkResT * shdM256 Coins * shdU1NV
  | .leaf => shdU1_zkLeaves * shdM256 Coins * shdU1NV
  | .node => shdU1_zkNodes * shdM512 Coins * shdU1NV
  | .dep  => 0

/-- Per-query after-request hit weight `shdU1KUf` matching `shdU1RunErrRes` (`0` on `.dep` `colDigest`). -/
def shdU1KUf (Coins : Type) [Fintype Coins] {Lq : ℕ} (tag : MTag) (key : Option Dig) (z : QB Lq) : ℕ :=
  match shdQKind tag key z with
  | .tr   => shdU1_zkResT * shdM256 Coins
  | .leaf => shdU1_zkLeaves * shdM256 Coins
  | .node => shdU1_zkNodes * shdM512 Coins
  | .dep  => 0

/-- Exact worst-case per-query weights, prover-query weighted budgets, and collision budget for `shdU1RunErrRes`. -/
def shdU1Km (Coins : Type) [Fintype Coins] : ℕ :=
  (shdU1_zkResT + shdU1_zkLeaves) * shdM256 Coins * shdU1NV + shdU1_zkNodes * shdM512 Coins * shdU1NV

def shdU1KUm (Coins : Type) [Fintype Coins] : ℕ :=
  (shdU1_zkResT + shdU1_zkLeaves) * shdM256 Coins + shdU1_zkNodes * shdM512 Coins

def shdU1Wp (Coins : Type) [Fintype Coins] : ℕ :=
  (shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves) * shdM256 Coins * shdU1NV
    + (shdU1_zkNodes * shdU1_zkNodes) * shdM512 Coins * shdU1NV

def shdU1Wpa (Coins : Type) [Fintype Coins] : ℕ :=
  (shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves) * shdM256 Coins
    + (shdU1_zkNodes * shdU1_zkNodes) * shdM512 Coins

def shdU1Kc (Coins : Type) [Fintype Coins] : ℕ :=
  (shdU1_zkResPts * shdU1_zkResPts) * shdM256 Coins * shdU1NV

theorem shdU1Km_ge (Coins : Type) [Fintype Coins] {Lq : ℕ} (tag : MTag) (key : Option Dig) (z : QB Lq) :
    shdU1Kf Coins tag key z ≤ shdU1Km Coins := by
  unfold shdU1Kf shdU1Km
  cases shdQKind tag key z <;> dsimp only
  · have h : shdU1_zkResT * shdM256 Coins * shdU1NV
        ≤ (shdU1_zkResT + shdU1_zkLeaves) * shdM256 Coins * shdU1NV :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact h.trans (Nat.le_add_right _ _)
  · have h : shdU1_zkLeaves * shdM256 Coins * shdU1NV
        ≤ (shdU1_zkResT + shdU1_zkLeaves) * shdM256 Coins * shdU1NV :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    exact h.trans (Nat.le_add_right _ _)
  · exact Nat.le_add_left _ _
  · exact Nat.zero_le _

theorem shdU1KUm_ge (Coins : Type) [Fintype Coins] {Lq : ℕ} (tag : MTag) (key : Option Dig) (z : QB Lq) :
    shdU1KUf Coins tag key z ≤ shdU1KUm Coins := by
  unfold shdU1KUf shdU1KUm
  cases shdQKind tag key z <;> dsimp only
  · exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
  · exact Nat.le_add_left _ _
  · exact Nat.zero_le _

theorem shdU1KG (Coins : Type) [Fintype Coins] {Lq : ℕ} (tag : MTag) (key : Option Dig) (z : QB Lq) :
    shdU1Kf Coins tag key z ≤ Fintype.card (Fin shdU1_zkResPts → Dig) * shdU1KUf Coins tag key z := by
  unfold shdU1Kf shdU1KUf shdU1NV
  cases shdQKind tag key z <;> dsimp only <;> exact le_of_eq (by ring)

/-- Discharge `hwb` for `shdU1Kf` directly from `PProg.KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes`. -/
theorem shdU1_hwb_of_kCount (Coins : Type) [Fintype Coins] {Lq : ℕ} {α : Type} {tag : MTag} {key : Option Dig}
    {p : PProg (QB Lq) Dig α} (hkc : p.KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes) :
    WB (shdU1Kf Coins tag key) p.oc (shdU1Wp Coins) := by
  have hwb := hkc.toWB (wt := shdU1Kf Coins tag key)
    (wT := shdU1_zkResT * shdM256 Coins * shdU1NV)
    (wL := shdU1_zkLeaves * shdM256 Coins * shdU1NV)
    (wN := shdU1_zkNodes * shdM512 Coins * shdU1NV)
    (fun z hz => by simp [shdU1Kf, hz])
    (fun z hz => by simp [shdU1Kf, hz])
    (fun z hz => by simp [shdU1Kf, hz])
    (fun z hz => by simp [shdU1Kf, hz])
  exact hwb.mono (le_of_eq (by unfold shdU1Wp; ring))

/-- Discharge `hwba` for `shdU1KUf` directly from `PProg.KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes`. -/
theorem shdU1_hwba_of_kCount (Coins : Type) [Fintype Coins] {Lq : ℕ} {α : Type} {tag : MTag} {key : Option Dig}
    {p : PProg (QB Lq) Dig α} (hkc : p.KCount tag key shdU1_zkResT shdU1_zkLeaves shdU1_zkNodes) :
    WB (shdU1KUf Coins tag key) p.oc (shdU1Wpa Coins) := by
  have hwb := hkc.toWB (wt := shdU1KUf Coins tag key)
    (wT := shdU1_zkResT * shdM256 Coins)
    (wL := shdU1_zkLeaves * shdM256 Coins)
    (wN := shdU1_zkNodes * shdM512 Coins)
    (fun z hz => by simp [shdU1KUf, hz])
    (fun z hz => by simp [shdU1KUf, hz])
    (fun z hz => by simp [shdU1KUf, hz])
    (fun z hz => by simp [shdU1KUf, hz])
  exact hwb.mono (le_of_eq (by unfold shdU1Wpa; ring))

open Classical in
/-- **Exact W16R2 `hKw` discharge from per-kind point counts and per-point freshness** (`2^-256` on `.tr`/`.leaf`,
`2^-512` on `.node`, `0` `.dep` points). -/
theorem hKw_of_shdU1QKind {Coins : Type} [Fintype Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins)
    {Lq : ℕ} (tag : MTag) (key : Option Dig)
    (pts : Coins × (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → QB Lq)
    (kOf : Fin shdU1_zkResPts → ShdQKind)
    (hkind : ∀ s i, shdQKind tag key (pts s i) = kOf i)
    (hcntT : (univ.filter (fun i => kOf i = .tr)).card ≤ shdU1_zkResT)
    (hcntL : (univ.filter (fun i => kOf i = .leaf)).card ≤ shdU1_zkLeaves)
    (hcntN : (univ.filter (fun i => kOf i = .node)).card ≤ shdU1_zkNodes)
    (hcntD : (univ.filter (fun i => kOf i = .dep)).card = 0)
    (hfreshT : ∀ i, kOf i = .tr → ∀ z,
      2 ^ 256 * (univ.filter (fun s => pts s i = z)).card ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)))
    (hfreshL : ∀ i, kOf i = .leaf → ∀ z,
      2 ^ 256 * (univ.filter (fun s => pts s i = z)).card ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)))
    (hfreshN : ∀ i, kOf i = .node → ∀ z,
      2 ^ 512 * (univ.filter (fun s => pts s i = z)).card ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)))
    (z : QB Lq) :
    (univ.filter (fun s => ∃ i, pts s i = z)).card ≤ shdU1Kf Coins tag key z := by
  have hprod256 : Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) = 2 ^ 256 * (shdM256 Coins * shdU1NV) := by
    rw [Fintype.card_prod, ← shdM256_mul Coins h512, shdU1NV, Nat.mul_assoc]
  have hprod512 : Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) = 2 ^ 512 * (shdM512 Coins * shdU1NV) := by
    rw [Fintype.card_prod, ← shdM512_mul Coins h512, shdU1NV, Nat.mul_assoc]
  let κ : ShdQKind → ℕ := fun
    | .tr   => shdM256 Coins * shdU1NV
    | .leaf => shdM256 Coins * shdU1NV
    | .node => shdM512 Coins * shdU1NV
    | .dep  => 0
  have hκ : ∀ i, (univ.filter (fun s => pts s i = z)).card ≤ κ (kOf i) := by
    intro i
    cases hk : kOf i
    · have h1 : 2 ^ 256 * (univ.filter (fun s => pts s i = z)).card ≤ 2 ^ 256 * (shdM256 Coins * shdU1NV) := by
        rw [← hprod256]; exact hfreshT i hk z
      exact Nat.le_of_mul_le_mul_left h1 (pow_pos Nat.zero_lt_two 256)
    · have h1 : 2 ^ 256 * (univ.filter (fun s => pts s i = z)).card ≤ 2 ^ 256 * (shdM256 Coins * shdU1NV) := by
        rw [← hprod256]; exact hfreshL i hk z
      exact Nat.le_of_mul_le_mul_left h1 (pow_pos Nat.zero_lt_two 256)
    · have h1 : 2 ^ 512 * (univ.filter (fun s => pts s i = z)).card ≤ 2 ^ 512 * (shdM512 Coins * shdU1NV) := by
        rw [← hprod512]; exact hfreshN i hk z
      exact Nat.le_of_mul_le_mul_left h1 (pow_pos Nat.zero_lt_two 512)
    · have hmem : i ∈ univ.filter (fun j => kOf j = .dep) := Finset.mem_filter.mpr ⟨mem_univ _, hk⟩
      have hpos : 0 < (univ.filter (fun j => kOf j = .dep)).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
  have hhit := ZKHonest.hit_card_by_label pts (shdQKind tag key) kOf hkind z κ hκ
  refine hhit.trans ?_
  unfold shdU1Kf
  cases shdQKind tag key z <;> dsimp only [κ]
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcntT
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcntL
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcntN
  · rw [hcntD, Nat.zero_mul]

open Classical in
/-- **Exact W16R2 `hKc` discharge from pairwise `2^-256` collision bounds and per-point `2^-256` dep-hit bounds**. -/
theorem hKc_of_shdU1Pairs {Coins : Type} [Fintype Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins)
    {Lq : ℕ} (Dep : Set (QB Lq))
    (pts : Coins × (Fin shdU1_zkResPts → Dig) → Fin shdU1_zkResPts → QB Lq)
    (hpairs : ∀ i j : Fin shdU1_zkResPts, i ≠ j →
      2 ^ 256 * (univ.filter (fun s => pts s i = pts s j)).card ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)))
    (hdeps : ∀ i : Fin shdU1_zkResPts,
      2 ^ 256 * (univ.filter (fun s => pts s i ∈ Dep)).card ≤ Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))) :
    (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
      ¬ Function.Injective (pts s) ∨ ∃ i, pts s i ∈ Dep)).card ≤ shdU1Kc Coins := by
  have hprod256 : Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) = 2 ^ 256 * (shdM256 Coins * shdU1NV) := by
    rw [Fintype.card_prod, ← shdM256_mul Coins h512, shdU1NV, Nat.mul_assoc]
  let offDiag : Finset (Fin shdU1_zkResPts × Fin shdU1_zkResPts) :=
    univ.filter (fun p => p.1 ≠ p.2)
  let diag : Finset (Fin shdU1_zkResPts × Fin shdU1_zkResPts) :=
    univ.filter (fun p => p.1 = p.2)
  have hdisj : Disjoint offDiag diag :=
    Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
  have hunion : offDiag ∪ diag = (univ : Finset (Fin shdU1_zkResPts × Fin shdU1_zkResPts)) := by
    ext p
    simp only [offDiag, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (or_comm.mp (Classical.em (p.1 = p.2)))
  have hdiag_card : diag.card = shdU1_zkResPts := by
    have hbij : diag = (univ : Finset (Fin shdU1_zkResPts)).image (fun i => (i, i)) := by
      ext ⟨a, b⟩
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨i, h1, h2⟩ => h1.symm.trans h2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
  have hoff_sum : offDiag.card + shdU1_zkResPts = shdU1_zkResPts * shdU1_zkResPts := by
    calc offDiag.card + shdU1_zkResPts
        = offDiag.card + diag.card := by rw [hdiag_card]
      _ = (offDiag ∪ diag).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = shdU1_zkResPts * shdU1_zkResPts := by rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsub : univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
        ¬ Function.Injective (pts s) ∨ ∃ i, pts s i ∈ Dep)
      ⊆ offDiag.biUnion (fun p => univ.filter (fun s => pts s p.1 = pts s p.2))
        ∪ (univ : Finset (Fin shdU1_zkResPts)).biUnion (fun i => univ.filter (fun s => pts s i ∈ Dep)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_union, Finset.mem_biUnion, offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs with hni | ⟨i, hi⟩
    · by_contra hno
      apply hni
      intro i j hij
      by_contra hne
      exact hno (Or.inl ⟨(i, j), hne, hij⟩)
    · exact Or.inr ⟨i, hi⟩
  have hpair_le : ∀ p ∈ offDiag,
      (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) => pts s p.1 = pts s p.2)).card
        ≤ shdM256 Coins * shdU1NV := by
    intro p hp
    have hpne : p.1 ≠ p.2 := by
      simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
    exact Nat.le_of_mul_le_mul_left (by rw [← hprod256]; exact hpairs p.1 p.2 hpne) (Nat.two_pow_pos 256)
  have hdep_le : ∀ i : Fin shdU1_zkResPts,
      (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) => pts s i ∈ Dep)).card
        ≤ shdM256 Coins * shdU1NV := fun i =>
    Nat.le_of_mul_le_mul_left (by rw [← hprod256]; exact hdeps i) (Nat.two_pow_pos 256)
  calc (univ.filter (fun s : Coins × (Fin shdU1_zkResPts → Dig) =>
          ¬ Function.Injective (pts s) ∨ ∃ i, pts s i ∈ Dep)).card
      ≤ (offDiag.biUnion (fun p => univ.filter (fun s => pts s p.1 = pts s p.2))).card
          + ((univ : Finset (Fin shdU1_zkResPts)).biUnion (fun i => univ.filter (fun s => pts s i ∈ Dep))).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ (∑ p ∈ offDiag, (univ.filter (fun s => pts s p.1 = pts s p.2)).card)
          + (∑ i : Fin shdU1_zkResPts, (univ.filter (fun s => pts s i ∈ Dep)).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ _p ∈ offDiag, shdM256 Coins * shdU1NV)
          + (∑ _i : Fin shdU1_zkResPts, shdM256 Coins * shdU1NV) :=
        Nat.add_le_add (Finset.sum_le_sum hpair_le) (Finset.sum_le_sum fun i _ => hdep_le i)
    _ = (offDiag.card + shdU1_zkResPts) * (shdM256 Coins * shdU1NV) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, smul_eq_mul, ← Nat.add_mul]
    _ = shdU1Kc Coins := by
        rw [hoff_sum]; unfold shdU1Kc; ring

open Classical in
private theorem hUw_of_u1HiddenLeaves_gen {M : ℕ} {Coins Out : Type} [Fintype Coins] [Nonempty Coins]
    (h512 : 2 ^ 512 ∣ Fintype.card Coins)
    {Lq : ℕ} (tag : MTag) (key : Option Dig)
    (vis : Fin M → Prop)
    (pts : Coins → Fin M → QB Lq)
    (out : Coins → Out)
    (hleaf : ∀ c i, ¬ vis i → shdQKind tag key (pts c i) = .leaf)
    (hhid_card : (univ.filter (fun i : Fin M => ¬ vis i)).card ≤ shdU1_zkLeaves)
    (hcond : ∀ i, ¬ vis i → ∀ o z,
      2 ^ 256 * (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card
        ≤ (univ.filter (fun c : Coins => out c = o)).card)
    (Zs : Out → Finset (QB Lq)) (Wt : ℕ)
    (hWt : ∀ o, ∑ z ∈ Zs o, shdU1KUf Coins tag key z ≤ Wt) :
    (univ.filter (fun c : Coins => ∃ i, ¬ vis i ∧ pts c i ∈ Zs (out c))).card ≤ Wt := by
  let S : Finset Coins := univ.filter (fun c => ∃ i, ¬ vis i ∧ pts c i ∈ Zs (out c))
  let hid : Finset (Fin M) := univ.filter (fun i => ¬ vis i)
  let Os : Finset Out := (univ : Finset Coins).image out
  have hS_fib : S.card = ∑ o ∈ Os, (S.filter (fun c => out c = o)).card :=
    Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_image_of_mem out (mem_univ c)
  have hU_fib : Fintype.card Coins = ∑ o ∈ Os, (univ.filter (fun c : Coins => out c = o)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_image_of_mem out (mem_univ c)
  have hfib_le : ∀ o ∈ Os,
      Fintype.card Coins * (S.filter (fun c => out c = o)).card
        ≤ Wt * (univ.filter (fun c : Coins => out c = o)).card := by
    intro o _
    let Zleaf : Finset (QB Lq) := (Zs o).filter (fun z => shdQKind tag key z = .leaf)
    have hsub : S.filter (fun c => out c = o)
        ⊆ hid.biUnion (fun i => Zleaf.biUnion (fun z => univ.filter (fun c => out c = o ∧ pts c i = z))) := by
      intro c hc
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      have hco : out c = o := (Finset.mem_filter.mp hc).2
      obtain ⟨i, hni, hmem⟩ := (Finset.mem_filter.mp hcS).2
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hni⟩,
        Finset.mem_biUnion.mpr ⟨pts c i, Finset.mem_filter.mpr ⟨by rwa [← hco], hleaf c i hni⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, hco, rfl⟩⟩⟩
    have hcard_o : (S.filter (fun c => out c = o)).card
        ≤ ∑ i ∈ hid, ∑ z ∈ Zleaf, (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card := by
      calc (S.filter (fun c => out c = o)).card
          ≤ (hid.biUnion (fun i => Zleaf.biUnion (fun z => univ.filter (fun c => out c = o ∧ pts c i = z)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i ∈ hid, (Zleaf.biUnion (fun z => univ.filter (fun c => out c = o ∧ pts c i = z))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ hid, ∑ z ∈ Zleaf, (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    have h256 : 2 ^ 256 * (S.filter (fun c => out c = o)).card
        ≤ shdU1_zkLeaves * (Zleaf.card * (univ.filter (fun c : Coins => out c = o)).card) := by
      calc 2 ^ 256 * (S.filter (fun c => out c = o)).card
          ≤ 2 ^ 256 * ∑ i ∈ hid, ∑ z ∈ Zleaf, (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card :=
            Nat.mul_le_mul_left _ hcard_o
        _ = ∑ i ∈ hid, ∑ z ∈ Zleaf, 2 ^ 256 * (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ hid, ∑ _z ∈ Zleaf, (univ.filter (fun c : Coins => out c = o)).card := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z _ =>
              hcond i (Finset.mem_filter.mp hi).2 o z
        _ = hid.card * (Zleaf.card * (univ.filter (fun c : Coins => out c = o)).card) := by
            simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ shdU1_zkLeaves * (Zleaf.card * (univ.filter (fun c : Coins => out c = o)).card) :=
            Nat.mul_le_mul_right _ hhid_card
    have hZsum : Zleaf.card * (shdU1_zkLeaves * shdM256 Coins) ≤ Wt := by
      have h1 : Zleaf.card * (shdU1_zkLeaves * shdM256 Coins) = ∑ z ∈ Zleaf, shdU1KUf Coins tag key z := by
        have hconst : ∑ z ∈ Zleaf, shdU1KUf Coins tag key z = ∑ _z ∈ Zleaf, shdU1_zkLeaves * shdM256 Coins :=
          Finset.sum_congr rfl fun z hz => by
            unfold shdU1KUf; rw [(Finset.mem_filter.mp hz).2]
        rw [hconst, Finset.sum_const, smul_eq_mul]
      rw [h1]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hWt o)
    calc Fintype.card Coins * (S.filter (fun c => out c = o)).card
        = shdM256 Coins * (2 ^ 256 * (S.filter (fun c => out c = o)).card) := by
          rw [← shdM256_mul Coins h512]; ring
      _ ≤ shdM256 Coins * (shdU1_zkLeaves * (Zleaf.card * (univ.filter (fun c : Coins => out c = o)).card)) :=
          Nat.mul_le_mul_left _ h256
      _ = (Zleaf.card * (shdU1_zkLeaves * shdM256 Coins)) * (univ.filter (fun c : Coins => out c = o)).card := by ring
      _ ≤ Wt * (univ.filter (fun c : Coins => out c = o)).card := Nat.mul_le_mul_right _ hZsum
  have htotal : Fintype.card Coins * S.card ≤ Fintype.card Coins * Wt := by
    calc Fintype.card Coins * S.card
        = ∑ o ∈ Os, Fintype.card Coins * (S.filter (fun c => out c = o)).card := by
          rw [hS_fib, Finset.mul_sum]
      _ ≤ ∑ o ∈ Os, Wt * (univ.filter (fun c : Coins => out c = o)).card := Finset.sum_le_sum hfib_le
      _ = Wt * Fintype.card Coins := by rw [← Finset.mul_sum, hU_fib]
      _ = Fintype.card Coins * Wt := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left htotal Fintype.card_pos

open Classical in
/-- **Zero-rounding-loss W16R2 `hUw` discharge from unopened-leaf conditional salt freshness**:
cancels `Fintype.card Coins = 2^256 * shdM256 Coins` exactly with zero division rounding. -/
theorem hUw_of_u1HiddenLeaves {Coins Out : Type} [Fintype Coins] [Nonempty Coins]
    (h512 : 2 ^ 512 ∣ Fintype.card Coins)
    {Lq : ℕ} (tag : MTag) (key : Option Dig)
    (vis : Fin shdU1_zkResPts → Prop)
    (pts : Coins → Fin shdU1_zkResPts → QB Lq)
    (out : Coins → Out)
    (hleaf : ∀ c i, ¬ vis i → shdQKind tag key (pts c i) = .leaf)
    (hhid_card : (univ.filter (fun i : Fin shdU1_zkResPts => ¬ vis i)).card ≤ shdU1_zkLeaves)
    (hcond : ∀ i, ¬ vis i → ∀ o z,
      2 ^ 256 * (univ.filter (fun c : Coins => out c = o ∧ pts c i = z)).card
        ≤ (univ.filter (fun c : Coins => out c = o)).card)
    (Zs : Out → Finset (QB Lq)) (Wt : ℕ)
    (hWt : ∀ o, ∑ z ∈ Zs o, shdU1KUf Coins tag key z ≤ Wt) :
    (univ.filter (fun c : Coins => ∃ i, ¬ vis i ∧ pts c i ∈ Zs (out c))).card ≤ Wt :=
  hUw_of_u1HiddenLeaves_gen h512 tag key vis pts out hleaf hhid_card hcond Zs Wt hWt

/-! ### Exact ENNReal rate discharges for `shdU1RunErrRes` -/

private theorem ennreal_mul_div_two_pow_u1 {a m k : ℕ} (hm : 0 < m) :
    ((a * m : ℕ) : ℝ≥0∞) / ((2 ^ k * m : ℕ) : ℝ≥0∞) = (a : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ hm0 (ENNReal.natCast_ne_top m),
    div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

private theorem shdU1_card_prod256 (Coins : Type) [Fintype Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) = 2 ^ 256 * (shdM256 Coins * shdU1NV) := by
  rw [Fintype.card_prod, ← shdM256_mul Coins h512, shdU1NV, Nat.mul_assoc]

private theorem shdU1_card_prod512 (Coins : Type) [Fintype Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) = 2 ^ 512 * (shdM512 Coins * shdU1NV) := by
  rw [Fintype.card_prod, ← shdM512_mul Coins h512, shdU1NV, Nat.mul_assoc]

private theorem shdU1_num_T : shdU1_zkResT = 1048576 := by unfold shdU1_zkResT; norm_num
private theorem shdU1_num_L : shdU1_zkLeaves = 2770944 := shdU1_zkProg_counts.2.1
private theorem shdU1_num_N : shdU1_zkNodes = 2770832 := shdU1_zkProg_counts.2.2.1

/-- Exact before-request rate `shdU1Km / |Coins × V| ≤ shdU1RunRes_δp`. -/
theorem shdU1_hrδp (Coins : Type) [Fintype Coins] [Nonempty Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    (shdU1Km Coins : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_δp := by
  have h1 : (((shdU1_zkResT + shdU1_zkLeaves) * (shdM256 Coins * shdU1NV) : ℕ) : ℝ≥0∞)
      / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
      = ((shdU1_zkResT + shdU1_zkLeaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 := by
    rw [shdU1_card_prod256 Coins h512, ennreal_mul_div_two_pow_u1 (Nat.mul_pos (shdM256_pos Coins h512) shdU1NV_pos)]
  have h2 : ((shdU1_zkNodes * (shdM512 Coins * shdU1NV) : ℕ) : ℝ≥0∞)
      / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
      = (shdU1_zkNodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512 := by
    rw [shdU1_card_prod512 Coins h512, ennreal_mul_div_two_pow_u1 (Nat.mul_pos (shdM512_pos Coins h512) shdU1NV_pos)]
  unfold shdU1Km shdU1RunRes_δp
  rw [Nat.cast_add, ENNReal.add_div, Nat.mul_assoc, Nat.mul_assoc, h1, h2, shdU1_num_T, shdU1_num_L, shdU1_num_N,
    Nat.cast_ofNat]

/-- Exact before-request prover-query weight rate `shdU1Wp / |Coins × V| ≤ shdU1RunRes_ωp`. -/
theorem shdU1_hrωp (Coins : Type) [Fintype Coins] [Nonempty Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    (shdU1Wp Coins : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_ωp := by
  have h1 : (((shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves) * (shdM256 Coins * shdU1NV) : ℕ) : ℝ≥0∞)
      / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
      = ((shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 := by
    rw [shdU1_card_prod256 Coins h512, ennreal_mul_div_two_pow_u1 (Nat.mul_pos (shdM256_pos Coins h512) shdU1NV_pos)]
  have h2 : (((shdU1_zkNodes * shdU1_zkNodes) * (shdM512 Coins * shdU1NV) : ℕ) : ℝ≥0∞)
      / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig))
      = ((shdU1_zkNodes * shdU1_zkNodes : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512 := by
    rw [shdU1_card_prod512 Coins h512, ennreal_mul_div_two_pow_u1 (Nat.mul_pos (shdM512_pos Coins h512) shdU1NV_pos)]
  unfold shdU1Wp shdU1RunRes_ωp
  rw [Nat.cast_add, ENNReal.add_div,
    Nat.mul_assoc (shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves),
    Nat.mul_assoc (shdU1_zkNodes * shdU1_zkNodes), h1, h2, shdU1_num_T, shdU1_num_L, shdU1_num_N]

/-- Exact collision / dep-hit rate `shdU1Kc / |Coins × V| ≤ shdU1RunRes_εc`. -/
theorem shdU1_hrεc (Coins : Type) [Fintype Coins] [Nonempty Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    (shdU1Kc Coins : ℝ≥0∞) / Fintype.card (Coins × (Fin shdU1_zkResPts → Dig)) ≤ shdU1RunRes_εc := by
  have hP : shdU1_zkResPts = 6590352 := shdU1_zkProg_counts.2.2.2.2.2.2.2.2.2.1
  unfold shdU1Kc shdU1RunRes_εc
  rw [Nat.mul_assoc (shdU1_zkResPts * shdU1_zkResPts), shdU1_card_prod256 Coins h512,
    ennreal_mul_div_two_pow_u1 (Nat.mul_pos (shdM256_pos Coins h512) shdU1NV_pos), hP]

/-- Exact after-request rate `(2 * shdU1KUm) / |Coins| ≤ shdU1RunRes_δh`. -/
theorem shdU1_hrδh (Coins : Type) [Fintype Coins] [Nonempty Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    ((2 * shdU1KUm Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins ≤ shdU1RunRes_δh := by
  have h1 : (((shdU1_zkResT + shdU1_zkLeaves) * shdM256 Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins
      = ((shdU1_zkResT + shdU1_zkLeaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 := by
    rw [← shdM256_mul Coins h512, ennreal_mul_div_two_pow_u1 (shdM256_pos Coins h512)]
  have h2 : ((shdU1_zkNodes * shdM512 Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins
      = (shdU1_zkNodes : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512 := by
    rw [← shdM512_mul Coins h512, ennreal_mul_div_two_pow_u1 (shdM512_pos Coins h512)]
  have hdiv : ((shdU1KUm Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins = shdU1RunRes_δp := by
    unfold shdU1KUm shdU1RunRes_δp
    rw [Nat.cast_add, ENNReal.add_div, h1, h2, shdU1_num_T, shdU1_num_L, shdU1_num_N, Nat.cast_ofNat]
  calc ((2 * shdU1KUm Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins
      = 2 * (((shdU1KUm Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    _ = 2 * shdU1RunRes_δp := by rw [hdiv]
    _ ≤ 2 * ((2770944 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + shdU1RunRes_δp) := mul_le_mul_right le_add_self _

/-- Exact after-request prover-query weight rate `(2 * shdU1Wpa) / |Coins| ≤ shdU1RunRes_ωh`. -/
theorem shdU1_hrωh (Coins : Type) [Fintype Coins] [Nonempty Coins] (h512 : 2 ^ 512 ∣ Fintype.card Coins) :
    ((2 * shdU1Wpa Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins ≤ shdU1RunRes_ωh := by
  have h1 : (((shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves) * shdM256 Coins : ℕ) : ℝ≥0∞)
      / Fintype.card Coins
      = ((shdU1_zkResT * shdU1_zkResT + shdU1_zkLeaves * shdU1_zkLeaves : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 := by
    rw [← shdM256_mul Coins h512, ennreal_mul_div_two_pow_u1 (shdM256_pos Coins h512)]
  have h2 : (((shdU1_zkNodes * shdU1_zkNodes) * shdM512 Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins
      = ((shdU1_zkNodes * shdU1_zkNodes : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 512 := by
    rw [← shdM512_mul Coins h512, ennreal_mul_div_two_pow_u1 (shdM512_pos Coins h512)]
  have hdiv : ((shdU1Wpa Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins = shdU1RunRes_ωp := by
    unfold shdU1Wpa shdU1RunRes_ωp
    rw [Nat.cast_add, ENNReal.add_div, h1, h2, shdU1_num_T, shdU1_num_L, shdU1_num_N]
  calc ((2 * shdU1Wpa Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins
      = 2 * (((shdU1Wpa Coins : ℕ) : ℝ≥0∞) / Fintype.card Coins) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    _ = 2 * shdU1RunRes_ωp := by rw [hdiv]
    _ ≤ 2 * (((2770944 * 2770944 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 256 + shdU1RunRes_ωp) :=
        mul_le_mul_right le_add_self _

end ShdU1VisAndRates

end ZK60.HonestShieldU1
