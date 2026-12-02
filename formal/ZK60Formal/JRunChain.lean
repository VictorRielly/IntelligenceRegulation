/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, the CHAINING (Antigravity's Audit B, finding 1, 2026-12-02): **the IO
slots 21 and 22 tie each block's extracted input and output planes to J's planes `k` and `k + 1`**, so J's run
statement (`jrun_knowledge` and its successors `_stable`, `_hdr`, `_m2`, `_rt`, `_inst`, `_m5`, now with the conjunct
`JChain`) says that consecutive blocks share J's planes.

Read 2026-12-02 at head b85f64ef9 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/argument.rs:4090-4096` (`SC_IO_IN | SC_IO_OUT`): a fresh `τ` of `log D` coordinates, the table `eq(τ, ·)`, the
  block's `A` column `A_X` (slot 21) or `A_X2` (slot 22), the endpoint `In` or `Out`, and the polynomial
  `v[0]·(v[1] − v[2])`: the zero-check `Σ_x eq(τ, x)·(A_X(x) − In(x)) = 0`;
* `pb/argument.rs:2634-2638` (`endpoint`): the endpoint is `Priv { cm, slices: [(0, 1)], log: log D, coords:
  rho(0..log D) }` for BOTH `Cm::In` and `Cm::Out`: offset `0`, coefficient `1`, the same cube for every block of the
  common shape. In J the endpoint's terminal is the census record (`argument.rs:2361-2372`, `io.record`) at site
  `2k + 1` (plane `k`) or `2(k + 1)` (plane `k + 1`), `JGeom.Stage.site`, `siteRow`; so block `k`'s output and block
  `k + 1`'s input are the SAME words of J's plane `k + 1` (`wideOffset = row·2^19 + offset`, `wide_claim.rs:147-175`).
  The kill line (a boundary plane the code's checks do not tie to J's matrix) is NOT met.

**What is proved.**
* In `JRunSound.lean`: `IORel`, `BIO` (block `k`'s planes are J's planes `k`, `k + 1` through a common reading `π`,
  `ix`), `evIO` (the IO slots' event), `jblock_cover_io` (J6's case split for the tie), `JChain`, **`jchain_planes`**
  (block `k`'s output = block `k + 1`'s input pointwise; block 0's input = J's plane `siteRow 0`, IN-C's output site;
  the last block's output = J's plane `siteRow 53`, OUT-C's input site) and **`jrun_knowledge`** with the conjunct
  `JChain` and the added error `Σ_{k<26} εio k`.
* Here: `ioDefSchedJ`, J's IO define schedule on slots `[21, 22]` (W16R2's `ioDefSchedB` with the endpoint read from
  the block's cuts instead of the header), its degree `1` (`ioDefSchedJ_indDeg`) and its Schwartz–Zippel step
  (`ioDefSchedJ_hΦ`: vanishing for every `τ` forces the planes equal, `eqB_vanish_zero`); **`jio_bound`**: the IO
  slots' event of one block is at most ONE define schedule's per-position Fiat–Shamir bound on J's header,
  `(q + draws₂₁ + draws₂₂)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + defLen P (hdrLen + 6) + 1`
  (`rel_of_definesJ_pos`, J6's, reused); **`jio_bound_run`**: the run theorems' `hIO` from `jio_bound` and extraction
  stability (`hXs`: on an accepted run the matrix read from block `k`'s cuts is the run's `X`, as `jrun_knowledge_stable`).

**Hypotheses that remain explicit** (each named in the statement):
* `hvIO`, the per-outcome fact of W16R2's form (as J6's `hvR` for the relations): at an accepting outcome with true
  claims and claimed sums, the IO schedule's polynomial vanishes at the drawn `τ` (W16R2 proves it for its slot run,
  `formAt_ioDefSchedB_u1`; J's slot loop is W16R2's, `jSlotsLoop_sim`);
* `hA`, `hB`, the reading: the extracted `X`, `X2` are `π` of the `A` columns on the cube (`pos`), and the endpoint
  tables are J's planes `k`, `k + 1` at the word `ix c` (offset `0`, `argument.rs:2634-2638`);
* `hXs`, extraction stability (D89), as in `jrun_knowledge_stable`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunProf
import ZK60Formal.JRunWide
import ZK60Formal.JBlockRel
import ZK60Formal.RunBlkAliveR13

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## J's IO define schedule (slots 21 and 22) -/

section Sched

variable {K : Type} [Field K] {L : ℕ}

/-- **J's IO define schedule** (`ks = [21, 22]`, degree `1`): slot 21's polynomial in its draws `τ` is
`Σ_b eq(τ, b)·(aIn(b) − bIn(b))`, slot 22's `Σ_b eq(τ, b)·(aOut(b) − bOut(b))`; the start claims are the planes'
pointwise equality. W16R2's `ioDefSchedB` with the endpoint (`bIn`, `bOut`) read from the block's cuts: in J the
endpoint is J's plane, committed at J's root before the block. -/
noncomputable def ioDefSchedJ (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin n → Bool) → K) : DefSched K L P where
  ks := [21, 22]
  Gd cu rt s _ := (s = 21 → ∀ b, aIn cu rt b = bIn cu rt b) ∧ (s = 22 → ∀ b, aOut cu rt b = bOut cu rt b)
  Φ cu rt s _ y :=
    if hs21 : s = 21 then
      ∑ b : Fin n → Bool, ZK60.ProtocolClassify.eqB
        (fun i : Fin n => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hs21 ▸ h21)⟩) b * (aIn cu rt b - bIn cu rt b)
    else if hs22 : s = 22 then
      ∑ b : Fin n → Bool, ZK60.ProtocolClassify.eqB
        (fun i : Fin n => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (hs22 ▸ h22)⟩) b * (aOut cu rt b - bOut cu rt b)
    else 0
  dg := fun _ => 1

/-- **The zero-checks' algebra**: if slot 21's (22's) polynomial vanishes for every `τ`, the planes are equal on the
whole cube (`eqB_vanish_zero`, the hypercube's Kronecker delta). -/
theorem ioDefSchedJ_hΦ (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin n → Bool) → K) :
    ∀ cu rt s h, s ∈ (ioDefSchedJ P n h21 h22 aIn aOut bIn bOut).ks →
      (∀ y, (ioDefSchedJ P n h21 h22 aIn aOut bIn bOut).Φ cu rt s h y = 0) →
      (ioDefSchedJ P n h21 h22 aIn aOut bIn bOut).Gd cu rt s h := by
  intro cu rt s h hs hy
  simp only [ioDefSchedJ, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨fun _ b => ?_, fun h22 => by omega⟩
    have hvan : ∀ τ : Fin n → K,
        (∑ b' : Fin n → Bool, ZK60.ProtocolClassify.eqB τ b' * (aIn cu rt b' - bIn cu rt b')) = 0 := by
      intro τ
      have h1 := hy (fun j => if hj : j.1 < n then τ ⟨j.1, hj⟩ else 0)
      simp only [ioDefSchedJ, ↓reduceDIte] at h1
      have heq : (fun i : Fin n => if hj : i.1 < n then τ ⟨i.1, hj⟩ else 0) = τ := by
        funext i
        simp [i.2]
      simpa only [heq] using h1
    exact sub_eq_zero.mp (ZK60.ProtocolClassify.eqB_vanish_zero (fun b' => aIn cu rt b' - bIn cu rt b') hvan b)
  · refine ⟨fun h21 => by omega, fun _ b => ?_⟩
    have hvan : ∀ τ : Fin n → K,
        (∑ b' : Fin n → Bool, ZK60.ProtocolClassify.eqB τ b' * (aOut cu rt b' - bOut cu rt b')) = 0 := by
      intro τ
      have h1 := hy (fun j => if hj : j.1 < n then τ ⟨j.1, hj⟩ else 0)
      have hne : ¬ (22 = 21) := by decide
      simp only [ioDefSchedJ, hne, ↓reduceDIte] at h1
      have heq : (fun i : Fin n => if hj : i.1 < n then τ ⟨i.1, hj⟩ else 0) = τ := by
        funext i
        simp [i.2]
      simpa only [heq] using h1
    exact sub_eq_zero.mp (ZK60.ProtocolClassify.eqB_vanish_zero (fun b' => aOut cu rt b' - bOut cu rt b') hvan b)

/-- **The schedule's polynomials have individual degree at most `1`** (multilinear in `τ`). -/
theorem ioDefSchedJ_indDeg (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin n → Bool) → K) (cu : Cuts3 L) (rt : RootsO) (s : ℕ) (h : Hist) :
    IndDegLE 1 ((ioDefSchedJ P n h21 h22 aIn aOut bIn bOut).Φ cu rt s h) := by
  unfold ioDefSchedJ
  dsimp only
  split_ifs with hs21 hs22
  · exact ZK60.ProtocolClassify.indDegLE_finset_sum Finset.univ _
      (fun b _ => ZK60.ProtocolClassify.eqB_indDeg (hs21 ▸ h21) b _)
  · exact ZK60.ProtocolClassify.indDegLE_finset_sum Finset.univ _
      (fun b _ => ZK60.ProtocolClassify.eqB_indDeg (hs22 ▸ h22) b _)
  · exact ZK60.StageX.IndDegLE.const 0

end Sched

/-! ## The IO slots' event, bounded -/

section Bound

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The IO slots' event of one block is one define schedule's Fiat–Shamir bound** (D63 lane J7, the chaining):
on J's header, `evIO` with J's planes read from the block's cuts (`Xc`) is at most
`(q + draws₂₁ + draws₂₂)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, given the per-outcome fact `hvIO`
(the schedule vanishes at the drawn `τ`) and the reading `hA`, `hB`. -/
theorem jio_bound [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    -- the cube, the `A` columns and the endpoints
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    -- the reading: `π` of the `A` columns, J's planes `k`, `k + 1` (read from the cuts) at the word `ix c`
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    -- the per-outcome fact (W16R2's `formAt_ioDefSchedB_u1` form on J's slot run)
    (hvIO : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs) :
    prH (fun G : QB L → Dig => evIO U key domain hs hL π ix k bi
        (Xc (bcu key domain hs hL bi G) (brt bi G)) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  have h := rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen hgeom hgt 1
    (fun _ => ioDefSchedJ bi.jp.P n h21 h22 aIn aOut bIn bOut) 1 (defND bi.jp.P [21, 22] (fun _ => 1))
    (fun _ _ j hj => by
      simp only [ioDefSchedJ, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ j _ cu rt hh => ioDefSchedJ_indDeg bi.jp.P n h21 h22 aIn aOut bIn bOut cu rt j hh)
    (fun _ _ => ioDefSchedJ_hΦ bi.jp.P n h21 h22 aIn aOut bIn bOut)
    (fun _ _ => le_rfl) q bi.A hA0
    (fun G => evIO U key domain hs hL π ix k bi (Xc (bcu key domain hs hL bi G) (brt bi G)) G)
    (fun G hG => by
      obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
      have hT : AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc := ⟨hw, ho, hcl⟩
      refine cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen 1
        (fun _ => ioDefSchedJ bi.jp.P n h21 h22 aIn aOut bIn bOut) _ _ G (bi.A.run G) bga rs acc _
        (slotsAccJ_of_jAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hw (hdec G hw.1))
        (fun _ _ _ => hvIO G bga rs acc hT) (fun hall => ?_) hng
      have hg := hall 0 Nat.one_pos
      have g21 := (hg 21 (by simp [ioDefSchedJ])).1 rfl
      have g22 := (hg 22 (by simp [ioDefSchedJ])).2 rfl
      intro c
      rw [(hA _ _ c).1, (hA _ _ c).2, g21, g22, (hB _ _ c).1, (hB _ _ c).2]
      exact ⟨rfl, rfl⟩)
  simpa only [Nat.cast_one, one_mul, mul_one] using h

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The run theorems' `hIO`**: on any event `RA` on which the matrix read from block `k`'s cuts is the run's `X`
(extraction stability `hXs`, as `jrun_knowledge_stable`'s), `RA ∧ evIO` at `X` is at most `jio_bound`'s term. -/
theorem jio_bound_run [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool)) (Xc : Cuts3 L → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu rt c, bIn cu rt (pos c) = Xc cu rt (k * width + ix c)
      ∧ bOut cu rt (pos c) = Xc cu rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ U key domain hs hL bi.jp k bi.hdrLen bi.F bi.csX bi.msX bi.A G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut bIn bOut) (cutsOf key domain hs hL bi.A G)
        (rootsOf (bi.A.run G).2) bga rs)
    -- the run's event and extraction stability on it
    (RA : (QB L → Dig) → Prop) (X : (QB L → Dig) → ℕ → K)
    (hXs : ∀ G, RA G → Xc (bcu key domain hs hL bi G) (brt bi G) = X G) :
    prH (fun G : QB L → Dig => RA G ∧ evIO U key domain hs hL π ix k bi (X G) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (jprH_mono fun G h => ?_) (jio_bound U hU hK2 key domain hs hL hL64 hL81 k bi q hA0 hgeom hgt h22s
    hdec n h21 h22 aIn aOut bIn bOut π ix pos Xc hA hB hvIO)
  rw [hXs G h.1]
  exact h.2

end Bound

end ZK60.J.Run
