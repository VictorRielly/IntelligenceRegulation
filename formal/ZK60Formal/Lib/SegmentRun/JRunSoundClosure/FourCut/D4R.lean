/-
D102 step 7, lane J7 closure, session 13, item 3 (Neon ruling 2026-12-05T05:05:00Z, option (a)): **the installed data
family read off the tower's PER-ROLE `GF` tie**, closing `hDA`, `hX`, `hcsH`, `hform`, `hformH` (and `hAH`, so
`hEval` reduces to the IO half `hIO`), and `jcBlk4NH_asm` specialized with them.

The tower lane's `JTowerSound/RoleTie.lean` (`aa339673b`, gate j7t-g31) reads a claim on `.a`/`.h` through
`roleDec isA encG e VA VH`: the rows `isA` marks are the `GF`-decoding of the A table `VA`, the others of the H table
`VH`. This file:
* `JcRD` (data only: the role marker, the `GF` code, the two role tables, the row counts, the layouts `ρA`, `ρH`);
  `jcXA`/`jcXH` (the role decoding read through the layout), **`jcD4R`** (the committed matrices: A's and H's from
  `jcXA`/`jcXH` at row log `14`, the endpoints' `XE` as given), `jcDof4R` (the four-cut family: `XE` read at the
  fourth cut), `jcDofAR` (the A-cut reading `(cut, [], [])`, `(rootOfCut … cut, none, none)`);
* **`jcD4R_base`** (`hX`: the A matrix is base-valued by construction, every entry an embedded `GF` value);
* `jcXA_cutA`, **`jcD4R_hDA`** (`hDA`: the A matrix reads the A cut and root alone, when every `ρA` row is an A row
  and `VA` is a function of the A cut and root; `rootOfCut_cutsOf` identifies the root on the run);
* `jcCsAHR` (the A/H claim semantics: `tieCsXR` at `AHJ4.jcCoefJ` for the layouts), **`jcHAH_coefR`**,
  `jcD4R_claimSem`, **`jcHAHR`** (`hAH` of `PolyJ4.jcAgree_withIO4`), **`jcHcsHR`** (`hcsH` of `SchedH4.jcHhr4H`),
  `jcCsTieR_at` (the tower's `CsTieR` holds for the instance at every fourth cut, the premise `htie` of
  `hFirst_of_srcJ`);
* **`jcHformR`**, **`jcHformHR`** (`hform`, `hformH`: `formAt_hosts_u1_raw` / `helperU1_formAt_pubs` on `D4`, carried
  to the four-cut family by `SameAH`), **`jcHbrR`** (`hbr` through `AlgH4.jcHbr4H` and `cover_xtU1_query`);
* **`jcBlk4NH_R`**: `jcBlk4NH_asm` with `D4`, `Dof4`, the program, the lookups, `hEval` (from `hIO`), `hform`,
  `hformH`, `hbr`, `hhr` discharged;
* J's instance `jcRJ` (`isAJ kr 36`, `VxAJ`, `VxHJ`, rows `2502`/`2604`, `ρA := jcLayA`, `ρH := jcLayH`):
  `jcRJ_hρA` (every `ρA` row is an A row, `kr ≥ 7`; `jcLay_rows`, `jcLayA_isA`), `jcRJ_hVA` (definitional).

Added premises (named, adversary-free, none carries a conclusion): instance data equations `hxtE` (the instance's
planes are `xtU1` of `D4`), `hcs` (the instance's claim semantics is `withIO4` of `jcCsAHR`); installed parameter facts
`hdef`, `hsl`, `hlc`, `hls`, `hcn`, `hS`, `hnG`, `hk3`, `hk19`, `hk20` (`InstK4.jcPkAt_*`, `jcPrec_at`,
`hnG_shieldU1`); the role data's `hρA`, `hVA` (both proved at J's instance). Still open (cross-lane): `hIO` (and its
`ev`, `Xc4`), the IO slot fields, and in the endpoint `hFirst`/`hLater`, `hJ`/`hIn`/`hOut`, `E`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `kr = 7`, `Q = 0` every cell of `ρA` over `2502` rows is an A row
(`jcLayA_isA`), and the failure fixture `jcLayH_notA`: every cell of `ρH` over `2604` rows is NOT (so `hρA` is a real
condition on the layout).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.BlkAsm4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.HbrD4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4
import ZK60Formal.Lib.SegmentRun.JTowerSound.RoleTie
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.BlockW16U1Help
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R

open ZK60.Sound
open ZK60.Sound.SlotW16 (SlotPoly)
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock Role rowIdx)
open ZK60.Lib.SegmentRun.JTower (roleDec tieCsXR CsTieR isAJ VxAJ VxHJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout shieldA shieldH shieldPackedDimensions)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgH4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.End4 (JcBlk4NH)
open ZK60.Exec.Block.Join (baseR)
open ZK60.Exec.Block.Join.W16 (aPl)
open ZK60.Exec.Block.Join.W16.Look (rootOfCut rootOfCut_cutsOf)
open ZK60.Exec.Block.Join.R13H (LayR PrecR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1)
open ZK60.Layout (W16Layout W16Pub W16Lookups)
open ZK60.Circuit (gP GF)

/-! ## 1. J's layout rows: `ρA`'s cells are A rows, `ρH`'s are not -/

section Rows

/-- **The packed row of every cell of `jcLay`** lies in `[base, base + g.rows)` (the row part of `jcLay_read`, without
source words). -/
theorem jcLay_rows (g : SourceLayout) (base kr : ℕ) {rows : ℕ} (Q : ℕ) (hkr : base + g.rows ≤ 2 ^ kr)
    (hrows : rows ≤ g.dataRows + 2 * g.count) (i : Fin rows) (s : Fin (2 ^ g.legacyLog + Q)) :
    base ≤ rowIdx kr (jcLay g base kr Q i s).1 ∧ rowIdx kr (jcLay g base kr Q i s).1 < base + g.rows := by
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
  exact ⟨by rw [hr]; exact Nat.le_add_right _ _, by rw [hr]; omega⟩

/-- **Every cell of J's `ρA` is an A row** (`rowIdx < 36`), over A's `2502` legacy rows, `kr ≥ 7`. -/
theorem jcLayA_isA (kr Q : ℕ) (hkr : 7 ≤ kr) {rows : ℕ} (hrows : rows ≤ 2502) (i : Fin rows)
    (s : Fin (2 ^ 14 + Q)) : isAJ kr 36 (jcLayA kr Q i s).1 = true := by
  have hk : 0 + shieldA.rows ≤ 2 ^ kr := by
    rw [shieldPackedDimensions.1]
    calc 0 + 36 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ kr := Nat.pow_le_pow_right (by norm_num) hkr
  obtain ⟨-, h2⟩ := jcLay_rows shieldA 0 kr Q hk (by rw [jcInst_rows.2.2.2.1]; exact hrows) i s
  rw [shieldPackedDimensions.1, Nat.zero_add] at h2
  exact decide_eq_true h2

/-- **No cell of J's `ρH` is an A row** (`rowIdx ≥ 36`), over H's `2604` legacy rows, `kr ≥ 7`. -/
theorem jcLayH_notA (kr Q : ℕ) (hkr : 7 ≤ kr) {rows : ℕ} (hrows : rows ≤ 2604) (i : Fin rows)
    (s : Fin (2 ^ 14 + Q)) : isAJ kr 36 (jcLayH kr Q i s).1 = false := by
  have hk : 36 + shieldH.rows ≤ 2 ^ kr := by
    rw [shieldPackedDimensions.2]
    calc 36 + 40 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ kr := Nat.pow_le_pow_right (by norm_num) hkr
  obtain ⟨h1, -⟩ := jcLay_rows shieldH 36 kr Q hk (by rw [jcInst_rows.2.2.2.2]; exact hrows) i s
  exact decide_eq_false (Nat.not_lt.mpr h1)

end Rows

/-! ## 2. The data family -/

/-- **The role data of the installed family** (data only, no proposition). -/
structure JcRD (L kr : ℕ) (μ ι : Type) where
  isA : (Fin kr → Bool) → Bool
  encG : (μ → GF) →ₗ[GF] (ι → GF)
  e : ℕ
  VA : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF
  VH : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF
  rA : ℕ
  rH : ℕ
  Q : ℕ
  ρA : Fin rA → Fin (2 ^ 14 + Q) → (Fin kr → Bool) × μ
  ρH : Fin rH → Fin (2 ^ 14 + Q) → (Fin kr → Bool) × μ

section Data

variable {K : Type} [Field K] [Algebra GF K] {L kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **A's matrix**: the per-role decoding read through `ρA`. -/
noncomputable def jcXA (RD : JcRD L kr μ ι) (cu : Cuts3 L) (rt : RootsO) : Fin RD.rA → Fin (2 ^ 14 + RD.Q) → K :=
  fun i s => roleDec RD.isA RD.encG RD.e (RD.VA cu rt) (RD.VH cu rt) (RD.ρA i s).1 (RD.ρA i s).2

/-- **H's matrix**: the per-role decoding read through `ρH`. -/
noncomputable def jcXH (RD : JcRD L kr μ ι) (cu : Cuts3 L) (rt : RootsO) : Fin RD.rH → Fin (2 ^ 14 + RD.Q) → K :=
  fun i s => roleDec RD.isA RD.encG RD.e (RD.VA cu rt) (RD.VH cu rt) (RD.ρH i s).1 (RD.ρH i s).2

/-- **The committed matrices** (`dXof`'s shape): A's and H's from the per-role decoding, the endpoints' `XE`. -/
noncomputable def jcD4R (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K) (cu : Cuts3 L)
    (rt : RootsO) : CmData K P :=
  ⟨rowsOfX RD.rA RD.rH rE, qOfX RD.Q QE, xOfX P hlc RD.rA RD.rH RD.Q (jcXA RD cu rt) (jcXH RD cu rt) rE QE (XE cu rt)⟩

/-- **The four-cut family**: the endpoints' matrices read at the fourth cut and root bytes. -/
noncomputable def jcDof4R (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog P cm + QE cm) → K) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K P :=
  fun cu c4 jr rt => jcD4R P hlc RD rE QE (XE4 c4 jr) cu rt

/-- **The A-cut reading**: the data at the A cut alone and the root it shows. -/
noncomputable def jcDofAR (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (absOf : QB L → Option (List UInt8)) {β : Type} (A : OC (QB L) Dig (β × Core)) (cut : List (QB L × Dig)) :
    CmData K P :=
  jcD4R P hlc RD rE QE XE (cut, [], []) (rootOfCut absOf A cut, none, none)

/-- **`hX`**: the A matrix is base-valued (each entry an embedded `GF` value). -/
theorem jcD4R_base (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K) :
    ∀ cu rt i t, (jcD4R P hlc RD rE QE XE cu rt).X .a i t ∈ baseR K := by
  intro cu rt i t
  show roleDec RD.isA RD.encG RD.e (RD.VA cu rt) (RD.VH cu rt) (RD.ρA i (colCast P hlc RD.Q t)).1
    (RD.ρA i (colCast P hlc RD.Q t)).2 ∈ baseR K
  unfold roleDec
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Two endpoint readings give the same A and H matrices (`SameAH`). -/
theorem jcD4R_sameAH (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE1 XE2 : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K) (cu : Cuts3 L)
    (rt : RootsO) :
    ZK60.ProtocolClassify.SameAH (jcD4R P hlc RD rE QE XE1 cu rt) (jcD4R P hlc RD rE QE XE2 cu rt) := by
  rintro cm (rfl | rfl)
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **A's matrix reads the A cut and root alone**, when every `ρA` row is an A row and `VA` is a function of the A cut
and root. -/
theorem jcXA_cutA (RD : JcRD L kr μ ι) (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none)) (cu : Cuts3 L) (rt : RootsO) :
    jcXA (K := K) RD cu rt = jcXA RD (cu.1, [], []) (rt.1, none, none) := by
  funext i s
  simp only [jcXA, roleDec, hρA i s, ↓reduceIte]
  rw [hVA cu rt]

/-- The A planes agree when A's matrices do. -/
theorem jcD4R_aPl (U : K) (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE1 XE2 : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (cu1 cu2 : Cuts3 L) (rt1 rt2 : RootsO) (h : jcXA (K := K) RD cu1 rt1 = jcXA RD cu2 rt2) (off log : ℕ)
    (b : Fin log → Bool) :
    aPl U P (jcD4R P hlc RD rE QE XE1 cu1 rt1) off log b = aPl U P (jcD4R P hlc RD rE QE XE2 cu2 rt2) off log b := by
  unfold aPl
  show ZK60.Exec.Block.Join.planeZ U (rowLog P .a) RD.rA RD.Q
      (fun i t => jcXA RD cu1 rt1 i (colCast P hlc RD.Q t)) ⟨.a, [(off, Fp2.one)], log, [], 0, 0⟩ b
    = ZK60.Exec.Block.Join.planeZ U (rowLog P .a) RD.rA RD.Q
      (fun i t => jcXA RD cu2 rt2 i (colCast P hlc RD.Q t)) ⟨.a, [(off, Fp2.one)], log, [], 0, 0⟩ b
  rw [h]

/-- **`hDA`**: the A-cut reading's A planes are the data's at the run's cuts and roots, at every oracle. -/
theorem jcD4R_hDA (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {β : Type} (A : OC (QB L) Dig (β × Core)) (P : BlockParams)
    (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none)) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K)
    (G : QB L → Dig) (off log : ℕ) (b : Fin log → Bool) :
    aPl U P (jcDofAR P hlc RD rE QE XE (absOfC (chainEncB key domain hs L hL)) A (cutsOf key domain hs hL A G).1)
        off log b
      = aPl U P (jcD4R P hlc RD rE QE XE (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) off log b := by
  unfold jcDofAR
  rw [rootOfCut_cutsOf key domain hs hL A G]
  refine jcD4R_aPl U P hlc RD rE QE XE XE _ _ _ _ ?_ off log b
  rw [jcXA_cutA RD hρA hVA (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)]

end Data

/-! ## 3. The tie's A/H readings are `claimSem` of the family -/

section Tie

variable {K : Type} [Field K] [Algebra GF K] {L kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The A/H claim semantics of the instance**: the tower's per-role tie `tieCsXR` with the layouts' coefficient
tables (`AHJ4.jcCoefJ`); the IO part is overridden by `withIO4`. -/
noncomputable def jcCsAHR (U : K) (RD : JcRD L kr μ ι) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K :=
  fun cu _ _ rt => tieCsXR (jcCoefJ U RD.rA RD.rH 14 RD.Q RD.ρA RD.ρH) RD.isA RD.encG RD.e RD.VA RD.VH
    (fun _ _ _ _ => 0) cu rt

/-- **The tie reads `claimSem` of A's and H's matrices**, every claim. -/
theorem jcHAH_coefR (U : K) (RD : JcRD L kr μ ι) (io : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (cu : Cuts3 L)
    (rt : RootsO) (z : Block.ZClaim) :
    tieCsXR (jcCoefJ U RD.rA RD.rH 14 RD.Q RD.ρA RD.ρH) RD.isA RD.encG RD.e RD.VA RD.VH io cu rt .a z
        = Link.claimSem U RD.rA 14 RD.Q (jcXA RD cu rt) z
      ∧ tieCsXR (jcCoefJ U RD.rA RD.rH 14 RD.Q RD.ρA RD.ρH) RD.isA RD.encG RD.e RD.VA RD.VH io cu rt .h z
        = Link.claimSem U RD.rH 14 RD.Q (jcXH RD cu rt) z := by
  refine ⟨?_, ?_⟩
  · show ZK60.B6b.firstDot (jcCoefOf RD.ρA (jcClaimW U RD.rA 14 RD.Q) z)
      (roleDec RD.isA RD.encG RD.e (RD.VA cu rt) (RD.VH cu rt)) = _
    rw [jcFirstDot_coefOf, jcClaimSem_eq]
    rfl
  · show ZK60.B6b.firstDot (jcCoefOf RD.ρH (jcClaimW U RD.rH 14 RD.Q) z)
      (roleDec RD.isA RD.encG RD.e (RD.VA cu rt) (RD.VH cu rt)) = _
    rw [jcFirstDot_coefOf, jcClaimSem_eq]
    rfl

/-- `claimSem` of the family's A (H) matrix is `claimSem` of `jcXA` (`jcXH`) at row log `14`. -/
theorem jcD4R_claimSem (U : K) (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog P cm + QE cm) → K) (cu : Cuts3 L)
    (rt : RootsO) (z : Block.ZClaim) :
    Link.claimSem U ((jcD4R P hlc RD rE QE XE cu rt).rows .a) (rowLog P .a) ((jcD4R P hlc RD rE QE XE cu rt).Q .a)
        ((jcD4R P hlc RD rE QE XE cu rt).X .a) z = Link.claimSem U RD.rA 14 RD.Q (jcXA RD cu rt) z
      ∧ Link.claimSem U ((jcD4R P hlc RD rE QE XE cu rt).rows .h) (rowLog P .h)
        ((jcD4R P hlc RD rE QE XE cu rt).Q .h) ((jcD4R P hlc RD rE QE XE cu rt).X .h) z
        = Link.claimSem U RD.rH 14 RD.Q (jcXH RD cu rt) z :=
  ⟨claimSem_cast14 U RD.rA RD.Q P.logCols hlc (jcXA RD cu rt) z,
    claimSem_cast14 U RD.rH RD.Q P.logCols hlc (jcXH RD cu rt) z⟩

/-- **`hAH` of `PolyJ4.jcAgree_withIO4`** at the four-cut family. -/
theorem jcHAHR (U : K) (P : BlockParams) (hlc : P.logCols = 14) (RD : JcRD L kr μ ι) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog P cm + QE cm) → K) :
    ∀ cu c4 jr rt z,
      jcCsAHR U RD cu c4 jr rt .a z = Link.claimSem U ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).rows .a)
          (rowLog P .a) ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).Q .a) ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).X .a) z
      ∧ jcCsAHR U RD cu c4 jr rt .h z = Link.claimSem U ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).rows .h)
          (rowLog P .h) ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).Q .h) ((jcDof4R P hlc RD rE QE XE4 cu c4 jr rt).X .h) z :=
  fun cu c4 jr rt z =>
    ⟨(jcHAH_coefR U RD _ cu rt z).1.trans (jcD4R_claimSem U P hlc RD rE QE (XE4 c4 jr) cu rt z).1.symm,
      (jcHAH_coefR U RD _ cu rt z).2.trans (jcD4R_claimSem U P hlc RD rE QE (XE4 c4 jr) cu rt z).2.symm⟩

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcsH` of `SchedH4.jcHhr4H`**: under `hcs`, the instance's H reading of every claim is `claimSem` of the
family's H matrix at the empty fourth cut (`D4`). -/
theorem jcHcsHR (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (RD : JcRD L kr μ ι)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev k (jcCsAHR U RD) Xc4) (hlc : bi.jp.P.logCols = 14) (rE QE : Cm → ℕ)
    (XE : Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm) → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K) :
    ∀ cu c4 jr rt z, bi.csX4 cu c4 jr rt .h z
      = Link.claimSem U ((jcD4R bi.jp.P hlc RD rE QE XE cu rt).rows .h) (rowLog bi.jp.P .h)
        ((jcD4R bi.jp.P hlc RD rE QE XE cu rt).Q .h) ((jcD4R bi.jp.P hlc RD rE QE XE cu rt).X .h) z := by
  intro cu c4 jr rt z
  rw [hcs]
  show jcCsAHR U RD cu c4 jr rt .h z = _
  exact (jcHAH_coefR U RD (fun _ _ _ _ => 0) cu rt z).2.trans
    (jcD4R_claimSem U bi.jp.P hlc RD rE QE XE cu rt z).2.symm

/-- **The tower's per-role tie holds for the instance at every fourth cut** (the premise `htie` of
`JTower.hFirst_of_srcJ`, at `bi.atG … G = bi.at (cut4 …) (jr4 …)`). -/
theorem jcCsTieR_at (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (RD : JcRD L kr μ ι)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev k (jcCsAHR U RD) Xc4) (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) :
    CsTieR (jcCoefJ U RD.rA RD.rH 14 RD.Q RD.ρA RD.ρH) RD.isA RD.encG RD.e RD.VA RD.VH (bi.at c4 jr).csX := by
  intro cu rt c
  refine ⟨?_, ?_⟩
  · show bi.csX4 cu c4 jr rt .a c = _
    rw [hcs]
    rfl
  · show bi.csX4 cu c4 jr rt .h c = _
    rw [hcs]
    rfl

end Tie

/-! ## 4. `hform`, `hformH` and `hbr` over the family -/

section Form

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **`hform`** at a four-cut family `Dof4` with the A/H matrices of `D4` (`SameAH`), on the instance's planes
`xtU1 … D4`: `formAt_hosts_u1_raw` on `D4`, carried by `polyS_congr_ah_u1` (the algebra hosts and what they host are
slots `< 21`, which read only A and H). -/
theorem jcHformR {S : ZK60.Block.BlockShape} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (P : BlockParams)
    (hdr : P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hsl : P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (Pb : ZK60.Block.BlockPublic S) (B : W16Pub S Pb Lay) (cnA cnM : ℕ) (hcn : cnA < 2 ^ 63 ∧ cnM < 2 ^ 63)
    (ioIn ioOut : ℕ) (hdef : P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 Pb Lay B S.nG))
    (hrl : 0 < rowLog P .a) (hS : PrecR (cfgU1 cnA cnM) S) (hLay : LayR (c := c0) Lay)
    (D4 : Cuts3 L → RootsO → CmData K P) (hX : ∀ cu rt i t, (D4 cu rt).X .a i t ∈ baseR K)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K P)
    (hsame : ∀ cu c4 jr rt, ZK60.ProtocolClassify.SameAH (Dof4 cu c4 jr rt) (D4 cu rt))
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (hxtE : ∀ cu rt, xtE cu rt = xtU1 U P (D4 cu rt)) :
    ∀ cu c4 jr rt bga rs, JcSlotsDef P bga rs → ∀ j ∈ algHosts,
      FormAt U P (polyS U P (Dof4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 Pb Lay B S.nG))
        (fun j h => (algSp U (algShapeU1 P hdr) (dtU1 Pb Lay B P hdr xtE (xcU1 U P D4 Pb Lay B)
          (pwcU1 U P D4 Pb Lay B)) hcard 0 cu rt j h).Φ) bga rs j := by
  intro cu c4 jr rt bga rs hsd j hj
  have hxt : xtE = fun cu' rt' => xtU1 U P (D4 cu' rt') := funext fun cu' => funext fun rt' => hxtE cu' rt'
  subst hxt
  have hf := ZK60.ProtocolClassify.formAt_hosts_u1_raw U hU hcard Pb Lay B P hdr hsl cnA cnM hcn.1 hcn.2 ioIn ioOut
    (pubsU1 Pb Lay B S.nG) hdef D4 hX hrl hS hLay
    (ZK60.Exec.Block.Join.W16U1.Tab.pubR_of_u1 U hU Pb Lay B S.nG) cu rt bga rs hsd j hj
  have hs21 : j < 21 := by
    simp only [algHosts, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  exact ZK60.ProtocolClassify.formAt_congr_poly U P _ _ _ bga rs j
    (ZK60.ProtocolClassify.polyS_congr_ah_u1 U P (hsame cu c4 jr rt) _ _ _ _ _ j hs21 _)
    (fun _ df' _ hdf' hk' hmem' => ZK60.ProtocolClassify.polyS_congr_ah_u1 U P (hsame cu c4 jr rt) _ _ _ _ _ hk'.1
      (ZK60.ProtocolClassify.progW16_shieldU1_hosted_lt21 _ _ _ _ j _ _ _ df' (hdef ▸ hdf') hk' hmem') _)
    hf

/-- **`hformH`** likewise: `helperU1_formAt_pubs` on `D4`, carried to `Dof4` by `SameAH`. -/
theorem jcHformHR {S : ZK60.Block.BlockShape} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (P : BlockParams)
    (hdr : P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hsl : P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (Pb : ZK60.Block.BlockPublic S) (B : W16Pub S Pb Lay) (cnA cnM : ℕ) (hcn : cnA < 2 ^ 63 ∧ cnM < 2 ^ 63)
    (ioIn ioOut : ℕ) (hdef : P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 Pb Lay B S.nG))
    (hrl : 0 < rowLog P .a) (hS : PrecR (cfgU1 cnA cnM) S) (hLay : LayR (c := c0) Lay)
    (hk3 : P.kind 3 = SlotKind.standalone) (hk19 : P.kind 19 = SlotKind.standalone)
    (hk20 : P.kind 20 = SlotKind.standalone)
    (D4 : Cuts3 L → RootsO → CmData K P) (hX : ∀ cu rt i t, (D4 cu rt).X .a i t ∈ baseR K)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K P)
    (hsame : ∀ cu c4 jr rt, ZK60.ProtocolClassify.SameAH (Dof4 cu c4 jr rt) (D4 cu rt))
    (xtE : Cuts3 L → RootsO → ZK60.Layout.W16Data CtU1 CwU1 CgU1 CjU1 CdU1 CfU1)
    (hxtE : ∀ cu rt, xtE cu rt = xtU1 U P (D4 cu rt)) :
    ∀ cu c4 jr rt bga rs, JcSlotsDef P bga rs → ∀ j ∈ w16r2RelKs 0,
      FormAt U P (polyS U P (Dof4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 Pb Lay B S.nG))
        (fun j h => (spHU1 U hcard P hdr (algShapeU1 P hdr) (dtU1 Pb Lay B P hdr xtE (xcU1 U P D4 Pb Lay B)
          (pwcU1 U P D4 Pb Lay B)) D4 Pb S.nG cu rt j h).Φ) bga rs j := by
  intro cu c4 jr rt bga rs hsd j hj
  have hxt : xtE = fun cu' rt' => xtU1 U P (D4 cu' rt') := funext fun cu' => funext fun rt' => hxtE cu' rt'
  subst hxt
  have hhost := ZK60.ProtocolClassify.formAt_hosts_u1_raw U hU hcard Pb Lay B P hdr hsl cnA cnM hcn.1 hcn.2 ioIn
    ioOut (pubsU1 Pb Lay B S.nG) hdef D4 hX hrl hS hLay
    (ZK60.Exec.Block.Join.W16U1.Tab.pubR_of_u1 U hU Pb Lay B S.nG) cu rt bga rs hsd
  have hf := ZK60.Exec.Block.Join.W16U1.Help.helperU1_formAt_pubs U hcard P hdr (algShapeU1 P hdr)
    (dtU1 Pb Lay B P hdr (fun cu' rt' => xtU1 U P (D4 cu' rt')) (xcU1 U P D4 Pb Lay B) (pwcU1 U P D4 Pb Lay B))
    D4 Pb S.nG hU hsl cnA cnM ioIn ioOut Lay B hrl hk3 hk19 hk20 cu rt bga rs hhost j hj
  have hs21 : j < 21 := by
    simp only [w16r2RelKs, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  exact ZK60.ProtocolClassify.formAt_congr_poly U P _ _ _ bga rs j
    (ZK60.ProtocolClassify.polyS_congr_ah_u1 U P (hsame cu c4 jr rt) _ _ _ _ _ j hs21 _)
    (fun _ df' _ hdf' hk' hmem' => ZK60.ProtocolClassify.polyS_congr_ah_u1 U P (hsame cu c4 jr rt) _ _ _ _ _ hk'.1
      (ZK60.ProtocolClassify.progW16_shieldU1_hosted_lt21 _ _ _ _ j _ _ _ df' (hdef ▸ hdf') hk' hmem') _)
    hf

end Form

section Hbr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}

/-- **`hbr`** (diagonal form of `JcBlk4NH`) over any data family `D4` with an A-cut reading `DofA` (`hDA`) and a
base-valued A matrix (`hX`): `AlgH4.jcHbr4H` with `cover_xtU1_query`. -/
theorem jcHbrR {S : ZK60.Block.BlockShape} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1} (U : K)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hlc : bi.jp.P.logCols = 14)
    (D4 : Cuts3 L → RootsO → CmData K bi.jp.P) (DofA : List (QB L × Dig) → CmData K bi.jp.P)
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U bi.jp.P (D4 cu rt))
    (hDA : ∀ G off log b, aPl U bi.jp.P (DofA (cutsOf key domain hs hL bi.A G).1) off log b
      = aPl U bi.jp.P (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) off log b)
    (hX : ∀ cu rt i t, (D4 cu rt).X .a i t ∈ baseR K)
    {cnA cnM : ℕ} (hS : PrecR (cfgU1 cnA cnM) S) (hnG : 0 < S.nG) :
    ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        famsLogUpW16U1 →
      ∃ l, ∀ j, TU1 (K := K) bi.Pb S.nG j ≠ AlkU1 U bi.jp.P bi.Pb Lay bi.Bp DofA (cutsOf key domain hs hL bi.A G).1 l :=
  jcHbr4H U key domain hs hL k bi fH famsLogUpW16U1 (AlkU1 U bi.jp.P bi.Pb Lay bi.Bp DofA) (TU1 bi.Pb S.nG)
    (ZK60.Exec.Block.Join.W16U1.Look.hTtab_u1 bi.Pb hnG)
    (fun G q hq => by
      rw [hxtE] at hq
      exact ZK60.Exec.Block.Join.W16U1.Look.cover_xtU1_query U bi.jp.P bi.Pb Lay bi.Bp DofA
        (cutsOf key domain hs hL bi.A G).1 (D4 (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (hDA G)
        (hX _ _) hS hlc q hq)

end Hbr

/-! ## 5. `jcBlk4NH_asm` at the family -/

section Asm

open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4 (JcIOAgree jcAgree_withIO4 jcHEval4_polyS)

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **Block `k`'s `JcBlk4NH` over the per-role family**: `BlkAsm4.jcBlk4NH_asm` with `D4 := jcDof4R … cu [] none rt`,
`Dof4 := jcDof4R …`, the program `progW16 (cfgU1 cnA cnM) ioIn ioOut` over `pubsU1`, the lookups `AlkU1`/`TU1`/`mlkU1`
read off `DofA := jcDofAR …`, and `hEval` (from `hIO`), `hform`, `hformH`, `hbr`, `hhr` discharged. The remaining
arguments are instance data equations (`hxtE`, `hcs`, `hF4`), installed parameter facts, the role data's `hρA`, `hVA`,
and the cross-lane IO premises (`hIO` and the IO slot fields). -/
noncomputable def jcBlk4NH_R (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (πr : K → GF) (ix : CtU1 × CwU1 → ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hdrN inLen : ℕ) (bl : ℕ → ℕ) (hjposE : bi.jpos = hdrN + 1)
    (hhlE : bi.hdrLen = hdrN + 2 + inLen + ZK60.J.Run.jBlksLen bl k + 2)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    -- installed parameter facts
    (cnA cnM : ℕ) (hcn : cnA < 2 ^ 63 ∧ cnM < 2 ^ 63) (hlc : bi.jp.P.logCols = 14)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws)
    (hsl : bi.jp.P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots)
    (hdef : bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubsU1 bi.Pb Lay bi.Bp S.nG))
    (hprog : progOKb (rowLog bi.jp.P) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) bi.jp.P.geom.slots = true)
    (hls : bi.jp.P.logupSumClaim = DefW16.logupSumW16 (cfgU1 cnA cnM))
    (hS : PrecR (cfgU1 cnA cnM) S) (hnG : 0 < S.nG) (hLay : LayR (c := c0) Lay)
    (hk3 : bi.jp.P.kind 3 = SlotKind.standalone) (hk19 : bi.jp.P.kind 19 = SlotKind.standalone)
    (hk20 : bi.jp.P.kind 20 = SlotKind.standalone) (hcard : 78 < Fintype.card K)
    -- the role data and the family
    (RD : JcRD L kr μ ι) (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none)) (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K)
    -- the instance's data equations
    (hxtE : ∀ cu rt, bi.xtE cu rt = xtU1 U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt))
    (Rm : Cuts3 L → RootsO → ℕ → ℕ → K)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (Rm cu rt) bi.jp.P
      (polyS U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt) (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut)
        (pubsU1 bi.Pb Lay bi.Bp S.nG)))
    (Wd : ℕ) (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (Rm cu rt) Wd)
    (hNs : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1 < 64
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k (jcCsAHR U RD) Xc4)
    -- OPEN (cross-lane, ruling (i)): the IO half and the IO slots
    (hIO : ∀ cu c4 jr rt, JcIOAgree U bi.jp.P ev k (Xc4 cu c4 jr rt) (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt))
    (h22s : 22 < bi.jp.P.geom.slots.length) (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (pos : CtU1 × CwU1 → (Fin n → Bool))
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = πr (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = πr (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = xc4J xJ cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) :
    JcBlk4NH U key domain hs hL famsLogUpW16U1 πr ix SgIxU1 PrIxU1 TbIxU1 xJ k bi fH :=
  have hrl : 0 < rowLog bi.jp.P .a := by
    show 0 < bi.jp.P.logCols
    rw [hlc]
    norm_num
  have hX : ∀ cu rt i t, (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt).X .a i t ∈ baseR K :=
    fun cu rt => jcD4R_base bi.jp.P hlc RD rE QE (XE4 [] none) cu rt
  have hsame : ∀ cu c4 jr rt, ZK60.ProtocolClassify.SameAH (jcDof4R bi.jp.P hlc RD rE QE XE4 cu c4 jr rt)
      (jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) :=
    fun cu c4 jr rt => jcD4R_sameAH bi.jp.P hlc RD rE QE (XE4 c4 jr) (XE4 [] none) cu rt
  have hDA : ∀ G off log b, aPl U bi.jp.P (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none)
        (absOfC (chainEncB key domain hs L hL)) bi.A (cutsOf key domain hs hL bi.A G).1) off log b
      = aPl U bi.jp.P (jcDof4R bi.jp.P hlc RD rE QE XE4 (cutsOf key domain hs hL bi.A G) [] none
          (rootsOf (bi.A.run G).2)) off log b :=
    fun G off log b => jcD4R_hDA U key domain hs hL bi.A bi.jp.P hlc RD hρA hVA rE QE (XE4 [] none) G off log b
  BlkAsm4.jcBlk4NH_asm (U := U) (hU := hU) (hK2 := hK2) (key := key) (domain := domain) (hs := hs) (hL := hL)
    (hL20 := hL20) (fams := famsLogUpW16U1) (πr := πr) (ix := ix) (ιL := SgIxU1) (πL := PrIxU1) (κL := TbIxU1)
    (xJ := xJ) (k := k) (bi := bi) (fH := fH) (tag := tag) (ioIn := ioIn) (ioOut := ioOut)
    (checkOpening := checkOpening) (Rp := Rp) (srcEval := srcEval) (tags := tags) (kOpen := kOpen)
    (nttLog := nttLog) (first0 := first0) (hjp := hjp) (hdrN := hdrN) (inLen := inLen) (bl := bl)
    (hjposE := hjposE) (hhlE := hhlE) (hdec := hdec) (R := Rm) (Dof4 := jcDof4R bi.jp.P hlc RD rE QE XE4)
    (prog := DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) (pubs := pubsU1 bi.Pb Lay bi.Bp S.nG) (hF4 := hF4)
    (hprog := hprog)
    (hEval := jcHEval4_polyS U hU (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square) bi Rm Wd
      (jcDof4R bi.jp.P hlc RD rE QE XE4) _ _ hF4 hlin (fun j hj => ⟨(hNs j hj).1, (hNs j hj).2.2⟩) hdef hprog
      (jcAgree_withIO4 U ev k bi (jcCsAHR U RD) Xc4 hcs (jcDof4R bi.jp.P hlc RD rE QE XE4)
        (jcHAHR U bi.jp.P hlc RD rE QE XE4) hIO))
    (hcard := hcard) (D4 := fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) (hLay := hLay)
    (Wd := Wd) (hlin := hlin) (hNs := hNs) (hdr := hdr)
    (hform := jcHformR U hU hcard bi.jp.P hdr hsl bi.Pb bi.Bp cnA cnM hcn ioIn ioOut hdef hrl hS hLay
      (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) hX (jcDof4R bi.jp.P hlc RD rE QE XE4) hsame
      bi.xtE hxtE)
    (hformH := jcHformHR U hU hcard bi.jp.P hdr hsl bi.Pb bi.Bp cnA cnM hcn ioIn ioOut hdef hrl hS hLay hk3 hk19
      hk20 (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) hX (jcDof4R bi.jp.P hlc RD rE QE XE4) hsame
      bi.xtE hxtE)
    (Alk := AlkU1 U bi.jp.P bi.Pb Lay bi.Bp
      (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A))
    (T := TU1 bi.Pb S.nG)
    (mlk := mlkU1 U bi.jp.P
      (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A))
    (hNL := ZK60.Exec.Block.Join.W16U1.Look.hN_u1)
    (hbr := jcHbrR U key domain hs hL k bi fH hlc (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt)
      (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A) hxtE hDA hX hS hnG)
    (hhr := SchedH4.jcHhr4H U hU key domain hs hL k bi fH hdr hsl (pubsU1 bi.Pb Lay bi.Bp S.nG) hdef hlc hls
      (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt)
      (jcDofAR bi.jp.P hlc RD rE QE (XE4 [] none) (absOfC (chainEncB key domain hs L hL)) bi.A)
      (fun cu c4 jr rt => jcHcsHR U ev k RD Xc4 bi hcs hlc rE QE (XE4 [] none) cu c4 jr rt _) hDA hdec)
    (h22s := h22s) (n := n) (h21 := h21) (h22 := h22) (aIn := aIn) (aOut := aOut) (bIn4 := bIn4) (bOut4 := bOut4)
    (pos := pos) (hA := hA) (hB := hB) (hvIO := hvIO)

end Asm

/-! ## 6. J's role data -/

section JInst

/-- **J's role data**: A rows below `36` (`isAJ`), the tower's tables `VxAJ`/`VxHJ`, A's `2502` and H's `2604` legacy
rows placed by `jcLayA`/`jcLayH`. -/
noncomputable def jcRJ (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type} (dA dH : ℕ) (pos : ι → ℕ)
    (kr rows : ℕ) (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ) : JcRD L kr (Fin (2 ^ 20)) ι where
  isA := isAJ kr 36
  encG := encG
  e := e
  VA := VxAJ tags L h64 36 dA dH pos kr rows
  VH := VxHJ tags L h64 36 dA dH pos kr rows
  rA := 2502
  rH := 2604
  Q := Q
  ρA := jcLayA kr Q
  ρH := jcLayH kr Q

/-- **`hρA` at J** (`kr ≥ 7`): every cell of `jcLayA` is an A row. -/
theorem jcRJ_hρA (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type} (dA dH : ℕ) (pos : ι → ℕ)
    (kr rows : ℕ) (hkr : 7 ≤ kr) (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ) :
    ∀ i s, (jcRJ tags L h64 dA dH pos kr rows encG e Q).isA ((jcRJ tags L h64 dA dH pos kr rows encG e Q).ρA i s).1
      = true :=
  fun i s => jcLayA_isA kr Q hkr (le_refl 2502) i s

/-- **`hVA` at J**: `VxAJ` reads the A cut and root alone, by definition. -/
theorem jcRJ_hVA (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type} (dA dH : ℕ) (pos : ι → ℕ)
    (kr rows : ℕ) (encG : (Fin (2 ^ 20) → GF) →ₗ[GF] (ι → GF)) (e Q : ℕ) :
    ∀ cu rt, (jcRJ tags L h64 dA dH pos kr rows encG e Q).VA cu rt
      = (jcRJ tags L h64 dA dH pos kr rows encG e Q).VA (cu.1, [], []) (rt.1, none, none) :=
  fun _ _ => rfl

end JInst

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): at `kr = 7`, `Q = 0` every `ρA` cell over A's `2502` rows is an A
row (the premise `hρA` holds at J), and (failure fixture) every `ρH` cell over H's `2604` rows is not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (7, 0)
  honestAccepts x := (∀ (i : Fin 2502) (s : Fin (2 ^ 14 + x.2)), isAJ x.1 36 (jcLayA x.1 x.2 i s).1 = true)
    ∧ ∀ (i : Fin 2604) (s : Fin (2 ^ 14 + x.2)), isAJ x.1 36 (jcLayH x.1 x.2 i s).1 = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(7, 0), rfl, fun i s => jcLayA_isA 7 0 le_rfl (le_refl _) i s,
    fun i s => jcLayH_notA 7 0 le_rfl (le_refl _) i s⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
