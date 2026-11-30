/-
D63 Item (3) — Closing R13 & W16R2 Model Limit (b) (`HonestShieldHooksComp.lean`):
replaces the three self-reported header fields of `HonestShieldHooks.ShdHdr` (`tierOk : Bool`,
`nttOk : Bool`, `wholeRunBits : ℕ`) with **computable verifier checks** derived directly from
concrete statement parameters (`ShdTier`, `ShdWholeRunGeom`), matching the Rust verifier
line-for-line:

1. **Certified `2^160`-scaled dyadic ceiling arithmetic** (`divScaleCeil`, `mulScaleCeil`,
   `powScaleCeil`, `powRatioCeil`) with proved `ℚ` soundness bounds (`powRatioCeil_sound`),
   enabling fast, exact, float-free kernel evaluation (`decide`) that is strictly conservative
   over the real rational D27 union bound.
2. **Computable tier check `shdTierCheck`** (`token_io.rs:207-248`): checks `lookupExtDegree = 2`,
   stage and endpoint row geometry/rate/pad bounds, DESIGN B-1 floors (`stageLogN ≥ 12`,
   stage per-opening `≤ 2^-103`, endpoint per-opening `≤ 2^-106`), `openedCols = 256` (`MASK_Q`),
   and registered-tier membership (`ShdTier.r1Mvp`).
3. **Computable NTT table-fit check `shdFitsNttTables`** (`protocol.rs:59-65`,
   `classify_run.rs:908`): checks power-of-two inverse rates, `max(blkLogCols + log2(blkInvRate), 12) ≤ 20`,
   and `blkEpLogN + log2(blkEpInvRate) ≤ 20` (`NTT_LOG_MAX = 20`, `MASK_LOG_DOM = 12`).
4. **Computable D27 whole-run floor `shdWholeRunFloorBits`** (`classify.rs:1381-1414`,
   `run.rs:108-188`, `token_io.rs:280-341`, `classify_run.rs:902-904`): derives the exact whole-run
   union bound (`column + logup + omitted`) for both `GeneralCode` (R13) and `UniqueDecoding` (W16R2,
   D59 / BCIKS20 Thm 3.1), proving `shdWholeRunFloorBits ShdTier.r1Mvp shdR13Geom = 96` (exact match
   to `classify_r16b_tests.rs:145`) and `shdWholeRunFloorBits ShdTier.r1Mvp shdW16R2Geom = 97`
   (matching `W16R2_SHIELD_T128_H24`), together with `shdWholeRunErrorQ_le_two_pow_neg_floor`.
5. **Non-trivial refusal theorems** proving `shdPreAComp` genuinely rejects invalid tiers,
   unregistered tiers, NTT ceiling overflows, low D27 floors, wrong block counts, and mismatched
   N-r13-1 table digests, plus `shdPreBComp` and `shdCheck0Comp` block-digest refusals.
6. **Complete unconditional `ProductionReadyL` theorems** with computable `shdPreAComp` (ZERO open
   `W_zk` or hook premises, ZERO self-reported `tierOk`/`nttOk`/`wholeRunBits`) for R13
   (`shdP_honest_productionReadyL_compHooks`) and W16R2 (`shdU1_honest_productionReadyL_compHooks`
   and `shdU1_honest_productionReadyL_compHooks_split`).

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.HonestShieldZKProgInst
import ZK60Formal.HonestShieldU1ZKProgInst

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShield

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.RunShape ZK60.RunShape.Shield
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestRun ZK60.HonestOpen
open ZK60.Circuit (gP)

/-! ## 1. Certified `2^160`-scaled dyadic ceiling arithmetic -/

section DyadicCeil

/-- Dyadic scale exponent `160` (`2^-160 ≈ 6.8 × 10^-49`, >16 orders of magnitude finer than `2^-95`). -/
def shdScaleExp : ℕ := 160

/-- Dyadic denominator `2^160`. -/
def shdScale : ℕ := 2 ^ shdScaleExp

theorem shdScale_pos : 0 < shdScale := Nat.two_pow_pos shdScaleExp

/-- Ceiling of `(a * 2^160) / b` in `ℕ`. -/
def divScaleCeil (a b : ℕ) : ℕ :=
  if b = 0 then shdScale else (a * shdScale + (b - 1)) / b

/-- Ceiling of `(x * y) / 2^160` in `ℕ`. -/
def mulScaleCeil (x y : ℕ) : ℕ :=
  (x * y + (shdScale - 1)) / shdScale

/-- Structural fuel-bounded binary exponentiation of a `2^160`-scaled fraction with per-step
ceiling rounding (avoids `WellFounded.fix` so kernel `decide` reduces in `O(log q)` steps). -/
def powScaleCeilFuel (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => shdScale
  | _, 0 => shdScale
  | fuel + 1, q =>
    let half := powScaleCeilFuel base fuel (q / 2)
    let sq := mulScaleCeil half half
    if q % 2 = 0 then sq else mulScaleCeil sq base

/-- Binary exponentiation of a `2^160`-scaled fraction with per-step ceiling rounding. -/
def powScaleCeil (base q : ℕ) : ℕ :=
  powScaleCeilFuel base (Nat.log2 q + 1) q

/-- Certified `2^160`-scaled ceiling upper bound on `(a / b)^q`. -/
def powRatioCeil (a b q : ℕ) : ℕ :=
  powScaleCeil (divScaleCeil a b) q

theorem nat_le_mul_div_ceil (m d : ℕ) (hd : 0 < d) : m ≤ ((m + (d - 1)) / d) * d := by
  have h1 : m + (d - 1) < ((m + (d - 1)) / d + 1) * d := by
    have hlt := Nat.lt_div_mul_add (a := m + (d - 1)) hd
    have heq : ((m + (d - 1)) / d + 1) * d = (m + (d - 1)) / d * d + d := Nat.succ_mul _ _
    omega
  have heq : ((m + (d - 1)) / d + 1) * d = ((m + (d - 1)) / d) * d + d := Nat.succ_mul _ _
  omega

theorem divScaleCeil_sound (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (divScaleCeil a b : ℚ) / (shdScale : ℚ) := by
  have hne : b ≠ 0 := Nat.ne_of_gt hb
  have hdef : divScaleCeil a b = (a * shdScale + (b - 1)) / b := by
    unfold divScaleCeil; exact ite_eq_right hne
  rw [hdef]
  have hnat : a * shdScale ≤ ((a * shdScale + (b - 1)) / b) * b :=
    nat_le_mul_div_ceil (a * shdScale) b hb
  have hq : (a : ℚ) * (shdScale : ℚ) ≤ (((a * shdScale + (b - 1)) / b : ℕ) : ℚ) * (b : ℚ) := by
    exact_mod_cast hnat
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hsQ : (0 : ℚ) < (shdScale : ℚ) := Nat.cast_pos.mpr shdScale_pos
  rw [div_le_div_iff₀ hbQ hsQ]
  exact hq

theorem mulScaleCeil_sound (x y : ℕ) :
    ((x : ℚ) / (shdScale : ℚ)) * ((y : ℚ) / (shdScale : ℚ))
      ≤ (mulScaleCeil x y : ℚ) / (shdScale : ℚ) := by
  have hnat : x * y ≤ mulScaleCeil x y * shdScale :=
    nat_le_mul_div_ceil (x * y) shdScale shdScale_pos
  have hq : (x : ℚ) * (y : ℚ) ≤ (mulScaleCeil x y : ℚ) * (shdScale : ℚ) := by
    exact_mod_cast hnat
  have hsQ : (0 : ℚ) < (shdScale : ℚ) := Nat.cast_pos.mpr shdScale_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hsQ hsQ) hsQ]
  have : (mulScaleCeil x y : ℚ) * ((shdScale : ℚ) * (shdScale : ℚ))
      = ((mulScaleCeil x y : ℚ) * (shdScale : ℚ)) * (shdScale : ℚ) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hq (le_of_lt hsQ)

theorem powScaleCeilFuel_sound (base : ℕ) :
    ∀ (fuel q : ℕ), q < 2 ^ fuel →
      ((base : ℚ) / (shdScale : ℚ)) ^ q ≤ (powScaleCeilFuel base fuel q : ℚ) / (shdScale : ℚ)
  | 0, q, hq => by
    have hq0 : q = 0 := by omega
    subst hq0
    have hs0 : (shdScale : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr shdScale_pos)
    simp [powScaleCeilFuel, div_self hs0]
  | fuel + 1, 0, _ => by
    have hs0 : (shdScale : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr shdScale_pos)
    simp [powScaleCeilFuel, div_self hs0]
  | fuel + 1, q + 1, hq => by
    have hhalf_lt : (q + 1) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hhalf := powScaleCeilFuel_sound base fuel ((q + 1) / 2) hhalf_lt
    have hnonneg : (0 : ℚ) ≤ ((base : ℚ) / (shdScale : ℚ)) ^ ((q + 1) / 2) :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    have hsq1 : (((base : ℚ) / (shdScale : ℚ)) ^ ((q + 1) / 2)) *
          (((base : ℚ) / (shdScale : ℚ)) ^ ((q + 1) / 2))
        ≤ ((powScaleCeilFuel base fuel ((q + 1) / 2) : ℚ) / (shdScale : ℚ)) *
          ((powScaleCeilFuel base fuel ((q + 1) / 2) : ℚ) / (shdScale : ℚ)) :=
      mul_le_mul hhalf hhalf hnonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hsq : ((base : ℚ) / (shdScale : ℚ)) ^ (2 * ((q + 1) / 2))
        ≤ (mulScaleCeil (powScaleCeilFuel base fuel ((q + 1) / 2))
            (powScaleCeilFuel base fuel ((q + 1) / 2)) : ℚ) / (shdScale : ℚ) := by
      rw [two_mul, pow_add]
      exact hsq1.trans (mulScaleCeil_sound _ _)
    simp only [powScaleCeilFuel]
    by_cases hev : (q + 1) % 2 = 0
    · rw [ite_eq_left hev]
      have hqeq : q + 1 = 2 * ((q + 1) / 2) := by omega
      conv_lhs => rw [hqeq]
      exact hsq
    · rw [ite_eq_right hev]
      have hqeq : q + 1 = 2 * ((q + 1) / 2) + 1 := by omega
      conv_lhs => rw [hqeq, pow_succ]
      have hbn : (0 : ℚ) ≤ (base : ℚ) / (shdScale : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right hsq hbn).trans (mulScaleCeil_sound _ _)

theorem powScaleCeil_sound (base q : ℕ) :
    ((base : ℚ) / (shdScale : ℚ)) ^ q ≤ (powScaleCeil base q : ℚ) / (shdScale : ℚ) := by
  refine powScaleCeilFuel_sound base (Nat.log2 q + 1) q ?_
  cases q with
  | zero => decide
  | succ n => exact (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self _)

theorem powRatioCeil_sound (a b q : ℕ) (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)) ^ q ≤ (powRatioCeil a b q : ℚ) / (shdScale : ℚ) := by
  have hbase : (a : ℚ) / (b : ℚ) ≤ (divScaleCeil a b : ℚ) / (shdScale : ℚ) :=
    divScaleCeil_sound a b hb
  have h0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ h0 hbase q).trans (powScaleCeil_sound (divScaleCeil a b) q)

end DyadicCeil

/-! ## 2. Computable Tier Check (`token_io.rs:165-248`) and NTT Fit (`protocol.rs:59-65`) -/

section TierAndNtt

/-- Exact power-of-two test in `ℕ`. -/
def isPow2Nat (n : ℕ) : Bool :=
  decide (0 < n ∧ 2 ^ Nat.log2 n = n)

/-- General-code column test miss probability `((2*enc + (n + q)) / (3*enc))^q`, scaled by `2^160`
(`token_io.rs:280-290`, D15 `(1 - δ/3)^Q` with `δ = 1 - (n + q)/(n * r)`). -/
def generalColScaled (logN invRate q : ℕ) : ℕ :=
  let n := 2 ^ logN
  let enc := n * invRate
  powRatioCeil (2 * enc + (n + q)) (3 * enc) q

/-- Exact rational general-code column test bound `((2*enc + (n + q)) / (3*enc))^q`. -/
def generalColQ (logN invRate q : ℕ) : ℚ :=
  let n := 2 ^ logN
  let enc := n * invRate
  (((2 * enc + (n + q) : ℕ) : ℚ) / ((3 * enc : ℕ) : ℚ)) ^ q

theorem generalColScaled_sound (logN invRate q : ℕ) (hr : 0 < invRate) :
    generalColQ logN invRate q ≤ (generalColScaled logN invRate q : ℚ) / (shdScale : ℚ) := by
  unfold generalColQ generalColScaled
  have hpos : 0 < 3 * (2 ^ logN * invRate) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos logN) hr)
  exact powRatioCeil_sound _ _ q hpos

/-- Mask commitment `M` column test bound (`token_io.rs:294-296`, `MASK_VEC = 1024`, `MASK_DOM = 4096`,
`MASK_Q = 256`), scaled by `2^160`. -/
def maskColScaled : ℕ :=
  powRatioCeil (2 * 4096 + 1024) (3 * 4096) 256

/-- Exact rational mask commitment `M` column test bound. -/
def maskColQ : ℚ :=
  (((2 * 4096 + 1024 : ℕ) : ℚ) / ((3 * 4096 : ℕ) : ℚ)) ^ 256

theorem maskColScaled_sound :
    maskColQ ≤ (maskColScaled : ℚ) / (shdScale : ℚ) :=
  powRatioCeil_sound _ _ 256 (by decide)

/-- Concrete token-I/O tier structure mirroring Rust's `token_io::Tier` (`token_io.rs:165-180`). -/
structure ShdTier where
  name : String
  openedCols : ℕ
  stageLogN : ℕ
  stageInvRate : ℕ
  epLogN : ℕ
  epInvRate : ℕ
  lookupExtDegree : ℕ
  deriving DecidableEq

/-- Registered D27 MVP tier (`token_io.rs:190`, `Tier::R1_MVP`). -/
def ShdTier.r1Mvp : ShdTier where
  name := "mvp-95-whole-run (D27)"
  openedCols := 256
  stageLogN := 12
  stageInvRate := 4
  epLogN := 8
  epInvRate := 8
  lookupExtDegree := 2

/-- Registered tiers (`token_io.rs:196`, review TR-1). -/
def shdRegisteredTiers : List ShdTier := [ShdTier.r1Mvp]

/-- Per-geometry range check helper matching `token_io.rs:211-218`. -/
def shdTierGeomOk (openedCols logN invRate : ℕ) : Bool :=
  decide (2 ≤ logN ∧ logN ≤ 20 ∧ isPow2Nat invRate = true ∧ 2 ≤ invRate
    ∧ logN + Nat.log2 invRate ≤ 24 ∧ 0 < openedCols ∧ openedCols ≤ 2 ^ logN)

/-- Computable tier check (`token_io.rs:207-248`, `Tier::check`): checks `F_p^2`, stage/endpoint
geometries, DESIGN B-1 floors (`stageLogN ≥ 12`, stage per-opening `≤ 2^-103`, endpoint per-opening
`≤ 2^-106`), `MASK_Q = 256` (review TR-2), and registered-tier membership (review TR-1). -/
def shdTierCheck (t : ShdTier) : Except String Unit :=
  if t.lookupExtDegree ≠ 2 then
    .error "token I/O tier: LogUp challenges only built over F_p^2"
  else if shdTierGeomOk t.openedCols t.stageLogN t.stageInvRate ≠ true then
    .error "token I/O tier: stage row geometry out of range"
  else if shdTierGeomOk t.openedCols t.epLogN t.epInvRate ≠ true then
    .error "token I/O tier: endpoint row geometry out of range"
  else if t.stageLogN < 12 then
    .error "token I/O tier: stage row width below DESIGN B-1 floor 2^12"
  else if t.openedCols ≠ 256 then
    .error "token I/O tier: only MASK_Q = 256 column checks built (review TR-2)"
  else if shdScale < generalColScaled t.stageLogN t.stageInvRate t.openedCols * 2 ^ 103 then
    .error "token I/O tier: stage per-opening error above DESIGN B-1 floor 2^-103"
  else if shdScale < generalColScaled t.epLogN t.epInvRate t.openedCols * 2 ^ 106 then
    .error "token I/O tier: endpoint per-opening error above DESIGN B-1 floor 2^-106"
  else if decide (t ∈ shdRegisteredTiers) ≠ true then
    .error "token I/O tier: not a registered tier (review TR-1)"
  else
    .ok ()

theorem shdTierCheck_r1Mvp : shdTierCheck ShdTier.r1Mvp = .ok () := by decide

/-- Block column-test regime (`shape.rs:345`, D15 `GeneralCode` vs D59 `UniqueDecoding`). -/
inductive ShdColRegime where
  | generalCode
  | uniqueDecoding
  deriving DecidableEq

/-- Concrete statement geometry inputs for `fits_the_ntt_tables` and `whole_run_of_classifier`. -/
structure ShdWholeRunGeom where
  blkLogCols : ℕ
  blkInvRate : ℕ
  blkOpenedCols : ℕ
  blkEpLogN : ℕ
  blkEpInvRate : ℕ
  regime : ShdColRegime
  nBlocks : ℕ
  dPad : ℕ
  tokens : ℕ
  blkLogupNum : ℕ
  inLogupN : ℕ
  inLogupR : ℕ
  outLogupN : ℕ
  outLogupR : ℕ
  deriving DecidableEq

/-- NTT prototype ceiling `2^20` (`protocol.rs:47`, `NTT_LOG_MAX`) and mask domain `2^12` (`MASK_LOG_DOM`). -/
def shdNttLogMax : ℕ := 20
def shdMaskLogDom : ℕ := 12

/-- Computable NTT table-fit check (`protocol.rs:59-65`, `fits_the_ntt_tables`, `classify_run.rs:908`). -/
def shdFitsNttTables (g : ShdWholeRunGeom) : Except String Unit :=
  if isPow2Nat g.blkInvRate ≠ true ∨ isPow2Nat g.blkEpInvRate ≠ true then
    .error "private block: inverse rate is not a power of two"
  else if shdNttLogMax < max (g.blkLogCols + Nat.log2 g.blkInvRate) shdMaskLogDom then
    .error "private block: block evaluation domain exceeds NTT_LOG_MAX"
  else if shdNttLogMax < g.blkEpLogN + Nat.log2 g.blkEpInvRate then
    .error "private block: endpoint evaluation domain exceeds NTT_LOG_MAX"
  else
    .ok ()

/-- Concrete R13 Shieldstral-1.0-3B T128 H24 geometry (`classify_r16b_tests.rs:145`: `N = 66,879,488`,
`T_d = 16,896`, `blkLogupNum = 66,947,071`; `inLogup = (4096, 131072)`, `outLogup = (53248, 256)`). -/
def shdR13Geom : ShdWholeRunGeom where
  blkLogCols := 14
  blkInvRate := 4
  blkOpenedCols := 256
  blkEpLogN := 14
  blkEpInvRate := 4
  regime := .generalCode
  nBlocks := 26
  dPad := 4096
  tokens := 128
  blkLogupNum := 66947071
  inLogupN := 4096
  inLogupR := 131072
  outLogupN := 53248
  outLogupR := 256

/-- Concrete W16R2 Shieldstral-1.0-3B T128 H24 (`export_u1`) geometry (`shape.rs:297-310, 2522-2530`,
`N = 34,897,920`, `T_d = 16,896`, `blkLogupNum = 34,965,503`; `UniqueDecoding` at `Q = 280`, rate `1/2`). -/
def shdW16R2Geom : ShdWholeRunGeom where
  blkLogCols := 14
  blkInvRate := 2
  blkOpenedCols := 280
  blkEpLogN := 14
  blkEpInvRate := 2
  regime := .uniqueDecoding
  nBlocks := 26
  dPad := 4096
  tokens := 128
  blkLogupNum := 34965503
  inLogupN := 4096
  inLogupR := 131072
  outLogupN := 53248
  outLogupR := 256

theorem shdFitsNttTables_r13 : shdFitsNttTables shdR13Geom = .ok () := by decide
theorem shdFitsNttTables_w16r2 : shdFitsNttTables shdW16R2Geom = .ok () := by decide

end TierAndNtt

/-! ## 3. Computable D27 Whole-Run Union Bound (`classify.rs:1381-1414`, `run.rs:108-188`) -/

section WholeRunComp

/-- Regular hiding-opening column test bound, scaled by `2^160` (`token_io.rs:313-324`,
`shape.rs:353-364`): D15 `((2N+K)/(3N))^Q` under `generalCode`, D59 BCIKS20 Thm 3.1
`((N - (e + 1))/N)^Q` with `e = ⌊(N - K)/2⌋` under `uniqueDecoding`. -/
def regularColScaled (regime : ShdColRegime) (logN invRate q : ℕ) : ℕ :=
  match regime with
  | .generalCode => generalColScaled logN invRate q
  | .uniqueDecoding =>
    let n := 2 ^ logN
    let enc := n * invRate
    let k := n + q
    let e := (enc - k) / 2
    powRatioCeil (enc - (e + 1)) enc q

/-- Exact rational regular hiding-opening column test bound. -/
def regularColQ (regime : ShdColRegime) (logN invRate q : ℕ) : ℚ :=
  match regime with
  | .generalCode => generalColQ logN invRate q
  | .uniqueDecoding =>
    let n := 2 ^ logN
    let enc := n * invRate
    let k := n + q
    let e := (enc - k) / 2
    (((enc - (e + 1) : ℕ) : ℚ) / (enc : ℚ)) ^ q

theorem regularColScaled_sound (regime : ShdColRegime) (logN invRate q : ℕ) (hr : 0 < invRate) :
    regularColQ regime logN invRate q ≤ (regularColScaled regime logN invRate q : ℚ) / (shdScale : ℚ) := by
  cases regime with
  | generalCode => exact generalColScaled_sound logN invRate q hr
  | uniqueDecoding =>
    unfold regularColQ regularColScaled
    have hpos : 0 < 2 ^ logN * invRate := Nat.mul_pos (Nat.two_pow_pos logN) hr
    exact powRatioCeil_sound _ _ q hpos

/-- Regular hiding-opening PCS field term (`token_io.rs:333-341`), scaled by `2^160`:
`2^-113` under `generalCode`; `max((N + 4096)/p^2, 2^-113)` under `uniqueDecoding`. -/
def regularFieldScaled (regime : ShdColRegime) (logN invRate : ℕ) : ℕ :=
  let base := 2 ^ (shdScaleExp - 113)
  match regime with
  | .generalCode => base
  | .uniqueDecoding =>
    let enc := 2 ^ logN * invRate
    max (divScaleCeil (enc + 4096) (gP * gP)) base

/-- Exact rational regular hiding-opening PCS field term. -/
def regularFieldQ (regime : ShdColRegime) (logN invRate : ℕ) : ℚ :=
  let base : ℚ := (1 : ℚ) / (2 ^ 113 : ℕ)
  match regime with
  | .generalCode => base
  | .uniqueDecoding =>
    let enc := 2 ^ logN * invRate
    max (((enc + 4096 : ℕ) : ℚ) / ((gP * gP : ℕ) : ℚ)) base

private theorem two_pow_sub_div_shdScale (k : ℕ) (hk : k ≤ shdScaleExp) :
    ((1 : ℚ) / ((2 ^ k : ℕ) : ℚ)) = ((2 ^ (shdScaleExp - k) : ℕ) : ℚ) / (shdScale : ℚ) := by
  have hk0 : ((2 ^ k : ℕ) : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.two_pow_pos k))
  have hs0 : (shdScale : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr shdScale_pos)
  rw [div_eq_div_iff hk0 hs0, one_mul]
  have hnat : shdScale = 2 ^ (shdScaleExp - k) * 2 ^ k := by
    unfold shdScale
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  exact_mod_cast hnat

theorem regularFieldScaled_sound (regime : ShdColRegime) (logN invRate : ℕ) :
    regularFieldQ regime logN invRate ≤ (regularFieldScaled regime logN invRate : ℚ) / (shdScale : ℚ) := by
  cases regime with
  | generalCode =>
    unfold regularFieldQ regularFieldScaled
    exact le_of_eq (two_pow_sub_div_shdScale 113 (by decide))
  | uniqueDecoding =>
    unfold regularFieldQ regularFieldScaled
    dsimp only
    have hp2 : 0 < gP * gP := by norm_num [gP]
    have h1 := divScaleCeil_sound (2 ^ logN * invRate + 4096) (gP * gP) hp2
    have h2 : (1 : ℚ) / ((2 ^ 113 : ℕ) : ℚ)
        = ((2 ^ (shdScaleExp - 113) : ℕ) : ℚ) / (shdScale : ℚ) :=
      two_pow_sub_div_shdScale 113 (by decide)
    exact max_le
      (h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (Nat.cast_nonneg _)))
      ((le_of_eq h2).trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (Nat.cast_nonneg _)))

/-- Combined LogUp numerator matching `classify.rs:1393-1410` (`OUT-C + IN-C + L * blk`). -/
def shdLogupTotalNum (g : ShdWholeRunGeom) : ℕ :=
  let outNum := g.outLogupN + 3 * g.outLogupR - 1
  let lg := Nat.log2 g.dPad
  let inNum := g.inLogupN + g.inLogupR * (3 + lg) + g.tokens * lg
  outNum + inNum + g.nBlocks * g.blkLogupNum

/-- Whole-run D27 union bound (`column + logup + omitted`), scaled by `2^160` (`classify.rs:1381-1414`).
Uses `2^-117` per stage (strictly conservative over Rust's `2^-117.2`) and `2^160` ceiling arithmetic. -/
def shdWholeRunTotalScaled (t : ShdTier) (g : ShdWholeRunGeom) : ℕ :=
  let colScaled :=
    4 * generalColScaled t.stageLogN t.stageInvRate t.openedCols
    + (2 + g.nBlocks) * maskColScaled
    + generalColScaled t.epLogN t.epInvRate t.openedCols
    + 2 * g.nBlocks * regularColScaled g.regime g.blkLogCols g.blkInvRate g.blkOpenedCols
    + (g.nBlocks + 1) * regularColScaled g.regime g.blkEpLogN g.blkEpInvRate g.blkOpenedCols
  let logupScaled := divScaleCeil (shdLogupTotalNum g) (gP * gP)
  let openings := 4 * g.nBlocks + 8
  let special := match g.regime with | .generalCode => 0 | .uniqueDecoding => 3 * g.nBlocks + 1
  let specialFieldScaled :=
    match g.regime with
    | .generalCode => 0
    | .uniqueDecoding =>
      2 * g.nBlocks * regularFieldScaled g.regime g.blkLogCols g.blkInvRate
      + (g.nBlocks + 1) * regularFieldScaled g.regime g.blkEpLogN g.blkEpInvRate
  let omittedScaled :=
    (openings - special) * 2 ^ (shdScaleExp - 113)
    + specialFieldScaled
    + (g.nBlocks + 2) * 2 ^ (shdScaleExp - 117)
  colScaled + logupScaled + omittedScaled

/-- Exact rational D27 whole-run union bound (`column + logup + omitted`, with `2^-117 ≥ 2^-117.2`
per stage). -/
def shdWholeRunErrorQ (t : ShdTier) (g : ShdWholeRunGeom) : ℚ :=
  let colQ :=
    4 * generalColQ t.stageLogN t.stageInvRate t.openedCols
    + ((2 + g.nBlocks : ℕ) : ℚ) * maskColQ
    + generalColQ t.epLogN t.epInvRate t.openedCols
    + ((2 * g.nBlocks : ℕ) : ℚ) * regularColQ g.regime g.blkLogCols g.blkInvRate g.blkOpenedCols
    + ((g.nBlocks + 1 : ℕ) : ℚ) * regularColQ g.regime g.blkEpLogN g.blkEpInvRate g.blkOpenedCols
  let logupQ := (shdLogupTotalNum g : ℚ) / ((gP * gP : ℕ) : ℚ)
  let openings := 4 * g.nBlocks + 8
  let special := match g.regime with | .generalCode => 0 | .uniqueDecoding => 3 * g.nBlocks + 1
  let specialFieldQ : ℚ :=
    match g.regime with
    | .generalCode => 0
    | .uniqueDecoding =>
      ((2 * g.nBlocks : ℕ) : ℚ) * regularFieldQ g.regime g.blkLogCols g.blkInvRate
      + ((g.nBlocks + 1 : ℕ) : ℚ) * regularFieldQ g.regime g.blkEpLogN g.blkEpInvRate
  let omittedQ :=
    ((openings - special : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 113 : ℕ) : ℚ))
    + specialFieldQ
    + ((g.nBlocks + 2 : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ 117 : ℕ) : ℚ))
  colQ + logupQ + omittedQ

private theorem mul_nat_div_le (c : ℕ) {q : ℚ} {n : ℕ} (h : q ≤ (n : ℚ) / (shdScale : ℚ)) :
    (c : ℚ) * q ≤ ((c * n : ℕ) : ℚ) / (shdScale : ℚ) := by
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg c)
  simpa only [Nat.cast_mul, mul_div_assoc] using h1

private theorem add_div_nat_le {a b : ℚ} {m n : ℕ}
    (ha : a ≤ (m : ℚ) / (shdScale : ℚ)) (hb : b ≤ (n : ℚ) / (shdScale : ℚ)) :
    a + b ≤ ((m + n : ℕ) : ℚ) / (shdScale : ℚ) := by
  rw [Nat.cast_add, add_div]
  exact add_le_add ha hb

/-- Soundness of the computable `2^160`-scaled whole-run union bound against the exact rational bound. -/
theorem shdWholeRunTotalScaled_sound (t : ShdTier) (g : ShdWholeRunGeom)
    (hsr : 0 < t.stageInvRate) (her : 0 < t.epInvRate)
    (hbr : 0 < g.blkInvRate) (hber : 0 < g.blkEpInvRate) :
    shdWholeRunErrorQ t g ≤ (shdWholeRunTotalScaled t g : ℚ) / (shdScale : ℚ) := by
  unfold shdWholeRunErrorQ shdWholeRunTotalScaled
  dsimp only
  have hc1 : (4 : ℚ) * generalColQ t.stageLogN t.stageInvRate t.openedCols
      ≤ ((4 * generalColScaled t.stageLogN t.stageInvRate t.openedCols : ℕ) : ℚ) / (shdScale : ℚ) :=
    mul_nat_div_le 4 (generalColScaled_sound t.stageLogN t.stageInvRate t.openedCols hsr)
  have hc2 := mul_nat_div_le (2 + g.nBlocks) maskColScaled_sound
  have hc3 := generalColScaled_sound t.epLogN t.epInvRate t.openedCols her
  have hc4 := mul_nat_div_le (2 * g.nBlocks) (regularColScaled_sound g.regime g.blkLogCols g.blkInvRate g.blkOpenedCols hbr)
  have hc5 := mul_nat_div_le (g.nBlocks + 1) (regularColScaled_sound g.regime g.blkEpLogN g.blkEpInvRate g.blkOpenedCols hber)
  have hcol := add_div_nat_le (add_div_nat_le (add_div_nat_le (add_div_nat_le hc1 hc2) hc3) hc4) hc5
  have hlog : (shdLogupTotalNum g : ℚ) / ((gP * gP : ℕ) : ℚ)
      ≤ (divScaleCeil (shdLogupTotalNum g) (gP * gP) : ℚ) / (shdScale : ℚ) :=
    divScaleCeil_sound _ _ (by norm_num [gP])
  have ho1 := mul_nat_div_le
    (4 * g.nBlocks + 8 - match g.regime with | .generalCode => 0 | .uniqueDecoding => 3 * g.nBlocks + 1)
    (le_of_eq (two_pow_sub_div_shdScale 113 (by decide)))
  have ho2 :
      (match g.regime with
        | .generalCode => (0 : ℚ)
        | .uniqueDecoding =>
          ((2 * g.nBlocks : ℕ) : ℚ) * regularFieldQ g.regime g.blkLogCols g.blkInvRate
          + ((g.nBlocks + 1 : ℕ) : ℚ) * regularFieldQ g.regime g.blkEpLogN g.blkEpInvRate)
      ≤ ((match g.regime with
          | .generalCode => 0
          | .uniqueDecoding =>
            2 * g.nBlocks * regularFieldScaled g.regime g.blkLogCols g.blkInvRate
            + (g.nBlocks + 1) * regularFieldScaled g.regime g.blkEpLogN g.blkEpInvRate : ℕ) : ℚ)
        / (shdScale : ℚ) := by
    cases hreg : g.regime with
    | generalCode => simp
    | uniqueDecoding =>
      exact add_div_nat_le
        (mul_nat_div_le (2 * g.nBlocks) (regularFieldScaled_sound .uniqueDecoding g.blkLogCols g.blkInvRate))
        (mul_nat_div_le (g.nBlocks + 1) (regularFieldScaled_sound .uniqueDecoding g.blkEpLogN g.blkEpInvRate))
  have ho3 := mul_nat_div_le (g.nBlocks + 2) (le_of_eq (two_pow_sub_div_shdScale 117 (by decide)))
  have hom := add_div_nat_le (add_div_nat_le ho1 ho2) ho3
  exact add_div_nat_le (add_div_nat_le hcol hlog) hom

/-- Computable derived D27 whole-run security floor in whole bits (`⌊-log₂(total)⌋`,
`classify.rs:1413`). -/
def shdWholeRunFloorBits (t : ShdTier) (g : ShdWholeRunGeom) : ℕ :=
  let s := shdWholeRunTotalScaled t g
  if s = 0 then shdScaleExp
  else if shdScale < s then 0
  else
    let b := shdScaleExp - Nat.log2 s
    if s * 2 ^ b ≤ shdScale then b else b - 1

/-- Specification of `shdWholeRunFloorBits`: whenever the scaled error is `≤ 1`, the returned
floor `b` certifies `totalScaled * 2^b ≤ 2^160`. -/
theorem shdWholeRunFloorBits_spec (t : ShdTier) (g : ShdWholeRunGeom)
    (hle : shdWholeRunTotalScaled t g ≤ shdScale) :
    shdWholeRunTotalScaled t g * 2 ^ (shdWholeRunFloorBits t g) ≤ shdScale := by
  unfold shdWholeRunFloorBits
  dsimp only
  set s := shdWholeRunTotalScaled t g
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, hs0, Nat.zero_mul]; exact Nat.zero_le _
  · rw [ite_eq_right hs0, ite_eq_right (Nat.not_lt.mpr hle)]
    by_cases hfit : s * 2 ^ (shdScaleExp - Nat.log2 s) ≤ shdScale
    · rw [ite_eq_left hfit]; exact hfit
    · rw [ite_eq_right hfit]
      have hlog_le : Nat.log2 s ≤ shdScaleExp := by
        have h1 : 2 ^ Nat.log2 s ≤ s := Nat.log2_self_le hs0
        have h2 : 2 ^ Nat.log2 s ≤ 2 ^ shdScaleExp := h1.trans hle
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
      have hlog_lt : Nat.log2 s < shdScaleExp := by
        rcases Nat.eq_or_lt_of_le hlog_le with heq | hlt
        · exfalso
          apply hfit
          rw [heq, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          exact hle
        · exact hlt
      have hs_lt : s < 2 ^ (Nat.log2 s + 1) := (Nat.log2_lt hs0).mp (Nat.lt_succ_self _)
      have hmul : s * 2 ^ (shdScaleExp - Nat.log2 s - 1)
          ≤ 2 ^ (Nat.log2 s + 1) * 2 ^ (shdScaleExp - Nat.log2 s - 1) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hs_lt)
      have hexp : Nat.log2 s + 1 + (shdScaleExp - Nat.log2 s - 1) = shdScaleExp := by omega
      rw [← Nat.pow_add, hexp] at hmul
      exact hmul

/-- Exact rational D27 security certification: `shdWholeRunErrorQ t g ≤ 1 / 2^(shdWholeRunFloorBits t g)`. -/
theorem shdWholeRunErrorQ_le_two_pow_neg_floor (t : ShdTier) (g : ShdWholeRunGeom)
    (hsr : 0 < t.stageInvRate) (her : 0 < t.epInvRate)
    (hbr : 0 < g.blkInvRate) (hber : 0 < g.blkEpInvRate)
    (hle : shdWholeRunTotalScaled t g ≤ shdScale) :
    shdWholeRunErrorQ t g ≤ (1 : ℚ) / ((2 ^ (shdWholeRunFloorBits t g) : ℕ) : ℚ) := by
  refine (shdWholeRunTotalScaled_sound t g hsr her hbr hber).trans ?_
  have hsQ : (0 : ℚ) < (shdScale : ℚ) := Nat.cast_pos.mpr shdScale_pos
  have hbQ : (0 : ℚ) < ((2 ^ (shdWholeRunFloorBits t g) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  rw [div_le_div_iff₀ hsQ hbQ, one_mul]
  exact_mod_cast shdWholeRunFloorBits_spec t g hle

/-- Exact computed whole-run floor for `R13_SHIELD_T128_H24`: **96 bits** (matches
`classify_r16b_tests.rs:145` / REVIEW_R16 N-r16-1). -/
theorem shdWholeRunFloorBits_r13 :
    shdWholeRunFloorBits ShdTier.r1Mvp shdR13Geom = 96 := by decide

/-- Exact computed whole-run floor for `W16R2_SHIELD_T128_H24` (`export_u1`): **97 bits**
(D59 unique-decoding radius at `Q = 280`, rate `1/2`, `≥ 95` D27 floor). -/
theorem shdWholeRunFloorBits_w16r2 :
    shdWholeRunFloorBits ShdTier.r1Mvp shdW16R2Geom = 97 := by decide

end WholeRunComp

/-! ## 4. Computable Header Structure, Verifier Hooks, and Non-Trivial Refusal Controls -/

section ComputableHooks

/-- Concrete classifier run header with **ZERO self-reported `tierOk`, `nttOk`, or `wholeRunBits`**:
carries the actual `ShdTier` and `ShdWholeRunGeom` statement parameters from which `shdPreAComp`
computably derives tier validity, NTT table fit, and D27 whole-run floor bits. -/
structure ShdCompHdr (Lq : ℕ) where
  w : ClsHdrW
  wFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq
  tier : ShdTier
  geom : ShdWholeRunGeom
  modelId : Dig
  profileSha : Dig
  isDerived : Bool
  embDigest : Dig
  wDigest : Dig
  bos : ℕ
  blkDigests : Fin 26 → Dig

/-- Header-word projection `hw : ShdCompHdr Lq → ClsHdrW`. -/
def shdCompHdrW {Lq : ℕ} (h : ShdCompHdr Lq) : ClsHdrW := h.w

/-- **Computable `preA`** (`verify_classify_run_with`, `classify_run.rs:898-910`, `classify.rs:1109-1117`):
computes `shdTierCheck h.tier`, derived D27 floor `shdWholeRunFloorBits h.tier h.geom ≥ policy.minWholeRunBits`,
block count `h.geom.nBlocks = 26`, `shdFitsNttTables h.geom`, and N-r13-1 table binding. -/
def shdPreAComp {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables) (h : ShdCompHdr Lq) :
    Except String Unit := do
  shdTierCheck h.tier
  if shdWholeRunFloorBits h.tier h.geom < policy.minWholeRunBits then
    .error "classifier run: derived whole-run floor below D27 policy minimum"
  if h.geom.nBlocks ≠ 26 then
    .error "classifier run: expected 26 blocks"
  shdFitsNttTables h.geom
  if h.modelId ≠ reg.modelId ∨ h.profileSha ≠ reg.profileSha ∨ h.isDerived ≠ reg.isDerived then
    .error "classifier run: tables bound to another trained statement (N-r13-1)"
  if h.embDigest ≠ reg.embDigest ∨ h.wDigest ≠ reg.wDigest ∨ h.bos ≠ reg.bos then
    .error "classifier run: tables do not match statement digests/BOS (N-r13-1)"
  .ok ()

/-- Concrete `preB` on `ShdCompHdr` (`classify_run.rs:926-934`, CS-6 pre-header block-digest check). -/
def shdPreBComp {Lq : ℕ} (regBlkDig : Fin 26 → Dig) (h : ShdCompHdr Lq) : Except String Unit :=
  if ∀ k : Fin 26, h.blkDigests k = regBlkDig k then .ok ()
  else .error "classifier run: block digest mismatch in pre-header check (CS-6)"

/-- Concrete per-block statement check `check0` on `ShdCompHdr` (`classify_run.rs:80-86`). -/
def shdCheck0Comp {Lq : ℕ} (regBlkDig : Fin 26 → Dig) (s : ClsStmt (ShdCompHdr Lq)) (k : ℕ) :
    Except String Unit :=
  if hk : k < 26 then
    if s.hdr.blkDigests ⟨k, hk⟩ = regBlkDig ⟨k, hk⟩ then .ok ()
    else .error "classifier run: block digest mismatch (CS-6)"
  else .error "classifier run: block index out of range"

/-- Concrete block-digest projection `digest` on `ShdCompHdr`. -/
def shdDigestComp {Lq : ℕ} (s : ClsStmt (ShdCompHdr Lq)) (k : ℕ) : Dig :=
  if hk : k < 26 then s.hdr.blkDigests ⟨k, hk⟩ else zeroDig

/-- Honest computable header for any registered `(tier, geom)` (R13: `shdR13Geom`, W16R2: `shdW16R2Geom`). -/
def shdCompHonestHdr {Lq : ℕ} (tier : ShdTier) (geom : ShdWholeRunGeom)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq) :
    ShdCompHdr Lq where
  w := w
  wFit := hwFit
  tier := tier
  geom := geom
  modelId := reg.modelId
  profileSha := reg.profileSha
  isDerived := reg.isDerived
  embDigest := reg.embDigest
  wDigest := reg.wDigest
  bos := reg.bos
  blkDigests := regBlkDig

theorem shdPreAComp_honest {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (regBlkDig : Fin 26 → Dig) (tier : ShdTier) (geom : ShdWholeRunGeom)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (htier : shdTierCheck tier = .ok ())
    (hfloor : policy.minWholeRunBits ≤ shdWholeRunFloorBits tier geom)
    (hnb : geom.nBlocks = 26)
    (hntt : shdFitsNttTables geom = .ok ()) :
    shdPreAComp policy reg (shdCompHonestHdr tier geom reg regBlkDig w hwFit) = .ok () := by
  have hlt : ¬ shdWholeRunFloorBits tier geom < policy.minWholeRunBits := Nat.not_lt.mpr hfloor
  simp [shdPreAComp, shdCompHonestHdr, htier, hlt, hnb, hntt, Bind.bind, Except.bind]

theorem shdPreAComp_honest_r13 {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (hpol : policy.minWholeRunBits ≤ 96) :
    shdPreAComp policy reg (shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit) = .ok () :=
  shdPreAComp_honest policy reg regBlkDig ShdTier.r1Mvp shdR13Geom w hwFit
    shdTierCheck_r1Mvp (by rw [shdWholeRunFloorBits_r13]; exact hpol) rfl shdFitsNttTables_r13

theorem shdPreAComp_honest_w16r2 {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (hpol : policy.minWholeRunBits ≤ 97) :
    shdPreAComp policy reg (shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit) = .ok () :=
  shdPreAComp_honest policy reg regBlkDig ShdTier.r1Mvp shdW16R2Geom w hwFit
    shdTierCheck_r1Mvp (by rw [shdWholeRunFloorBits_w16r2]; exact hpol) rfl shdFitsNttTables_w16r2

theorem shdPreBComp_honest {Lq : ℕ} (tier : ShdTier) (geom : ShdWholeRunGeom)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq) :
    shdPreBComp regBlkDig (shdCompHonestHdr tier geom reg regBlkDig w hwFit) = .ok () := by
  simp [shdPreBComp, shdCompHonestHdr]

theorem shdCheck0Comp_honest {Lq : ℕ} (tier : ShdTier) (geom : ShdWholeRunGeom)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (r : Dig) (v : ℕ) (k : ℕ) (hk : k < 26) :
    shdCheck0Comp regBlkDig (honestStmt (shdCompHonestHdr tier geom reg regBlkDig w hwFit) r v) k = .ok () := by
  simp [shdCheck0Comp, honestStmt, shdCompHonestHdr, hk]

theorem shdDigestComp_honest {Lq : ℕ} (tier : ShdTier) (geom : ShdWholeRunGeom)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig) (w : ClsHdrW)
    (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (r : Dig) (v : ℕ) (k : ℕ) (hk : k < 26) :
    shdDigestComp (honestStmt (shdCompHonestHdr tier geom reg regBlkDig w hwFit) r v) k
      = shdBlkDigFn regBlkDig k := by
  simp [shdDigestComp, shdBlkDigFn, honestStmt, shdCompHonestHdr, hk]

/-! ### Non-trivial negative controls for computable `shdPreAComp` -/

/-- Negative control 1: `shdPreAComp` refuses any tier whose lookup extension degree is not `2`. -/
theorem shdPreAComp_refuses_bad_extDeg {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (h : ShdCompHdr Lq) (hext : h.tier.lookupExtDegree ≠ 2) :
    ∃ msg, shdPreAComp policy reg h = .error msg :=
  ⟨"token I/O tier: LogUp challenges only built over F_p^2",
    by simp [shdPreAComp, shdTierCheck, hext, Bind.bind, Except.bind]⟩

/-- Negative control 2: `shdPreAComp` refuses an unregistered or weakened tier (e.g. `openedCols = 128`). -/
theorem shdPreAComp_refuses_weak_tier {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (h : ShdCompHdr Lq) (ht : h.tier = { ShdTier.r1Mvp with openedCols := 128 }) :
    ∃ msg, shdPreAComp policy reg h = .error msg := by
  have herr : shdTierCheck { ShdTier.r1Mvp with openedCols := 128 }
      = .error "token I/O tier: only MASK_Q = 256 column checks built (review TR-2)" := by decide
  refine ⟨"token I/O tier: only MASK_Q = 256 column checks built (review TR-2)", ?_⟩
  unfold shdPreAComp
  rw [ht, herr]
  rfl

/-- Negative control 3: `shdPreAComp` refuses a header whose derived whole-run floor is below `policy`
(e.g. `W16R2` at `97` bits when `policy.minWholeRunBits = 98`, or weakened `blkOpenedCols`). -/
theorem shdPreAComp_refuses_low_floor {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (h : ShdCompHdr Lq) (htier : shdTierCheck h.tier = .ok ())
    (hlow : shdWholeRunFloorBits h.tier h.geom < policy.minWholeRunBits) :
    ∃ msg, shdPreAComp policy reg h = .error msg :=
  ⟨"classifier run: derived whole-run floor below D27 policy minimum",
    by simp [shdPreAComp, htier, hlow, Bind.bind, Except.bind]⟩

/-- Negative control 4: `shdPreAComp` refuses a geometry whose NTT evaluation domain exceeds `2^20`. -/
theorem shdPreAComp_refuses_ntt_overflow {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (h : ShdCompHdr Lq) (htier : shdTierCheck h.tier = .ok ())
    (hfloor : policy.minWholeRunBits ≤ shdWholeRunFloorBits h.tier h.geom)
    (hnb : h.geom.nBlocks = 26)
    (hp2b : isPow2Nat h.geom.blkInvRate = true) (hp2e : isPow2Nat h.geom.blkEpInvRate = true)
    (hov : shdNttLogMax < max (h.geom.blkLogCols + Nat.log2 h.geom.blkInvRate) shdMaskLogDom) :
    ∃ msg, shdPreAComp policy reg h = .error msg := by
  have hlt : ¬ shdWholeRunFloorBits h.tier h.geom < policy.minWholeRunBits := Nat.not_lt.mpr hfloor
  exact ⟨"private block: block evaluation domain exceeds NTT_LOG_MAX",
    by simp [shdPreAComp, shdFitsNttTables, htier, hlt, hnb, hp2b, hp2e, hov, Bind.bind, Except.bind]⟩

/-- Negative control 5: `shdPreAComp` refuses mismatched N-r13-1 embedding digest. -/
theorem shdPreAComp_refuses_bad_embDigest {Lq : ℕ} (policy : ShdPolicy) (reg : ShdRegTables)
    (h : ShdCompHdr Lq) (htier : shdTierCheck h.tier = .ok ())
    (hfloor : policy.minWholeRunBits ≤ shdWholeRunFloorBits h.tier h.geom)
    (hnb : h.geom.nBlocks = 26) (hntt : shdFitsNttTables h.geom = .ok ())
    (hmid : h.modelId = reg.modelId) (hps : h.profileSha = reg.profileSha)
    (hder : h.isDerived = reg.isDerived) (hemb : h.embDigest ≠ reg.embDigest) :
    ∃ msg, shdPreAComp policy reg h = .error msg := by
  have hlt : ¬ shdWholeRunFloorBits h.tier h.geom < policy.minWholeRunBits := Nat.not_lt.mpr hfloor
  exact ⟨"classifier run: tables do not match statement digests/BOS (N-r13-1)",
    by simp [shdPreAComp, htier, hlt, hnb, hntt, hmid, hps, hder, hemb, Bind.bind, Except.bind]⟩

/-- Negative control 6: `shdPreBComp` refuses any mismatched block digest. -/
theorem shdPreBComp_refuses_bad_block {Lq : ℕ} (regBlkDig : Fin 26 → Dig) (h : ShdCompHdr Lq)
    (k : Fin 26) (hne : h.blkDigests k ≠ regBlkDig k) :
    ∃ msg, shdPreBComp regBlkDig h = .error msg := by
  have hnot : ¬ (∀ j : Fin 26, h.blkDigests j = regBlkDig j) := fun hall => hne (hall k)
  exact ⟨"classifier run: block digest mismatch in pre-header check (CS-6)",
    by simp [shdPreBComp, hnot]⟩

/-- Negative control 7: `shdCheck0Comp` refuses a statement with mismatched block `k` digest. -/
theorem shdCheck0Comp_refuses_bad_block {Lq : ℕ} (regBlkDig : Fin 26 → Dig)
    (s : ClsStmt (ShdCompHdr Lq)) (k : ℕ) (hk : k < 26)
    (hne : s.hdr.blkDigests ⟨k, hk⟩ ≠ regBlkDig ⟨k, hk⟩) :
    ∃ msg, shdCheck0Comp regBlkDig s k = .error msg :=
  ⟨"classifier run: block digest mismatch (CS-6)", by simp [shdCheck0Comp, hk, hne]⟩

end ComputableHooks

/-! ## 5. Complete Unconditional `ProductionReadyL` Theorems Closing Model Limit (b) -/

section ProductionReadyCompR13

/-- **R13 Shieldstral T128 `ProductionReadyL` closing model limit (b)** (`shdPreAComp` computes
`shdTierCheck`, `shdFitsNttTables`, and `shdWholeRunFloorBits = 96` directly from `ShdCompHdr`,
with ZERO self-reported `tierOk`/`nttOk`/`wholeRunBits` and ZERO open `W_zk` or hook premises). -/
theorem shdP_honest_productionReadyL_compHooks
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 96)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdP_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
          (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
        (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
        (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  let hdr := shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit
  exact shdP_openShell_res tag Lq hL20 hL64 key Rp hReg.1 shdCompHdrW (fun hd => hd.wFit)
    (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdP_segPaths
    shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdP_blkOpenGeom)
    reg.embDigest 32 reg.wDigest 34
    (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0Comp regBlkDig) shdDigestComp shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    shdEpBase
    (shdP_runSite tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr
      34 32 (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdEpBase
      (shdP_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdEpBase shdIncRndOf
        shdBlkRndOf shdOutcRndOf))
    hReg.2 hweights hinPub houtPub
    ⟨shdPreAComp_honest_r13 policy reg regBlkDig w hwFit hpol,
     shdPreBComp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit⟩
    (shdP_honestRunP_zk_hsegIn tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdP_segPaths shdDigestComp
      (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdP_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 hdr refused hReg.2 hweights hinPub houtPub
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    (shdP_honestRunP_zk_hsegBlk tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdDigestComp 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 hdr refused
      hweights hinPub houtPub shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
      (fun k hk _ _ _ _ => shdCheck0Comp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit _ _ k hk)
      shdP_blk_hgrpA_of_checkOpeningExec shdP_blk_hgrpH_of_checkOpeningExec)
    (shdP_honestRunP_zk_hsegOut tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdP_segPaths shdDigestComp
      (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdP_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 hdr refused hweights hinPub houtPub
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    (shdP_refuse_hk tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdEpBase
      (shdP_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdEpBase shdIncRndOf
        shdBlkRndOf shdOutcRndOf))
    (shdP_refuse_hδ tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdEpBase
      (shdP_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdEpBase shdIncRndOf
        shdBlkRndOf shdOutcRndOf))
    (shdP_honestRunP_zk_hcover tag Lq hL20 key Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdCompHdrW (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig)
      shdP_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      hdr refused (shdBlkDigFn regBlkDig)
      (shdDigestComp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit)
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
      (fun _ _ _ e h => ⟨e, h⟩) (fun _ _ _ e h => ⟨e, h⟩))
    (shdP_O_zk_ideal Rp Lq hL20 tag key shdP_runDomain w.shape
      (shdP_runV tag key shdP_runDomain shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
        (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
        (shdCheck0Comp regBlkDig) shdP_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl))
      (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
        (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
        (shdCheck0Comp regBlkDig) shdDigestComp shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
      (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base
      (shdP_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
        shdCompHdrW (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig)
        shdP_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl)
        hdr hwFit refused 34 32 reg.embDigest 32 reg.wDigest 34 regBlkDig
        (fun r v k => (shdDigestComp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit r v k.val k.isLt).trans
          (by unfold shdBlkDigFn; exact dite_eq_left k.isLt))))

end ProductionReadyCompR13

end ZK60.HonestShield

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.RunShape ZK60.RunShape.Shield
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestRun ZK60.HonestOpen ZK60.HonestShield

section ProductionReadyCompU1

/-- **W16R2 Shieldstral T128 (`export_u1`) `ProductionReadyL` closing model limit (b)**
(`shdPreAComp` computes `shdTierCheck`, `shdFitsNttTables`, and `shdWholeRunFloorBits = 97`
directly from `ShdCompHdr`, with ZERO self-reported `tierOk`/`nttOk`/`wholeRunBits` and ZERO open
`W_zk` or hook premises). -/
theorem shdU1_honest_productionReadyL_compHooks
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 97)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdU1_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  let hdr := shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit
  exact shdU1_openShell_res tag Lq hL20 hL64 key Rp hReg.1 shdCompHdrW (fun hd => hd.wFit)
    (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdU1_segPaths
    shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
    reg.embDigest 32 reg.wDigest 34
    (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0Comp regBlkDig) shdDigestComp shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    shdU1EpBase
    (shdU1_runSite tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr
      34 32 (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdU1EpBase
      (shdU1_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdU1EpBase shdU1IncRndOf
        shdU1BlkRndOf shdU1OutcRndOf))
    hReg.2 hweights hinPub houtPub
    ⟨shdPreAComp_honest_w16r2 policy reg regBlkDig w hwFit hpol,
     shdPreBComp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit⟩
    (shdU1_honestRunP_zk_hsegIn tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdU1_segPaths shdDigestComp
      (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 hdr refused hReg.2 hweights hinPub houtPub
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    (shdU1_honestRunP_zk_hsegBlk tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdDigestComp 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 hdr refused
      hweights hinPub houtPub shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
      (fun k hk _ _ _ _ => shdCheck0Comp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit _ _ k hk)
      shdU1_blk_hgrpA_of_checkOpeningExec shdU1_blk_hgrpH_of_checkOpeningExec)
    (shdU1_honestRunP_zk_hsegOut tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
      (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdU1_segPaths shdDigestComp
      (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 hdr refused hweights hinPub houtPub
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    (shdU1_refuse_hk tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdU1EpBase
      (shdU1_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdU1EpBase shdU1IncRndOf
        shdU1BlkRndOf shdU1OutcRndOf))
    (shdU1_refuse_hδ tag Lq hL20 key Rp hReg.1 hReg.2 shdCompHdrW hdr 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig)
      shdU1EpBase
      (shdU1_honestRunWitness (Hdr := ShdCompHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 shdU1EpBase shdU1IncRndOf
        shdU1BlkRndOf shdU1OutcRndOf))
    (shdU1_honestRunP_zk_hcover tag Lq hL20 key Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdCompHdrW (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig)
      shdU1_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      hdr refused (shdBlkDigFn regBlkDig)
      (shdDigestComp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit)
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
      (fun _ _ _ e h => ⟨e, h⟩) (fun _ _ _ e h => ⟨e, h⟩))
    (shdU1_O_zk_ideal Rp Lq hL20 tag key shdU1_runDomain w.shape
      (shdU1_runV tag key shdU1_runDomain shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
        (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
        (shdCheck0Comp regBlkDig) shdU1_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl))
      (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
        (shdCheck0Comp regBlkDig) shdDigestComp shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
      (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base
      (shdU1_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
        shdCompHdrW (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig)
        shdU1_segPaths shdDigestComp (fun _ _ cl _ => shdP_bndCheckPure cl)
        hdr hwFit refused 34 32 reg.embDigest 32 reg.wDigest 34 regBlkDig
        (fun r v k => (shdDigestComp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit r v k.val k.isLt).trans
          (by unfold shdBlkDigFn; exact dite_eq_left k.isLt))))

/-- **W16R2 Shieldstral T128 (`export_u1`) split-eval `ProductionReadyL` closing model limit (b)**. -/
theorem shdU1_honest_productionReadyL_compHooks_split
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 97)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecPSplit Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdU1_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdU1_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
    (d12aBlockProfSplit_segAgree (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))]
  exact shdU1_honest_productionReadyL_compHooks tag Lq hL20 hL64 key hsep policy hpol reg
    regBlkDig w hwFit Rp hReg refused hweights hinPub houtPub

end ProductionReadyCompU1

end ZK60.HonestShieldU1
