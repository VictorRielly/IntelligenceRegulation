/-
Profile J v2 (D109), the S bundle's item 8 AT S'S OBJECTS: **`hSide ≤ sideN·uJ + εS`** with
`εS = (SideFitS3.sQ3·qa + SideFitS3.sF3)·uJ` (`sQ3 = 8,913,632`, `sF3 = 297,543,202`), the side family `SWXw.XwS` at
* `xI := SWGnI.XinSdG` at the final prover `OpnOutE2.ApSE2` and the IN-C reader (`SWGnE.xinSdSE2_bound`, then
  `EpsUnS.epsInS_units` with `FixNXS2.fixNX2_qRIS`: `qa·4,456,508 + 12,845,060 + 2·4,456,452 + 14,696·56` units);
* `xO := SWGnW.XoutSdFVG` at `ApSE2` and the guarded reader (`SWGnE.xoutSdFVE2_bound`, then `EpsUnS.epsOutS_units`:
  `qa·4,456,500 + 327,378,116` units);
* per block `k`, the first rung's side event `xF k := BatRE.EvFirstAHS` (`evFirstAHS_bound`, then
  `SideFitS3.evF_units`: `8·qa + 8` units) and the later rungs' `xL k := CenSrcSJ.XwLS` (`FixNXS3.xwLS_units`:
  `16·qa + 16` units), at per-block parameters (`xFS`, `xLS`).

* **`xFS`**, **`xLS`**, **`xFS_units`**, **`xLS_units`**: the per-block events and their unit bounds, given each block's
  `(A.bind V).Bounded T` with `T ≤ qa + 2^63`, `qa < 2^100`;
* **`hSide_units`**: from the four unit bounds, the side sum is at most `sideN·uJ + (sQ3·qa + sF3)·uJ` (the units add
  up EXACTLY: per query `4,456,508 + 4,456,500 + 26·24 = sQ3`, fixed `22,580,940 + 327,378,116 + 26·24 = sideN + sF3`);
* **`hSide_SS`**: the same at `xF := xFS …`, `xL := xLS …`;
* **`hSide_SE2`**: THE FIELD `hSide` AT S'S OBJECTS: `xI`, `xO` at `ApSE2` (decoder `decOutS`), `xF`, `xL` as above.

The per-block parameters (`tags`, the reader `absOf`, lane counts, `A`, the roots `rA`/`rH`/`rW`/`r3f`/`rBf`/`rMf`,
the replay `V`, the shapes) are those of the first-rung cover (J7's `BatSF.FstBatS`) and the later cover (J7b's); this
module bounds the events at ANY such parameters whose run `A.bind V` is bounded by `T`. No premise carries a conclusion.
Constant: exactly `SideFitS3.fixS3_final`'s (per query `52,347,024 ≤ 2^28`, fixed `7,461,525,368 ≤ 2^33`, about
`2^-95.20`); unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the units' sum at `qa = 1` meets the allowance with equality; failure
control: an allowance one unit smaller is exceeded.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWXw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SideFitS3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EpsUnS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FixNXS2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE apSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_run apSE2_log hlogE_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW (hlogE_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp (KeyOff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (epsInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS (epsOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (hvOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (XinSdG xinSdG_bound hopsA_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW (XoutSdFVG xoutSdFVG_bound)

open ZK60.B6b.TowerExec (Role Shp)
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ sideN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWXw (XwS hSide_S_SG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS evFirstAHS_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (XwLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS3 (xwLS_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SideFitS3 (evF_units sQ3 sF3)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EpsUnS (epsInS_units epsOutS_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FixNXS2 (fixNX2_qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (xinSdSE2_bound xoutSdFVE2_bound)

/-! ## 1. The per-block S events and the unit sum -/

section Units

/-- **The side sum from the four unit bounds** (the units add up exactly to `sideN + sQ3·qa + sF3`). -/
theorem hSide_units {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (xI xO : (Q → D) → Prop) (xF xL : Fin blocks → (Q → D) → Prop) (qa : ℕ)
    (hI : prH xI ≤ ((qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) : ℕ) : ℝ≥0∞) * uJ)
    (hO : prH xO ≤ ((qa * 4456500 + 327378116 : ℕ) : ℝ≥0∞) * uJ)
    (hF : ∀ k, prH (xF k) ≤ ((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ)
    (hL : ∀ k, prH (xL k) ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS xI xO xF xL w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ := by
  refine hSide_S_SG xI xO xF xL _ _ _ _ _ hI hO hF hL ?_
  have e1 : ((qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) : ℕ) : ℝ≥0∞) * uJ
      + ((qa * 4456500 + 327378116 : ℕ) : ℝ≥0∞) * uJ
      + (blocks : ℝ≥0∞) * ((((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ)
        + (((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ))
      = ((qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (qa * 4456500 + 327378116)
          + blocks * (8 * qa + 8 + (16 * qa + 16)) : ℕ) : ℝ≥0∞) * uJ := by
    push_cast
    ring
  have e2 : (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ
      = ((sideN + (sQ3 * qa + sF3) : ℕ) : ℝ≥0∞) * uJ := by
    push_cast
    ring
  rw [e1, e2]
  have hn : qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (qa * 4456500 + 327378116)
      + blocks * (8 * qa + 8 + (16 * qa + 16)) ≤ sideN + (sQ3 * qa + sF3) := by
    unfold sideN sQ3 sF3 blocks
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) bot_le

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (absOf : QB L → Option Dig) {α β α' β' : Type}

/-- **S's first-rung side event at block `k`** (`BatRE.EvFirstAHS` at the block's parameters). -/
def xFS (nA nH : Fin blocks → ℕ) (hA : ∀ k, 32 + 8 * nA k ≤ L) (hH : ∀ k, 32 + 8 * nH k ≤ L)
    (Af : Fin blocks → OC (QB L) Dig α) (rA rH : Fin blocks → α → Dig) (Vf : Fin blocks → α → OC (QB L) Dig β)
    (k : Fin blocks) : (QB L → Dig) → Prop :=
  EvFirstAHS tags L h64 absOf (nA k) (nH k) (hA k) (hH k) (Af k) (rA k) (rH k) (Vf k)

/-- **S's later rungs' side event at block `k`** (`CenSrcSJ.XwLS` at the block's parameters). -/
def xLS (s2 s3 sB : Fin blocks → Shp) (h2 : ∀ k, 32 + 8 * (s2 k).lanes ≤ L) (h3 : ∀ k, 32 + 8 * (s3 k).lanes ≤ L)
    (hB : ∀ k, 32 + 8 * (sB k).lanes ≤ L) (hM : ∀ k, 32 + 8 * ((sB k).withRole .baseMask).lanes ≤ L)
    (Al : Fin blocks → OC (QB L) Dig α') (rW r3f rBf rMf : Fin blocks → α' → Dig)
    (Vl : Fin blocks → α' → OC (QB L) Dig β') (k : Fin blocks) : (QB L → Dig) → Prop :=
  XwLS tags L h64 (s2 k) (s3 k) (sB k) (h2 k) (h3 k) (hB k) (hM k) (Al k) (rW k) (r3f k) (rBf k) (rMf k) (Vl k)

/-- **`xFS` in units**: `8·qa + 8`. -/
theorem xFS_units (nA nH : Fin blocks → ℕ) (hA : ∀ k, 32 + 8 * nA k ≤ L) (hH : ∀ k, 32 + 8 * nH k ≤ L)
    (Af : Fin blocks → OC (QB L) Dig α) (rA rH : Fin blocks → α → Dig) (Vf : Fin blocks → α → OC (QB L) Dig β)
    (qa T : ℕ) (hC : ∀ k, ((Af k).bind (Vf k)).Bounded T) (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63)
    (k : Fin blocks) :
    prH (xFS tags L h64 absOf nA nH hA hH Af rA rH Vf k) ≤ ((8 * qa : ℕ) : ℝ≥0∞) * uJ + ((8 : ℕ) : ℝ≥0∞) * uJ :=
  (evFirstAHS_bound tags L h64 absOf (nA k) (nH k) (hA k) (hH k) (Af k) (rA k) (rH k) (Vf k) T (hC k)).trans
    (evF_units qa T hqa hT)

/-- **`xLS` in units**: `16·qa + 16`. -/
theorem xLS_units (s2 s3 sB : Fin blocks → Shp) (h2 : ∀ k, 32 + 8 * (s2 k).lanes ≤ L)
    (h3 : ∀ k, 32 + 8 * (s3 k).lanes ≤ L) (hB : ∀ k, 32 + 8 * (sB k).lanes ≤ L)
    (hM : ∀ k, 32 + 8 * ((sB k).withRole .baseMask).lanes ≤ L)
    (Al : Fin blocks → OC (QB L) Dig α') (rW r3f rBf rMf : Fin blocks → α' → Dig)
    (Vl : Fin blocks → α' → OC (QB L) Dig β') (qa T : ℕ) (hC : ∀ k, ((Al k).bind (Vl k)).Bounded T)
    (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63) (k : Fin blocks) :
    prH (xLS tags L h64 s2 s3 sB h2 h3 hB hM Al rW r3f rBf rMf Vl k)
      ≤ ((16 * qa : ℕ) : ℝ≥0∞) * uJ + ((16 : ℕ) : ℝ≥0∞) * uJ :=
  xwLS_units tags L h64 (s2 k) (s3 k) (sB k) (h2 k) (h3 k) (hB k) (hM k) (Al k) (rW k) (r3f k) (rBf k) (rMf k)
    (Vl k) qa T (hC k) hqa hT

/-- **`hSide` at S's per-block events** from the two stage bounds in units. -/
theorem hSide_SS (xI xO : (QB L → Dig) → Prop)
    (nA nH : Fin blocks → ℕ) (hA : ∀ k, 32 + 8 * nA k ≤ L) (hH : ∀ k, 32 + 8 * nH k ≤ L)
    (Af : Fin blocks → OC (QB L) Dig α) (rA rH : Fin blocks → α → Dig) (Vf : Fin blocks → α → OC (QB L) Dig β)
    (s2 s3 sB : Fin blocks → Shp) (h2 : ∀ k, 32 + 8 * (s2 k).lanes ≤ L)
    (h3 : ∀ k, 32 + 8 * (s3 k).lanes ≤ L) (hB : ∀ k, 32 + 8 * (sB k).lanes ≤ L)
    (hM : ∀ k, 32 + 8 * ((sB k).withRole .baseMask).lanes ≤ L)
    (Al : Fin blocks → OC (QB L) Dig α') (rW r3f rBf rMf : Fin blocks → α' → Dig)
    (Vl : Fin blocks → α' → OC (QB L) Dig β') (qa T : ℕ)
    (hCF : ∀ k, ((Af k).bind (Vf k)).Bounded T) (hCL : ∀ k, ((Al k).bind (Vl k)).Bounded T)
    (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63)
    (hI : prH xI ≤ ((qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) : ℕ) : ℝ≥0∞) * uJ)
    (hO : prH xO ≤ ((qa * 4456500 + 327378116 : ℕ) : ℝ≥0∞) * uJ) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS xI xO
        (xFS tags L h64 absOf nA nH hA hH Af rA rH Vf) (xLS tags L h64 s2 s3 sB h2 h3 hB hM Al rW r3f rBf rMf Vl) w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ :=
  hSide_units xI xO _ _ qa hI hO (xFS_units tags L h64 absOf nA nH hA hH Af rA rH Vf qa T hCF hqa hT)
    (xLS_units tags L h64 s2 s3 sB h2 h3 hB hM Al rW r3f rBf rMf Vl qa T hCL hqa hT)

end Units

/-! ## 2. The field at S's objects: the stage side events at the final prover `ApSE2` -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ)
  (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (NI M NO nI nO : ℕ)
variable (tags : Role → MTag) (h64 : 64 ≤ Lq) (absOf : QB Lq → Option Dig) {α β α' β' : Type}

include hhf hU hL64 hbij hK in
/-- **THE FIELD `hSide` AT S'S OBJECTS**: the side family `XwS` at `xI := XinSdG` (IN-C reader) and
`xO := XoutSdFVG` (guarded OUT-C reader), both at the final window prover `ApSE2` (decoder `decOutS`), and the per-block
`xFS` / `xLS`, is at most `sideN·uJ + (sQ3·qa + sF3)·uJ`. -/
theorem hSide_SE2 (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (hkey : cfg.key ≠ some kO) (hkO : some kO ≠ cfg.P₀.stageTag.leaf ∧ some kO ≠ cfg.P₀.stageTag.node)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (hM : M = 10 + (jIncPart (pDS cfg)).len) (hNI : M ≤ NI) (h6 : 6 < nO)
    (hNO : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ NO)
    (nA nH : Fin blocks → ℕ) (hA : ∀ k, 32 + 8 * nA k ≤ Lq) (hH : ∀ k, 32 + 8 * nH k ≤ Lq)
    (Af : Fin blocks → OC (QB Lq) Dig α) (rA rH : Fin blocks → α → Dig) (Vf : Fin blocks → α → OC (QB Lq) Dig β)
    (s2 s3 sB : Fin blocks → Shp) (h2 : ∀ k, 32 + 8 * (s2 k).lanes ≤ Lq)
    (h3 : ∀ k, 32 + 8 * (s3 k).lanes ≤ Lq) (hB : ∀ k, 32 + 8 * (sB k).lanes ≤ Lq)
    (hMk : ∀ k, 32 + 8 * ((sB k).withRole .baseMask).lanes ≤ Lq)
    (Al : Fin blocks → OC (QB Lq) Dig α') (rW r3f rBf rMf : Fin blocks → α' → Dig)
    (Vl : Fin blocks → α' → OC (QB Lq) Dig β') (qa T : ℕ)
    (hCF : ∀ k, ((Af k).bind (Vf k)).Bounded T) (hCL : ∀ k, ((Al k).bind (Vl k)).Bounded T)
    (hqa : qa < 2 ^ 100) (hT : T ≤ qa + 2 ^ 63) (hA0 : A.Bounded qa) (hqI : qa + qRIS cfg + 1 ≤ 2 ^ 102)
    (hqO : qa + qROS + 1 ≤ 2 ^ 102) :
    (Finset.univ.erase (.inl .census : JWin5)).sum (fun w => prH (XwS
        (XinSdG Lq hL20 R cfg hhf hs hL U s0 A
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A) nI
          (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id
          (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key
            (Or.inl rfl) NI (opsIS M cIn)))
        (XoutSdFVG Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 s0 A
          (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A) nO NO)
        (xFS tags Lq h64 absOf nA nH hA hH Af rA rH Vf) (xLS tags Lq h64 s2 s3 sB h2 h3 hB hMk Al rW r3f rBf rMf Vl) w))
      ≤ (sideN : ℝ≥0∞) * uJ + ((sQ3 * qa + sF3 : ℕ) : ℝ≥0∞) * uJ := by
  have hc : (jIncPart (pDS cfg)).sq ≤ cIn + 822 := by omega
  have h1091 : cIn + 1091 < 2 ^ 64 := by omega
  have eI := (xinSdSE2_bound Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP
    s0 A cIn gO kr m2 wB lat hW hW64 (Or.inl rfl) NI M hv hp hcan nI hkey h1091 hc hM hNI qa hA0 hqI).trans
    (epsInS_units Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa hqI)
  rw [fixNX2_qRIS] at eI
  have eO := (xoutSdFVE2_bound Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK sJ0 d0 o0 nE kO nT dT dA dP s0 A cIn gO kr
    m2 wB lat hW hW64 NO hkey hkO hd0 hcIn hgO h64c nO h6 hNO qa hA0 hqO).trans
    (epsOutS_units Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (hvOS cfg sJ0) qa hqO)
  exact hSide_SS tags Lq h64 absOf _ _ nA nH hA hH Af rA rH Vf s2 s3 sB h2 h3 hB hMk Al rW r3f rBf rMf Vl qa T hCF hCL
    hqa hT eI eO

end AtS

/-! ## Non-vacuity -/

/-- Premises: at `qa = 1` the units' sum (`qa·4,456,508 + 22,580,940 + qa·4,456,500 + 327,378,116 + 26·(24·qa + 24)`)
meets the allowance `sideN + sQ3·qa + sF3` with equality. Failure control: an allowance one unit smaller is exceeded,
so the comparison is tight and load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises qa := qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (qa * 4456500 + 327378116)
      + 26 * (8 * qa + 8 + (16 * qa + 16)) ≤ sideN + (sQ3 * qa + sF3)
  honestAccepts qa := ¬ (qa * 4456508 + (12845060 + 2 * 4456452 + (14695 + 1) * 56) + (qa * 4456500 + 327378116)
      + 26 * (8 * qa + 8 + (16 * qa + 16)) ≤ sideN + (sQ3 * qa + sF3) - 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), by dsimp only [nonVacuitySpec]; unfold sideN sQ3 sF3; omega,
    by dsimp only [nonVacuitySpec]; unfold sideN sQ3 sF3; omega⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdS
