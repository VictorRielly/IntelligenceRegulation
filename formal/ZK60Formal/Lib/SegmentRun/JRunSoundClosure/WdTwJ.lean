/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 3: **the tower kinds (bind, first
rung on `c_T`, later rungs) as one-window families, and the later rungs' cap at the BLOCK tower's shapes**.

* **`wK2`**: the one-window family with `LaterKWin2.IsLWinK2`'s data (every tower kind is a two-start keyed window),
  `wK2_is` (by construction), `isLWinK2_wdOf` (the transfer to `WdRunJ.wdOf`, so `FirstCtAsm.hcFirst_jB` and
  `LaterCovW`'s covers apply at the assembled family). `CBTw.winOK_bindJ`, `winOK_ct`, `winOK_lj` are generic in the
  family and apply to `wK2 …` directly through `wK2_is`; `wK2_ok_of` packages the transfer.
* **The block later rungs' cap.** J's block tower (`JBlockInst.laterV2`: W2 width `2^15`, `138` pads and checks, code
  `2^18`; W3 width `1024`, code `2^15`; BASE width `2048`, code `2^16`; `120` checks each) at the unique-decoding radii
  (`ljRad`: `114619`, `15812`, `31684`), `B = N` and BASE's `A = N`: **`ljCapL_blk_le`**: `ljCapL ≤ (2^18 + 1)·uJ`
  (`ConstJ.capB .later`). The fold line `2^18/p²` binds; the positions terms are about `11923`, `15617`, `12672` units
  (W2 at `138` checks), all below the cap. So `ConstJ`'s later cap and its later budget (`9·(2^18+1) + 9·(2^15+1) +
  2·(2^16+1)`) stand at the block shapes. (The JOINT later rungs' cap `ConstJT.capLJ = 831351` is the census tower's,
  a different shape.)

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the radii evaluate (`ljRad_w2V`, `ljRad_w3V`, `ljRad_bV`) and the
failure fixture `fxLj_fail`: W2's positions term at `120` checks would not meet the cap `2^13` (so the check count is
load-bearing); no new probability bound (caps only).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.JBlockInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wdOf winOK_wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad col_u uJ_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (small_u fp2Bias_eq)
open ZK60.Lib.SegmentRun.JTower (lbaseErr)
open scoped ENNReal

/-! ## 1. The two-start keyed one-window family -/

section K2

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {ι α : Type} (c : ι) (kB : Option Dig) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ)
  (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (sHd sEnt : ℕ)
  (hd : α → List (ItF R Ks L))

/-- **A two-start keyed window at root `c`** (`IsLWinK2`'s data). -/
noncomputable def wK2 : Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csIn sEnt
  St _ := gSt (RlF R Ks L kB) sEnt Wf (fun P => handL Wf (cs P)) (toTFK R Ks L off)
  s _ := sHd
  heads _ := hd
  e _ := csE Wf sk εmax (toTFK R Ks L off)

theorem wK2_is (st : ι → QB L) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt (wK2 c kB off Wf cs sk εmax sHd sEnt hd) hd () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

variable {W : Type} {st : ι → QB L} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}

theorem isLWinK2_wdOf (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α)
    (w : W) (h : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt (g w) hd ()) :
    IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt (wdOf g) hd w :=
  ⟨h.root_eq, h.inW_eq, h.St_eq, h.s_eq, h.heads_eq, h.e_eq⟩

/-- **A tower kind's `WinOK` at the assembled family**: from `WinOK` of its one-window family (`CBTw.winOK_bindJ`,
`winOK_ct`, `winOK_lj` at `wK2_is`). -/
theorem wK2_ok_of (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (g : W → Wins Unit ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (hg : g w = wK2 c kB off Wf cs sk εmax sHd sEnt hd) (n : ℕ)
    (h : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 c kB off Wf cs sk εmax sHd sEnt hd) εmax n ()) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (wdOf g) εmax n w := by
  refine winOK_wdOf _ _ g w ?_
  rw [hg]
  exact h

end K2

/-! ## 2. The block later rungs' cap -/

section Cap

/-- J's block tower's later shapes (`JBlockInst.laterV2`). -/
abbrev w2V : Shp := ZK60.J.Blk.laterV2.w2
abbrev w3V : Shp := ZK60.J.Blk.laterV2.w3
abbrev bV : Shp := ZK60.J.Blk.laterV2.w4

theorem ljRad_w2V : ljRad w2V = 114619 := by decide
theorem ljRad_w3V : ljRad w3V = 15812 := by decide
theorem ljRad_bV : ljRad bV = 31684 := by decide

/-- The block later cap in units: `2^18 + 1`. -/
def capLV : ℕ := 2 ^ 18 + 1

theorem capLV_eq : capLV = capB .later := rfl

/-- A fold line `N/p²` times the bias squared, in units of the block later cap, for `N ≤ 2^18`. -/
theorem foldV_u {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {N : ℕ} (hN : N ≤ 2 ^ 18) :
    ((max N 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2 ≤ ((capLV : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [fp2Bias_eq, natCast_div_pow, hF, natCast_div_mul_div, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  refine natCast_div_le_div (by norm_num [gP]) (by norm_num) ?_
  have hm : max N 2 ≤ 2 ^ 18 := max_le hN (by norm_num)
  calc max N 2 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 ≤ 2 ^ 18 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 := by gcongr
    _ ≤ capLV * (gP ^ 2 * (2 ^ 128) ^ 2) := by norm_num [gP, capLV]

set_option exponentiation.threshold 300 in
/-- **The block tower's later-rung cap at J**: `ljCapL` at `laterV2`'s shapes, the RS codes' unique-decoding radii,
`B = N` and BASE's `A = N`, is at most `(2^18 + 1)·uJ` (`ConstJ.capB .later`). -/
theorem ljCapL_blk_le (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2) :
    ljCapL K w2V w3V bV (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) (ljRad w2V) (ljRad w3V) (2 ^ bV.codeLog) (ljRad bV)
      ≤ ((capB .later : ℕ) : ℝ≥0∞) * uJ := by
  rw [← capLV_eq, uJ_eq]
  unfold ljCapL rungErr lbaseErr
  refine max_le (max_le ?_ ?_) ?_
  · refine max_le (small_u hcardK (by norm_num [gP, capLV]) (by norm_num))
      (max_le (foldV_u hcardK (by decide)) (max_le ?_ ?_))
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_w2V]
      show (2 ^ 18 - (114619 + 1)) ^ 138 * 2 ^ 128 ≤ capLV * (2 ^ 18) ^ 138
      norm_num [capLV]
    · have h := small_u hcardK (a := 1) (j := 2 * (1 + 2 * w2V.checks)) (c := capLV) (by norm_num [gP, capLV])
        (by decide)
      rwa [Nat.cast_one] at h
  · refine max_le (small_u hcardK (by norm_num [gP, capLV]) (by norm_num))
      (max_le (foldV_u hcardK (by decide)) (max_le ?_ ?_))
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_w3V]
      show (2 ^ 15 - (15812 + 1)) ^ 120 * 2 ^ 128 ≤ capLV * (2 ^ 15) ^ 120
      norm_num [capLV]
    · have h := small_u hcardK (a := 1) (j := 2 * (1 + 2 * w3V.checks)) (c := capLV) (by norm_num [gP, capLV])
        (by decide)
      rwa [Nat.cast_one] at h
  · refine max_le ?_ ?_
    · have h := foldV_u hcardK (N := 2 ^ bV.codeLog) (by decide)
      rwa [show max (2 ^ bV.codeLog) 2 = 2 ^ bV.codeLog by decide] at h
    · refine col_u _ _ _ _ (by positivity) ?_
      rw [ljRad_bV]
      show (2 ^ 16 - (31684 + 1)) ^ 120 * 2 ^ 128 ≤ capLV * (2 ^ 16) ^ 120
      norm_num [capLV]

end Cap

/-! ## Non-vacuity -/

section NonVac

set_option exponentiation.threshold 300 in
/-- **Failure fixture**: W2's positions term at `120` checks is above `2^13` units, so the check count enters. -/
theorem fxLj_fail : ¬ ((2 ^ 18 - (114619 + 1)) ^ 120 * 2 ^ 128 ≤ 2 ^ 13 * (2 ^ 18) ^ 120) := by
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ljRad w2V = 114619 ∧ ljRad w3V = 15812 ∧ ljRad bV = 31684
  honestAccepts _ := ¬ ((2 ^ 18 - (114619 + 1)) ^ 120 * 2 ^ 128 ≤ 2 ^ 13 * (2 ^ 18) ^ 120)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨ljRad_w2V, ljRad_w3V, ljRad_bV⟩, fxLj_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ
