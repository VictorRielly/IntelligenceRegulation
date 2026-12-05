/-
J100, piece 5: **the rest of the budget evaluated at J** (the windows this variant does not change): `Budget100`'s
symbolic terms `εSc`, `εRel`, `εIO` per block and `εStg` (the stage windows) replaced by named window charges at J's
installed parameters, so `C ≤ 2^-101` and the per-query coefficient `≤ 2^-100` hold without the symbolic `2^-104`
premise.

Each window's verifier charge is at most (its charged steps) × (the per-step error of its sub-protocols), every
per-step error a `WinSc.scEps` count (`d·fibC/|Dig|`, `|Dig| = 2^256`, `FSCodecBytes.card_Dig`); the counts:
* **`Sc`** (`epsScB`): the slots' sumcheck rounds `Σ (n + e)` (`slotRounds`), each at most the cap `scEps 5`
  (J's slot degrees are at most `5`: `WinCapJ.jPk_dmax` on the window-cores branch; `shield_slot_facts`);
* **`Rel` with the helper layer** (`epsRelB`, option (b)): the block's define draws (`drawTotal`), each at most the
  union window's cap `(4 + 1)·scEps 80` (four relation layers and one helper layer, escape count `80`;
  `WinCapJ.w16r2RelH_dg`, `WinBU.bUPlug_e`);
* **`IO`** (`epsIOB`): slots `21` and `22`'s draws, each `scEps 1` (`ioDefSchedJ`, `dg = 1`);
* **the stage windows** (`epsStg`, IN-C and OUT-C, `WinStS`): the heads' LogUp squeezes (`15` at `shdP_eI = 2^19`,
  `2` at `shdP_eO = 2^16`, `stgLkSqV`), the stage define draws `Σ draws·dg` (`stgDefIn`, `stgDefOut`, escape counts
  `sshDgI`, `sshDgO`), and the stage slots' degree-weighted rounds `ndS` (a count of the statement's stage geometry);
* the census is J's opening (`RelInst.JStW.census`, J's joint tower), already `Budget100.epsJtw`.

At J's installed blocks (`JRunInst.jPk`: `W16R2.shieldSlots`, `W16R2.shieldDraws`): `370` rounds, `426` draws, `38`
IO draws (`jPk_epsScB`, `jPk_epsRelB`, `jPk_epsIOB`; `InstGeo.jPk_draws`).

Results (unit `u120 n = n·2^-120`):
* `blk_le`: `epsScB + epsRelB ≤ 673`, `epsIOB ≤ 1` per block; `stg_le`: `epsStg ≤ 37,020` when the stage logs are at
  most `64` (`RunStgShieldToK.ssh_inc_dg_count`, `ssh_outc_dg_count`) and `ndS ≤ 2^20`;
* **`c100J_le`**: `C ≤ 505,154·2^-120 (= 2^-101.053) ≤ 2^-101` (`Budget100.c100` at these terms);
* **`coef100J_le`**: the per-query coefficient with `nR = 5`, `cSc = scEps 5`, `cIO = scEps 1`, `cRel = scEps 80`
  and the stage roots' caps `scEps 2^19 + scEps 2^16` is at most `2^-100`.

Added premises (numeric, none carrying a conclusion): the stage logs at most `64` (the form `ssh_inc_dg_count` takes)
and the stage slots' degree-weighted round count `ndS ≤ 2^20` (the statement's stage geometry; the honest stage has a
few thousand); `Budget100`'s `wT, wTJ ≤ 2^59`, `n ≤ 2^40`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the all-zero stage data, `ndS = 0`, `wT = wTJ = 1`,
`n = 37,774,696`: `C ≤ 2^-101` and the coefficient `≤ 2^-100`. Failure fixture `c100J_gt_big`: at `ndS = 2^30` the
stage term alone exceeds `2^-101`, so the `ndS` premise is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.J100.Budget100
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSc
import ZK60Formal.RunStgShieldToK
import ZK60Formal.RunStgShieldLu
import ZK60Formal.JRunInst
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.FSCodecBytes
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.J100.Rest100

open ZK60.Lib.SegmentRun.J100.Budget100 (u120 u120_add natCast_mul_u120 u120_mono frac_le_u120 u120_le_inv inv104_le
  c100 c100_le_eval coef100 coef100_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinF (sum_bkCap)
open ZK60.Exec (fibC Dig)
open ZK60.Exec.Block (BlockParams)
open ZK60.Exec.StageV (IncPub OutcPub incDraws outcDraws clog2)
open ZK60.ProtocolClassify (sshDgI sshDgO shdP_eI shdP_eO ssh_inc_dg_count ssh_outc_dg_count)
open ZK60.Circuit (gP)
open scoped ENNReal

/-! ## 1. The per-step unit -/

section Unit

theorem scEps_add (a b : ℕ) : scEps (a + b) = scEps a + scEps b := by
  unfold scEps
  rw [Nat.add_mul, Nat.cast_add, ENNReal.add_div]

theorem natCast_mul_scEps (n d : ℕ) : (n : ℝ≥0∞) * scEps d = scEps (n * d) := by
  unfold scEps
  rw [Nat.mul_assoc, Nat.cast_mul n (d * fibC), mul_div_assoc]

theorem scEps_mono {a b : ℕ} (h : a ≤ b) : scEps a ≤ scEps b := by
  unfold scEps
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ h)) _

/-- `scEps c ≤ n·2^-120` from `c·fibC·2^120 ≤ n·2^256`. -/
theorem scEps_le_u120 {c n : ℕ} (h : c * fibC * 2 ^ 120 ≤ n * 2 ^ 256) : scEps c ≤ u120 n := by
  unfold scEps
  rw [ZK60.Sound.card_Dig]
  exact frac_le_u120 (by positivity) h

end Unit

/-! ## 2. The block windows -/

section Block

/-- The slots' sumcheck rounds `Σ (n + e)`. -/
def slotRounds (sl : List (ℕ × ℕ × ℕ)) : ℕ := (sl.map (fun x => x.1 + x.2.1)).sum

/-- The block's define draws over its slots. -/
def drawTotal (sl : List (ℕ × ℕ × ℕ)) (dr : ℕ → ℕ) : ℕ := ((List.range sl.length).map dr).sum

/-- **`Sc`'s charge**: every slot round at the cap `scEps 5`. -/
noncomputable def epsScB (sl : List (ℕ × ℕ × ℕ)) : ℝ≥0∞ := (slotRounds sl : ℝ≥0∞) * scEps 5

/-- **`Rel`'s charge with the helper layer** (option (b)): every define draw at the union cap `(4 + 1)·scEps 80`. -/
noncomputable def epsRelB (sl : List (ℕ × ℕ × ℕ)) (dr : ℕ → ℕ) : ℝ≥0∞ :=
  (drawTotal sl dr : ℝ≥0∞) * (((4 + 1 : ℕ) : ℝ≥0∞) * scEps 80)

/-- **`IO`'s charge**: slots `21` and `22`'s draws at `scEps 1`. -/
noncomputable def epsIOB (dr : ℕ → ℕ) : ℝ≥0∞ := ((dr 21 + dr 22 : ℕ) : ℝ≥0∞) * scEps 1

theorem slotRounds_shield : slotRounds ZK60.Exec.Block.W16R2.shieldSlots = 370 := by decide

theorem drawTotal_shield :
    drawTotal ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldDraws = 426 := by decide

theorem io_shield : ZK60.Exec.Block.W16R2.shieldDraws 21 + ZK60.Exec.Block.W16R2.shieldDraws 22 = 38 := by decide

/-- **`Sc` and `Rel` of one block at J's lists**: at most `673·2^-120`. -/
theorem blk_le :
    epsScB ZK60.Exec.Block.W16R2.shieldSlots
        + epsRelB ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldDraws ≤ u120 673 := by
  unfold epsScB epsRelB
  rw [slotRounds_shield, drawTotal_shield, natCast_mul_scEps, natCast_mul_scEps, natCast_mul_scEps, ← scEps_add]
  exact scEps_le_u120 (by norm_num [fibC, gP])

/-- **`IO` of one block at J's lists**: at most `2^-120`. -/
theorem io_le : epsIOB ZK60.Exec.Block.W16R2.shieldDraws ≤ u120 1 := by
  unfold epsIOB
  rw [io_shield, natCast_mul_scEps]
  exact scEps_le_u120 (by norm_num [fibC, gP])

section Inst

open ZK60.Exec ZK60.Exec.Block

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

theorem jPk_epsScB (k : ℕ) : epsScB (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).geom.slots
    = epsScB ZK60.Exec.Block.W16R2.shieldSlots := by
  rw [ZK60.J.Run.jPk_slots]

theorem jPk_epsRelB (k : ℕ) : epsRelB (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).geom.slots
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).draws
    = epsRelB ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldDraws := by
  rw [ZK60.J.Run.jPk_slots, ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo.jPk_draws]

theorem jPk_epsIOB (k : ℕ) : epsIOB (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).draws
    = epsIOB ZK60.Exec.Block.W16R2.shieldDraws := by
  rw [ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo.jPk_draws]

end Inst

end Block

/-! ## 3. The stage windows -/

section Stage

/-- IN-C's define draws weighted by their escape counts (slots `0..3`). -/
def stgDefIn (I : IncPub) : ℕ := ∑ k ∈ Finset.range 4, incDraws I k * sshDgI k

/-- OUT-C's define draws weighted by their escape counts (slots `0..7`). -/
def stgDefOut (O : OutcPub) : ℕ := ∑ k ∈ Finset.range 8, outcDraws O k * sshDgO k

/-- **The stage windows' charge**: IN-C's `15` head squeezes at `2^19`, OUT-C's `2` at `2^16`, both stages' define
draws, and the stage slots' degree-weighted rounds `ndS`. -/
noncomputable def epsStg (I : IncPub) (O : OutcPub) (ndS : ℕ) : ℝ≥0∞ :=
  scEps (15 * shdP_eI + 2 * shdP_eO + stgDefIn I + stgDefOut O + ndS)

theorem stgDefIn_le (I : IncPub) (h0 : clog2 I.inEpWords ≤ 64) (h1 : I.tiLog ≤ 64) (h2 : I.vocLog ≤ 64) :
    stgDefIn I ≤ 4 * (80 * 451) := by
  have h := Finset.sum_le_card_nsmul (Finset.range 4) (fun k => incDraws I k * sshDgI k) (80 * 451)
    (fun k _ => (ssh_inc_dg_count I h0 h1 h2 k).2)
  rwa [Finset.card_range, smul_eq_mul] at h

theorem stgDefOut_le (O : OutcPub) (h0 : O.dBits ≤ 64) (h1 : O.llo ≤ 64) (h2 : O.ldo ≤ 64) (h3 : O.ltab ≤ 64) :
    stgDefOut O ≤ 8 * (80 * 451) := by
  have h := Finset.sum_le_card_nsmul (Finset.range 8) (fun k => outcDraws O k * sshDgO k) (80 * 451)
    (fun k _ => (ssh_outc_dg_count O h0 h1 h2 h3 k).2)
  rwa [Finset.card_range, smul_eq_mul] at h

/-- **The stage windows' charge is at most `37,020·2^-120`.** -/
theorem stg_le {I : IncPub} {O : OutcPub} {ndS : ℕ} (hI0 : clog2 I.inEpWords ≤ 64) (hI1 : I.tiLog ≤ 64)
    (hI2 : I.vocLog ≤ 64) (hO0 : O.dBits ≤ 64) (hO1 : O.llo ≤ 64) (hO2 : O.ldo ≤ 64) (hO3 : O.ltab ≤ 64)
    (hnd : ndS ≤ 2 ^ 20) : epsStg I O ndS ≤ u120 37020 := by
  unfold epsStg
  have hc : 15 * shdP_eI + 2 * shdP_eO + stgDefIn I + stgDefOut O + ndS ≤ 9476928 := by
    have h1 := stgDefIn_le I hI0 hI1 hI2
    have h2 := stgDefOut_le O hO0 hO1 hO2 hO3
    have e1 : shdP_eI = 524288 := by unfold shdP_eI; norm_num
    have e2 : shdP_eO = 65536 := by unfold shdP_eO; norm_num
    have h3 : ndS ≤ 1048576 := hnd
    rw [e1, e2]
    omega
  exact (scEps_mono hc).trans (scEps_le_u120 (by norm_num [fibC, gP]))

end Stage

/-! ## 4. `C` and the per-query coefficient at J -/

section C

/-- **J100's constant term with the rest evaluated**: `Budget100.c100` at J's block windows (`Sc`, `Rel` with the
helper layer, `IO`, at W16R2's lists; the same at every installed block: `jPk_epsScB` …) and the stage windows. -/
noncomputable def c100J (wT wTJ n : ℕ) (I : IncPub) (O : OutcPub) (ndS : ℕ) : ℝ≥0∞ :=
  c100 wT wTJ n (fun _ => epsScB ZK60.Exec.Block.W16R2.shieldSlots)
    (fun _ => epsRelB ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldDraws)
    (fun _ => epsIOB ZK60.Exec.Block.W16R2.shieldDraws) (epsStg I O ndS)

/-- **`C ≤ 505,154·2^-120 ≤ 2^-101`** (`2^-101.053`), with no symbolic term left. -/
theorem c100J_le {wT wTJ n : ℕ} (hwT : wT ≤ 2 ^ 59) (hwTJ : wTJ ≤ 2 ^ 59) (hn : n ≤ 2 ^ 40) {I : IncPub}
    {O : OutcPub} {ndS : ℕ} (hI0 : clog2 I.inEpWords ≤ 64) (hI1 : I.tiLog ≤ 64) (hI2 : I.vocLog ≤ 64)
    (hO0 : O.dBits ≤ 64) (hO1 : O.llo ≤ 64) (hO2 : O.ldo ≤ 64) (hO3 : O.ltab ≤ 64) (hnd : ndS ≤ 2 ^ 20) :
    c100J wT wTJ n I O ndS ≤ (2⁻¹ : ℝ≥0∞) ^ 101 := by
  unfold c100J
  refine (c100_le_eval hwT hwTJ hn _ _ _ _).trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  have hb := blk_le
  have hi := io_le
  have hs := stg_le hI0 hI1 hI2 hO0 hO1 hO2 hO3 hnd
  calc u120 450610
        + ((ZK60.J.blocks : ℝ≥0∞) * (epsScB ZK60.Exec.Block.W16R2.shieldSlots
          + epsRelB ZK60.Exec.Block.W16R2.shieldSlots ZK60.Exec.Block.W16R2.shieldDraws)
          + (ZK60.J.blocks : ℝ≥0∞) * epsIOB ZK60.Exec.Block.W16R2.shieldDraws + epsStg I O ndS)
      ≤ u120 450610 + ((ZK60.J.blocks : ℝ≥0∞) * u120 673 + (ZK60.J.blocks : ℝ≥0∞) * u120 1 + u120 37020) := by
        gcongr
    _ = u120 505154 := by
        rw [natCast_mul_u120, natCast_mul_u120, u120_add, u120_add, u120_add]
        rfl
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ 101 := u120_le_inv (by norm_num)

/-- The stage roots' caps add to the block cap `cSc` of `Budget100.coef100` (it enters once, linearly). -/
theorem coef100_add_cSc (wT wTJ n nR : ℕ) (cSc x cIO cRel : ℝ≥0∞) :
    coef100 wT wTJ n nR (cSc + x) cIO cRel = coef100 wT wTJ n nR cSc cIO cRel + x := by
  unfold coef100
  rw [sum_bkCap, sum_bkCap]
  ring

/-- **The per-query coefficient at J is at most `2^-100`**: `Budget100.coef100` at `nR = 4 + 1` layers (option (b)),
`cSc = scEps 5`, `cIO = scEps 1`, `cRel = scEps 80`, plus the stage roots' caps `scEps 2^19 + scEps 2^16`. -/
theorem coef100J_le {wT wTJ n : ℕ} (hwT : wT ≤ 2 ^ 59) (hwTJ : wTJ ≤ 2 ^ 59) (hn : n ≤ 2 ^ 40) :
    coef100 wT wTJ n 5 (scEps 5) (scEps 1) (scEps 80) + (scEps shdP_eI + scEps shdP_eO) ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  rw [← coef100_add_cSc]
  refine coef100_le hwT hwTJ hn ?_
  rw [natCast_mul_scEps, ← scEps_add, ← scEps_add, ← scEps_add, ← scEps_add]
  have he : 5 + (shdP_eI + shdP_eO) + 1 + 5 * 80 = 590230 := by unfold shdP_eI shdP_eO; norm_num
  rw [he]
  exact (scEps_le_u120 (n := 2306) (by norm_num [fibC, gP])).trans (u120_le_inv (by norm_num))

end C

/-! ## 5. Fixtures -/

section NonVac

/-- A fraction comparison over the naturals. -/
theorem frac_lt {x y u v : ℕ} (hy : y ≠ 0) (hv : v ≠ 0) (h : x * v < u * y) :
    (x : ℝ≥0∞) / y < (u : ℝ≥0∞) / v := by
  have hy' : (y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hy
  have hv' : (v : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv
  rw [← ENNReal.mul_div_mul_right (x : ℝ≥0∞) y hv' (ENNReal.natCast_ne_top v),
    ← ENNReal.mul_div_mul_right (u : ℝ≥0∞) v hy' (ENNReal.natCast_ne_top y), mul_comm (v : ℝ≥0∞) (y : ℝ≥0∞)]
  refine ENNReal.div_lt_div_right (mul_ne_zero hy' hv')
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) ?_
  exact_mod_cast h

/-- `clog2 v ≤ k` when `v ≤ 2^k`. -/
theorem clog2_le_of {v k : ℕ} (h : v ≤ 2 ^ k) : clog2 v ≤ k := by
  unfold clog2
  split_ifs with h1
  · exact Nat.zero_le _
  · have h2 : (v - 1).log2 < k :=
      (Nat.log2_lt (by omega)).mpr (lt_of_lt_of_le (Nat.sub_lt (by omega) Nat.one_pos) h)
    omega

/-- The all-zero IN-C public data. -/
def inc0 : IncPub := ⟨0, 0, 0, 0, 0, 0, fun _ => false, fun _ => 0, 0, 0, ZK60.Exec.dig0, id⟩

/-- The all-zero OUT-C public data. -/
def outc0 : OutcPub := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], ZK60.Exec.dig0, 0, 0⟩

theorem inc0_logs : clog2 inc0.inEpWords ≤ 64 ∧ inc0.tiLog ≤ 64 ∧ inc0.vocLog ≤ 64 :=
  ⟨clog2_le_of (by decide), max_le (clog2_le_of (by decide)) (by decide),
    max_le (clog2_le_of (by decide)) (by decide)⟩

theorem outc0_logs : outc0.dBits ≤ 64 ∧ outc0.llo ≤ 64 ∧ outc0.ldo ≤ 64 ∧ outc0.ltab ≤ 64 :=
  ⟨clog2_le_of (by decide), max_le (clog2_le_of (by decide)) (by decide),
    max_le (clog2_le_of (by decide)) (by decide), max_le (clog2_le_of (by decide)) (by decide)⟩

/-- `2^-101 < scEps 2^30`. -/
theorem inv101_lt_scEps : (2⁻¹ : ℝ≥0∞) ^ 101 < scEps (2 ^ 30) := by
  rw [ZK60.Sound.inv_two_pow_eq]
  unfold scEps
  rw [ZK60.Sound.card_Dig]
  exact frac_lt (by positivity) (by positivity) (by norm_num [fibC, gP])

/-- **Failure fixture**: at `ndS = 2^30` the stage term alone exceeds `2^-101`, whatever the other terms; so the
premise `ndS ≤ 2^20` is load-bearing. -/
theorem c100J_gt_big (wT wTJ n : ℕ) (I : IncPub) (O : OutcPub) :
    (2⁻¹ : ℝ≥0∞) ^ 101 < c100J wT wTJ n I O (2 ^ 30) := by
  unfold c100J c100 epsStg
  exact lt_of_lt_of_le inv101_lt_scEps ((scEps_mono (Nat.le_add_left _ _)).trans le_add_self)

/-- The component's non-vacuity (gate convention): at the all-zero stage data, `ndS = 0`, `wT = wTJ = 1` and
`n = 37,774,696`, `C ≤ 2^-101` and the coefficient is at most `2^-100`; at `ndS = 2^30`, `C > 2^-101`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ × ℕ
  premises x := x = (1, 1, 37774696)
  honestAccepts x := c100J x.1 x.2.1 x.2.2 inc0 outc0 0 ≤ (2⁻¹ : ℝ≥0∞) ^ 101
    ∧ coef100 x.1 x.2.1 x.2.2 5 (scEps 5) (scEps 1) (scEps 80) + (scEps shdP_eI + scEps shdP_eO)
      ≤ (2⁻¹ : ℝ≥0∞) ^ 100
    ∧ (2⁻¹ : ℝ≥0∞) ^ 101 < c100J x.1 x.2.1 x.2.2 inc0 outc0 (2 ^ 30)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1, 1, 37774696), rfl, ?_, ?_, c100J_gt_big _ _ _ _ _⟩
  · exact c100J_le (by norm_num) (by norm_num) (by norm_num) inc0_logs.1 inc0_logs.2.1 inc0_logs.2.2
      outc0_logs.1 outc0_logs.2.1 outc0_logs.2.2.1 outc0_logs.2.2.2 (by norm_num)
  · exact coef100J_le (by norm_num) (by norm_num) (by norm_num)

end NonVac

end ZK60.Lib.SegmentRun.J100.Rest100
