/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the concrete per-block instance, part 1: **the
geometry and `M` fields of `JcBlk` at J's installed block parameters**, as theorems about `jInstJ … k` (no `BlkInst`
needed; the instance constructor reads them).

At every block `k`, J's installed parameters `jPk … k` are W16R2's Shieldstral `export_u1` block parameters
(`jPk_cov`: `covParamsW16` at block `k`'s layer and public data). Proved here, each for every `k`:
* `jcInst_P`: `(jInstJ … k).P = jPk … k` (`rfl`).
* `jPk_nFun`: `34` functionals (`JcBlk.hk` via `jcInst_hk`); `jPk_draws`: the draw schedule `shieldDraws`.
* `jPk_shape`: the slot phase's operation and squeeze counts `shapeLen = 1258`, `shapeSq = 819`; `jPk_defOff`:
  `defOff … 0 23 = 1258`.
* **`jcNBJ_eq`**: J's installed per-block cap `RunBlk.jcNBJ … k = 1551` (`16 + 1258 + (2·23 + 69) + (111 + (44 + 1)) + 6`).
* **`jcInst_hgeom`** (`JcBlk.hgeom` with `dmax := 64`): every slot has degree in `[1, 64]` and its two byte bounds fit
  `L ≥ 2^20`; `jcInst_hdp`: `64 < p`; `jcInst_hgt` (`JcBlk.hgt`); `jcInst_hrowsM` (`JcBlk.hrowsM` at `S = 23`);
  `jcInst_hPm` (`JcBlk.hPm` at `tag`, `23`).
* **`jcInst_pr`**: a `JMProf` (`JcBlk.pr`) at tag `tag`, `S = 23`, from the header's length and squeeze count with
  `hdrLen + 1389 ≤ 2^20` and `hdrSq + 935 < 2^64` (the run header's numeric bounds; strictly weaker than fixing them).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the closed numeric facts `shapeLenW shieldDraws 0 shieldSlots = 1258`,
`shapeSqW … = 819`, and the failure fixture `jcInst_not_shape0` (the shape count is not `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBlk
import ZK60Formal.BlockInstProf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)

section Inst

variable {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

theorem jcInst_P (k : ℕ) :
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P = jPk tag ioIn ioOut checkOpening Rp k :=
  rfl

theorem jPk_nFun (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).nFunctionals = 34 := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

theorem jPk_draws (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

/-- The W16R2 Shieldstral slot phase: 1,258 operations, 819 squeezes (426 draws, 370 rounds). -/
theorem w16shield_shape : Link.shapeLenW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots = 1258
    ∧ Link.shapeSqW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots = 819 := by
  decide

theorem jPk_shape (k : ℕ) :
    Link.shapeLen (jPk tag ioIn ioOut checkOpening Rp k) 0 (jPk tag ioIn ioOut checkOpening Rp k).geom.slots = 1258
    ∧ Link.shapeSq (jPk tag ioIn ioOut checkOpening Rp k) 0 (jPk tag ioIn ioOut checkOpening Rp k).geom.slots = 819 := by
  rw [Link.shapeLen_eq, Link.shapeSq_eq, jPk_draws, jPk_slots]
  exact w16shield_shape

theorem w16shield_defOff : defOffW ZK60.Exec.Block.W16R2.shieldDraws ZK60.Exec.Block.W16R2.shieldSlots 0 23 = 1258 := by
  decide

theorem jPk_defOff (k : ℕ) : defOff (jPk tag ioIn ioOut checkOpening Rp k) 0 23 = 1258 := by
  rw [defOff_eq, jPk_draws, jPk_slots]
  exact w16shield_defOff

theorem w16shield_len : ZK60.Exec.Block.W16R2.shieldSlots.length = 23 := by decide

/-- The installed private-table sums: `111` in `A`, `44` in `H`. -/
theorem jcCnt_sums (k : ℕ) : sumFrom (jCntA k) 0 23 = 111 ∧ sumFrom (jCntH k) 0 23 = 44 := by
  have h := ZK60.Exec.Link.cnt_sums_w16_shield
  have h2 : sumFrom (jCntH k) 0 23 + 1 = 44 + 1 := h.2
  exact ⟨h.1, by omega⟩

/-- **J's installed per-block cap is `1551` operations at every block.** -/
theorem jcNBJ_eq (k : ℕ) : jcNBJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k = 1551 := by
  show 16 + defOff (jPk tag ioIn ioOut checkOpening Rp k) 0 (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length
      + (2 * 23 + 69) + (sumFrom (jCntA k) 0 (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length
      + (sumFrom (jCntH k) 0 (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length + 1) + 6) = 1551
  rw [jPk_slots, w16shield_len, jPk_defOff, (jcCnt_sums k).1, (jcCnt_sums k).2]

theorem shieldSlots_deg_le64 : ∀ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, x.2.2 ≤ 64 := by decide

/-- **`JcBlk.hgeom` at J's installed parameters with `dmax := 64`.** -/
theorem jcInst_hgeom (L : ℕ) (hL : 2 ^ 20 ≤ L) (k : ℕ) :
    ∀ j, j < (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.geom.slots.length →
      1 ≤ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P j).2.2
      ∧ (slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P j).2.2 ≤ 64
      ∧ 56 + 16 * ((slotShape (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P j).2.2 + 1)
          ≤ L
      ∧ 55 + 16 * slotTerms (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P j ≤ L := by
  intro j hj
  rw [jcInst_P] at hj ⊢
  refine ⟨jPk_hgeom tag ioIn ioOut checkOpening Rp k j hj, ?_, jPk_geomL tag ioIn ioOut checkOpening Rp L hL k j hj⟩
  have hs := jPk_slots tag ioIn ioOut checkOpening Rp k
  rw [hs] at hj
  have hmem : ZK60.Exec.Block.W16R2.shieldSlots.getD j (0, 0, 0) ∈ ZK60.Exec.Block.W16R2.shieldSlots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  show ((jPk tag ioIn ioOut checkOpening Rp k).geom.slots.getD j (0, 0, 0)).2.2 ≤ 64
  rw [hs]
  exact shieldSlots_deg_le64 _ hmem

theorem jcInst_hdp : (64 : ℕ) < gP := by decide

theorem jcInst_hgt (k : ℕ) :
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.geom.slots.length
      = (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.geom.terms.length :=
  jPk_hgt tag ioIn ioOut checkOpening Rp k

theorem jcInst_hk (k : ℕ) :
    0 < (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.nFunctionals := by
  rw [jcInst_P, jPk_nFun]
  decide

theorem jcInst_hPm (k : ℕ) :
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.maskVerify = maskField tag 23 :=
  jPk_hPm tag ioIn ioOut checkOpening Rp k

theorem jcInst_hrowsM (L : ℕ) (hL : 2 ^ 20 ≤ L) : 8 * (2 * 23 + 4) ≤ L := by
  have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

/-- **`JcBlk.pr` at J's installed parameters**: tag `tag`, `S = 23`, the header's length and squeeze count, from
their numeric bounds. -/
def jcInst_pr (k hdrLen hdrSq : ℕ) (h1 : hdrLen + 1389 ≤ 2 ^ 20) (h2 : hdrSq + 935 < 2 ^ 64) :
    JMProf (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k) where
  tag := tag
  S := 23
  hdrLen := hdrLen
  hdrSq := hdrSq
  hS := by norm_num
  hlen := by
    rw [jcInst_P, (jPk_shape tag ioIn ioOut checkOpening Rp k).1]
    have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  hsq := by
    rw [jcInst_P, (jPk_shape tag ioIn ioOut checkOpening Rp k).2]
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    omega

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: the installed slot phase is not empty. -/
theorem jcInst_not_shape0 :
    Link.shapeLenW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots ≠ 0 := by
  rw [w16shield_shape.1]
  decide

/-- The component's non-vacuity (gate convention): the installed slot phase's counts are `1258` and `819`, and not
`0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := Link.shapeLenW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots = 1258
    ∧ Link.shapeSqW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots = 819
    ∧ Link.shapeLenW ZK60.Exec.Block.W16R2.shieldDraws 0 ZK60.Exec.Block.W16R2.shieldSlots ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, w16shield_shape.1, w16shield_shape.2, jcInst_not_shape0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
