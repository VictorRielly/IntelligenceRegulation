/-
D102 step 7, lane J7 closure, session 10, item 2 (first pieces): **block `k`'s layer, shape, layout and public data at
J's installed parameters**, and the parameter facts `SchedH4` takes, from one identification.

J's installed parameters of block `k` are `jPk … k = jNoLeg (shdU1_Pk0 … k)`, and `shdU1_Pk0` reads block `k`'s layer
`shieldExportU1[k]` and the run's public data `Rp.blks[k].pub`. This file:
* **`JcPkAt`** (a `Prop`, no field carries a conclusion): `jPk … k = jNoLeg (covParamsW16 … Ly Pb)` for a layer `Ly`
  and public data `Pb` of `shieldShape Ly`; the instance's `S k := shieldShape Ly`, `Lay k := shdP_bitLay Ly`,
  `Bp := shdP_w16Pub Ly Pb`.
* **`jcPkAt_inst`**: for every block `k < 26` of an installed run (`ShieldU1Run Rp`), `JcPkAt` holds at
  `Ly := shieldExportU1[k]` and the run's own public data of block `k` (`shdU1_Pk0_eq_blkParams`).
* `jcPkAt_draws`, `jcPkAt_slots`, `jcPkAt_define`, `jcPkAt_logCols`, `jcPkAt_logup` (the premises `hdr`, `hsl`,
  `hdef`, `hlc`, `hls` of `SchedH4`), `jcLayR_at` (`hLay`), `jcPrec_at` (`PrecR`, for `HbrD4`), `jcLy_mem`.
* **`jcInst_hjpos`**: `JcBlk4NH.hjpos` at `jpos := |hdr| + 1` (`End4.hjpos`) and `hdrLen := Rt.hdrLen bl k`.

Nothing added beyond the identification; `jcPkAt_inst` discharges it at the installed run.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcInst_jposLt` (the header position is inside the header at
every `k`, with the run header empty) and the failure fixture `jcExport_len` (`26` layers, not `25`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.SchedH4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J
open ZK60.J.Run
open ZK60.Exec.Block.Join.R13H (LayR PrecR)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 precR_shieldU1)
open ZK60.Exec.Block.Join.W16U1.Cover (covParamsW16 cov_layR_c0)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub shdU1_Pk0_eq_blkParams shdU1_blk_cal_eq shdU1_blks_length)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length ShieldU1Run)
open ZK60.Circuit (gP GF)

section At

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ClassifyRunPublicP shieldS0)

/-- **Block `k`'s installed parameters are `export_u1`'s at layer `Ly` and public data `Pb`.** -/
def JcPkAt (k : ℕ) (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)) : Prop :=
  jPk tag ioIn ioOut checkOpening Rp k = jNoLeg (covParamsW16 tag ioIn ioOut checkOpening Ly Pb)

/-- **At an installed run every block `k < 26` is at its own layer and the run's public data.** -/
theorem jcPkAt_inst (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    JcPkAt tag ioIn ioOut checkOpening Rp k (shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk))
      (cast (congrArg (fun cal => ZK60.Block.BlockPublic (cal.over shieldS0)) (shdU1_blk_cal_eq hR k hk))
        (Rp.blks[k]'(by rw [shdU1_blks_length hR]; exact hk)).pub) := by
  unfold JcPkAt jPk
  rw [shdU1_Pk0_eq_blkParams tag ioIn ioOut checkOpening Rp hR k hk]

variable {tag ioIn ioOut checkOpening Rp}
variable {k : ℕ} {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}

theorem jcPkAt_draws (h : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    (jPk tag ioIn ioOut checkOpening Rp k).draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  rw [h]
  rfl

theorem jcPkAt_slots (h : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    (jPk tag ioIn ioOut checkOpening Rp k).geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := by
  rw [h]
  rfl

theorem jcPkAt_define (h : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    (jPk tag ioIn ioOut checkOpening Rp k).define
      = defineS (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut)
        (ZK60.Exec.Block.Join.W16U1.Tab.pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG) := by
  rw [h]
  rfl

theorem jcPkAt_logCols (h : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    (jPk tag ioIn ioOut checkOpening Rp k).logCols = 14 := by
  rw [h]
  rfl

theorem jcPkAt_logup (h : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    (jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim = DefW16.logupSumW16 (cfgU1 Ly.cnA Ly.cnM) := by
  rw [h]
  rfl

end At

/-- The bit-cube layout of any layer is `LayR` at `c0` (`hLay` of `SchedH4.jcHgdR4H`). -/
theorem jcLayR_at (Ly : ShieldLayer) : LayR (S := shieldShape Ly) (c := c0) (shdP_bitLay Ly) := cov_layR_c0 Ly

theorem jcLy_mem (k : ℕ) (hk : k < 26) :
    shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk) ∈ shieldExportU1 :=
  List.getElem_mem _

/-- `PrecR` at every installed layer (`HbrD4.jcHbr4_D`'s `hS`). -/
theorem jcPrec_at (k : ℕ) (hk : k < 26) :
    PrecR (cfgU1 (shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk)).cnA
      (shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk)).cnM)
      (shieldShape (shieldExportU1[k]'(by rw [shieldExportU1_length]; exact hk))) :=
  precR_shieldU1 _ (jcLy_mem k hk)

/-- **`JcBlk4NH.hjpos` at J's installed header position**: `|hdr| + 1 < |hdr| + 2 + inLen + jBlksLen bl k + 2`. -/
theorem jcInst_hjpos (hdrN inLen : ℕ) (bl : ℕ → ℕ) (k : ℕ) :
    hdrN + 1 < hdrN + 2 + inLen + jBlksLen bl k + 2 := by
  omega

/-! ## Non-vacuity -/

section NonVac

theorem jcInst_jposLt : ∀ k, (0 : ℕ) + 1 < 0 + 2 + 0 + jBlksLen (fun _ => 1551) k + 2 :=
  fun k => jcInst_hjpos 0 0 _ k

theorem jcExport_len : shieldExportU1.length ≠ 25 := by
  rw [shieldExportU1_length]
  decide

/-- The component's non-vacuity (gate convention): the header position is inside the header at every block, and the
installed run has `26` layers (failure fixture: not `25`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := (0 : ℕ) + 1 < 0 + 2 + 0 + jBlksLen (fun _ => 1551) k + 2
  honestAccepts _ := shieldExportU1.length = 26 ∧ shieldExportU1.length ≠ 25

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), jcInst_jposLt 0, shieldExportU1_length, jcExport_len⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4
