/-
D102 step 7, lane J7 closure, session 14, follow-up of item 3 (session 13): **`D4R.jcBlk4NH_R`'s installed parameter
facts at block `k` of installed J**, through `InstK4`'s lemmas (`D4R.lean` untouched).

For a four-cut instance `bi` at block `k` of installed J (`hjp : bi.jp = jInstJ … k`) whose block parameters are
`export_u1`'s at layer `Ly` and public data `Pb` (`hPk : InstK4.JcPkAt … k Ly Pb`; at an installed run this is
`InstK4.jcPkAt_inst`, with `Ly := shieldExportU1[k]`, `jcRJ_inst`):
* `jcRJ_hlc`, `jcRJ_hdr`, `jcRJ_hsl`, `jcRJ_hls`, `jcRJ_hep`, `jcRJ_hk` (`hlc`, `hdr`, `hsl`, `hls`, the endpoint size,
  `hk3`/`hk19`/`hk20`);
* `jcRJ_hdef`, `jcRJ_hprog` (`hdef`, `hprog` at `cnA := Ly.cnA`, `cnM := Ly.cnM`; `hdef` reads the instance's public
  tables, so it takes `hpubs`: `bi`'s `pubsU1` is the layer's, an instance data equation);
* `jcRJ_layer` (`hcn`, `hS`, `hnG`, `hLay` at a layer of `export_u1`: `shieldExportU1_cn_lt`, `precR_shieldU1`,
  `hnG_shieldU1`, `InstK4.jcLayR_at`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): every installed block `k < 26` is at its layer (`jcRJ_inst`'s premise
holds at `k = 0` of any `ShieldU1Run`, stated as an implication) and slot `3` is standalone at installed J; failure
fixture `jcRJ_fix`: slot `2` is NOT standalone (`shdP_slotKind 2 = host`), so `jcRJ_hk` is selective.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4
import ZK60Formal.BlockW16U1HostDzc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.InstK4 (JcPkAt jcPkAt_draws jcPkAt_slots jcPkAt_define
  jcPkAt_logCols jcPkAt_logup jcPkAt_inst jcLayR_at jcLy_mem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcInst_P)
open ZK60.Exec.Block.Join.R13H (LayR PrecR)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 c0 precR_shieldU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub shdP_slotKind)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.RunShape.ShieldU1 (shieldExportU1 shieldExportU1_length ShieldU1Run)
open ZK60.Circuit (gP GF)

section Facts

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ClassifyRunPublicP shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {k : ℕ} {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}

theorem jcRJ_hlc (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) : bi.jp.P.logCols = 14 := by
  rw [hjp, jcInst_P]
  exact jcPkAt_logCols hPk

theorem jcRJ_hdr (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) : bi.jp.P.draws = W16R2.shieldDraws := by
  rw [hjp, jcInst_P]
  exact jcPkAt_draws hPk

theorem jcRJ_hsl (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) : bi.jp.P.geom.slots = W16R2.shieldSlots := by
  rw [hjp, jcInst_P]
  exact jcPkAt_slots hPk

theorem jcRJ_hls (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    bi.jp.P.logupSumClaim = DefW16.logupSumW16 (cfgU1 Ly.cnA Ly.cnM) := by
  rw [hjp, jcInst_P]
  exact jcPkAt_logup hPk

theorem jcRJ_hep (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) : 0 < bi.jp.P.endpointLogN := by
  rw [hjp, jcInst_P, hPk]
  exact Nat.zero_lt_succ 13

theorem jcRJ_hk (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    bi.jp.P.kind 3 = SlotKind.standalone ∧ bi.jp.P.kind 19 = SlotKind.standalone
      ∧ bi.jp.P.kind 20 = SlotKind.standalone := by
  rw [hjp, jcInst_P, hPk]
  exact ⟨rfl, rfl, rfl⟩

theorem jcRJ_hprog (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb) :
    progOKb (rowLog bi.jp.P) (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut) bi.jp.P.geom.slots = true :=
  DefW16.progW16_shieldU1_okP _ (jcRJ_hsl tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 bi hjp hPk)
    (by rw [jcRJ_hlc tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 bi hjp hPk]; norm_num)
    (jcRJ_hep tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 bi hjp hPk) Ly.cnA Ly.cnM ioIn ioOut

/-- **`hdef` at installed J**: block `k`'s `define` is `defineS` of the Shieldstral program at the layer's counts over
the instance's public tables, when those are the layer's (`hpubs`). -/
theorem jcRJ_hdef (bi : BlkInst4 K L SrcC FP (shieldShape Ly) (shdP_bitLay Ly))
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 k)
    (hPk : JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb)
    (hpubs : pubsU1 bi.Pb (shdP_bitLay Ly) bi.Bp (shieldShape Ly).nG
      = pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG) :
    bi.jp.P.define = defineS (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut)
      (pubsU1 bi.Pb (shdP_bitLay Ly) bi.Bp (shieldShape Ly).nG) := by
  rw [hjp, jcInst_P, jcPkAt_define hPk, hpubs]

end Facts

/-- **The layer facts** (`hcn`, `hS`, `hnG`, `hLay`) at a layer of `export_u1`. -/
theorem jcRJ_layer (Ly : ShieldLayer) (hLy : Ly ∈ shieldExportU1) :
    (Ly.cnA < 2 ^ 63 ∧ Ly.cnM < 2 ^ 63) ∧ PrecR (cfgU1 Ly.cnA Ly.cnM) (shieldShape Ly)
      ∧ 0 < (shieldShape Ly).nG ∧ LayR (S := shieldShape Ly) (c := c0) (shdP_bitLay Ly) :=
  ⟨ZK60.Exec.Block.Join.W16U1.Dzc.shieldExportU1_cn_lt Ly hLy, precR_shieldU1 Ly hLy,
    ZK60.Exec.Block.Join.W16U1.Look.hnG_shieldU1 Ly hLy, jcLayR_at Ly⟩

/-- **At an installed run** block `k < 26` meets `hPk` at its own layer, which is a layer of `export_u1`. -/
theorem jcRJ_inst (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)
    (hR : ShieldU1Run Rp) (k : ℕ) (hk : k < 26) :
    ∃ (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)),
      Ly ∈ shieldExportU1 ∧ JcPkAt tag ioIn ioOut checkOpening Rp k Ly Pb :=
  ⟨_, _, jcLy_mem k hk, jcPkAt_inst tag ioIn ioOut checkOpening Rp hR k hk⟩

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: slot `2` is a host slot, not standalone. -/
theorem jcRJ_fix : shdP_slotKind 2 ≠ SlotKind.standalone := by
  simp [shdP_slotKind]

/-- The component's non-vacuity (gate convention): slots `3`, `19`, `20` are standalone in the installed kind table
and slot `2` is not; every installed run's block `0` meets `hPk` at a layer of `export_u1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (shdP_slotKind 3 = SlotKind.standalone ∧ shdP_slotKind 19 = SlotKind.standalone
      ∧ shdP_slotKind 20 = SlotKind.standalone) ∧ shdP_slotKind 2 ≠ SlotKind.standalone
    ∧ ∀ (tag : MTag) (ioIn ioOut : ℕ)
      (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0), ShieldU1Run Rp →
        ∃ (Ly : ShieldLayer) (Pb : ZK60.Block.BlockPublic (shieldShape Ly)),
          Ly ∈ shieldExportU1 ∧ JcPkAt tag ioIn ioOut checkOpening Rp 0 Ly Pb

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, ⟨rfl, rfl, rfl⟩, jcRJ_fix,
    fun tag ioIn ioOut checkOpening Rp hR => jcRJ_inst tag ioIn ioOut checkOpening Rp hR 0 (by norm_num)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RJ
