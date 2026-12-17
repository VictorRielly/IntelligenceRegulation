/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 38: **THE OUT-C VERIFIER'S NUMBERS AT S** (the numeric
premises of `SWOutCv.stOutUCoverT` / `SWOutX.cbOutSd_coverT` / `SWOutXS.cbOutSd_coverST`, at S's deployed OUT-C verifier
`OutShS.voS cfg v = outcVAtR lrV2 …` at verdict `v`, its reference parameters `P0OS cfg := (voS cfg 0).bp`, the
verdict-free public data `O := OutShS.oPubS cfg` and the statement `Rp := cfg.P₀.statement`).

S's OUT-C verifier differs from v1's `shdP_outcV` only in its three opening-check fields (`outcVAtR`); its public data,
geometry and stage dimension are v1's at the same arguments (`voS_pub`, `voS_geo`, `voS_blk`, all `rfl` on ONE record).
The bridge to v1's reference slots (`P0OS_same`) goes through the generic single-sided field lemmas `bpO_draws`,
`bpO_geom`, `geomO_eq` (no v1 record and rule-lr record meet in a definitional check).

Exports, each the cover premise of the same name at `Vo := voS cfg v`, `P0 := P0OS cfg`, `O := oPubS cfg`,
`Rp := cfg.P₀.statement`, `b := v`: `hrA_O`, `hP_O`, `hgt_O`, `hgeomO_O`, `hgeomL_O`, `h7_O`, `hN0_O`, `hN64_O`,
`hhost_O`, `hGb_O`, `hOL_O`, `hllo_O`, `hldo_O`, `hltab_O`, `hdB_O`, `hlift_O`, `htB_O`, `hbo_O`, `hdPad_O`, `hlt_O`,
`hlt12_O`, `hlc_O`, `hOllo_O`, `hOldo_O`, `hOltab_O`, `hOlt_O`, `hverd_O`, `hrowR_O`, `hcc_O`, `hlim_O`, `hdd_O`,
`hwl_O`, `hwD_O`, `hg0_O`, `hcn_O`, `htn_O`, `hceps_O`.

Remaining named inputs, not numbers of the verifier: `hPv : cfg.P₀.statement.out.Valid` (public, the final theorem's
`hOut`; the deployed instance meets it, `DeployedV2Inst.jZeroRun_outValid`) and `hb : v ≤ 1` (from the bundle's
`SWOutSat.OutSatVS` antecedent). None carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration (`SWTr.fxCfgS`), OUT-C's reference slots
are the eight registered `(12,1,2), (12,1,4), (1,1,3), (12,1,2), (12,1,4), (12,1,5), (12,1,3), (12,1,2)` and the
statement meets `hPv`; control: the slot count is not `7` (so `h7_O`'s strict bound is content).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.RunShieldInstP
import ZK60Formal.RunStgAlgHost
import ZK60Formal.RunStgAlive
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify ZK60.Exec.Link
open ZK60.Exec.StageV
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS)

/-! ## 1. Generic single-sided field lemmas -/

/-- An OUT-C verifier's slot parameters have the verifier's draws. -/
theorem bpO_draws (V : OutcV) : V.bp.draws = outcDraws V.pub := rfl

/-- An OUT-C verifier's slot parameters have the verifier's geometry. -/
theorem bpO_geom (V : OutcV) : V.bp.geom = V.geom := rfl

/-- An OUT-C verifier's geometry in normal form. -/
theorem geomO_eq (V : OutcV) : V.geom = mGeom (outcLay V.pub V.geo.bLogN) V.blk outcAGroups outcHGroups := rfl

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's OUT-C reference parameters** (the twin of `shdP_P0out`). -/
noncomputable abbrev P0OS : Block.BlockParams := (voS cfg 0).bp

theorem voS_pub (v : ℕ) : (voS cfg v).pub = rcVerdict (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) v := rfl

theorem voS_geo (v : ℕ) : (voS cfg v).geo = shdP_outcGeo cfg.P₀.outRow := rfl

theorem voS_blk (v : ℕ) : (voS cfg v).blk = shdP_stgDim := rfl

theorem v1O_pub (v : ℕ) : (shdP_outcV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow v).pub
    = rcVerdict (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) v := rfl

theorem v1O_geo (v : ℕ) : (shdP_outcV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow v).geo
    = shdP_outcGeo cfg.P₀.outRow := rfl

theorem v1O_blk (v : ℕ) : (shdP_outcV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow v).blk
    = shdP_stgDim := rfl

/-- **Every verdict's slot parameters are the same stage as `P0OS`.** -/
theorem hP_O (v : ℕ) : StgSame (P0OS cfg) (voS cfg v).bp := by
  unfold StgSame P0OS
  rw [bpO_draws, bpO_draws, bpO_geom, bpO_geom, geomO_eq, geomO_eq, voS_pub, voS_pub, voS_geo, voS_geo,
    voS_blk, voS_blk, rc_outcDraws_verdict, rc_outcDraws_verdict, rc_outcLay_verdict, rc_outcLay_verdict]
  exact ⟨rfl, rfl⟩

/-- S's reference parameters and v1's have the same draws and slots (single-sided normal forms). -/
theorem P0OS_same : StgSame (P0OS cfg)
    (shdP_P0out cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow) := by
  unfold StgSame P0OS shdP_P0out
  rw [bpO_draws, bpO_draws, bpO_geom, bpO_geom, geomO_eq, geomO_eq, voS_pub, v1O_pub, voS_geo, v1O_geo,
    voS_blk, v1O_blk]
  exact ⟨rfl, rfl⟩

theorem hrA_O : (76 : ℕ) = 76 := rfl

theorem hgt_O (v : ℕ) : (voS cfg v).bp.geom.slots.length = (voS cfg v).bp.geom.terms.length :=
  rc_outcGeom_gt (voS cfg v)

theorem hgeomO_O (v : ℕ) : ∀ k < (voS cfg v).bp.geom.slots.length, 1 ≤ (Block.slotShape (voS cfg v).bp k).2.2 :=
  fun k hk => (rc_outcBounds (voS cfg v) k hk).1

theorem hgeomL_O {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (v : ℕ) : ∀ k < (voS cfg v).bp.geom.slots.length,
    56 + 16 * ((Block.slotShape (voS cfg v).bp k).2.2 + 1) ≤ Lq ∧ 55 + 16 * Block.slotTerms (voS cfg v).bp k ≤ Lq := by
  intro k hk
  obtain ⟨-, h2, h3⟩ := rc_outcBounds (voS cfg v) k hk
  have hL : 1048576 ≤ Lq := by simpa using hL20
  exact ⟨by omega, by omega⟩

theorem h7_O : 7 < (P0OS cfg).geom.slots.length := by
  rw [(P0OS_same cfg).2, shdP_P0out_slots]
  decide

theorem hN0_O : ∀ k < (P0OS cfg).geom.slots.length,
    0 < stgN (P0OS cfg) k ∧ stgN (P0OS cfg) k * (Block.slotShape (P0OS cfg) k).2.2 + 2 ≤ 512 := by
  intro k hk
  rw [stg_stgN (P0OS_same cfg), stg_slotShape (P0OS_same cfg)]
  rw [(P0OS_same cfg).2] at hk
  exact shdP_hNout cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow k hk

theorem hN64_O : ∀ k < (P0OS cfg).geom.slots.length, stgN (P0OS cfg) k < 64 := by
  intro k hk
  rw [stg_stgN (P0OS_same cfg)]
  rw [(P0OS_same cfg).2] at hk
  exact shdP_hN64O cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.weightsDigest cfg.P₀.outRow k hk

theorem hhost_O (v : ℕ) : ∀ k hist dr df, (voS cfg v).bp.define k hist dr = Except.ok df →
    df.hosted = List.map (fun x => (x.1, dr.getD x.2 Fp2.zero)) (stgHostOut (P0OS cfg) k) :=
  stg_hhOut (fun (_ : Unit) w => voS cfg w) (P0OS cfg) (fun _ w => hP_O cfg w) () v

theorem hGb_O (v : ℕ) : (voS cfg v).geo.bLogN = 14 := rfl

theorem hOL_O (v : ℕ) : outcLay (voS cfg v).pub 14 = outcLay (oPubS cfg) 14 := rfl

theorem hOllo_O : (oPubS cfg).llo = 12 := (shdP_outcPub_logs cfg.P₀.statement cfg.P₀.weightsDigest).1

theorem hOldo_O : (oPubS cfg).ldo = 12 := (shdP_outcPub_logs cfg.P₀.statement cfg.P₀.weightsDigest).2.1

theorem hOltab_O : (oPubS cfg).ltab = 12 := (shdP_outcPub_logs cfg.P₀.statement cfg.P₀.weightsDigest).2.2.1

theorem hOdB_O : (oPubS cfg).dBits = 12 := (shdP_outcPub_logs cfg.P₀.statement cfg.P₀.weightsDigest).2.2.2

theorem hOlt_O : (oPubS cfg).lt = 12 := rfl

theorem hllo_O (v : ℕ) : (voS cfg v).pub.llo = 12 := hOllo_O cfg

theorem hldo_O (v : ℕ) : (voS cfg v).pub.ldo = 12 := hOldo_O cfg

theorem hltab_O (v : ℕ) : (voS cfg v).pub.ltab = 12 := hOltab_O cfg

theorem hdB_O (v : ℕ) : (voS cfg v).pub.dBits = 12 := hOdB_O cfg

theorem hlift_O (v : ℕ) : (voS cfg v).pub.lift = 0 := by
  show (oPubS cfg).ldo - (oPubS cfg).dBits = 0
  rw [hOldo_O, hOdB_O]

theorem htB_O (v : ℕ) : (voS cfg v).pub.tBits = 7 := by
  show clog2 128 = 7
  exact shdP_clog2_128

theorem hbo_O (v : ℕ) : (voS cfg v).pub.bOutLog = 19 := by
  show Nat.log2 (128 * 4096) = 19
  rw [show 128 * 4096 = 2 ^ 19 by norm_num]
  exact Nat.log2_two_pow

theorem hdPad_O (v : ℕ) : (voS cfg v).pub.dPad = 4096 := rfl

theorem hlt_O (v : ℕ) : (voS cfg v).pub.lt ≤ ogStage.lc := by
  show 12 ≤ 12
  omega

theorem hlt12_O (v : ℕ) : (voS cfg v).pub.lt = 12 := rfl

theorem hlc_O (v : ℕ) : 0 < (voS cfg v).bp.logCols := by
  show 0 < 12
  norm_num

theorem hverd_O (v : ℕ) : (voS cfg v).pub.verdict = v := rfl

theorem hrowR_O (v : ℕ) : (voS cfg v).pub.verdictRow = ↑cfg.P₀.statement.row := rfl

theorem hcc_O (v : ℕ) : (voS cfg v).pub.c = cfg.P₀.statement.out.c := rfl

theorem hlim_O (v : ℕ) : (voS cfg v).pub.limbs = cfg.P₀.statement.out.limbs := rfl

theorem hdd_O (v : ℕ) : (voS cfg v).pub.d = shieldS0.d := rfl

theorem hwl_O (v : ℕ) : shieldS0.d ≤ (voS cfg v).pub.wDelta.length := by
  show shieldS0.d ≤ (shdP_wDelta cfg.P₀.statement.out.wΔ).length
  rw [shdP_wDelta_length]
  exact le_refl _

theorem hwD_O (v : ℕ) : ∀ i : Fin shieldS0.d, (voS cfg v).pub.wDelta.getD ↑i 0 = cfg.P₀.statement.out.wΔ i :=
  fun i => shdP_wDelta_getD cfg.P₀.statement.out.wΔ i.val i.isLt

theorem hg0_O (v : ℕ) : cfg.P₀.statement.out.g0 = (voS cfg v).pub.g0 := rfl

theorem hcn_O (v : ℕ) : cfg.P₀.statement.out.cn = (voS cfg v).pub.cn := rfl

theorem htn_O (v : ℕ) : cfg.P₀.statement.out.tn = (voS cfg v).pub.tn := rfl

theorem hceps_O (v : ℕ) : (voS cfg v).pub.ceps = cfg.P₀.statement.out.ceps := rfl

end Num

/-! ## 2. Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises: the public `hPv` at S's deployed configuration. Honest: S's OUT-C reference slots are the eight
registered ones; control: the slot count is not `7` (so `h7_O`'s strict bound is content). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fxCfgS.P₀.statement.out.Valid
  honestAccepts _ := (P0OS fxCfgS).geom.slots
      = [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
    ∧ (P0OS fxCfgS).geom.slots.length ≠ 7

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun_outValid, ?_, ?_⟩
  · rw [(P0OS_same fxCfgS).2, shdP_P0out_slots]
  · rw [(P0OS_same fxCfgS).2, shdP_P0out_slots]
    decide

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO
