/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 25: **THE IN-C VERIFIER'S NUMBERS AT S** (the twins of
`RunStgShieldIncNum`'s `shdN_*` and of `Stages.InstJ`'s discharged stage numbers, at S's deployed IN-C verifier
`FarDepSJ.viDS cfg = shdP_incVR lrV2 …` and its reference parameters `P0S cfg := (viDS cfg).bp rcCx0`).

S's verifier differs from v1's `shdP_incV` only in its three opening-check fields (`incVAtR`); its public data, geometry,
draws and define are v1's at the same arguments, so every number is v1's (`viDS_pub`, `bpS_geom`, `bpS_draws`, all
`rfl`), and the slot facts come from S's own contract `RtIncLJ.shdP_IinR` (`hgt`, `hgeomL`) and `stg_hhIn` (hosting).

Exports, each the cover premise of the same name at `Vi := viDS cfg`, `P0 := P0S cfg`, `Rp := cfg.P₀.statement`:
`hmI_S`, `hP_S`, `hgt_S`, `hgeomS_S`, `hhost_S`, `h3_S`, `hd0_S`, `hd1_S`, `hd2_S`, `hN_S`, `hN64_S`, `hti_S`,
`hvoc_S`, `htB_S`, `hbIn_S`, `hGb_S`, `hlt_S`, `hlt12_S`, `hlc_S`, `hbos_S`, `hkap_S`, `hns_S`, `hEmb_S`, `hvP_S`,
`hV_S`, `htok_S`, `hcq_S`, `hbosP_S`, `hTP_S`, `hkP_S`, `hep_S`, `hpow_S`, `hlw8_S`.

Named public premises: `hPV : cfg.P₀.statement.inp.Valid`, `hVV : cfg.P₀.statement.inp.V = 131072` (as v1's), and for
`hEmb_S` the embedding-fold pin `cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp` (the deployed configuration
meets it by `rfl`, `DeployedV2Inst.jDeployedConfigS_embFold`). None carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration (`SWTr.fxCfgS`), IN-C's reference slots
are the four `(8,1,3), (12,1,4), (17,1,4), (12,1,2)` and the head draws `15`; control: the slot count is not `3`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.RunStgShieldIncNum
import ZK60Formal.RunStgShieldIncLay
import ZK60Formal.RunStgShieldEmbFold
import ZK60Formal.RunStgShieldLuRd
import ZK60Formal.RunStgAlgHost
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify ZK60.StageX ZK60.TokenRun ZK60.Exec.StageCheck ZK60.Exec.Link
open ZK60.Exec.StageV
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (shdP_IinR)

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's IN-C reference parameters** (the twin of `shdP_P0in`). -/
abbrev P0S : Block.BlockParams := (viDS cfg).bp rcCx0

/-- S's IN-C public data is v1's at the same arguments. -/
theorem viDS_pub :
    (viDS cfg).pub = shdP_incPub cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold := rfl

/-- A stage verifier's slot parameters have the verifier's draws (any context). -/
theorem bpI_draws (V : IncV) (cx : IncCtx) : (V.bp cx).draws = incDraws V.pub := rfl

/-- A stage verifier's slot parameters have the verifier's geometry (any context). -/
theorem bpI_geom (V : IncV) (cx : IncCtx) : (V.bp cx).geom = V.geom := rfl

/-- **The slot parameters at two contexts are the same stage** (the twin of `RunShieldInstP`'s private
`stgSame_incBp`). -/
theorem stgSame_bp (V : IncV) (cx0 cx : IncCtx) : StgSame (V.bp cx0) (V.bp cx) := by
  unfold StgSame
  rw [bpI_draws, bpI_draws, bpI_geom, bpI_geom]
  exact ⟨rfl, rfl⟩

theorem viDS_geo : (viDS cfg).geo = shdP_incGeo cfg.P₀.inRow := rfl

theorem viDS_blk : (viDS cfg).blk = shdP_stgDim := rfl

theorem v1_pub : (shdP_incV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow).pub = shdP_incPub cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold := rfl

theorem v1_geo : (shdP_incV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow).geo = shdP_incGeo cfg.P₀.inRow := rfl

theorem v1_blk : (shdP_incV cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow).blk = shdP_stgDim := rfl

/-- S's reference parameters and v1's have the same draws and slots. -/
theorem P0S_same : StgSame (P0S cfg)
    (shdP_P0in cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow) := by
  unfold StgSame P0S shdP_P0in
  rw [bpI_draws, bpI_draws, bpI_geom, bpI_geom, viDS_pub, v1_pub]
  refine ⟨rfl, ?_⟩
  unfold IncV.geom IncV.lay
  rw [viDS_pub, v1_pub, viDS_geo, v1_geo, viDS_blk, v1_blk]

theorem hmI_S : incHeadDraws (viDS cfg).pub = 15 := by
  rw [viDS_pub]
  exact (shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.2.2

theorem hP_S : ∀ ch, StgSame (P0S cfg) ((viDS cfg).bp (incCtx (viDS cfg).pub ch)) :=
  fun _ => stgSame_bp (viDS cfg) rcCx0 _

theorem hgt_S {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : ∀ ch, ((viDS cfg).bp (incCtx (viDS cfg).pub ch)).geom.slots.length
    = ((viDS cfg).bp (incCtx (viDS cfg).pub ch)).geom.terms.length :=
  fun _ => (shdP_IinR (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow).hgt ()

theorem hgeomS_S {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) : ∀ ch k, k < ((viDS cfg).bp (incCtx (viDS cfg).pub ch)).geom.slots.length →
    1 ≤ (Block.slotShape ((viDS cfg).bp (incCtx (viDS cfg).pub ch)) k).2.2
    ∧ 56 + 16 * ((Block.slotShape ((viDS cfg).bp (incCtx (viDS cfg).pub ch)) k).2.2 + 1) ≤ Lq
    ∧ 55 + 16 * Block.slotTerms ((viDS cfg).bp (incCtx (viDS cfg).pub ch)) k ≤ Lq :=
  fun _ k hk => (shdP_IinR (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow).hgeomL () _ k hk

theorem hhost_S : ∀ ch k hist dr df, ((viDS cfg).bp (incCtx (viDS cfg).pub ch)).define k hist dr = .ok df →
    df.hosted = (stgHostIn k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)) :=
  fun _ k hist dr df h => stg_hhIn (fun _ : Unit => viDS cfg) () _ k hist dr df h

theorem h3_S : 3 < (P0S cfg).geom.slots.length := by
  rw [(P0S_same cfg).2, shdP_P0in_slots]
  decide

theorem hd0_S : 0 < (P0S cfg).draws 0 := by
  rw [P0S, bpI_draws, viDS_pub]
  show 0 < clog2 (shdP_incPub cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).inEpWords
  rw [(shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.1, shdP_clog2_256]
  norm_num

theorem hd1_S : 0 < (P0S cfg).draws 1 := by
  rw [(P0S_same cfg).1]
  exact shdN_d1 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hd2_S : 0 < (P0S cfg).draws 2 := by
  rw [(P0S_same cfg).1]
  exact shdN_d2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hN_S : ∀ k, k < (P0S cfg).geom.slots.length →
    0 < stgN (P0S cfg) k ∧ stgN (P0S cfg) k * (Block.slotShape (P0S cfg) k).2.2 + 2 ≤ 512 := by
  intro k hk
  rw [stg_stgN (P0S_same cfg), stg_slotShape (P0S_same cfg)]
  rw [(P0S_same cfg).2] at hk
  exact shdP_hNin cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow k hk

theorem hN64_S : ∀ k, k < (P0S cfg).geom.slots.length → stgN (P0S cfg) k < 64 := by
  intro k hk
  rw [stg_stgN (P0S_same cfg)]
  rw [(P0S_same cfg).2] at hk
  exact shdP_hN64I cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow k hk

theorem hti_S : (viDS cfg).pub.tiLog = 12 := by
  rw [viDS_pub]; exact (shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).1

theorem hvoc_S : (viDS cfg).pub.vocLog = 17 := by
  rw [viDS_pub]; exact (shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.1

theorem htB_S : (viDS cfg).pub.tBits = 7 :=
  shdN_tB cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hbIn_S : (viDS cfg).pub.bInLog = 19 :=
  shdN_bIn cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hGb_S : (viDS cfg).geo.bLogN = 14 := rfl

theorem hlt_S : (viDS cfg).pub.lt ≤ ogStage.lc :=
  shdN_lt cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hlt12_S : (viDS cfg).pub.lt = 12 := rfl

theorem hlc_S : ∀ cx, 0 < ((viDS cfg).bp cx).logCols := by
  intro cx
  show 0 < 12
  norm_num

theorem hbos_S (hPV : cfg.P₀.statement.inp.Valid) : (viDS cfg).pub.bos < 2 ^ 63 :=
  shdN_bos cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow hPV

theorem hkap_S (hPV : cfg.P₀.statement.inp.Valid) : ∀ t, (viDS cfg).pub.kappa t < 2 ^ 63 :=
  shdN_kap cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow hPV

theorem hns_S : (viDS cfg).pub.numSpecial = cfg.P₀.statement.inp.ns := rfl

theorem hEmb_S {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hPV : cfg.P₀.statement.inp.Valid) (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp) :
    ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin cfg.P₀.statement.inp.V,
      (((viDS cfg).pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (shdEpad cfg.P₀.statement.inp v c))
            (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U) := by
  rw [viDS_pub]
  show ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin cfg.P₀.statement.inp.V,
      ((cfg.P₀.embeddingFold rEmb).getD v Fp2.zero).toK U = _
  rw [hEF]
  exact embFoldL_hEmb U hU cfg.P₀.statement.inp hPV

theorem hvP_S (hVV : cfg.P₀.statement.inp.V = 131072) : (viDS cfg).pub.v = cfg.P₀.statement.inp.V :=
  shdN_v cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow hVV

theorem hV_S (hVV : cfg.P₀.statement.inp.V = 131072) : cfg.P₀.statement.inp.V ≤ 2 ^ 17 := by
  rw [hVV]; norm_num

theorem htok_S : (viDS cfg).pub.tokens = 128 := rfl

theorem hcq_S : ∀ t : shieldS0.Tok, (viDS cfg).pub.ctlQ t.val = decide (ctlPos cfg.P₀.statement.inp t = 1) :=
  shdN_cq cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

theorem hbosP_S : (viDS cfg).pub.bos = cfg.P₀.statement.inp.bos := rfl

theorem hTP_S : ∀ t : shieldS0.Tok, (viDS cfg).pub.isTemplate t.val = cfg.P₀.statement.inp.isT t :=
  (shdP_incPub_lay cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.2.1

theorem hkP_S : ∀ t : shieldS0.Tok, (viDS cfg).pub.kappa t.val = cfg.P₀.statement.inp.kap t :=
  (shdP_incPub_lay cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.2.2.1

theorem hep_S : (viDS cfg).pub.epLogN = 8 := rfl

theorem hlw8_S : clog2 (viDS cfg).pub.inEpWords = 8 := by
  rw [viDS_pub, (shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.1,
    shdP_clog2_256]

theorem hpow_S : 2 ^ clog2 (viDS cfg).pub.inEpWords = (viDS cfg).pub.inEpWords := by
  rw [hlw8_S, viDS_pub, (shdP_incPub_logs cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold).2.2.1]
  norm_num

end Num

/-! ## Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises: none beyond the deployed configuration. Honest: S's IN-C reference slots are the four registered ones
and its head draws `15`; control: the slot count is not `3` (so `h3_S`'s strict bound is content). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := incHeadDraws (viDS fxCfgS).pub = 15
  honestAccepts _ := (P0S fxCfgS).geom.slots = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
    ∧ (P0S fxCfgS).geom.slots.length ≠ 3

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), hmI_S fxCfgS, ?_, ?_⟩
  · rw [(P0S_same fxCfgS).2, shdP_P0in_slots]
  · rw [(P0S_same fxCfgS).2, shdP_P0in_slots]
    decide

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum
