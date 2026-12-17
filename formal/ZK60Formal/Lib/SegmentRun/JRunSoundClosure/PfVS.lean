/-
Profile J v2 (D109), D105's own-query route (3): **S's two stage profiles are valid** (public facts, no premise).

* OUT-C (`OpnOutBS.jcsOpenBndOutS`'s `hv`): **`hvOS`** `: (jsoPfI (hlS cfg sJ) (hqS cfg sJ) (pOS cfg)).Valid` at every
  statement `sJ`, from the closed counts `shapeLenO_S` (`290`), `shapeSqO_S` (`173`), `pOS_len` (`860`), `pOS_sq`
  (`708`), `pOS_sqs`, `hlS_eq` (`hlS = 40,990`: the header's `8`, `bind_root`'s `2`, IN-C's `602`, `26 · 1,553`) and
  `hqS_le` (`hqS ≤ hlS`).
* IN-C (`OpnInBS.jcsOpenBndInS`'s `hv`): **`hvIS`** `: (jsoPfI 10 0 (pDS cfg)).Valid` (`InNdSJ`'s counts at S).

Every count is at S's own rule-`lr` OUT-C verifier `voS cfg 0` and its contracts (`rcPcsAtR lrV2`), through the
single-sided field lemmas of `SWNumO`; no v1 record meets a rule-`lr` one in a defeq check.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed fixture `fxCfgS`, both profiles are valid and OUT-C's
part has `860` operations; failure control: the profile with header count `0` is not valid (`RtProf.Valid.hdr`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutPadS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNumO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InNdSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.ProtocolClassify ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV (OutcV OutcPub outcLay outcDraws outcAGroups outcHGroups)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS sqBlks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS (part_sq_le hpsDS sqBlks_le_jBlksLen jcBlkSq_le)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoPfI_valid)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNumO (bpO_draws bpO_geom geomO_eq hOllo_O hOldo_O hOltab_O hOdB_O)

/-! ## 1. OUT-C's part at S in closed form -/

section Num

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **OUT-C's slot phase at S has `290` operations** (S's own verifier; the draws and slots of `outcLay` at `14`). -/
theorem shapeLenO_S : shapeLen (voS cfg 0).bp 0 (voS cfg 0).bp.geom.slots = 290 := by
  rw [shapeLen_eq]
  change shapeLenW (outcDraws (rcVerdict (oPubS cfg) 0)) 0 (outcLay (rcVerdict (oPubS cfg) 0) 14).geomSlots = 290
  rw [rc_outcDraws_verdict, rc_outcLay_verdict, (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).2.2.2]
  simp only [shapeLenW, outcDraws, OutcPub.toLog, hOdB_O cfg, hOllo_O cfg, hOldo_O cfg, hOltab_O cfg]

/-- **OUT-C's slot phase at S has `173` squeezes.** -/
theorem shapeSqO_S : shapeSq (voS cfg 0).bp 0 (voS cfg 0).bp.geom.slots = 173 := by
  rw [shapeSq_eq]
  change shapeSqW (outcDraws (rcVerdict (oPubS cfg) 0)) 0 (outcLay (rcVerdict (oPubS cfg) 0) 14).geomSlots = 173
  rw [rc_outcDraws_verdict, rc_outcLay_verdict, (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).2.2.2]
  simp only [shapeSqW, outcDraws, OutcPub.toLog, hOdB_O cfg, hOllo_O cfg, hOldo_O cfg, hOltab_O cfg]

/-- `A`'s rows at S's OUT-C verifier. -/
theorem layA_S : (voS cfg 0).lay.aRows = 76 := by
  change (outcLay (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) 14).aRows = 76
  exact (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).1

/-- `H`'s rows at S's OUT-C verifier. -/
theorem layH_S : (voS cfg 0).lay.hRows = 38 := by
  change (outcLay (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) 14).hRows = 38
  exact (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).2.1

/-- **`pOS` in normal form** (`OutShS.jsoPOR` at `S = 8`, `nA = 29`, `nH = 10`, the groups `16`, `5`, the contracts'
index squeezes `(256 + 3) / 4 = 64`). -/
theorem pOS_eq : pOS cfg = ⟨14 + shapeLen (voS cfg 0).bp 0 (voS cfg 0).bp.geom.slots,
    2 + shapeSq (voS cfg 0).bp 0 (voS cfg 0).bp.geom.slots, 8, 29 + (voS cfg 0).lay.aRows, 16, 64,
    10 + (voS cfg 0).lay.hRows, 5, 64, 29 + (voS cfg 0).lay.aRows, 0, 64⟩ := rfl

/-- **OUT-C's part at S has `860` operations.** -/
theorem pOS_len : (jIncPart (pOS cfg)).len = 860 := by
  rw [pOS_eq]
  simp only [jIncPart, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA,
    shapeLenO_S, layA_S, layH_S]

/-- **OUT-C's part at S has `708` squeezes.** -/
theorem pOS_sq : (jIncPart (pOS cfg)).sq = 708 := by
  rw [pOS_eq]
  simp only [jIncPart, RtPart.sq, shapeSqO_S, layA_S, layH_S]

/-- **OUT-C's squeeze runs at S are positive and at most `2^61`.** -/
theorem pOS_sqs : ∀ n ∈ (jIncPart (pOS cfg)).sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
  intro n hn
  rw [pOS_eq] at hn
  simp only [jIncPart, RtPart.sqs, shapeSqO_S, layA_S, layH_S, List.mem_append, List.mem_replicate,
    List.mem_cons, List.not_mem_nil, or_false] at hn
  have h61 : (2 : ℕ) ^ 61 = 2305843009213693952 := by norm_num
  rw [h61]
  omega

/-- **S's OUT-C profile header count: `40,990`** (`8 + 2 + 602 + 26 · 1,553`). -/
theorem hlS_eq (sJ : ClsStmt Hdr) : hlS cfg sJ = 40990 := by
  have h := SBHs2.hdrLenS_eq cfg sJ 26
  have hp := SBHs2.pDS_len cfg
  unfold hdrLenS at h
  unfold hlS
  omega

/-- **S's OUT-C profile header squeezes are at most its operations.** -/
theorem hqS_le (sJ : ClsStmt Hdr) : hqS cfg sJ ≤ hlS cfg sJ := by
  have h1 := part_sq_le (jIncPart (pDS cfg)) (hpsDS cfg)
  have h2 := sqBlks_le_jBlksLen (jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH)
    (jBlkLen (jpS cfg sJ) (fun _ => 23) jCntA jCntH) (jcBlkSq_le (jpS cfg sJ) (fun _ => 23) jCntA jCntH) 26
  unfold hlS hqS nBS
  omega

/-- **OUT-C'S PROFILE AT S IS VALID** at every statement (`OpnOutBS.jcsOpenBndOutS`'s `hv`). -/
theorem hvOS (sJ : ClsStmt Hdr) : (jsoPfI (hlS cfg sJ) (hqS cfg sJ) (pOS cfg)).Valid := by
  have hl := hlS_eq cfg sJ
  have hq := hqS_le cfg sJ
  refine jsoPfI_valid _ _ _ (by omega) (pOS_sqs cfg) ?_ ?_
  · rw [pOS_sq]
    exact lt_of_le_of_lt (Nat.add_le_add_right (hl ▸ hq) 708) (by norm_num)
  · rw [pOS_len, hl]
    norm_num

/-- **IN-C'S PROFILE AT S IS VALID** (`OpnInBS.jcsOpenBndInS`'s `hv`). -/
theorem hvIS : (jsoPfI 10 0 (pDS cfg)).Valid := by
  have hs := InNdSJ.jIncSqs_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow
  have hq := InNdSJ.jIncSq_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow
  have hl := SBHs2.pDS_len cfg
  refine jsoPfI_valid 10 0 _ (by norm_num) hs ?_ ?_
  · rw [Nat.zero_add]
    exact hq
  · rw [hl]
    norm_num

end Num

/-! ## 2. Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- No premise. Honest: at the deployed fixture both stage profiles are valid and OUT-C's part has `860` operations;
control: a profile with an empty header is not valid. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (jIncPart (pOS fxCfgS)).len = 860
  honestAccepts _ := (jsoPfI (hlS fxCfgS (⟨(), zeroDig, 0⟩ : ClsStmt Unit)) (hqS fxCfgS (⟨(), zeroDig, 0⟩ : ClsStmt Unit)) (pOS fxCfgS)).Valid
    ∧ (jsoPfI 10 0 (pDS fxCfgS)).Valid ∧ ¬ (jsoPfI 0 0 (pDS fxCfgS)).Valid

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), pOS_len fxCfgS, hvOS fxCfgS _, hvIS fxCfgS, fun h => (Nat.lt_irrefl 0 h.hdr)⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS
