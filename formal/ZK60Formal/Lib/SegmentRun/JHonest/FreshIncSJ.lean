/-
J8 completeness, the squeeze-freshness premise, part 11 (item 2 (d) of the session-42 plan, at S): **the IN-C stage
premise discharged at S's objects**.

`FreshStartJ.disc_stateAtS` asked the IN-C stage model to be disciplined at EVERY sample. That is stronger than needed
(and false for a malformed sample whose table has more rows than the verifier reads: the prover's dropped opening
would then draw more challenges than the verifier's re-run). The run uses ONE sample, the honest one (`QLTop.sampleD`,
which is `ShieldSample.fromAdmissible`); here the premise is discharged there.

* `incCfgR_facts`: at the rule-lr configuration `shieldConfigR lrV2 P` of ANY instance, the IN-C mask has `4` slots,
  the `A`/`H` tables `41`/`76` rows (`ProtocolClassify.shdP_incLay_nums`), the token endpoint `6` rows with
  `1 + 5 ≤ 6`, and the stage and endpoint dimensions `256` queries;
* `fromAdm_rows`: the honest sample's `A`, `H` and token tables have `41`, `76`, `6` rows
  (`HonestShield.shdP_incTA_rows_len`, `shdP_incTH_rows_len`, `shdP_epTable_rows_length`): the table-row equality the
  PCS forks need HOLDS at S (no finding);
* **`disc_incStageR`**: the IN-C stage at `shieldConfigR lrV2 P` and the honest sample is disciplined from every state;
* **`disc_stateAtS_in`**: the tag-free state of the v2 run at S's objects is disciplined from counter `0`, with the IN-C
  premise DISCHARGED; the block premise `hblk` is now asked only at the honest sample (item 2 (e)).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a prover table of `41` rows keeps its draws within the verifier's;
failure control: one more row would not (the table-row equality is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshIncJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshStartJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshIncSJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Cursor)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample (fromAdmissible)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS disc_n_eq disc_stateAtJTF)
open ZK60.Lib.SegmentRun.JHonest.FreshIncJ (disc_incStageOC)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS jInstallFullSaltedDrawsS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incStageOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS sampleD)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The configuration's and the sample's IN-C facts -/

/-- **The rule-lr configuration's IN-C facts**, at every instance. -/
theorem incCfgR_facts (P : ShieldInstance) :
    (shieldConfigR lrV2 P).input.lay.ns ≤ 4 ∧ (shieldConfigR lrV2 P).input.lay.aRows = 41
      ∧ (shieldConfigR lrV2 P).input.lay.hRows = 76 ∧ (shieldConfigR lrV2 P).input.geo.epRows = 6
      ∧ (shieldConfigR lrV2 P).input.blk.checks = 256 ∧ (shieldConfigR lrV2 P).input.ed.checks = 256
      ∧ (shieldConfigR lrV2 P).input.geo.epDataRows + epMaskRows ≤ (shieldConfigR lrV2 P).input.geo.epRows := by
  obtain ⟨ha, hh, -, -⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  refine ⟨le_of_eq rfl, ha, hh, rfl, rfl, rfl, ?_⟩
  show 1 + 5 ≤ 6
  omega

/-- **The honest sample's IN-C tables have the verifier's row counts.** -/
theorem fromAdm_rows (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws) :
    (fromAdmissible P hR hWeights hIn hOut tok hv d).input.a.rows.length = 41
      ∧ (∀ ch, ((fromAdmissible P hR hWeights hIn hOut tok hv d).input.h ch).rows.length = 76)
      ∧ (fromAdmissible P hR hWeights hIn hOut tok hv d).token.rows.length = 6 :=
  ⟨ZK60.HonestShield.shdP_incTA_rows_len tok d.input.toR13,
    fun ch => ZK60.HonestShield.shdP_incTH_rows_len P.statement P.embeddingDigest tok d.input.toR13 ch,
    ZK60.HonestShield.shdP_epTable_rows_length (Hdr := Unit) P.stageTag tok d.token⟩

/-! ## 2. The IN-C stage at the honest sample -/

section Stage

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **The IN-C stage at the rule-lr configuration and the honest sample is disciplined** from every state. -/
theorem disc_incStageR (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (lvTok : List (Array Dig)) (hl : (shieldConfigR lrV2 P).stageTag.leaf ≠ k)
    (hn : (shieldConfigR lrV2 P).stageTag.node ≠ k) (st : WireRun.RunState Committed) :
    Disc k G (tcS st) 0 (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (incStageOC (lrV2OC (L := L)) shdP_U shdP_hbij (shieldConfigR lrV2 P)
        (fromAdmissible P hR hWeights hIn hOut tok hv d) lvTok 2 256 3 256 st) := by
  obtain ⟨hns, ha, hh, he, hb, hd, hep⟩ := incCfgR_facts P
  obtain ⟨ra, rh, rt⟩ := fromAdm_rows P hR hWeights hIn hOut tok hv d
  exact disc_incStageOC G k h47 shdP_U shdP_hbij _ _ lvTok 2 256 3 256 hl hn hns (ra.trans ha.symm)
    (fun ch => (rh ch).trans hh.symm) (rt.trans he.symm) hb hd (by norm_num) hep st

end Stage

/-! ## 3. The state at S's objects with the IN-C premise discharged -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **The IN-C stage at S's configuration and S's honest sample is disciplined** from every state (statement root `x`,
draws `d`). -/
theorem disc_incStageS (G : QB Lq → Dig) (k : Option Dig) (h47 : 47 ≤ Lq) (x : Dig) (d : ShieldSample.Draws)
    (lvTok : List (Array Dig))
    (hl : (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k)
    (hn : (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k)
    (st : WireRun.RunState Committed) :
    Disc k G (tcS st) 0 (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (incStageOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv d) lvTok 2 256 3 256 st) := by
  have hStmt : (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)).statement = R := cfg.hStmt₀
  exact disc_incStageR G k h47 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)) (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (by rw [hStmt]; exact hv) d lvTok hl hn st

/-- **The tag-free state of the v2 run at S's objects is disciplined from counter `0`**, at every oracle, coins and
cursor, with the IN-C stage premise discharged: it remains to show the block stage model disciplined at the honest
sample (`hblk`), besides the domain pin and the tag keys. -/
theorem disc_stateAtS_in (G : QB Lq → Dig) (k : Option Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (hpl : (shdP_cin Hdr cfg.P₀.stageTag).tag.leaf ≠ k) (hpn : (shdP_cin Hdr cfg.P₀.stageTag).tag.node ≠ k)
    (htl : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k)
    (htn : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k)
    (hwl : ∀ (x : Dig) r, ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags r).leaf ≠ k)
    (hwn : ∀ (x : Dig) r, ((shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags r).node ≠ k)
    (cs : JFullSaltedCoins rJ tJ rB tB)
    (hblk : ∀ (x : Dig) j st, Disc k G (tcS st) 0
      (eC fun r : ZK60.J.Blk.JFrame × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (blockStageOC (lrV2OC (L := Lq)) shdP_U shdP_hbij (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (shieldBad (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr)))
        (sampleD R hR hWeights hIn hOut cfg tok (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr) hv (jInstallFullSaltedDrawsS dBase cs))
        j st))
    (c : Cursor) :
    Disc k G 0 0 (oC (tcS (σ := Owner Committed)))
      (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) := by
  have h47 : 47 ≤ Lq := le_trans (by norm_num) hL20
  unfold stateAtS
  refine disc_bind_free (fun m => logBelow_planeTreeOC _ Lq _ _ G hpl hpn _ _) ?_
  refine disc_bind_free (fun m => logBelow_clsStartOC k m G _ _ _ _ hd) ?_
  refine disc_bind_free (fun m => logBelow_tableTreeOC G _ (htl _) (htn _) _ _) ?_
  refine disc_n_eq G k ?_ (disc_stateAtJTF G k h47 _ (hwl _) (hwn _) _ _ _ _ c (fun st => ?_) (hblk _))
  · exact clsStartOC_counter _ _ _ _ G
  · exact disc_incStageS Lq R hR hWeights hIn hOut cfg tok v hv G k h47 _ _ _ (htl _) (htn _) st

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the prover table's row count; premise: it is the verifier's `41`; conclusion: the prover's
proximity draws plus the index draws stay within the verifier's (`41 + idxSq 256 256`); failure control: one more row
would NOT (the table-row equality is load-bearing). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises r := r = 41
  honestAccepts r := r + ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep.idxSq 256 256
      ≤ 41 + ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep.idxSq 256 256
    ∧ ¬ (r + 1 + ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep.idxSq 256 256
      ≤ 41 + ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep.idxSq 256 256)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(41 : ℕ), rfl, le_refl _, by omega⟩

end ZK60.Lib.SegmentRun.JHonest.FreshIncSJ
