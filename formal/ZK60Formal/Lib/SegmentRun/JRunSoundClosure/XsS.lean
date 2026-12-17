/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane: **S's hashing steps by queries `XsS`** (the
census replay's components `Xs`, `SBC0`'s named inputs) and the three replay facts of `CenOpAS.J7CenOpS` at the final
instance's replay `PreOC := SBX.PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS ..) (BpS ..))`.

* `PbS` (S's block parameters, statement-free: `jPkR lrV2` at the configuration's instance, `SBPar.jpS_P`);
  **`XsS Lq cfg s`** (`XsG.XJ` at `cfg.pubAt s`, `lrV2OC`, the stage tag, PCS parameters `2, 256, 3, 256`);
* **`hXS_runs`** (`SBC0.hPreMC`'s `hX`): `XsS s` runs as S's records `iRL lrV2 (cfg.pubAt s) (icsDS ..)`, `iB`, `iI`,
  `iBTL lrV2`, `iJTL lrV2` at every oracle; the block mask through `SBPar.jPkR_hPm`, every other instance fact `rfl`;
* **`csS cfg`** (one statement-free cost record: `XsG.cJ` at `viDS cfg`, `voS cfg 0`, `PbS cfg`, the IN-C decoder's
  `14,080`) with **`hbS`** (`SBC0.hPreC`'s `hb`, at every statement: the OUT-C costs do not read the verdict,
  `gO_v`, `outcVB_v`) and **`hInS`** (`hIn`);
* **`kcTailS_le`**: `kcTailB (csS cfg) ≤ 1,217,439` (`QLTopB.acceptB_shield` and `acceptB_const_eq`: the tail is part
  of the run verifier's budget at S's instance); **`fitS`**: `14,695 + kcTailB ≤ 2^25` (`qPre ≤ 1,232,134`);
* **`hPreS`**, **`hqPreS`**, **`hPreMS`**: `J7CenOpS.hPre`, `hqPre`, `hPreM` at the final instance's replay (the last
  needs only the public domain pin `hdom`).

No premise carries a conclusion; the constant does not move (`qPre` enters `J7CenOpS.bound` only through `hqPre`).
Every object is S's (`cfg.pubAt s`, `viDS`, `pDS`, `icsDS`, `voS`, `jPkR lrV2`, `lrV2OC`); no v1 record meets a
rule-`lr` one in a defeq check.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the deployed fixture `fxCfgS` the fit holds; failure control: at slot
cost `2^25` it fails (`SBC0.fx_fit_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.XsG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBC0
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNumO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.XsS

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.B6b.TowerExec (LaterP LaterTail decodeJoint)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt Costs BoundedBy blockB acceptB accTailB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC (nSlotsG vCosts)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStageB (outcVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLStageB (stSlotsB_congr)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS RpS BpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcSB (kcTailB fxCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBC0 (qPreC hPreC hqPreC hPreMC fx_fit_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsG (XJ XJ_runs XJ_bounded cJ)

/-! ## 1. S's components and `hX` -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's block parameters**, statement-free (`SBPar.jpS_P`). -/
noncomputable def PbS : ℕ → BlockParams :=
  fun k => jPkR lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k

/-- **S'S HASHING STEPS BY QUERIES at statement `s`.** -/
noncomputable def XsS (s : ClsStmt Hdr) : StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig :=
  XJ (lrV2OC (L := Lq)) (cfg.pubAt s) (PbS cfg) cfg.P₀.stageTag 2 256 3 256 cfg.P₀.stageTag 2 256 cfg.P₀.stageTag

/-- **`hX` AT S** (`SBC0.hPreMC`'s named input): `XsS s` runs as S's records at every oracle. -/
theorem hXS_runs : ∀ s G, RunsAt G (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G)
    (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
    (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
    (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) (XsS Lq cfg s) :=
  fun s G => XJ_runs (lrV2OC (L := Lq)) G (cfg.pubAt s) (icsDS hL20 cfg s) (PbS cfg) cfg.P₀.stageTag 2 256 3 256
    cfg.P₀.stageTag 2 256 cfg.P₀.stageTag (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) rfl (fun _ _ _ _ _ _ => rfl)
    (fun k => SBPar.jPkR_hPm lrV2 _ _ _ _ _ k)

end AtS

/-! ## 2. One statement-free cost record -/

section Costs

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- OUT-C's stage geometry at S does not read the verdict. -/
theorem gO_v (v : ℕ) :
    OutWire.jOutStageGeom (voS cfg v).pub (voS cfg v).geo.bLogN (voS cfg v).blk
      = OutWire.jOutStageGeom (voS cfg 0).pub (voS cfg 0).geo.bLogN (voS cfg 0).blk := by
  rw [SWNumO.voS_pub, SWNumO.voS_pub, SWNumO.voS_geo, SWNumO.voS_geo, SWNumO.voS_blk, SWNumO.voS_blk]
  unfold OutWire.jOutStageGeom
  rw [rc_outcLay_verdict, rc_outcLay_verdict]

/-- OUT-C's budget at S does not read the verdict. -/
theorem outcVB_v (bd : ℕ) (v n a b : ℕ) : outcVB bd (voS cfg v) n a b = outcVB bd (voS cfg 0) n a b := by
  have hlay : (voS cfg v).lay = (voS cfg 0).lay := rfl
  have hd : (voS cfg v).bp.draws = (voS cfg 0).bp.draws := by
    rw [SWNumO.bpO_draws, SWNumO.bpO_draws, SWNumO.voS_pub, SWNumO.voS_pub, rc_outcDraws_verdict,
      rc_outcDraws_verdict]
  have hg : (voS cfg v).bp.geom = (voS cfg 0).bp.geom := by
    rw [SWNumO.bpO_geom, SWNumO.bpO_geom, SWNumO.geomO_eq, SWNumO.geomO_eq, SWNumO.voS_pub, SWNumO.voS_pub,
      SWNumO.voS_geo, SWNumO.voS_geo, SWNumO.voS_blk, SWNumO.voS_blk, rc_outcLay_verdict, rc_outcLay_verdict]
  have he : (voS cfg v).bp.endpointLogN = (voS cfg 0).bp.endpointLogN := by
    show (voS cfg v).geo.bLogN = (voS cfg 0).geo.bLogN
    rw [SWNumO.hGb_O, SWNumO.hGb_O]
  have hga : ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoA (voS cfg v)
      = ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoA (voS cfg 0) := by
    unfold ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoA; rw [hlay]
  have hgh : ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoH (voS cfg v)
      = ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoH (voS cfg 0) := by
    unfold ZK60.Lib.SegmentRun.JPrivacy.QLVStage.ogeoH; rw [hlay]
  unfold outcVB
  rw [he, stSlotsB_congr (voS cfg v).bp (voS cfg 0).bp _ hd hg, hga, hgh, hlay]

/-- **`cJ` at S's OUT-C verifier does not read the verdict.** -/
theorem cJ_voS {Vi : IncV} {p : RtPart} (bd : ℕ) (Vin : IncV) (Pb : ℕ → BlockParams) (bk : Dig) (nl : ℕ) (jk : Dig)
    (dB ilr iq ielr ieq olr oq v : ℕ) :
    cJ (PB := PB) (Vi := Vi) (p := p) bd Vin (voS cfg v) Pb bk nl jk dB ilr iq ielr ieq olr oq
      = cJ (PB := PB) (Vi := Vi) (p := p) bd Vin (voS cfg 0) Pb bk nl jk dB ilr iq ielr ieq olr oq := by
  unfold cJ
  rw [gO_v cfg v, outcVB_v cfg bd v]

/-- **S's cost record** (statement-free: the input `viDS`, OUT-C at verdict `0`, `PbS`, the tower keys and NTT log of
the configuration's instance, the IN-C decoder's `14,080`). -/
noncomputable def csS : Costs (SigJ PB (viDS cfg) (pDS cfg)) :=
  cJ 1 (viDS cfg) (voS cfg 0) (PbS cfg) (cfg.pubAt cfg.refusedStmt).blockKey (cfg.pubAt cfg.refusedStmt).nttLog
    (cfg.pubAt cfg.refusedStmt).jointKey 14080 2 256 3 256 2 256

/-- The cost record at the instance of statement `s` is `csS`. -/
theorem csS_eq (s : ClsStmt Hdr) :
    cJ (PB := PB) (Vi := viDS cfg) (p := pDS cfg) 1 (cfg.pubAt s).input (cfg.pubAt s).output (PbS cfg)
      (cfg.pubAt s).blockKey (cfg.pubAt s).nttLog (cfg.pubAt s).jointKey 14080 2 256 3 256 2 256 = csS cfg := by
  have hi : (cfg.pubAt s).input = viDS cfg := rfl
  have ho : (cfg.pubAt s).output = voS cfg s.verdict := rfl
  have hk : (cfg.pubAt s).blockKey = (cfg.pubAt cfg.refusedStmt).blockKey := rfl
  have hn : (cfg.pubAt s).nttLog = (cfg.pubAt cfg.refusedStmt).nttLog := rfl
  have hj : (cfg.pubAt s).jointKey = (cfg.pubAt cfg.refusedStmt).jointKey := rfl
  rw [hi, ho, hk, hn, hj]
  exact cJ_voS cfg 1 _ _ _ _ _ 14080 2 256 3 256 2 256 s.verdict

/-- **`hIn` AT S**: every shaped IN-C segment meets `csS`'s IN-C shape (`True`). -/
theorem hInS : ∀ d : JInSeg (viDS cfg) (pDS cfg), (csS cfg).PIn d := fun _ => trivial

variable (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)

/-- **`hb` AT S** (`SBC0.hPreC`'s named input): at every statement the components keep `csS`. -/
theorem hbS : ∀ s, BoundedBy (RpS Lq hL20 cfg s) (BpS Lq cfg s) (XsS Lq cfg s) (csS cfg) := by
  intro s
  have h := XJ_bounded (lrV2OC (L := Lq)) (fun _ => zeroDig) (cfg.pubAt s) (icsDS hL20 cfg s) (PbS cfg)
    cfg.P₀.stageTag 2 256 3 256 cfg.P₀.stageTag 2 256 cfg.P₀.stageTag 14080
    (fun b d x => decOS_bounded Lq cfg s b d x) rfl (fun _ => rfl)
  rw [show (lrV2OC (L := Lq)).bd = 1 from rfl, csS_eq cfg s] at h
  exact h

end Costs

/-! ## 3. The fit and the replay facts -/

section Fit

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **THE CONTINUATION'S TAIL BUDGET AT S IS AT MOST `1,217,439`** (the run verifier's budget at S's instance). -/
theorem kcTailS_le : kcTailB (csS cfg) ≤ 1217439 := by
  have hA : acceptB (vCosts 1 (cfg.pubAt cfg.refusedStmt) (PbS cfg) 2 256 3 256 2 256) = 1217439 :=
    (ZK60.Lib.SegmentRun.JPrivacy.QLTopB.acceptB_shield (PB := PB)
      { cfg.P₀ with verdict := cfg.refusedStmt.verdict, tokenRoot := cfg.refusedStmt.inRoot } cfg.R₀).trans
      ZK60.Lib.SegmentRun.JPrivacy.QLTopB.acceptB_const_eq
  set vC := vCosts 1 (cfg.pubAt cfg.refusedStmt) (PbS cfg) 2 256 3 256 2 256 with hvC
  have hi : (cfg.pubAt cfg.refusedStmt).input = viDS cfg := rfl
  have hv : (cfg.pubAt cfg.refusedStmt).output = voS cfg cfg.refusedStmt.verdict := rfl
  have hblk : ∀ k, blockB (csS cfg) k = blockB vC k := by
    intro k
    simp only [blockB, csS, cJ, hvC, vCosts]
  have hsum : ((List.range blocks).map (blockB (csS cfg))).sum = ((List.range blocks).map (blockB vC)).sum :=
    congrArg List.sum (List.map_congr_left fun k _ => hblk k)
  have hin : (csS cfg).inC = vC.inC := by
    simp only [csS, cJ, hvC, vCosts, hi]
  have hdo : (csS cfg).decOut = vC.decOut := by
    simp only [csS, cJ, hvC, vCosts, hv]
    rw [gO_v cfg cfg.refusedStmt.verdict]
  have hoc : (csS cfg).outC = vC.outC := by
    simp only [csS, cJ, hvC, vCosts, hv]
    rw [gO_v cfg cfg.refusedStmt.verdict, outcVB_v cfg 1 cfg.refusedStmt.verdict]
  have hbr : (csS cfg).bindRoot = vC.bindRoot := by simp only [csS, cJ, hvC, vCosts]
  have hpo : (csS cfg).pos = vC.pos := by simp only [csS, cJ, hvC, vCosts]
  unfold kcTailB
  unfold acceptB accTailB at hA
  rw [hsum, hin, hdo, hoc, hbr, hpo]
  omega

/-- **THE REPLAY COUNT'S FIT AT S** (`SBC0.hqPreC`'s `hfit`): `qPre ≤ 14,695 + 1,217,439 = 1,232,134 ≤ 2^25`. -/
theorem fitS : 14695 + (kcTailB (csS cfg) + 0) ≤ 2 ^ 25 := by
  have h := kcTailS_le cfg
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  rw [h25]
  omega

/-- The replay count at S is at most `1,232,134`. -/
theorem qPreCS_le : qPreC cfg (csS cfg) ≤ 1232134 := by
  have h := kcTailS_le cfg
  unfold qPreC
  omega

variable (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)

/-- **`J7CenOpS.hPre` AT THE FINAL INSTANCE'S REPLAY.** -/
theorem hPreS : ∀ o : ClsStmt Hdr × List (List UInt8),
    (PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) o).Bounded (qPreC cfg (csS cfg)) :=
  hPreC Lq hL20 cfg (XsS Lq cfg) (csS cfg) (hbS cfg Lq hL20) (hInS cfg)

/-- **`J7CenOpS.hqPre` AT THE FINAL INSTANCE'S REPLAY.** -/
theorem hqPreS : qPreC cfg (csS cfg) ≤ 2 ^ 25 := hqPreC cfg (csS cfg) (fitS cfg)

/-- **`J7CenOpS.hPreM` AT THE FINAL INSTANCE'S REPLAY** (only the public domain pin `hdom`). -/
theorem hPreMS (hdom : cfg.domain = jRunDomainBytes) (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) :
    ∀ s G
      (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
        (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
        (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOCS Lq cfg (kcS Lq cfg (XsS Lq cfg) (RpS Lq hL20 cfg) (BpS Lq cfg)) (s, (advF A).run G)).run G
        = some (T.tr2, T.root, T.wc, fr) :=
  hPreMC Lq hL20 cfg (XsS Lq cfg) hdom (hXS_runs Lq hL20 cfg) A

end Fit

/-! ## Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises: the public `hOut` at S's deployed fixture. Honest: the fit holds at the fixture's cost record; control:
at slot cost `2^25` the fit fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := fxCfgS.P₀.statement.out.Valid
  honestAccepts _ := 14695 + (kcTailB (csS fxCfgS) + 0) ≤ 2 ^ 25 ∧ kcTailB (csS fxCfgS) ≤ 1217439
    ∧ ¬ (14695 + (kcTailB (fxCs (2 ^ 25)) + 0) ≤ 2 ^ 25)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jZeroRun_outValid, fitS fxCfgS, kcTailS_le fxCfgS, fx_fit_fail⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.XsS
