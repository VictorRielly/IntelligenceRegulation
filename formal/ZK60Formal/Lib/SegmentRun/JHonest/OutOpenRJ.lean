/-
Order b4 of the J8 lane record: **the honest OUT-C openings at any leaf rule, and the OUT-C opening cover** (twins
of the OUT-C parts of `InstalledCover28Base` and of `OutCoverG1C.out_openM_A_H_coverG`).

* `outVR_maskVerify`, `outVR_pcsVerify_a`, `outVR_pcsVerify_h`: the rule-`lr` OUT-C record's opening checks are the
  leaf rule's (`maskFieldR lr tag 8`, `pcsAtR lr tag 12 2 256`); `out_head_mR`, `out_head_aR`, `out_head_hR`: the
  corrected producer's OUT-C head roots are the leaf rule's roots of the sample's tables (`rootOfR lr`);
* **`HonestOutDataR lr P s`**: the OUT-C data fields the cover reads (tables, row counts at the rule-`lr` record, mask
  and column honesty), the twin of the OUT-C part of `HonestSampleData.HonestSampleDataJ`; **`honestOutDataR_S`**: it
  HOLDS at S's actual objects (`dInstS`, `dSampleS`, `lrV2`), with no premise beyond the run-shape parameters;
* **`out_openM_A_H_coverR`**: a refusal of the OUT-C `M` / `A` / `H` openings after an accepting slot loop fires a
  site of `OutSitesRJ.outCSiteExtractorR lr` (kind 0 / kind 1 through the record's own `checkOpening` challenge
  checks, a code check), or contradicts the honest openings.

Honest openings are the leaf rule's (`bMaskR lr`, `bOpenR lr`), accepted by the record's own leaf-rule checks
(`OpenRJ.maskFieldR_of_prove`, `OpenRJ.pcsAtR_of_prove`), never through `checkOpening`. Site family, counts and
`kPer` bounds are v1's; the completeness constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule the rule-`lr` OUT-C mask check is the leaf rule's
`maskFieldR` at mask width `8` and the head's mask root is the leaf rule's root of the sample's mask table; failure
control: the OUT-C mask width `8` is not IN-C's `4`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverHelpRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InOpenRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverG1RJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutSwapRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutOpenRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR maskRootOfR maskFromR pcsFromR bMaskR bOpenR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
open ZK60.Lib.SegmentRun.JHonest.OutCoverHelpRJ
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ (maskFromR_fwd pcsFromR_ok14)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. The record's opening checks and the head's roots -/

theorem outVR_maskVerify (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).maskVerify = maskFieldR lr P.stageTag 8 := rfl

theorem outVR_pcsVerify_a (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).pcsVerify P.H .a =
      fun root cl o t => pcsAtR lr P.stageTag 12 2 256 P.H root (outInstanceVR lr P).lay.aRows cl o t := rfl

theorem outVR_pcsVerify_h (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).pcsVerify P.H .h =
      fun root cl o t => pcsAtR lr P.stageTag 12 2 256 P.H root (outInstanceVR lr P).lay.hRows cl o t := rfl

theorem out_head_mR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) tr).m =
      rootOfR lr P.H P.stageTag 12 (mTab 8 (cosetPt (rootFp 12)) s.output.m) := by
  unfold jOutcSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem out_head_aR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) tr).a =
      rootOfR lr P.H P.stageTag 14 s.output.a := by
  unfold jOutcSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem out_head_hR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (tr : Tr) :
    (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) tr).h =
      rootOfR lr P.H P.stageTag 14
        (s.output.h (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) tr).draws) := by
  unfold jOutcSlotHead cfgAlgsRC algorithmsR shieldConfigR; rfl

theorem outOpen_mR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    ((cfgAlgsRC lr P).outOpen s).m = maskFromR lr P.H P.stageTag shdP_U shdP_hbij 8 s.output.m := rfl

theorem outOpen_aR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) :
    ((cfgAlgsRC lr P).outOpen s).a = pcsFromR lr P.H P.stageTag ⟨12, 14, 256⟩ s.output.a := rfl

theorem outOpen_hR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) :
    ((cfgAlgsRC lr P).outOpen s).h ch = pcsFromR lr P.H P.stageTag ⟨12, 14, 256⟩ (s.output.h ch) := rfl

/-! ## 2. The OUT-C data fields at rule `lr` -/

/-- **The OUT-C data fields the cover reads, at rule `lr`** (twin of the OUT-C part of `HonestSampleDataJ`): the
row counts are the rule-`lr` record's. -/
structure HonestOutDataR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) : Prop where
  hOutA : TableOk s.output.a
  hOutH : ∀ ch, TableOk (s.output.h ch)
  hOutARows : s.output.a.rows.length = (outInstanceVR lr P).lay.aRows
  hOutHRows : ∀ ch, (s.output.h ch).rows.length = (outInstanceVR lr P).lay.hRows
  hOutMHonest : MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.output.m 8
  hOutAHonest : ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2) s.output.a
  hOutHHonest : ∀ ch, ColsHonest shdP_U (lagK 12 (by norm_num)) 256 (cosetPt (rootFp 14)) (2 ^ 12 * 2 ^ 2)
    (s.output.h ch)

section S

open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SampleSJ

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **The OUT-C data fields at rule `lrV2` hold at S's honest sample.** -/
theorem honestOutDataR_S (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (G : QB Lq → Dig)
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    HonestOutDataR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
      (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  let P := dInstS Lq hL20 R cfg tok v G cs
  have hStmt : P.statement = R := cfg.hStmt₀
  obtain ⟨-, -, -, hA, hH⟩ := InstalledPremises.fromAdmissible_tables P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨-, -, -, rA, rH⟩ := HonestSampleData.fromAdmissible_rows P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  obtain ⟨-, -, -, -, mO, cA, cH, -⟩ := HonestSampleData.fromAdmissible_honest P (hStmt.symm ▸ hR)
    (hStmt.symm ▸ hWeights) (hStmt.symm ▸ hIn) (hStmt.symm ▸ hOut) tok (hStmt.symm ▸ hv)
    (jInstallFullSaltedDrawsS dBase cs)
  refine ⟨hA, hH, ?_, fun ch => ?_, mO, cA, cH⟩
  · rw [OutSwapRJ.outVR_lay]; exact rA
  · rw [OutSwapRJ.outVR_lay]; exact rH ch

end S

/-! ## 3. The OUT-C opening cover -/

theorem out_openM_A_H_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestOutDataR lr P s)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (cur1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceVR lr P).bp (fun _ => (outInstanceVR lr P).bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).2.2 8 0
      (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript) st.owner.pairs st.joint.census) = some cur1)
    (hfsLen : (cur1.acc.fs ++ cur1.acc.hostFs).length = (outInstanceVR lr P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
          (mA shdP_U s.output.m 8) j)
    (hclA : ∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c))
    (hclH : ∀ c ∈ cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws).rows (toZClaim c))
    (haLen : cur1.acc.claims.a.length ≤ 12000)
    (hhLen : (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length ≤ 12000)
    (hOutNil : cur1.acc.claims.out = [])
    (gA gH : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceVR lr P).lay.aRows (outInstanceVR lr P).lay.aSiteRows none (outInstanceVR lr P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (outInstanceVR lr P).lay.logN = .ok gA)
    (hglA : gA.length = outcAGroups) (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]) (2 ^ 12) (outInstanceVR lr P).lay.hRows
      (outInstanceVR lr P).lay.hSiteRows (some (outInstanceVR lr P).lay.hURows) (outInstanceVR lr P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]) (outInstanceVR lr P).lay.logN = .ok gH)
    (hglH : gH.length = outcHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length)
    (href : OpenMAHRefuses ((cfgAlgsRC lr P).outOpen s) ((outInstanceVR lr P).checkOpening P.H)
      ((outInstanceVR lr P).maskVerify P.H) ((outInstanceVR lr P).pcsVerify P.H)
      (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript)
      (outInstanceVR lr P).lay.nFunctionals true (outInstanceVR lr P).lay.logupSumClaim cur1) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set ops := (cfgAlgsRC lr P).outOpen s
  set fs := cur1.acc.fs ++ cur1.acc.hostFs
  have hDm : ops.m head.m fs cur1.tr = .ok (bMaskR lr P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 :=
    maskFromR_fwd lr P.H P.stageTag 8 s.output.m head.m fs cur1.tr (out_head_mR lr P s _)
  have hmVer : vo.maskVerify P.H head.m fs (bMaskR lr P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 cur1.tr =
      .ok (bMaskR lr P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).2 := by
    rw [outVR_maskVerify, out_head_mR]
    exact OpenRJ.maskFieldR_of_prove lr P.H P.stageTag shdP_U shdP_hbij shdP_hU s.output.m 8
      hSOk.hOutMHonest fs hmTrue cur1.tr
  have houtSlot : outSlotCurR lr P s t0 8 = some cur1 := by
    unfold outSlotCurR; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have houtCheckA := outCheckATr_of_okR lr P s t0 st cur1 _ _ htrace houtSlot hDm hmVer
  rcases href with hne | ⟨e, hmErr⟩ | ⟨m, hmOk, hmCases⟩
  · exact absurd hfsLen hne
  · rw [hDm] at hmErr; cases hmErr
  · rw [hDm] at hmOk
    rw [← Except.ok.inj hmOk] at hmCases
    rcases hmCases with ⟨e, hvErr⟩ | ⟨afterM, hvOk, hRest⟩
    · rw [hmVer] at hvErr; cases hvErr
    · rw [hmVer] at hvOk
      have haMEq := (Except.ok.inj hvOk).symm
      rw [← haMEq] at houtCheckA
      rcases hRest with ⟨_, hBadOut⟩ | ⟨e, hchkA⟩ | ⟨e, hDa⟩ | ⟨a, haOk, haCases⟩
      · exact absurd hOutNil hBadOut
      · exact out_checkA_refuses_sitesR lr P t0 s cur1 _ gA e haLen haudA hgrpA hglA hsumA houtCheckA hchkA
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFromR_ok14 lr P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_aR lr P s _)
        rw [hDaOk] at hDa; cases hDa
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFromR_ok14 lr P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_aR lr P s _)
        rw [hDaOk] at haOk
        rw [← Except.ok.inj haOk] at haCases
        have haVer : vo.pcsVerify P.H .a head.a cur1.acc.claims.a
            (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 afterM =
            .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).2 := by
          have hpcs := OpenRJ.pcsAtR_of_prove lr P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
            s.output.a hSOk.hOutAHonest cur1.acc.claims.a hclA afterM
          rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
          have hrows : s.output.a.rows.length = vo.lay.aRows := hSOk.hOutARows
          rw [outVR_pcsVerify_a, ← hrows, out_head_aR]; exact hpcs
        have houtCheckH := outCheckHTr_of_okR lr P s t0 st cur1 afterM _ _ htrace houtSlot houtCheckA hDaOk haVer
        rcases haCases with ⟨e, haVErr⟩ | ⟨afterA, haVOk, hHRest⟩
        · rw [haVer] at haVErr; cases haVErr
        · rw [haVer] at haVOk
          have haAEq := (Except.ok.inj haVOk).symm
          rw [← haAEq] at houtCheckH
          set hs := cur1.acc.claims.h ++ [vo.lay.logupSumClaim]
          rcases hHRest with ⟨e, hchkH⟩ | ⟨e, hDh⟩ | ⟨hProof, hhOk, e, hVerH⟩
          · exact out_checkH_refuses_sitesR lr P t0 s cur1 _ gH e hhLen haudH hgrpH hglH hsumH houtCheckH hchkH
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFromR_ok14 lr P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_hR lr P s _)
            rw [hDhOk] at hDh; cases hDh
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFromR_ok14 lr P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_hR lr P s _)
            rw [hDhOk] at hhOk
            rw [← Except.ok.inj hhOk] at hVerH
            have hhVer : vo.pcsVerify P.H .h head.h hs
                (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 afterA =
                .ok (bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).2 := by
              have hpcs := OpenRJ.pcsAtR_of_prove lr P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
                (s.output.h head.draws) (hSOk.hOutHHonest head.draws) hs hclH afterA
              rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
              have hrows : (s.output.h head.draws).rows.length = vo.lay.hRows := hSOk.hOutHRows head.draws
              rw [outVR_pcsVerify_h, ← hrows, out_head_hR]; exact hpcs
            rw [hhVer] at hVerH; cases hVerH

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a mask width; premise: it is `8`; conclusion: at every rule, instance, sample and transcript
the rule-`lr` OUT-C mask check is the leaf rule's `maskFieldR` at that width and the head's mask root is the leaf
rule's root of the sample's mask table, and (failure control) the width is not IN-C's `4`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises w := w = 8
  honestAccepts w := w ≠ 4 ∧ ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
      (tr : Tr), (outInstanceVR lr P).maskVerify = maskFieldR lr P.stageTag w ∧
        (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) tr).m =
          rootOfR lr P.H P.stageTag 12 (mTab w (cosetPt (rootFp 12)) s.output.m)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : ℕ), rfl, (by decide : (8 : ℕ) ≠ 4), fun lr P s tr => ⟨outVR_maskVerify lr P, out_head_mR lr P s tr⟩⟩

end ZK60.Lib.SegmentRun.JHonest.OutOpenRJ
