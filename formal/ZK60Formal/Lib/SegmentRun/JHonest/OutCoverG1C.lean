/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `OutCoverG1` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The OUT-C cover's opening, local-invariant and slot-loop branches restated against `HonestDetOkGC.HonestSampleDetOkG3` (copies of `OutCoverB1`; FINDING 7: the stage clause is read only off `outcAlphaBad`)
(`out_openM_A_H_coverG`, `out_localInvG`, `out_loopErr_coverG`).

Copies of `InstalledCover28OutC`'s private lemmas (suffix `B`): the opening branch reads the mask, A and H tables'
honesty and row counts from `HonestSampleDetOkG3`; a `jSlotClaims` refusal at the selected OUT-C slot is closed by
`SlotClaimsHonest.outc_sel_claims_ok` at the definition the installed `define` returned, instead of the removed
`forall df` clause. Unchanged private helpers are reused through `open private`. Non-vacuity: the original cover's
fixture (`InstalledCover28OutC.nonVacuity`); here, the replacement fact's statement at the selected slot.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC
import ZK60Formal.Lib.SegmentRun.JHonest.SlotClaimsHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutCoverG1C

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
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
open ZK60.Lib.SegmentRun.JHonest.CommitTotal
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal
open ZK60.Lib.SegmentRun.JHonest.PackTotal
open ZK60.Lib.SegmentRun.JHonest.FoldTotal
open ZK60.Lib.SegmentRun.JHonest.TowerTotal
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC (outCSiteExtractor)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC (HonestSampleDetOkG3)
open private outSlotCur outCheckATr_of_ok outCheckHTr_of_ok out_checkA_refuses_sites out_checkH_refuses_sites outc_ok_inv out_loopErr_checks out_loopErr_none_cover outV_atLog_define outV_atLog_draws from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem out_openM_A_H_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOkG3 P t0 s)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .outC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (cur1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 8 0
      (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript) st.owner.pairs st.joint.census) = some cur1)
    (hfsLen : (cur1.acc.fs ++ cur1.acc.hostFs).length = (outInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
          (mA shdP_U s.output.m 8) j)
    (hclA : ∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c))
    (hclH : ∀ c ∈ cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).rows (toZClaim c))
    (haLen : cur1.acc.claims.a.length ≤ 12000)
    (hhLen : (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length ≤ 12000)
    (hOutNil : cur1.acc.claims.out = [])
    (gA gH : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceV P).lay.aRows (outInstanceV P).lay.aSiteRows none (outInstanceV P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (outInstanceV P).lay.logN = .ok gA)
    (hglA : gA.length = outcAGroups) (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (2 ^ 12) (outInstanceV P).lay.hRows
      (outInstanceV P).lay.hSiteRows (some (outInstanceV P).lay.hURows) (outInstanceV P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (outInstanceV P).lay.logN = .ok gH)
    (hglH : gH.length = outcHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length)
    (href : OpenMAHRefuses ((cfgAlgs P).outOpen s) ((outInstanceV P).checkOpening P.H)
      ((outInstanceV P).maskVerify P.H) ((outInstanceV P).pcsVerify P.H)
      (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
      (outInstanceV P).lay.nFunctionals true (outInstanceV P).lay.logupSumClaim cur1) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set ops := (cfgAlgs P).outOpen s
  set fs := cur1.acc.fs ++ cur1.acc.hostFs
  have hDm : ops.m head.m fs cur1.tr = .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 :=
    maskFrom_ok P.H P.stageTag 8 s.output.m head.m fs cur1.tr (out_head_m P s _)
  have hmVer : vo.maskVerify P.H head.m fs (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 cur1.tr =
      .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).2 := by
    rw [outV_maskVerify, out_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.output.m 8
      hSOk.hOutMHonest fs hmTrue cur1.tr
  have houtSlot : outSlotCur P s t0 8 = some cur1 := by
    unfold outSlotCur; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have houtCheckA := outCheckATr_of_ok P s t0 st cur1 _ _ htrace houtSlot hDm hmVer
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
      · exact out_checkA_refuses_sites P t0 s cur1 _ gA e haLen haudA hgrpA hglA hsumA houtCheckA hchkA
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_a P s _)
        rw [hDaOk] at hDa; cases hDa
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_a P s _)
        rw [hDaOk] at haOk
        rw [← Except.ok.inj haOk] at haCases
        have haVer : vo.pcsVerify P.H .a head.a cur1.acc.claims.a
            (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).2 := by
          have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
            s.output.a hSOk.hOutAHonest cur1.acc.claims.a hclA afterM
          rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
          have hrows : s.output.a.rows.length = vo.lay.aRows := hSOk.hOutARows
          rw [outV_pcsVerify_a, ← hrows, out_head_a]; exact hpcs
        have houtCheckH := outCheckHTr_of_ok P s t0 st cur1 afterM _ _ htrace houtSlot houtCheckA hDaOk haVer
        rcases haCases with ⟨e, haVErr⟩ | ⟨afterA, haVOk, hHRest⟩
        · rw [haVer] at haVErr; cases haVErr
        · rw [haVer] at haVOk
          have haAEq := (Except.ok.inj haVOk).symm
          rw [← haAEq] at houtCheckH
          set hs := cur1.acc.claims.h ++ [vo.lay.logupSumClaim]
          rcases hHRest with ⟨e, hchkH⟩ | ⟨e, hDh⟩ | ⟨hProof, hhOk, e, hVerH⟩
          · exact out_checkH_refuses_sites P t0 s cur1 _ gH e hhLen haudH hgrpH hglH hsumH houtCheckH hchkH
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_h P s _)
            rw [hDhOk] at hDh; cases hDh
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_h P s _)
            rw [hDhOk] at hhOk
            rw [← Except.ok.inj hhOk] at hVerH
            have hhVer : vo.pcsVerify P.H .h head.h hs
                (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).2 := by
              have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
                (s.output.h head.draws) (hSOk.hOutHHonest head.draws) hs hclH afterA
              rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
              have hrows : (s.output.h head.draws).rows.length = vo.lay.hRows := hSOk.hOutHRows head.draws
              rw [outV_pcsVerify_h, ← hrows, out_head_h]; exact hpcs
            rw [hhVer] at hVerH; cases hVerH

theorem out_localInvG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) :
    ∀ seg pairs claims ending,
      OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
          ((cfgAlgs P).outSlot s) st = .ok (seg, pairs, claims, ending) →
        pairs.next = sites ∧ claims.length = sites ∧ CensusInv claims := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
  have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
  have hInv : CensusInv st.joint.census := hrReady.censusInv
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  intro seg pairs claims ending hOk
  obtain ⟨slots, r1, _, r1', _, hOw, _, _, _, hr1p, hr1c, _, hpairs, hclaims, _⟩ :=
    outc_ok_inv P.H vo ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st seg pairs claims ending hOk
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
    cases hba : outcAlphaBad head.draws
    · rw [hba] at hOw
      rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
      exact hOw
    · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
  obtain ⟨htake, hlen', hinv'⟩ := proveLoop_pair_inv P.H (cfgAlgs P).output.bp
    (fun _ => (cfgAlgs P).output.bp.endpointLogN) jOutcSel
    ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hAg hLen hInv hloopOk
  have hsites : cur0.pairs.next + OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = sites := by
    have : expectedPairs .outC = 53 := rfl
    have : sites = 54 := rfl
    have : OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = 1 := by decide
    have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
    show st.owner.pairs.next + _ = _; omega
  rw [hpairs, hclaims, hr1p, hr1c, htake, hsites]
  exact ⟨rfl, by omega, hinv'⟩

theorem out_loopErr_some_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .outC = some st)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : outSlotCur P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jOutcSel i = some lane)
    (hRt : jStRoute P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) (jOutcSel i) i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        cur.tr = .ok ())
    (hSelDet : ∀ (lane : Lane), jOutcSel i = some lane →
      (∃ tk, cur.pairs.take .outC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
          cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
          r = .ok sel) ∧
        (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')))
    (hChecks : ∀ df, (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws i)).1 = .ok df →
      let vo := outInstanceV P
      let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
      let bga := OutcV.bga head.draws
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      let sd := OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN)
        jOutcSel ((cfgAlgs P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2
        i cur = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set Q := StageV.atLog vo.bp vo.bp.endpointLogN
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgs P).outSlot s i) s.prepared .outC lane i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgs P).outSlot s i) s.prepared .outC lane i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
          (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hJsErr with
          ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨hdfOk, e, hclErr⟩⟩
      · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
      · rcases slotProve_cover_sites P.H Q _ i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sites P i hi
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [outCSiteExtractor]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind, Option.bind_some]
            show (do let c ← outSlotCur P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
              outcNz_lt P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [outCSiteExtractor]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 18 := lt_of_lt_of_le hjLt (slotShape_e_bound_outC P i hi)
          refine ⟨⟨3, by decide⟩, ⟨i * 18 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
          dsimp only [outCSiteExtractor]
          apply extractorFires_unitDeg
          · have hdiv : (i * 18 + j) / 18 = i := by omega
            have hmod : (i * 18 + j) % 18 = j := by omega
            simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_some, hCurSlot]
            change (match vo.bp.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
            rw [outV_atLog_define P] at hdefOk
            rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
          · exact hbad
      · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
          unfold HonestClassify.slotProve at hspOk
          rw [outV_atLog_define P] at hspOk
          rw [outV_atLog_draws P] at hspOk ⊢
          cases h0 : vo.bp.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
              (Tr.challengeFp2Vec P.H cur.tr (vo.bp.draws i)).1 with
          | error _ => rw [h0] at hspOk; cases hspOk
          | ok df0 =>
            rw [h0] at hspOk; dsimp only at hspOk
            split_ifs at hspOk
            all_goals try cases hspOk
            cases h1 : slotDefChecks vo.bp i cur.acc df0 with
              | error _ => rw [h1] at hspOk; cases hspOk
              | ok _ =>
                rw [h1] at hspOk; dsimp only at hspOk
                cases h2 : hostedSum cur.acc.scalars _ df0.hosted with
                | error _ => rw [h2] at hspOk; cases hspOk
                | ok _ =>
                  rw [h2] at hspOk; dsimp only at hspOk
                  cases h3 : tabVals _ _ _ df0.tabs 0 with
                  | error _ => rw [h3] at hspOk; cases hspOk
                  | ok _ =>
                    rw [h3] at hspOk; dsimp only at hspOk
                    rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hspOk)).2).1]
        rw [hdr] at hdefErr
        obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sites P i hi
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [outCSiteExtractor]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind, Option.bind_some]
          show (do let c ← outSlotCur P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
            outcNz_lt P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := SlotClaimsHonest.outc_sel_claims_ok P vo.bp.endpointLogN i lane hsel
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r'.draws df hdfOk Q r'.rho r'.es r'.terms cur.acc.claims
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

theorem out_loopErr_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st)
    (htrace : traceStateAt P s t0 .outC = some st)
    (hSOk : HonestSampleDetOkG3 P t0 s)
    (hgood : outcAlphaBad (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws = false)
    (hloopErr : OwnedSchedule.proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN)
        jOutcSel ((cfgAlgs P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2
        8 0 (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
          st.owner.pairs st.joint.census) = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hOutDet st.transcript st.owner.pairs st.joint.census
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  dsimp only at hDet
  rcases hDet with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', _, _, _, hcs', hsc', _, hadvErr⟩ :=
    proveLoop_first_error P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs' hsc'
  have hCurSlot : outSlotCur P s t0 i = some cur := by
    unfold outSlotCur; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
  have hChecks := out_loopErr_checks P s st i hi cur
    (by simpa [cur0, OwnedSchedule.slotStart] using hcs')
    (by simpa [cur0, OwnedSchedule.slotStart] using hsc')
  cases hsel : jOutcSel i with
  | none =>
    exact out_loopErr_none_cover P t0 s st htrace i hi cur hCurSlot hsel
      (fun df hdf => by have h := hChecks df hdf; rw [hsel] at h; exact h) hadvErr
  | some lane =>
    have hChecks' := hChecks
    dsimp only [vo, head, bga] at hChecks'
    exact out_loopErr_some_coverG P t0 s st htrace i hi cur lane hCurSlot hag' hsel
      hRt hSelDet (fun df hdf => by have h := hChecks' df hdf; rw [hsel] at h; exact h) hadvErr

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      HonestSampleDetOkG3 P t0 s →
        MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) s.output.m 8) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun _ _ _ h => h.hOutMHonest), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.OutCoverG1C
