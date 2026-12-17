/-
Order b4 (c) of the J8 lane record, part 1: **the OUT-C cover helpers at any leaf rule.**

Twins (suffix `R`) of the private OUT-C cover helpers of `InstalledCover28OutC` (`outV_*`, `outCSiteExtractor_*`,
`extractorFires_lineBad`, `outCheckATr_of_ok`, `outCheckHTr_of_ok`, `out_checkA_refuses_sites`,
`out_checkH_refuses_sites`, `out_localInv`, `out_alphaBad_cover`), stated at the corrected plan's canonical state
`TraceStateRJ.traceStateAtRC lr`, its algorithms `cfgAlgsRC lr`, its OUT-C record `outInstanceVR lr` and the twin
extractors of `OutSitesRJ`. The record's layout, public data and `checkOpening` are read on the rule-`lr` record
alone (single-sided `rfl`); no defeq check meets v1's record. The kind-0 / kind-1 sites read the stage record's own
`checkOpening` challenge checks (a code check), never an honest opening's acceptance. The leaf-free `outc_ok_inv` is
used as it is.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` OUT-C layout has `logN = 12`
and `aRows = aProx + 2`; failure control: `aRows ≠ aProx`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutSitesRJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutCoverHelpRJ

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private outc_ok_inv from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem outV_logNR (P : NativeWiring.ShieldInstance) : (outInstanceVR lr P).lay.logN = 12 := rfl

theorem outV_aRows_eqR (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).lay.aRows = (outInstanceVR lr P).lay.aProx + 2 := rfl

theorem outV_hRows_eqR (P : NativeWiring.ShieldInstance) :
    (outInstanceVR lr P).lay.hRows = (outInstanceVR lr P).lay.hProx + 2 := rfl

theorem outV_atLog_defineR (P : NativeWiring.ShieldInstance) :
    (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).define = (outInstanceVR lr P).bp.define := rfl

theorem outV_atLog_drawsR (P : NativeWiring.ShieldInstance) :
    (StageV.atLog (outInstanceVR lr P).bp (outInstanceVR lr P).bp.endpointLogN).draws = (outInstanceVR lr P).bp.draws := rfl

theorem outV_checkOpening_aR (P : NativeWiring.ShieldInstance) (cl : List Block.ZClaim) (t : Tr) :
    (outInstanceVR lr P).checkOpening P.H .a cl t =
      checkOpeningExec P.H
        { rows := (outInstanceVR lr P).lay.aRows, siteRows := (outInstanceVR lr P).lay.aSiteRows, sumRows := none,
          prox := (outInstanceVR lr P).lay.aProx, groups := outcAGroups }
        (outInstanceVR lr P).lay.logN cl t := rfl

theorem outV_checkOpening_hR (P : NativeWiring.ShieldInstance) (cl : List Block.ZClaim) (t : Tr) :
    (outInstanceVR lr P).checkOpening P.H .h cl t =
      checkOpeningExec P.H
        { rows := (outInstanceVR lr P).lay.hRows, siteRows := (outInstanceVR lr P).lay.hSiteRows, sumRows := some (outInstanceVR lr P).lay.hURows,
          prox := (outInstanceVR lr P).lay.hProx, groups := outcHGroups }
        (outInstanceVR lr P).lay.logN cl t := rfl

theorem outCSiteExtractor_0_0R (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    outCSiteExtractorR lr P t0 ⟨0, by decide⟩ ⟨0, by decide⟩ =
      lineBadExtractor (fun s => (outCheckATrR lr P s t0).map fun p =>
        (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))) := rfl

theorem outCSiteExtractor_0_1R (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    outCSiteExtractorR lr P t0 ⟨0, by decide⟩ ⟨1, by decide⟩ =
      lineBadExtractor (fun s => (outCheckHTrR lr P s t0).map fun p =>
        (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))) := rfl

theorem extractorFires_lineBadR (P : NativeWiring.ShieldInstance)
    (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2))
    (s : NativeWiring.NativeSample) (tr : Tr) (x : Fp2)
    (hp : pairOf s = some (tr, x))
    (hbad : (challengeFp2Of (P.H (squeezeIn tr))).toK shdP_U ∈ lineBad shdP_U x) :
    extractorFires P (lineBadExtractor pairOf) s :=
  ⟨tr, x, by simp [lineBadExtractor, hp], by simp [lineBadExtractor, hp], hbad⟩

theorem outCheckATr_of_okR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (mProof : Block.MaskOpening) (afterM : Tr)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (houtSlot : outSlotCurR lr P s t0 8 = some cur1)
    (hmOp : ((cfgAlgsRC lr P).outOpen s).m
        (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr = .ok mProof)
    (hmVer : (outInstanceVR lr P).maskVerify P.H
        (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) mProof cur1.tr = .ok afterM) :
    outCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceVR lr P).lay.aProx) := by
  unfold outCheckATrR
  simp only [htrace, houtSlot, Bind.bind, Option.bind]
  rw [hmOp]; dsimp only; rw [hmVer]

theorem outCheckHTr_of_okR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (aProof : Block.OpeningZk) (afterA : Tr)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (houtSlot : outSlotCurR lr P s t0 8 = some cur1)
    (houtCheckA : outCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceVR lr P).lay.aProx))
    (haOp : ((cfgAlgsRC lr P).outOpen s).a
        (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).a
        cur1.acc.claims.a afterM = .ok aProof)
    (haVer : (outInstanceVR lr P).pcsVerify P.H .a
        (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).a
        cur1.acc.claims.a aProof afterM = .ok afterA) :
    outCheckHTrR lr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length, (outInstanceVR lr P).lay.hProx) := by
  unfold outCheckHTrR
  simp only [htrace, houtSlot, houtCheckA, Bind.bind, Option.bind]
  rw [haOp]; dsimp only; rw [haVer]

theorem out_checkA_refuses_sitesR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (gA : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (haLen : cur1.acc.claims.a.length ≤ 12000)
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceVR lr P).lay.aRows (outInstanceVR lr P).lay.aSiteRows none (outInstanceVR lr P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (outInstanceVR lr P).lay.logN = .ok gA)
    (hglA : gA.length = outcAGroups)
    (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (houtCheckA : outCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceVR lr P).lay.aProx))
    (hchkA : (outInstanceVR lr P).checkOpening P.H .a cur1.acc.claims.a afterM = .error e) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  rw [outV_checkOpening_aR] at hchkA
  unfold checkOpeningExec at hchkA
  rw [outV_logNR] at hchkA hgrpA
  simp only [haudA, hgrpA, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglA)] at hchkA
  have hrowA : (outInstanceVR lr P).lay.aProx + 1 < (outInstanceVR lr P).lay.aRows := by
    rw [outV_aRows_eqR]; omega
  rcases openingChallenges_to_sites P.H (gA.map Prod.snd) (outInstanceVR lr P).lay.aRows (outInstanceVR lr P).lay.aProx afterM e hrowA hchkA with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumA] at hj
    have hjB : j < 12000 := lt_of_lt_of_le hj haLen
    refine ⟨⟨1, by decide⟩, ⟨j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM j)
    · dsimp only [outCSiteExtractorR, unitZeroExtractor, outOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_left hjB, houtCheckA]; dsimp only; rw [ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumA] at hz
    refine ⟨⟨1, by decide⟩, ⟨12000, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM (cur1.acc.claims.a.length + (outInstanceVR lr P).lay.aProx))
    · dsimp only [outCSiteExtractorR, unitZeroExtractor, outOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (12000 < 12000)), ite_eq_left rfl, houtCheckA]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumA] at hne hline
    have hline' : Fp2.toK shdP_U (challengeFp2Of (P.H (squeezeIn (drawTrAt P.H afterM
          (cur1.acc.claims.a.length + (outInstanceVR lr P).lay.aProx + 1))))) ∈
        lineBad shdP_U (HonestOpen.drawAt P.H afterM (cur1.acc.claims.a.length + (outInstanceVR lr P).lay.aProx)) := by
      rw [← drawAt_eq_squeeze]; exact hline
    refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    rw [outCSiteExtractor_0_0R]
    exact extractorFires_lineBadR P _ s _ _ (by rw [houtCheckA]; rfl) hline'

theorem out_checkH_refuses_sitesR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterA : Tr) (gH : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (hhLen : (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length ≤ 12000)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]) (2 ^ 12) (outInstanceVR lr P).lay.hRows
      (outInstanceVR lr P).lay.hSiteRows (some (outInstanceVR lr P).lay.hURows) (outInstanceVR lr P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]) (outInstanceVR lr P).lay.logN = .ok gH)
    (hglH : gH.length = outcHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length)
    (houtCheckH : outCheckHTrR lr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]).length, (outInstanceVR lr P).lay.hProx))
    (hchkH : (outInstanceVR lr P).checkOpening P.H .h
        (cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]) afterA = .error e) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  set hs := cur1.acc.claims.h ++ [(outInstanceVR lr P).lay.logupSumClaim]
  rw [outV_checkOpening_hR] at hchkH
  unfold checkOpeningExec at hchkH
  rw [outV_logNR] at hchkH hgrpH
  simp only [haudH, hgrpH, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglH)] at hchkH
  have hrowH : (outInstanceVR lr P).lay.hProx + 1 < (outInstanceVR lr P).lay.hRows := by
    rw [outV_hRows_eqR]; omega
  rcases openingChallenges_to_sites P.H (gH.map Prod.snd) (outInstanceVR lr P).lay.hRows (outInstanceVR lr P).lay.hProx afterA e hrowH hchkH with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumH] at hj
    have hjB : 12001 + j < 24001 := by omega
    refine ⟨⟨1, by decide⟩, ⟨12001 + j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA j)
    · dsimp only [outCSiteExtractorR, unitZeroExtractor, outOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (12001 + j < 12000)),
        ite_eq_right (by omega : ¬ (12001 + j = 12000)),
        ite_eq_left hjB, houtCheckH]
      dsimp only
      have hsub : 12001 + j - 12001 = j := by omega
      rw [hsub, ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumH] at hz
    refine ⟨⟨1, by decide⟩, ⟨24001, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA (hs.length + (outInstanceVR lr P).lay.hProx))
    · dsimp only [outCSiteExtractorR, unitZeroExtractor, outOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (24001 < 12000)),
        ite_eq_right (by omega : ¬ (24001 = 12000)),
        ite_eq_right (by omega : ¬ (24001 < 24001)),
        ite_eq_left rfl, houtCheckH]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumH] at hne hline
    have hline' : Fp2.toK shdP_U (challengeFp2Of (P.H (squeezeIn (drawTrAt P.H afterA
          (hs.length + (outInstanceVR lr P).lay.hProx + 1))))) ∈
        lineBad shdP_U (HonestOpen.drawAt P.H afterA (hs.length + (outInstanceVR lr P).lay.hProx)) := by
      rw [← drawAt_eq_squeeze]; exact hline
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    rw [outCSiteExtractor_0_1R]
    exact extractorFires_lineBadR P _ s _ _ (by rw [houtCheckH]; rfl) hline'

theorem outCSiteExtractor_5R (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin 24) :
    outCSiteExtractorR lr P t0 ⟨5, by decide⟩ ⟨idx.val, by simp [cursorSiteCounts]⟩ =
      { PreCtx := Fp2
        trOf := fun s => (traceStateAtRC lr P s t0 .outC).map fun st => drawTrAt P.H (outHeadBaseTrR lr P s st) 1
        prevOf := fun s => (traceStateAtRC lr P s t0 .outC).map fun st => HonestOpen.drawAt P.H (outHeadBaseTrR lr P s st) 0
        bad := fun gamma => outcAlphaChunkAt gamma idx.val
        boundK := 2 ^ 17
        card_le := fun gamma => outcAlphaChunkAt_card gamma idx.val } := rfl

theorem out_localInvR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .outC st) :
    ∀ seg pairs claims ending,
      OwnedEndpoints.outc P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s)
          ((cfgAlgsRC lr P).outSlot s) st = .ok (seg, pairs, claims, ending) →
        pairs.next = sites ∧ claims.length = sites ∧ CensusInv claims := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
  have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
  have hInv : CensusInv st.joint.census := hrReady.censusInv
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  intro seg pairs claims ending hOk
  obtain ⟨slots, r1, _, r1', _, hOw, _, _, _, hr1p, hr1c, _, hpairs, hclaims, _⟩ :=
    outc_ok_inv P.H vo ((cfgAlgsRC lr P).outRoots s) ((cfgAlgsRC lr P).outOpen s) ((cfgAlgsRC lr P).outSlot s) st seg pairs claims ending hOk
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgsRC lr P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
    cases hba : outcAlphaBad head.draws
    · rw [hba] at hOw
      rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
      exact hOw
    · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
  obtain ⟨htake, hlen', hinv'⟩ := proveLoop_pair_inv P.H (cfgAlgsRC lr P).output.bp
    (fun _ => (cfgAlgsRC lr P).output.bp.endpointLogN) jOutcSel
    ((cfgAlgsRC lr P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hAg hLen hInv hloopOk
  have hsites : cur0.pairs.next + OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = sites := by
    have : expectedPairs .outC = 53 := rfl
    have : sites = 54 := rfl
    have : OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = 1 := by decide
    have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
    show st.owner.pairs.next + _ = _; omega
  rw [hpairs, hclaims, hr1p, hr1c, htake, hsites]
  exact ⟨rfl, by omega, hinv'⟩

theorem out_alphaBad_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .outC = some st)
    (hbad : outcAlphaBad (jOutcSlotHead P.H (outInstanceVR lr P) ((cfgAlgsRC lr P).outRoots s) st.transcript).draws = true) :
    ∃ kind idx, extractorFires P (outCSiteExtractorR lr P t0 kind idx) s := by
  set vo := outInstanceVR lr P
  set head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  have hchCan : (head.draws.getD 1 Fp2.zero).Canon := by
    unfold head jOutcSlotHead; dsimp only
    exact Fp2.canon_getD (chalVec_canon _ _ _) 1
  obtain ⟨idx, hidx⟩ := outcAlphaBad_eq_true_iff_chunk head.draws hchCan hbad
  have hcnt5 : cursorSiteCounts .outC ⟨5, by decide⟩ = 24 := rfl
  refine ⟨⟨5, by decide⟩, ⟨idx.val, by omega⟩, ?_⟩
  rw [outCSiteExtractor_5R]
  refine ⟨drawTrAt P.H (outHeadBaseTrR lr P s st) 1, HonestOpen.drawAt P.H (outHeadBaseTrR lr P s st) 0, ?_, ?_, ?_⟩
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only [outcAlphaChunkAt]
    rw [dif_pos idx.isLt]
    have h0 : head.draws.getD 0 Fp2.zero = HonestOpen.drawAt P.H (outHeadBaseTrR lr P s st) 0 :=
      challengeFp2Vec_getD_eq_squeeze P.H 2 0 (outHeadBaseTrR lr P s st) (by omega)
    have h1 : head.draws.getD 1 Fp2.zero = challengeFp2Of (P.H (squeezeIn (drawTrAt P.H (outHeadBaseTrR lr P s st) 1))) :=
      challengeFp2Vec_getD_eq_squeeze P.H 2 1 (outHeadBaseTrR lr P s st) (by omega)
    rw [← h0, ← h1]; exact hidx


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a leaf rule; premise: it is the v2 rule; conclusion: at every instance the rule's OUT-C
layout has `logN = 12` and two proximity rows above `aProx`, and (failure control) `aRows ≠ aProx`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := LeafRule
  premises r := r = ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2
  honestAccepts r := ∀ P : NativeWiring.ShieldInstance, (outInstanceVR r P).lay.logN = 12 ∧
    (outInstanceVR r P).lay.aRows = (outInstanceVR r P).lay.aProx + 2 ∧
    (outInstanceVR r P).lay.aRows ≠ (outInstanceVR r P).lay.aProx

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2, rfl, fun P =>
    ⟨outV_logNR _ P, outV_aRows_eqR _ P, by rw [outV_aRows_eqR]; omega⟩⟩

end ZK60.Lib.SegmentRun.JHonest.OutCoverHelpRJ
