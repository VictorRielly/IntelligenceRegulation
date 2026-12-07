/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `OutCoverG` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The OUT-C cursor cover restated against `HonestDetOkGC.HonestSampleDetOkG3`, the corrected tower input
`HonestTowerInputK.TowerOkJK` and the tower witness facts `HonestTowerFacts.TowerFactsJ` (`outc_cover_of_detOkG`).

At a reachable OUT-C state whose step refuses, some OUT-C site extractor (`InstalledCover28OutC.outCSiteExtractor`, the
family the sealed bound counts) fires. The proof is `InstalledCover28OutC.outc_cover_of_detOk`'s with the defective
last clause of `hOutDet` (every opening proof, every source) replaced by route (b) facts at the producer's own values:
* the shape check: `OutValidateHonest.outc_validate_ok` (witness tables and public J facts);
* the attachment: `hTowerOk.joint` at the committed source (`outc_source_of_reachableG`: at a reachable state the sealed
  source is `jointCommit` of the sealed filled planes) and at the keyed ending (`outc_local_props`), with the tower
  witness facts, then `OutEncodeHonest.attach_iff_produce`;
* the writer: `OutRetainedHonest.outc_encode_ok_attached`.
FINDING 7: `hOutDet` is read only off `outcAlphaBad`; on it, `out_alphaBad_cover`'s site fires.

Non-vacuity: the original cover's fixture (`InstalledCover28OutC.nonVacuity`); here, the source lemma's own
statement at the start state.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutCoverG1C
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerFacts
import ZK60Formal.Lib.SegmentRun.JHonest.OutRetainedHonest
import ZK60Formal.Lib.SegmentRun.JHonest.OutValidateHonest
import ZK60Formal.Lib.SegmentRun.JHonest.JStagePublicFacts
import ZK60Formal.Lib.SegmentRun.JHonest.RunInvariants

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutCoverGC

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
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (siteExtractorC firesC_of_firesA inColl_cover outColl_cover)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (firesA_of_fires)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts
open ZK60.Lib.SegmentRun.JHonest.OutCoverG1C
open private outc_ok_inv outV_bp_slotsLen out_alphaBad_cover from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC
open private outc_local_props outcVAt_maskVerify_key outcVAt_pcsVerify_key from ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- **The sealed source is the joint commitment of the sealed filled planes** at every reachable state: the start seals
`jointCommit` of `s.prepared.filled s.unusedJoint` (`Bookends.sealJSource_reads_filled`), and every step keeps the
sealed source (`RunInvariants.step_keeps`). -/
theorem outc_source_of_reachableG (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
    {c : Cursor} {st : WireRun.RunState ProverTower.Committed} (h : TraceReachable P s t0 c st) :
    TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
      some st.owner.sourceSeal.source := by
  induction h with
  | @start st0 hst0 =>
    unfold ReleaseRefusal.startOf InstalledProducer.start InstalledProducer.startWithCommit at hst0
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst0
    obtain ⟨sealed, hseal, heq⟩ := hst0
    simp only [Option.some.injEq] at heq
    subst heq
    obtain ⟨hc, -, -⟩ := Bookends.sealJSource_reads_filled _ s.prepared s.unusedJoint sealed hseal
    obtain ⟨src, hsrc, hpair⟩ := Option.map_eq_some_iff.mp hc
    have hs : src = sealed.source := (Prod.mk.inj hpair).1
    subst hs
    exact hsrc
  | step _ _ _ hstep ih =>
    obtain ⟨-, hO⟩ := RunInvariants.step_keeps _ _ _ _ _ _ hstep
    rw [hO]
    exact ih

/-- **The OUT-C ending is keyed**: the transcript `outc` returns has the entered state's key, which is the run's. -/
theorem outc_ending_keyedG (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (hr : RunReady P s t0 .outC st)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOutOk : OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
        ((cfgAlgs P).outSlot s) st = .ok (seg, pairs, claims, ending)) :
    ending.key.isSome = true := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  have hAg0 : st.owner.pairs.agrees st.owner.sourceSeal.prepared := by
    rw [hrReady.prepared]; exact hrReady.pairsAgrees
  have hp := outc_local_props P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
    ((cfgAlgs P).outSlot s)
    (fun r fs m t t' h => outcVAt_maskVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ _ r fs m t t' h)
    (fun cm r cl o t t' h => outcVAt_pcsVerify_key P.H P.stageTag _ _ _ _ _ _ _ _ _ cm r cl o t t' h)
    st seg pairs claims ending hAg0 hrReady.censusLen hrReady.censusInv hOutOk
  rw [hp.2.2.2.2]
  exact hrReady.keySome

/-- Old-family firings at this stage are firings of `CollFireJ.siteExtractorC`. -/
theorem outFiresC (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .outC kind idx) s := by
  obtain ⟨kind, idx, hf⟩ := h
  exact ⟨kind, idx, firesC_of_firesA P t0 .outC kind idx s (firesA_of_fires P t0 .outC kind idx s hf)⟩

theorem out_ownedOk_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st)
    (htrace : traceStateAt P s t0 .outC = some st)
    (hSOk : HonestSampleDetOkG3 P t0 s)
    (hgood : outcAlphaBad (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws = false)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedOutcSlots P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outSlot s)
        st.owner.sourceSeal.prepared st.owner.pairs st.joint.census st.transcript = .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jOutcSlots P.H (outInstanceV P)
          ((jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceV P).frame P.H st.transcript) = .error e) ∨
      ∃ native,
        jOutcSlots P.H (outInstanceV P)
          ((jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceV P).frame P.H st.transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native.2 = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native.2 = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgs P).outOpen s) ((outInstanceV P).checkOpening P.H)
              ((outInstanceV P).maskVerify P.H) ((outInstanceV P).pcsVerify P.H)
              (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
              (outInstanceV P).lay.nFunctionals true (outInstanceV P).lay.logupSumClaim r1') ∨
            r1'.acc.claims.inp.isEmpty = false))) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .outC kind idx) s := by
        have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
        have hkeySt : st.transcript.key = t0.key := hrReady.keyed
        have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
        have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
        have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
        have hInv : CensusInv st.joint.census := hrReady.censusInv
        have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
        set vo := outInstanceV P
        set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
        set bga := OutcV.bga head.draws
        set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
        have hDet := hSOk.hOutDet st.transcript st.owner.pairs st.joint.census
          hkeySt hAg hExp hLen hInv hgood
        dsimp only at hDet
        rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
        have hbadFalse : outcAlphaBad head.draws = false := by
          unfold OwnedSchedule.ownedOutcSlots at hOwnedOk; dsimp only at hOwnedOk
          cases hba : outcAlphaBad head.draws
          · rfl
          · rw [hba] at hOwnedOk; simp only [↓reduceIte] at hOwnedOk; cases hOwnedOk
        have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
          unfold OwnedSchedule.ownedOutcSlots at hOwnedOk; dsimp only at hOwnedOk
          rw [hbadFalse] at hOwnedOk
          simp only [Bool.false_eq_true, ↓reduceIte, hSrcEq] at hOwnedOk
          exact hOwnedOk
        have hcur1 : proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 (OwnedSchedule.slotStart head st.owner.pairs st.joint.census) = some r1 :=
          proveSlotCursor_complete_eq P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hloopOk
        obtain ⟨hfsLen, hmTrue, hclA, hclH, haLen, hhLen, hInpNil, hOutNil,
            ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩⟩ := hPostDet slots r1 hloopOk
        rcases hglA with hglA | hcollA
        swap
        · exact outColl_cover P t0 s st htrace r1 hcur1 (Or.inl hcollA)
        rcases hglH with hglH | hcollH
        swap
        · exact outColl_cover P t0 s st htrace r1 hcur1 (Or.inr hcollH)
        refine outFiresC P t0 s ?_
        have hjOutOk : jOutcSlots P.H vo (head.slotCore slots) (vo.frame P.H st.transcript) =
            .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr) := by
          have hrb := OwnedSchedule.proveLoop_readback P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
            ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
            (fun i hi => hdDeg i (by rw [outV_bp_slotsLen P] at hi; exact hi)) 8 0 cur0 slots r1
            (by rw [outV_bp_slotsLen P]) hLoopArith hloopOk
          dsimp only [cur0, OwnedSchedule.slotStart] at hrb
          change (match jStSlotsLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
              bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] head.beforeSlots with
            | .ok out => Except.ok (head.draws, out)
            | .error e => Except.error e) = .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr)
          rw [hrb]
        have hReadOk : OwnedEndpoints.readSlots r1 (r1.recs, r1.acc, r1.emitted, r1.tr) = .ok r1 := by
          simp [OwnedEndpoints.readSlots]
        rcases hSlotsErr with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
        · rw [hjOutOk] at hjErr; cases hjErr
        · rw [hjOutOk] at hjEq
          have hnEq := Except.ok.inj hjEq
          rw [← hnEq] at hNatRest
          rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨r1', hRdEq, hrefMAH | hBadInp⟩
          · rw [hReadOk] at hRdErr; cases hRdErr
          · rw [hReadOk] at hRdEq
            have hr1Eq := Except.ok.inj hRdEq
            rw [← hr1Eq] at hrefMAH
            exact out_openM_A_H_coverG P t0 s hSOk st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen hOutNil
              gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
          · rw [hReadOk] at hRdEq
            have hr1Eq := Except.ok.inj hRdEq
            rw [← hr1Eq] at hBadInp
            rw [hInpNil] at hBadInp; cases hBadInp

/-- **The OUT-C writer accepts what `outc` returned** (route (b) for `hOutDet`'s last clause): shape check, attachment
at the committed source and the keyed ending, and writer, at the producer's own values. -/
theorem out_outOk_extractG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) (hSOk : HonestSampleDetOkG3 P t0 s)
    (hTowerOk : TowerOkJK P t0 s) (hFacts : TowerFactsJ P t0 s)
    (hSrc : TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
      some st.owner.sourceSeal.source)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOutOk : OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
        ((cfgAlgs P).outSlot s) st = .ok (seg, pairs, claims, ending)) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN
        (outInstanceV P).blk) seg = .ok () ∧
      ∃ proof afterTower bytes,
        InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s
            st.owner.sourceSeal.source (List.map WideExec.projectSite claims) ending =
          some (proof, afterTower) ∧
        OutWire.encodeInstalledJOut (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN
            (outInstanceV P).blk) OutWire.shield3bOutJointGeo
            (RetainedFrontier.packOut P.H P.stageTag
              (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk))
            seg proof st.binding (posTag P.H st.transcript) (posTag P.H afterTower) = .ok bytes := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  obtain ⟨hblk, hlogN⟩ := JStagePublicFacts.outV_facts P
  have hVal := OutValidateHonest.outc_validate_ok P.H P.stageTag shdP_U shdP_hbij (outInstanceV P) s.output
    ((cfgAlgs P).outSlot s) st seg pairs claims ending hSOk.hOutA hSOk.hOutH hSOk.hOutARows hSOk.hOutHRows
    hblk hlogN hOutOk
  have hKey := outc_ending_keyedG P t0 s st hr seg pairs claims ending hOutOk
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  obtain ⟨slots, r1, _, r1', opened, hOw, _, _, _, _, hr1c, hSegEq, _, hCl, hEndEq⟩ :=
    outc_ok_inv P.H vo ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st
      seg pairs claims ending hOutOk
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
    cases hba : outcAlphaBad head.draws
    · rw [hba] at hOw
      rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
      exact hOw
    · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
  have hClEq : claims = r1.census := by rw [hCl, hr1c]
  have hJ := hTowerOk.joint st.transcript st.owner.pairs st.joint.census hrReady.keyed hrReady.pairsAgrees
    hrReady.pairsCount hrReady.censusLen hrReady.censusInv
  have hF := hFacts.jointClaims st.transcript st.owner.pairs st.joint.census hrReady.keyed hrReady.pairsAgrees
    hrReady.pairsCount hrReady.censusLen hrReady.censusInv
  dsimp only at hJ hF
  obtain ⟨hWF, hTrue⟩ := hF slots r1 hloopOk st.owner.sourceSeal.source hSrc
  obtain ⟨⟨proof, afterTower⟩, hP⟩ :=
    hJ slots r1 hloopOk st.owner.sourceSeal.source hSrc hWF hTrue hFacts.jointCoins ending hKey
  rw [← hClEq] at hP
  have hAtt := (OutEncodeHonest.attach_iff_produce (NativeWiring.shieldConfig P) shdP_U shdP_hbij s
    st.owner.sourceSeal.source _ ending (proof, afterTower)).mpr hP
  obtain ⟨bytes, hEnc⟩ := OutRetainedHonest.outc_encode_ok_attached P.H P.stageTag shdP_U shdP_hbij vo s.output
    ((cfgAlgs P).outSlot s) st seg pairs claims ending P.towerTags P.jointKey 21 st.owner.sourceSeal.source
    _ s.joint.switch proof afterTower st.binding (posTag P.H st.transcript) (posTag P.H afterTower)
    hSOk.hOutA hSOk.hOutH hSOk.hOutARows hSOk.hOutHRows hblk hlogN (JStagePublicFacts.outV_bounds P) hP hOutOk
  exact ⟨hVal, proof, afterTower, bytes, hAtt, hEnc⟩

theorem outc_cover_of_detOkG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) (htr : TraceReachable P s t0 .outC st)
    (_hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s)
    (hTowerOk : TowerOkJK P t0 s) (hFacts : TowerFactsJ P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step .outC s st = .error ()) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .outC kind idx) s := by
  have htrace : traceStateAt P s t0 .outC = some st := traceStateAt_of_traceReachable (by simp) htr
  change Except.mapError (fun _ => ()) (Except.map (fun out => (out.state, out.frame))
      (Bookends.emitJOut P.H P.stageTag (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
        OutWire.shield3bOutJointGeo WideExec.projectWide
        (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s)
        (OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
          ((cfgAlgs P).outSlot s)) st)) = .error () at hstep
  cases hemit : Bookends.emitJOut P.H P.stageTag
      (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s)
      (OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
        ((cfgAlgs P).outSlot s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
    rcases emitJOut_refuses_of_ready P.H P.stageTag
        (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
        (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s) _
        s.prepared s.unusedJoint t0 st hr (out_localInvG P t0 s st hr) eEmit hemit with
        ⟨e1, hOutErr⟩ | ⟨seg, pairs, claims, ending, hOutOk, hWireRest⟩
    · rcases InstalledCover28.ownedEndpoints_outc_refuses P.H (outInstanceV P) ((cfgAlgs P).outRoots s)
          ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st e1 hOutErr with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact outFiresC P t0 s (out_alphaBad_cover P t0 s st htrace hbad)
      · have hns : (outInstanceV P).lay.ns = 8 := rfl
        rw [hSrcEq, hns] at hloopErr
        cases hgb : outcAlphaBad (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws with
        | true => exact outFiresC P t0 s (out_alphaBad_cover P t0 s st htrace hgb)
        | false =>
          exact outFiresC P t0 s (out_loopErr_coverG P t0 s st hr htrace hSOk hgb hloopErr)
      · cases hgb : outcAlphaBad (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws with
        | true => exact outFiresC P t0 s (out_alphaBad_cover P t0 s st htrace hgb)
        | false =>
          exact out_ownedOk_coverG P t0 s st hr htrace hSOk hgb slots r1 hOwnedOk hSlotsErr
    · obtain ⟨hVal, proof, afterTower, bytes, hAttOk, hEncOk⟩ :=
        out_outOk_extractG P t0 s st hr hSOk hTowerOk hFacts (outc_source_of_reachableG P s t0 htr)
          seg pairs claims ending hOutOk
      rcases hWireRest with ⟨e2, hValErr⟩ | hAttNone | ⟨proof', afterTower', hAttOk', hEncErr⟩
      · rw [hVal] at hValErr; cases hValErr
      · rw [hAttOk] at hAttNone; cases hAttNone
      · rw [hAttOk] at hAttOk'
        have hpa := Option.some.inj hAttOk'
        have hp' := congrArg Prod.fst hpa
        have ha' := congrArg Prod.snd hpa
        subst hp'; subst ha'
        rw [hEncOk] at hEncErr; cases hEncErr

/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the OUT-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (t0 : Tr)
      (st0 : WireRun.RunState ProverTower.Committed), ReleaseRefusal.startOf P s t0 = some st0 →
      TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
        some st0.owner.sourceSeal.source) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun P s t0 _ h => outc_source_of_reachableG P s t0 (TraceReachable.start h)), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.OutCoverGC
