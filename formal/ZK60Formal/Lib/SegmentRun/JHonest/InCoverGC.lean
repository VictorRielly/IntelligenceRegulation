/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `InCoverG` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The IN-C cursor cover restated against `HonestDetOkGC.HonestSampleDetOkG3` (`inc_cover_of_detOkG`).

At a reachable IN-C state whose step refuses, some IN-C site extractor (`InstalledCover28InC.inCSiteExtractor`, the
same extractor family the sealed bound counts) fires. The proof is `InstalledCover28InC.inc_cover_of_detOk`'s with the
two defective clauses replaced by route (b) facts at the producer's own values:
* `jSlotClaims` refusal at a selected slot: impossible at the definition the installed `define` returned
  (`SlotClaimsHonest.inc_sel_claims_ok`, premise `hEmbFold` of `ShieldInstanceOk`);
* writer refusal after `inc` returned: impossible (`in_encode_contradictG`).
FINDING 7: the stage clause is read only off `incAlphaBad`; on it, `in_alphaBad_cover`'s site fires.
Copied proofs carry the suffix `G`. Non-vacuity: the original cover's fixture (`InstalledCover28InC.nonVacuity`);
here, the writer lemma's premises are met by public facts at every instance (`JStagePublicFacts`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverG1C
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverB
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverBR
import ZK60Formal.Lib.SegmentRun.JHonest.SlotClaimsHonest
import ZK60Formal.Lib.SegmentRun.JHonest.JStagePublicFacts
import ZK60Formal.Lib.SegmentRun.JHonest.OutRetainedHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCoverGC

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

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC (inCSiteExtractor)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC (HonestSampleDetOkG3)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (siteExtractorC firesC_of_firesA inColl_cover outColl_cover)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (firesA_of_fires)
open private inEnteredState inHeadBaseTr inSlotStart inSlotCur inCheckATr inCheckHTr inCheckEpTr incOpenZeroTr inV_logN inV_aRows_eq inV_hRows_eq inV_eq_shdVi inV_bp_slotsLen inV_bp_draws_eq inV_atLog_eq shdVi_atLog_define shdVi_atLog_draws shdVi_atLog_shape in_headCh_len15 inV_pub_eq inCSiteExtractor_5 inCheckATr_of_ok inCheckHTr_of_ok in_checkA_refuses_sites in_checkH_refuses_sites in_tokenOpen_eq except_bind_ok_left inc_ok_inv in_alphaBad_cover in_loopErr_checks inCSiteExtractor_3_eq in_loopErr_none_cover jIncSlots_of_proveLoop from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InCoverG1C
open ZK60.Lib.SegmentRun.JHonest.InCoverBR (in_loopErr_some_coverB2)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- **The writer never refuses what `inc` returns** (route (b) for `hInDet`'s writer clause): the installed IN-C
writer accepts it (`InEncodeHonest.inc_encode_ok`, with the public J facts of `JStagePublicFacts`). -/
theorem in_encode_contradictG (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (eEmit : String) (hSOk : HonestSampleDetOkG3 P t0 s)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hIncOk : OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
        ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s) (inEnteredState P st) =
      .ok (seg, pairs, claims, ending))
    (hEncErr : InWire.encodeInstalledJIn P.H P.stageTag (InWire.jInStageGeom (inInstanceV P)) seg
        st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H ending) = .error eEmit) :
    False := by
  obtain ⟨hblk, hed, hlogN, hedc⟩ := JStagePublicFacts.inV_facts P
  obtain ⟨bytes, hb⟩ := InEncodeHonest.inc_encode_ok P.H P.stageTag shdP_U shdP_hbij (inInstanceV P) s.input s.token
    ((cfgAlgs P).inSlot s) P.tokenRoot (inEnteredState P st) seg pairs claims ending st.owner.sourceSeal.root
    st.binding (posTag P.H st.transcript) (posTag P.H ending) hSOk.hInA hSOk.hInH hSOk.hTok hSOk.hInARows
    hSOk.hInHRows hSOk.hTokRows hblk hed hlogN hedc (JStagePublicFacts.inV_groupBounds P) hIncOk
  rw [hb] at hEncErr
  cases hEncErr

theorem in_loopErr_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s)
    (hgood : incAlphaBad (incCtx (inInstanceV P).pub
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws) = false)
    (hloopErr : OwnedSchedule.proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hInDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  dsimp only at hDet
  rcases hDet with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', hlen', hinv', htake', hcs', _, _, hadvErr⟩ :=
    proveLoop_first_error P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs'
  have hCurSlot : inSlotCur P s t0 i = some cur := by
    unfold inSlotCur inEnteredState; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
  have hChecks : ∀ df, (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).draws i)).1 = .ok df →
      _ := in_loopErr_checks P s st hPOk i hi cur (by simpa [cur0, OwnedSchedule.slotStart] using hcs')
  cases hsel : jIncSel i with
  | none =>
    exact in_loopErr_none_cover P t0 s st htrace hPOk i hi cur hCurSlot hsel
      (fun df hdf => by simpa [hsel] using hChecks df hdf) hadvErr
  | some lane =>
    have hChecks' := hChecks
    dsimp only [vi, head, entered, bp] at hChecks'
    exact in_loopErr_some_coverB2 P t0 s st htrace hPOk i hi cur lane hCurSlot hag' hsel
      hRt hSelDet (fun df hdf => by simpa [hsel] using hChecks' df hdf) hadvErr

theorem in_ownedOk_afterH_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (hSOk : HonestSampleDetOkG3 P t0 s)
    (r1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = some r1)
    (hfsLen : (r1.acc.fs ++ r1.acc.hostFs).length = (inInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((r1.acc.fs ++ r1.acc.hostFs).map toMF).length,
      (((r1.acc.fs ++ r1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((r1.acc.fs ++ r1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j)
    (hclA : ∀ c ∈ r1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c))
    (hclH : ∀ c ∈ r1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12
        (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws).rows
        (toZClaim c))
    (hclTok : ∀ c ∈ r1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c))
    (hOutNil : r1.acc.claims.out = [])
    (cTok : Block.ZClaim) (p0 p1 p2 : Block.ZPart)
    (hTokEq : r1.acc.claims.inp = [cTok]) (hTokParts : cTok.parts = [p0, p1, p2])
    (hp0 : StageV.partRows p0 (inInstanceV P).pub.epN = (0, (inInstanceV P).geo.epDataRows))
    (hp1 : StageV.partRows p1 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows, (inInstanceV P).geo.epDataRows + 1))
    (hp2 : StageV.partRows p2 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows + 1, (inInstanceV P).geo.epDataRows + 2))
    (hTokNz : (cTok.parts.all fun p => !p.coef.isZero) = true)
    (opened : OwnedEndpoints.Opened)
    (hOpenOk : OwnedEndpoints.openM_A_H ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
        ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
        (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1 = .ok opened)
    (hTokRest : (∃ e, StageV.checkTokenEp P.H r1.acc.claims.inp (inInstanceV P).geo.epDataRows
          (inInstanceV P).pub.epN opened.afterH = .error e) ∨
        (∃ e, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e) ∨
        (∃ close e,
          (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
          (inInstanceV P).epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e) ∨
        r1.acc.claims.out.isEmpty = false) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set ops := (cfgAlgs P).inOpen s
  set fs := r1.acc.fs ++ r1.acc.hostFs
  set hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  set bm := bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs r1.tr
  set ba := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a r1.acc.claims.a bm.2
  set bh := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs ba.2
  have hDm : ops.m head.m fs r1.tr = .ok bm.1 :=
    maskFrom_ok P.H P.stageTag 4 s.input.m head.m fs r1.tr (in_head_m P s _)
  have hmVer : vi.maskVerify P.H head.m fs bm.1 r1.tr = .ok bm.2 := by
    rw [inV_maskVerify, in_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.input.m 4
      hSOk.hInMHonest fs hmTrue r1.tr
  have hDaOk : ops.a head.a r1.acc.claims.a bm.2 = .ok ba.1 :=
    pcsFrom_ok_14 P.H P.stageTag s.input.a head.a r1.acc.claims.a _ (in_head_a P s _)
  have haVer : vi.pcsVerify P.H .a head.a r1.acc.claims.a ba.1 bm.2 = .ok ba.2 := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      s.input.a hSOk.hInAHonest r1.acc.claims.a hclA bm.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : s.input.a.rows.length = vi.lay.aRows := hSOk.hInARows
    rw [inV_pcsVerify_a, ← hrows, in_head_a]; exact hpcs
  have hDhOk : ops.h head.draws head.h hs ba.2 = .ok bh.1 :=
    pcsFrom_ok_14 P.H P.stageTag (s.input.h head.draws) head.h hs _ (in_head_h P s _)
  have hhVer : vi.pcsVerify P.H .h head.h hs bh.1 ba.2 = .ok bh.2 := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      (s.input.h head.draws) (hSOk.hInHHonest head.draws) hs hclH ba.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : (s.input.h head.draws).rows.length = vi.lay.hRows := hSOk.hInHRows head.draws
    rw [inV_pcsVerify_h, ← hrows, in_head_h]; exact hpcs
  have haHEq := in_openM_A_H_afterHG P t0 s hSOk st r1 hfsLen hmTrue hclA hclH opened hOpenOk
  have hinSlot : inSlotCur P s t0 4 = some r1 := by
    unfold inSlotCur inEnteredState; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have hinCheckA := inCheckATr_of_ok P s t0 st r1 bm.1 bm.2 htrace hinSlot hDm hmVer
  have hinCheckH := inCheckHTr_of_ok P s t0 st r1 bm.2 ba.1 ba.2 htrace hinSlot hinCheckA hDaOk haVer
  have hinCheckEp : inCheckEpTr P s t0 = some opened.afterH := by
    unfold inCheckEpTr; simp only [htrace, hinSlot, hinCheckH, Bind.bind, Option.bind]
    dsimp only [ops, head, hs, vi, entered] at hDhOk hhVer ⊢
    rw [hDhOk]; dsimp only; rw [hhVer]; dsimp only
    exact congrArg some haHEq.symm
  have hTokRest' : (∃ e3, StageV.checkTokenEp P.H r1.acc.claims.inp vi.geo.epDataRows vi.pub.epN opened.afterH = .error e3) ∨
      (∃ e4, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e4) ∨
      (∃ close e5, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
        vi.epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e5) ∨
      r1.acc.claims.out ≠ [] := by
    rcases hTokRest with h1 | h2 | ⟨close, e5, htk, he5⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨close, e5, htk, he5⟩))
    · exact Or.inr (Or.inr (Or.inr (by simp_all)))
  exact in_afterH_coverG P t0 s hSOk r1 opened.afterH hinCheckEp hclTok hOutNil
    cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz hTokRest'


/-- Old-family firings at this stage are firings of `CollFireJ.siteExtractorC`. -/
theorem inFiresC (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (h : ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .inC kind idx) s := by
  obtain ⟨kind, idx, hf⟩ := h
  exact ⟨kind, idx, firesC_of_firesA P t0 .inC kind idx s (firesA_of_fires P t0 .inC kind idx s hf)⟩

theorem in_ownedOk_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s)
    (hgood : incAlphaBad (incCtx (inInstanceV P).pub
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws) = false)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedIncSlots P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inSlot s)
        (inEnteredState P st).owner.sourceSeal.prepared (inEnteredState P st).owner.pairs
        (inEnteredState P st).joint.census (inEnteredState P st).transcript = .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jIncSlots P.H (inInstanceV P)
          ((jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).slotCore slots)
          (jIncFrame P.H (inInstanceV P) (inEnteredState P st).transcript) = .error e) ∨
      ∃ native,
        jIncSlots P.H (inInstanceV P)
          ((jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).slotCore slots)
          (jIncFrame P.H (inInstanceV P) (inEnteredState P st).transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
              ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
              (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
              (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1') ∨
            ∃ opened,
              OwnedEndpoints.openM_A_H ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
                ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
                (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
                (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1' = .ok opened ∧
              ((∃ e, StageV.checkTokenEp P.H r1'.acc.claims.inp (inInstanceV P).geo.epDataRows
                  (inInstanceV P).pub.epN opened.afterH = .error e) ∨
               (∃ e, (cfgAlgs P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .error e) ∨
               (∃ close e,
                  (cfgAlgs P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .ok close ∧
                  (inInstanceV P).epVerify P.H P.tokenRoot r1'.acc.claims.inp close opened.afterH = .error e) ∨
               r1'.acc.claims.out.isEmpty = false)))) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .inC kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hInDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  dsimp only at hDet
  rcases hDet with ⟨hdDeg, hLoopArith, _, hPostDet⟩
  have hbadFalse : incAlphaBad (incCtx vi.pub head.draws) = false := by
    unfold OwnedSchedule.ownedIncSlots at hOwnedOk
    dsimp only at hOwnedOk
    cases hba : incAlphaBad (incCtx vi.pub head.draws)
    · rfl
    · rw [hba] at hOwnedOk; simp only [↓reduceIte] at hOwnedOk; cases hOwnedOk
  have hloopOk : OwnedSchedule.proveLoop P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedIncSlots at hOwnedOk
    dsimp only at hOwnedOk
    rw [hbadFalse] at hOwnedOk
    have hns : vi.lay.ns = 4 := rfl
    dsimp only [entered, inEnteredState] at hOwnedOk
    rw [ite_eq_right (by simp), hSrcEq, show (inInstanceV P).lay.ns = 4 from rfl] at hOwnedOk
    exact hOwnedOk
  have hcur1 : proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = some r1 :=
    proveSlotCursor_complete_eq P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 r1 slots hloopOk
  obtain ⟨hfsLen, hmTrue, hclA, hclH, hclTok, haLen, hhLen, hOutNil,
      ⟨cTok, p0, p1, p2, hTokEq, hTokParts, hp0, hp1, hp2, hTokNz⟩,
      ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩⟩ :=
    hPostDet slots r1 hloopOk
  rcases hglA with hglA | hcollA
  swap
  · exact inColl_cover P t0 s st htrace r1 hcur1 (Or.inl hcollA)
  rcases hglH with hglH | hcollH
  swap
  · exact inColl_cover P t0 s st htrace r1 hcur1 (Or.inr hcollH)
  refine inFiresC P t0 s ?_
  have hjIncOk : jIncSlots P.H vi (head.slotCore slots) (jIncFrame P.H vi entered.transcript) =
      .ok (r1.recs, r1.acc, r1.emitted, r1.tr) :=
    jIncSlots_of_proveLoop P.H vi ((cfgAlgs P).inRoots s) ((cfgAlgs P).inSlot s) s.prepared entered.transcript
      st.owner.pairs st.joint.census slots r1 (inV_bp_slotsLen P hPOk.hEmbFold head.draws)
      hdDeg hLoopArith hloopOk
  have hReadOk : OwnedEndpoints.readSlots r1 (r1.recs, r1.acc, r1.emitted, r1.tr) = .ok r1 := by
    simp [OwnedEndpoints.readSlots]
  rcases hSlotsErr with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
  · rw [hjIncOk] at hjErr; cases hjErr
  · rw [hjIncOk] at hjEq
    have hnEq := Except.ok.inj hjEq
    rw [← hnEq] at hNatRest
    rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨r1', hRdEq, hr1Rest⟩
    · rw [hReadOk] at hRdErr; cases hRdErr
    · rw [hReadOk] at hRdEq
      have hr1Eq := Except.ok.inj hRdEq
      rw [← hr1Eq] at hr1Rest
      rcases hr1Rest with hrefMAH | ⟨opened, hOpenOk, hTokRest⟩
      · exact in_openM_A_H_coverG P t0 s hSOk st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen
          gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
      · exact in_ownedOk_afterH_coverG P t0 s st htrace hSrcEq hSOk r1 hcur1 hfsLen hmTrue hclA hclH hclTok hOutNil
          cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz opened hOpenOk hTokRest

theorem inc_cover_of_detOkG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st) (htr : TraceReachable P s t0 .inC st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step .inC s st = .error ()) :
    ∃ kind idx, extractorFires P (siteExtractorC P t0 .inC kind idx) s := by
  have htrace : traceStateAt P s t0 .inC = some st := traceStateAt_of_traceReachable (by simp) htr
  change Except.mapError (fun _ => ())
      (Bookends.emitJIn P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P))
        (OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
          ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s)) st) = .error () at hstep
  cases hemit : Bookends.emitJIn P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P))
      (OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
        ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
    have hkeySt : st.transcript.key = t0.key := hrReady.keyed
    have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
    have hExp : st.owner.pairs.next = expectedPairs .inC := hrReady.pairsCount
    have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
    have hInv : CensusInv st.joint.census := hrReady.censusInv
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
    rcases emitJIn_refuses_of_ready P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P)) _
        s.prepared s.unusedJoint t0 st hr eEmit hemit with ⟨e1, hInc⟩ | ⟨seg, pairs, claims, ending, hIncOk, hEncErr⟩
    · rcases InstalledCover28.ownedEndpoints_inc_refuses P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
          ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s) (inEnteredState P st) e1 hInc with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact inFiresC P t0 s (in_alphaBad_cover P t0 s st htrace hPOk hbad)
      · dsimp only [inEnteredState] at hloopErr
        rw [hSrcEq] at hloopErr
        cases hgb : incAlphaBad (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws) with
        | true => exact inFiresC P t0 s (in_alphaBad_cover P t0 s st htrace hPOk hgb)
        | false =>
          exact inFiresC P t0 s (in_loopErr_coverG P t0 s st hr htrace hPOk hSOk hgb hloopErr)
      · cases hgb : incAlphaBad (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws) with
        | true => exact inFiresC P t0 s (in_alphaBad_cover P t0 s st htrace hPOk hgb)
        | false =>
          exact in_ownedOk_coverG P t0 s st hr htrace hPOk hSOk hgb slots r1 hOwnedOk hSlotsErr
    · exact False.elim (in_encode_contradictG P t0 s st eEmit hSOk seg pairs claims ending hIncOk hEncErr)


/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the IN-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
  honestAccepts L := (∀ P : NativeWiring.ShieldInstance,
      InEncodeHonest.GroupBoundsOk (inInstanceV P) ∧ (inInstanceV P).ed.encCols ≤ 2 ^ 64) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun P => ⟨JStagePublicFacts.inV_groupBounds P, (JStagePublicFacts.inV_facts P).2.2.2⟩), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.InCoverGC
