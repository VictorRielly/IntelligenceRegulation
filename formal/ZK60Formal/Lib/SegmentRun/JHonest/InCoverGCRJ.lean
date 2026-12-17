/-
Order b2 of the J8 lane record (FINDING 12 ruling (a)): **the IN-C cover at any leaf rule** (twin of
`InCoverGC.inc_cover_of_detOkG`).

At a reachable IN-C state of the corrected plan (`RefusalFrameRJ.TraceReachableRC lr`) whose step
`planStepR lr (shieldPlanRC lr P) .inC` refuses, a site of the rule-`lr` IN-C family `InCollRJ.inSiteCR` fires.
* `emitJInR_refuses_of_ready`: the rule-`lr` IN-C emitter refuses only in the local endpoint or in the rule-`lr`
  writer (`enterJIn` is total at a ready state);
* `in_encode_contradictR`: the rule-`lr` writer never refuses what the rule-`lr` producer returns
  (`InEncodeRJ.inc_encode_okR`, with the public facts at the rule-`lr` record, `inVR_facts`, `inVR_groupBounds`);
* `in_loopErr_coverR`, `in_ownedOk_afterH_coverR`, `in_ownedOk_coverR`: the slot-loop, opening and token refusals
  (twins of `InCoverGC`'s, through `InSlotCoverRJ`, `InCoverG1RJ` and `InCollRJ`);
* **`inc_cover_of_detOkR`**: premises `StateReady`, `TraceReachableRC lr`, `ShieldInstanceOk`, the IN-C data fields
  `InOpenRJ.HonestInDataR lr` and the IN-C sample clause `InDetSJ.HonestInDetR lr`; both hold at S
  (`InOpenRJ.honestInDataR_S`, `InDetSJ.honestInDetR_S`).
No honest opening goes through `checkOpening`; the kind-0 / kind-1 sites read the stage record's own `checkOpening`
(a code check). Site family, counts and `kPer` bounds are v1's; the completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` IN-C record carries v1's
public writer facts (the premises of `in_encode_contradictR` beyond the data fields); failure control: the writer's
geometry at index `1` is refused (`InEncodeRJ.fxBadGeom`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InSlotCoverRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverG1RJ
import ZK60Formal.Lib.SegmentRun.JHonest.InDetSJ
import ZK60Formal.Lib.SegmentRun.JHonest.JStagePublicFacts
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlotRefusal

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCoverGCRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WriterShape
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR bMaskR bOpenR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitJInR encodeInstalledJInR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR
  traceStateAtRC_of_traceReachable)
open ZK60.Lib.SegmentRun.JHonest.InSitesRJ
open ZK60.Lib.SegmentRun.JHonest.InCoverHelpRJ
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ
open ZK60.Lib.SegmentRun.JHonest.InSlotCoverRJ
open ZK60.Lib.SegmentRun.JHonest.InOpenRJ
open ZK60.Lib.SegmentRun.JHonest.InCoverG1RJ
open ZK60.Lib.SegmentRun.JHonest.InCollRJ
open ZK60.Lib.SegmentRun.JHonest.InDetSJ (HonestInDetR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState jIncSlots_of_proveLoop from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. The rule-`lr` IN-C emitter's refusals -/

/-- **Exact refusal decomposition of `LeafRuleRun.emitJInR lr`** at a ready `.inC` state (twin of
`OwnedSlotRefusal.emitJIn_refuses_of_ready`). -/
theorem emitJInR_refuses_of_ready {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (g : StageGeom) (prove : Bookends.LocalEndpoint Source)
    (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 .inC st) (e : String)
    (h : emitJInR lr H stmtD tag g prove st = .error e) :
    let entered : WireRun.RunState Source :=
      ⟨st.cursor, jBindRootC H stmtD st.binding st.owner.sourceSeal.root st.transcript,
        st.binding, some st.owner.sourceSeal.root, st.joint, st.owner⟩
    (∃ e1, prove entered = .error e1)
    ∨ ∃ seg pairs claims ending,
        prove entered = .ok (seg, pairs, claims, ending) ∧
        encodeInstalledJInR lr H tag g seg st.owner.sourceSeal.root st.binding
          (posTag H st.transcript) (posTag H ending) = .error e := by
  intro entered
  have hEnter := CommitTotal.enterJIn_total H stmtD st hr.cursor (by simpa using hr.root) hr.keySome
  unfold emitJInR at h
  rw [hEnter] at h
  dsimp only [Bind.bind, Except.bind] at h
  cases hp : prove entered with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨seg, pairs, claims, ending⟩
    rw [hp] at h
    dsimp only at h
    cases henc : encodeInstalledJInR lr H tag g seg st.owner.sourceSeal.root st.binding
        (posTag H st.transcript) (posTag H ending) with
    | error e2 =>
      rw [henc] at h
      have heq : e2 = e := Except.error.inj h
      rw [← heq]
      exact Or.inr ⟨seg, pairs, claims, ending, rfl, henc⟩
    | ok frame =>
      rw [henc] at h
      cases h

/-! ## 2. The rule-`lr` writer never refuses what the rule-`lr` producer returns -/

theorem inVR_ed_nf (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).ed = shdP_epDim := rfl

theorem inV_ed_nf (P : NativeWiring.ShieldInstance) : (inInstanceV P).ed = shdP_epDim := rfl

theorem inVR_ed (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).ed = (inInstanceV P).ed := by
  rw [inVR_ed_nf, inV_ed_nf]

/-- **IN-C public facts at the rule-`lr` record** (twin of `JStagePublicFacts.inV_facts`). -/
theorem inVR_facts (P : NativeWiring.ShieldInstance) :
    DimOf (inInstanceVR lr P).pub.lt (inInstanceVR lr P).blk ∧ DimOf (inInstanceVR lr P).pub.epLogN (inInstanceVR lr P).ed ∧
      (inInstanceVR lr P).lay.logN = (inInstanceVR lr P).pub.lt ∧ (inInstanceVR lr P).ed.encCols ≤ 2 ^ 64 := by
  rw [inVR_pub, inVR_blk, inVR_ed, inVR_lay]
  exact JStagePublicFacts.inV_facts P

theorem inVR_stageGeom (P : NativeWiring.ShieldInstance) :
    InWire.jInStageGeom (inInstanceVR lr P) = InWire.jInStageGeom (inInstanceV P) := by
  unfold InWire.jInStageGeom IncV.geom
  rw [inVR_lay, inVR_blk, inVR_ed, inVR_geo]

/-- **IN-C group bounds at the rule-`lr` record.** -/
theorem inVR_groupBounds (P : NativeWiring.ShieldInstance) : InEncodeHonest.GroupBoundsOk (inInstanceVR lr P) := by
  unfold InEncodeHonest.GroupBoundsOk
  rw [inVR_stageGeom]
  exact JStagePublicFacts.inV_groupBounds P

/-- **The rule-`lr` writer never refuses what the rule-`lr` `inc` returns.** -/
theorem in_encode_contradictR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (eEmit : String) (hData : HonestInDataR lr P s)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hIncOk : OwnedEndpoints.inc P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) ((cfgAlgsRC lr P).inOpen s)
        ((cfgAlgsRC lr P).inSlot s) P.tokenRoot ((cfgAlgsRC lr P).tokenOpen s) (inEnteredState P st) =
      .ok (seg, pairs, claims, ending))
    (hEncErr : encodeInstalledJInR lr P.H P.stageTag (InWire.jInStageGeom (inInstanceVR lr P)) seg
        st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H ending) = .error eEmit) :
    False := by
  obtain ⟨hblk, hed, hlogN, hedc⟩ := inVR_facts lr P
  obtain ⟨bytes, hb⟩ := InEncodeRJ.inc_encode_okR lr P.H P.stageTag shdP_U shdP_hbij (inInstanceVR lr P) s.input
    s.token ((cfgAlgsRC lr P).inSlot s) P.tokenRoot (inEnteredState P st) seg pairs claims ending
    st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H ending) hData.hInA hData.hInH
    hData.hTok hData.hInARows hData.hInHRows hData.hTokRows hblk hed hlogN hedc (inVR_groupBounds lr P) hIncOk
  rw [hb] at hEncErr
  cases hEncErr

/-! ## 3. The slot loop -/

theorem in_loopErr_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hrReady : StateReady s.prepared s.unusedJoint t0 .inC st)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hDet : HonestInDetR lr P t0 s)
    (hgood : incAlphaBad (incCtx (inInstanceVR lr P).pub
      (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws) = false)
    (hloopErr : OwnedSchedule.proveLoop P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
        ((cfgAlgsRC lr P).inSlot s (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStartR lr P s st) = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set vi := inInstanceVR lr P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hB := hDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  unfold InBodyQ at hB
  rcases hB with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', hlen', hinv', htake', hcs', _, _, hadvErr⟩ :=
    proveLoop_first_error P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs'
  have hCurSlot : inSlotCurR lr P s t0 i = some cur := by
    unfold inSlotCurR inEnteredState; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
  have hChecks := fun df hdf => in_loopErr_checksR lr P s st hPOk i hi cur
    (by simpa [cur0, OwnedSchedule.slotStart] using hcs') df hdf
  cases hsel : jIncSel i with
  | none =>
    exact in_loopErr_none_coverR lr P t0 s st htrace hPOk i hi cur hCurSlot hsel
      (fun df hdf => by simpa [hsel] using hChecks df hdf) hadvErr
  | some lane =>
    exact in_loopErr_some_coverB2R lr P t0 s st htrace hPOk i hi cur lane hCurSlot hag' hsel
      hRt hSelDet (fun df hdf => by simpa [hsel] using hChecks df hdf) hadvErr

/-! ## 4. After the slot loop: openings and token -/

theorem in_ownedOk_afterH_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (hData : HonestInDataR lr P s)
    (r1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
        ((cfgAlgsRC lr P).inSlot s (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStartR lr P s st) = some r1)
    (hfsLen : (r1.acc.fs ++ r1.acc.hostFs).length = (inInstanceVR lr P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((r1.acc.fs ++ r1.acc.hostFs).map toMF).length,
      (((r1.acc.fs ++ r1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((r1.acc.fs ++ r1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j)
    (hclA : ∀ c ∈ r1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c))
    (hclH : ∀ c ∈ r1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12
        (s.input.h (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (inEnteredState P st).transcript).draws).rows (toZClaim c))
    (hclTok : ∀ c ∈ r1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c))
    (hOutNil : r1.acc.claims.out = [])
    (cTok : Block.ZClaim) (p0 p1 p2 : Block.ZPart)
    (hTokEq : r1.acc.claims.inp = [cTok]) (hTokParts : cTok.parts = [p0, p1, p2])
    (hp0 : StageV.partRows p0 (inInstanceVR lr P).pub.epN = (0, (inInstanceVR lr P).geo.epDataRows))
    (hp1 : StageV.partRows p1 (inInstanceVR lr P).pub.epN =
      ((inInstanceVR lr P).geo.epDataRows, (inInstanceVR lr P).geo.epDataRows + 1))
    (hp2 : StageV.partRows p2 (inInstanceVR lr P).pub.epN =
      ((inInstanceVR lr P).geo.epDataRows + 1, (inInstanceVR lr P).geo.epDataRows + 2))
    (hTokNz : (cTok.parts.all fun p => !p.coef.isZero) = true)
    (opened : OwnedEndpoints.Opened)
    (hOpenOk : OwnedEndpoints.openM_A_H ((cfgAlgsRC lr P).inOpen s) ((inInstanceVR lr P).checkOpening P.H)
        ((inInstanceVR lr P).maskVerify P.H) ((inInstanceVR lr P).pcsVerify P.H)
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript)
        (inInstanceVR lr P).lay.nFunctionals false (inInstanceVR lr P).lay.logupSumClaim r1 = .ok opened)
    (hTokRest : (∃ e, StageV.checkTokenEp P.H r1.acc.claims.inp (inInstanceVR lr P).geo.epDataRows
          (inInstanceVR lr P).pub.epN opened.afterH = .error e) ∨
        (∃ e, (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e) ∨
        (∃ close e,
          (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
          (inInstanceVR lr P).epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e) ∨
        r1.acc.claims.out.isEmpty = false) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set vi := inInstanceVR lr P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  set ops := (cfgAlgsRC lr P).inOpen s
  set fs := r1.acc.fs ++ r1.acc.hostFs
  set hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  set bm := bMaskR lr P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs r1.tr
  set ba := bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a r1.acc.claims.a bm.2
  set bh := bOpenR lr P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs ba.2
  have hDm : ops.m head.m fs r1.tr = .ok bm.1 :=
    maskFromR_fwd lr P.H P.stageTag 4 s.input.m head.m fs r1.tr (in_head_mR lr P s _)
  have hmVer : vi.maskVerify P.H head.m fs bm.1 r1.tr = .ok bm.2 := by
    rw [inVR_maskVerify, in_head_mR]
    exact OpenRJ.maskFieldR_of_prove lr P.H P.stageTag shdP_U shdP_hbij shdP_hU s.input.m 4
      hData.hInMHonest fs hmTrue r1.tr
  have hDaOk : ops.a head.a r1.acc.claims.a bm.2 = .ok ba.1 :=
    pcsFromR_ok14 lr P.H P.stageTag s.input.a head.a r1.acc.claims.a _ (in_head_aR lr P s _)
  have haVer : vi.pcsVerify P.H .a head.a r1.acc.claims.a ba.1 bm.2 = .ok ba.2 := by
    have hpcs := OpenRJ.pcsAtR_of_prove lr P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      s.input.a hData.hInAHonest r1.acc.claims.a hclA bm.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : s.input.a.rows.length = vi.lay.aRows := hData.hInARows
    rw [inVR_pcsVerify_a, ← hrows, in_head_aR]; exact hpcs
  have hDhOk : ops.h head.draws head.h hs ba.2 = .ok bh.1 :=
    pcsFromR_ok14 lr P.H P.stageTag (s.input.h head.draws) head.h hs _ (in_head_hR lr P s _)
  have hhVer : vi.pcsVerify P.H .h head.h hs bh.1 ba.2 = .ok bh.2 := by
    have hpcs := OpenRJ.pcsAtR_of_prove lr P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      (s.input.h head.draws) (hData.hInHHonest head.draws) hs hclH ba.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : (s.input.h head.draws).rows.length = vi.lay.hRows := hData.hInHRows head.draws
    rw [inVR_pcsVerify_h, ← hrows, in_head_hR]; exact hpcs
  have haHEq := in_openM_A_H_afterHR lr P t0 s hData st r1 hfsLen hmTrue hclA hclH opened hOpenOk
  have hinSlot : inSlotCurR lr P s t0 4 = some r1 := by
    unfold inSlotCurR inEnteredState; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have hinCheckA := inCheckATr_of_okR lr P s t0 st r1 bm.1 bm.2 htrace hinSlot hDm hmVer
  have hinCheckH := inCheckHTr_of_okR lr P s t0 st r1 bm.2 ba.1 ba.2 htrace hinSlot hinCheckA hDaOk haVer
  have hinCheckEp : inCheckEpTrR lr P s t0 = some opened.afterH := by
    unfold inCheckEpTrR; simp only [htrace, hinSlot, hinCheckH, Bind.bind, Option.bind]
    dsimp only [ops, head, hs, vi, entered] at hDhOk hhVer ⊢
    rw [hDhOk]; dsimp only; rw [hhVer]; dsimp only
    exact congrArg some haHEq.symm
  have hTokRest' : (∃ e3, StageV.checkTokenEp P.H r1.acc.claims.inp vi.geo.epDataRows vi.pub.epN opened.afterH =
        .error e3) ∨
      (∃ e4, (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e4) ∨
      (∃ close e5, (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
        vi.epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e5) ∨
      r1.acc.claims.out ≠ [] := by
    rcases hTokRest with h1 | h2 | ⟨close, e5, htk, he5⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨close, e5, htk, he5⟩))
    · exact Or.inr (Or.inr (Or.inr (by simp_all)))
  exact in_afterH_coverR lr P t0 s hData r1 opened.afterH hinCheckEp hclTok hOutNil
    cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz hTokRest'

theorem in_ownedOk_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hrReady : StateReady s.prepared s.unusedJoint t0 .inC st)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hData : HonestInDataR lr P s) (hDet : HonestInDetR lr P t0 s)
    (hgood : incAlphaBad (incCtx (inInstanceVR lr P).pub
      (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws) = false)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedIncSlots P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
        ((cfgAlgsRC lr P).inSlot s)
        (inEnteredState P st).owner.sourceSeal.prepared (inEnteredState P st).owner.pairs
        (inEnteredState P st).joint.census (inEnteredState P st).transcript = .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jIncSlots P.H (inInstanceVR lr P)
          ((jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).slotCore
            slots)
          (jIncFrame P.H (inInstanceVR lr P) (inEnteredState P st).transcript) = .error e) ∨
      ∃ native,
        jIncSlots P.H (inInstanceVR lr P)
          ((jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).slotCore
            slots)
          (jIncFrame P.H (inInstanceVR lr P) (inEnteredState P st).transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgsRC lr P).inOpen s) ((inInstanceVR lr P).checkOpening P.H)
              ((inInstanceVR lr P).maskVerify P.H) ((inInstanceVR lr P).pcsVerify P.H)
              (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript)
              (inInstanceVR lr P).lay.nFunctionals false (inInstanceVR lr P).lay.logupSumClaim r1') ∨
            ∃ opened,
              OwnedEndpoints.openM_A_H ((cfgAlgsRC lr P).inOpen s) ((inInstanceVR lr P).checkOpening P.H)
                ((inInstanceVR lr P).maskVerify P.H) ((inInstanceVR lr P).pcsVerify P.H)
                (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript)
                (inInstanceVR lr P).lay.nFunctionals false (inInstanceVR lr P).lay.logupSumClaim r1' = .ok opened ∧
              ((∃ e, StageV.checkTokenEp P.H r1'.acc.claims.inp (inInstanceVR lr P).geo.epDataRows
                  (inInstanceVR lr P).pub.epN opened.afterH = .error e) ∨
               (∃ e, (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .error e) ∨
               (∃ close e,
                  (cfgAlgsRC lr P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .ok close ∧
                  (inInstanceVR lr P).epVerify P.H P.tokenRoot r1'.acc.claims.inp close opened.afterH = .error e) ∨
               r1'.acc.claims.out.isEmpty = false)))) :
    ∃ kind idx, extractorFires P (inSiteCR lr P t0 kind idx) s := by
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vi := inInstanceVR lr P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hB := hDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv hgood
  unfold InBodyQ at hB
  rcases hB with ⟨hdDeg, hLoopArith, _, hPostDet⟩
  have hbadFalse : incAlphaBad (incCtx vi.pub head.draws) = false := hgood
  have hloopOk : OwnedSchedule.proveLoop P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel
      ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedIncSlots at hOwnedOk
    dsimp only at hOwnedOk
    rw [hbadFalse] at hOwnedOk
    dsimp only [entered, inEnteredState] at hOwnedOk
    rw [ite_eq_right (by simp), hSrcEq, show (inInstanceVR lr P).lay.ns = 4 by rw [inVR_lay]; rfl] at hOwnedOk
    exact hOwnedOk
  have hcur1 : proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStartR lr P s st) = some r1 :=
    proveSlotCursor_complete_eq P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 r1 slots hloopOk
  obtain ⟨hfsLen, hmTrue, hclA, hclH, hclTok, haLen, hhLen, hOutNil,
      ⟨cTok, p0, p1, p2, hTokEq, hTokParts, hp0, hp1, hp2, hTokNz⟩,
      ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩⟩ :=
    hPostDet slots r1 hloopOk
  rcases hglA with hglA | hcollA
  swap
  · exact inColl_coverR lr P t0 s st htrace r1 hcur1 (Or.inl hcollA)
  rcases hglH with hglH | hcollH
  swap
  · exact inColl_coverR lr P t0 s st htrace r1 hcur1 (Or.inr hcollH)
  refine inFiresCR lr P t0 s ?_
  have hjIncOk : jIncSlots P.H vi (head.slotCore slots) (jIncFrame P.H vi entered.transcript) =
      .ok (r1.recs, r1.acc, r1.emitted, r1.tr) :=
    jIncSlots_of_proveLoop P.H vi ((cfgAlgsRC lr P).inRoots s) ((cfgAlgsRC lr P).inSlot s) s.prepared
      entered.transcript st.owner.pairs st.joint.census slots r1 (inV_bp_slotsLenR lr P hPOk.hEmbFold head.draws)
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
      · exact in_openM_A_H_coverR lr P t0 s hData st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen
          gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
      · exact in_ownedOk_afterH_coverR lr P t0 s st htrace hSrcEq hData r1 hcur1 hfsLen hmTrue hclA hclH hclTok
          hOutNil cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz opened hOpenOk hTokRest

/-! ## 5. The IN-C cover at rule `lr` -/

/-- **The IN-C cover at any leaf rule**: at a reachable IN-C state of the corrected plan whose step refuses, a site of
`InCollRJ.inSiteCR lr` fires. -/
theorem inc_cover_of_detOkR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 .inC st) (htr : TraceReachableRC lr P s t0 .inC st)
    (hPOk : ShieldInstanceOk P) (hData : HonestInDataR lr P s) (hDet : HonestInDetR lr P t0 s)
    (hstep : planStepR lr (shieldPlanRC lr P) .inC s st = .error ()) :
    ∃ kind idx, extractorFires P (inSiteCR lr P t0 kind idx) s := by
  have htrace : traceStateAtRC lr P s t0 .inC = some st := traceStateAtRC_of_traceReachable lr (by simp) htr
  change Except.mapError (fun _ => ())
      (emitJInR lr P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceVR lr P))
        (OwnedEndpoints.inc P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) ((cfgAlgsRC lr P).inOpen s)
          ((cfgAlgsRC lr P).inSlot s) P.tokenRoot ((cfgAlgsRC lr P).tokenOpen s)) st) = .error () at hstep
  cases hemit : emitJInR lr P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceVR lr P))
      (OwnedEndpoints.inc P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) ((cfgAlgsRC lr P).inOpen s)
        ((cfgAlgsRC lr P).inSlot s) P.tokenRoot ((cfgAlgsRC lr P).tokenOpen s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
    rcases emitJInR_refuses_of_ready lr P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceVR lr P)) _
        s.prepared s.unusedJoint t0 st hr eEmit hemit with ⟨e1, hInc⟩ | ⟨seg, pairs, claims, ending, hIncOk, hEncErr⟩
    · rcases InstalledCover28.ownedEndpoints_inc_refuses P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          ((cfgAlgsRC lr P).inOpen s) ((cfgAlgsRC lr P).inSlot s) P.tokenRoot ((cfgAlgsRC lr P).tokenOpen s)
          (inEnteredState P st) e1 hInc with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact inFiresCR lr P t0 s (in_alphaBad_coverR lr P t0 s st htrace hPOk hbad)
      · dsimp only [inEnteredState] at hloopErr
        rw [hSrcEq, show (inInstanceVR lr P).lay.ns = 4 by rw [inVR_lay]; rfl] at hloopErr
        cases hgb : incAlphaBad (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws) with
        | true => exact inFiresCR lr P t0 s (in_alphaBad_coverR lr P t0 s st htrace hPOk hgb)
        | false =>
          exact inFiresCR lr P t0 s (in_loopErr_coverR lr P t0 s st hr htrace hPOk hDet hgb hloopErr)
      · cases hgb : incAlphaBad (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws) with
        | true => exact inFiresCR lr P t0 s (in_alphaBad_coverR lr P t0 s st htrace hPOk hgb)
        | false =>
          exact in_ownedOk_coverR lr P t0 s st hr htrace hPOk hData hDet hgb slots r1 hOwnedOk hSlotsErr
    · exact False.elim (in_encode_contradictR lr P s st eEmit hData seg pairs claims ending hIncOk hEncErr)

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a writer geometry; premise: it is `InEncodeRJ.fxBadGeom`; conclusion: at every rule and
instance the rule-`lr` IN-C record carries the writer's public facts and group bounds (the premises of
`in_encode_contradictR` beyond the data fields), and (failure control) the fixture geometry fails the writer's gate. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := StageGeom
  premises g := g = InEncodeRJ.fxBadGeom
  honestAccepts g := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
      InEncodeHonest.GroupBoundsOk (inInstanceVR lr P) ∧ (inInstanceVR lr P).ed.encCols ≤ 2 ^ 64 ∧
      (inInstanceVR lr P).lay.logN = (inInstanceVR lr P).pub.lt) ∧
    InWire.jInWireGeomOk g = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨InEncodeRJ.fxBadGeom, rfl,
    fun lr P => ⟨inVR_groupBounds lr P, (inVR_facts lr P).2.2.2, (inVR_facts lr P).2.2.1⟩, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.InCoverGCRJ
