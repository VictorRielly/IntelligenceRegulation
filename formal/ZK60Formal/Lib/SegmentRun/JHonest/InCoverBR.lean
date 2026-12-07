/-
The IN-C selected-slot loop-error cover with the weakened route clause (FINDING 8 of the J8 lane record, option (a)).

`in_loopErr_some_coverB2` is `InCoverB.in_loopErr_some_coverB` with its route premise `hRt` required only where the
slot's `define` accepts at the cursor's draws. In the route-error branch, a `define` refusal is the charged kind-4 site
(`incNzList`, the zero batching draws 12..16 of slot 1 and 17..19 of slot 2, `incDefine_refuses_sites`), exactly as the
`slotProve` branch already routes it; a `define` acceptance contradicts `hRt`.

Non-vacuity: batching draws `[1, 1, 1, 1]` pass `nonzeroE`; failure control: `[1, 0, 1, 1]` is refused, and that
refusal is counted: slot 1's draws 12..16 are entries of `incNzList`, which fits the 146 charged IN-C kind-4 sites, each
charged `kPer 4 = 1` value.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkB
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverB1
import ZK60Formal.Lib.SegmentRun.JHonest.SlotClaimsHonest
import ZK60Formal.Lib.SegmentRun.JHonest.JStagePublicFacts
import ZK60Formal.Lib.SegmentRun.JHonest.OutRetainedHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCoverBR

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
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB (HonestSampleDetOkB)
open private inEnteredState inHeadBaseTr inSlotStart inSlotCur inCheckATr inCheckHTr inCheckEpTr incOpenZeroTr inV_logN inV_aRows_eq inV_hRows_eq inV_eq_shdVi inV_bp_slotsLen inV_bp_draws_eq inV_atLog_eq shdVi_atLog_define shdVi_atLog_draws shdVi_atLog_shape in_headCh_len15 inV_pub_eq inCSiteExtractor_5 inCheckATr_of_ok inCheckHTr_of_ok in_checkA_refuses_sites in_checkH_refuses_sites in_tokenOpen_eq except_bind_ok_left inc_ok_inv in_alphaBad_cover in_loopErr_checks inCSiteExtractor_3_eq in_loopErr_none_cover jIncSlots_of_proveLoop from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
open ZK60.Lib.SegmentRun.JHonest.InCoverB1
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- **The writer never refuses what `inc` returns** (route (b) for `hInDet`'s writer clause): the installed IN-C
writer accepts it (`InEncodeHonest.inc_encode_ok`, with the public J facts of `JStagePublicFacts`). -/

theorem in_loopErr_some_coverB2 (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : inSlotCur P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jIncSel i = some lane)
    (hRt : ∀ df, (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df →
      (jStRoute P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (jIncSel i) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr) = .ok ())
    (hSelDet : ∀ (lane : Lane), jIncSel i = some lane →
      (∃ tk, cur.pairs.take .inC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
            (inEnteredState P st).transcript).draws i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
        (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')))
    (hChecks : ∀ df,
      (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df →
      let vi := inInstanceV P
      let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
      let sd := OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
          (inEnteredState P st).transcript).draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i cur = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgs P).inSlot s head.draws i) s.prepared .inC lane i
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgs P).inSlot s head.draws i) s.prepared .inC lane i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s head.draws i) lane
            (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
          (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hJsErr with
          ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨hdfOk, e, hclErr⟩⟩
      · cases hdq : Q.define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
            (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 with
        | ok df0 =>
          have hRt' := hRt df0 hdq
          rw [hsel] at hRt'; rw [hRt'] at hRtErr; cases hRtErr
        | error e' =>
          obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e' hdq
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind]
            show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
              rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
              exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
      · rcases slotProve_cover_sites P.H Q _ i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind]
            show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
              rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
              exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [inCSiteExtractor]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 36 := lt_of_lt_of_le hjLt (slotShape_e_bound_inC P head.draws i hi)
          have hcnt3 : cursorSiteCounts .inC ⟨3, by decide⟩ = 146 := by decide
          refine ⟨⟨3, by decide⟩, ⟨i * 36 + j, by omega⟩, ?_⟩
          rw [inCSiteExtractor_3_eq P t0 i j hi (by omega) (by omega) (by omega)]
          apply extractorFires_unitDeg
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
            have hdefOk' := hdefOk; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at hdefOk'
            have htr'' := htr'; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at htr''
            rw [hdefOk']; dsimp only; rw [hsel]; dsimp only; exact htr''
          · exact hbad
      · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
          unfold HonestClassify.slotProve at hspOk
          cases h0 : Q.define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) (Tr.challengeFp2Vec P.H cur.tr _).1 with
          | error _ => rw [h0] at hspOk; cases hspOk
          | ok df0 =>
            simp only [h0] at hspOk
            split_ifs at hspOk
            cases h1 : slotDefChecks _ i cur.acc df0 with
              | error _ => rw [h1] at hspOk; cases hspOk
              | ok _ =>
                rw [h1] at hspOk; dsimp only at hspOk
                cases h2 : hostedSum _ _ _ with
                | error _ => rw [h2] at hspOk; cases hspOk
                | ok _ =>
                  rw [h2] at hspOk; dsimp only at hspOk
                  cases h3 : tabVals _ _ _ _ 0 with
                  | error _ => rw [h3] at hspOk; cases hspOk
                  | ok _ =>
                    rw [h3] at hspOk; dsimp only at hspOk
                    rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hspOk)).2).1]
        rw [hdr] at hdefErr
        obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind]
          show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
            rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
            exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := SlotClaimsHonest.inc_sel_claims_ok P hPOk.hEmbFold head.draws
          (incElog vi.pub vi.geo.bLogN i) i lane hsel (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r'.draws df hdfOk
          Q r'.rho r'.es r'.terms cur.acc.claims
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

/-! ## Non-vacuity -/

/-- Non-vacuity: the zero-draw refusal the new branch routes to the kind-4 site. Fixture: the batching draws
`[1, 1, 1, 1]` pass `nonzeroE`; failure control: `[1, 0, 1, 1]` is refused, and slot 1's draws 12..16 are counted
kind-4 sites (one charged value each). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises v := v = [Fp2.one, Fp2.one, Fp2.one, Fp2.one]
  honestAccepts v := (∃ w, StageV.nonzeroE v = .ok w) ∧
    (∃ e, StageV.nonzeroE [Fp2.one, Fp2.zero, Fp2.one, Fp2.one] = .error e) ∧
    (∀ j < 17, 12 ≤ j → (1, j) ∈ incNzList) ∧
    incNzList.length ≤ cursorSiteCounts .inC ⟨4, by decide⟩ ∧ kPer gP (2 ^ 17) (2 ^ 20) 4 = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, by decide, by decide, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.InCoverBR
