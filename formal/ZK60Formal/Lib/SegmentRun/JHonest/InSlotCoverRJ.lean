/-
Order b2 (b) of the J8 lane record, part 2: **the slot-level IN-C cover at any leaf rule.**

Twins (suffix `R`) of v1's slot-level IN-C facts, at the corrected plan's canonical state `traceStateAtRC lr`, its
algorithms `cfgAlgsRC lr`, its IN-C record `inInstanceVR lr` and the `InSitesRJ` extractors:
* `incDefine_refuses_sitesR`, `slotShape_e_bound_inCR`: from v1's `InstalledCover28Base` facts at the same context
  through the FINDING 13 transport (`InSwapRJ.inBpR_swap`: the rule-`lr` block parameters are v1's with the three
  opening-check fields swapped; each field these facts read is unchanged by the swap);
* `in_loopErr_checksR` (the slot's schedule / hosted-sum / terminal checks never refuse an accepted `define`), and
  `in_loopErr_none_coverR` (a refused unselected slot fires an IN-C site: kind 4 `define` zero draw, kind 2 zero CFS
  challenge, kind 3 degenerate extension), `inc_sel_claims_okR` and `in_loopErr_some_coverB2R` (a refused selected
  slot fires an IN-C site, or contradicts the IN-C sample clause's route / selection / claims facts). Proofs the originals', with v1's record reached only through the swap and
  v1's single-sided normal forms (no concrete defeq check between the two records).

Site family, counts and `kPer` bounds are v1's; the completeness constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` IN-C slot `0`'s extension
round count is at most `36` and its draws are v1's count; failure control: slot `4` is past IN-C's slots
(`jIncSel 4 = none`, `4 ≮ 4`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InCoverHelpRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InSwapRJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InSlotCoverRJ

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
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.InSitesRJ
open ZK60.Lib.SegmentRun.JHonest.InCoverHelpRJ
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ
open ZK60.Lib.SegmentRun.JHonest.InSwapRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState inV_atLog_eq shdVi_atLog_define shdVi_atLog_draws shdVi_atLog_shape
  from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem swapV_slotShape {Q : BlockParams}
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) (i : ℕ) :
    slotShape (swapV Q m c p) i = slotShape Q i := rfl

theorem incDefine_refuses_sitesR (P : NativeWiring.ShieldInstance) (hPOk : ShieldInstanceOk P)
    (ch : List Fp2) (i : ℕ) (hi : i < 4)
    (hist : Hist) (dr : List Fp2)
    (hlen : dr.length = ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch)).draws i)
    (hcan : ∀ a ∈ dr, a.Canon) (e : String)
    (herr : ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch)).define i hist dr = .error e) :
    ∃ (idx : Fin (cursorSiteCounts .inC ⟨4, by decide⟩)),
      ∃ hnz : idx.val < incNzList.length,
        incNzList[idx.val].1 = i ∧ (dr.getD incNzList[idx.val].2 Fp2.zero).isZero = true := by
  rw [inBpR_swap, swapV_define, inVR_pub] at herr
  rw [inBpR_swap, swapV_draws, inVR_pub] at hlen
  exact incDefine_refuses_sites P hPOk ch i hi hist dr hlen hcan e herr

theorem slotShape_e_bound_inCR (P : NativeWiring.ShieldInstance)
    (ch : List Fp2) (i : ℕ) (hi : i < 4) :
    (slotShape (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)) i).2.1 ≤ 36 := by
  rw [inQR_slotShape, inVR_pub, inVR_geo]
  exact slotShape_e_bound_inC P ch i hi

theorem in_loopErr_checksR (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor)
    (hcs : cur.acc.cs.length = i)
    (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i)).1 = .ok df) :
    let vi := inInstanceVR lr P
    let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
    let bp := vi.bp (incCtx vi.pub head.draws)
    let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
    let sd := match jIncSel i with
      | none => (cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero
      | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).inSlot s head.draws i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
    slotDefChecks Q i cur.acc df = .ok () ∧
      (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
      ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
        (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
        (List.take (slotShape Q i).1
          (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
        (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
  intro vi head bp Q sd
  have hch15 : head.draws.length = 15 := in_headCh_len15R lr P ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
  have hlenDr : (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1.length =
      StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
    rw [chalVec_length, inV_bp_draws_eqR lr P hPOk.hEmbFold head.draws i]
  have hcanDr := chalVec_canon P.H (Q.draws i) cur.tr
  have hrhoLen : ∀ sd0, (List.take (slotShape Q i).1
      (slotRho P.H Q sd0 i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)).length =
      (slotShape Q i).1 := by
    intro sd0
    rw [List.length_take, Nat.min_eq_left]
    unfold slotRho slotSP
    rw [scChal_length, scProve_rounds_length, slotN]
    omega
  have hAtLogEq := inV_atLog_eq P hPOk.hEmbFold head.draws i
  have hRW : ∀ {α : Type} (F : BlockParams → α),
      F (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub head.draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)) =
      F (swapV (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (inInstanceVR lr P).maskVerify
        (IncV.checkOpening (inInstanceVR lr P)) (inInstanceVR lr P).pcsVerify) := by
    intro α F; rw [inBpR_swap, inVR_pub, inVR_geo]; rfl
  have hDefEq : (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).define =
      incDefine (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) (shdP_incGeo P.inRow)
        (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws) := by
    change (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub head.draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).define = _
    rw [hRW (fun X => X.define), swapV_define, congrArg (fun X => X.define) hAtLogEq, shdVi_atLog_define]
  have hDrEq : (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).draws i =
      StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
    change (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub head.draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i = _
    rw [hRW (fun X => X.draws i), swapV_draws, congrArg (fun X => X.draws i) hAtLogEq, shdVi_atLog_draws]
  have hShapeEq : slotShape Q i = slotShape ((shdVi P.stageTag P.statement P.embeddingDigest P.inRow).bp
        (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws)) i := by
    change slotShape (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub head.draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)) i = _
    rw [hRW (fun X => slotShape X i), swapV_slotShape, congrArg (fun X => slotShape X i) hAtLogEq, shdVi_atLog_shape]
  have hChkEq : slotDefChecks Q i cur.acc df = slotDefChecks
      (StageV.atLog ((shdVi P.stageTag P.statement P.embeddingDigest P.inRow).bp
        (incCtx (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub head.draws))
        (incElog (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub
          (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo.bLogN i)) i cur.acc df := by
    change slotDefChecks (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub head.draws))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)) i cur.acc df = _
    rw [hRW (fun X => slotDefChecks X i cur.acc df), slotDefChecks_swap, hAtLogEq]
  have hok := shdP_inc_slotChecks_ok P.stageTag P.statement P.embeddingDigest P.inRow head.draws hch15 i hi
    (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc hcs
    (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 hlenDr hcanDr df
    (by
      have hdf' := hdf
      dsimp only [Q] at hdf'
      rw [hDefEq, hDrEq] at hdf'
      exact hdf')
    (oneMinusProd (List.drop (slotShape Q i).1
      (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
    (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar
    (List.take (slotShape Q i).1
      (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
    (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms
    (by rw [← hShapeEq]; exact hrhoLen sd)
  exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2⟩

theorem in_loopErr_none_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor)
    (hCurSlot : inSlotCurR lr P s t0 i = some cur)
    (hsel : jIncSel i = none)
    (hChecks : ∀ df,
      (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i)).1 = .ok df →
      let vi := inInstanceVR lr P
      let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i
              (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
        ((cfgAlgsRC lr P).inSlot s (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (inEnteredState P st).transcript).draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i cur = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set vi := inInstanceVR lr P
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hj : jStSlotProve P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) none i
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr with
  | ok _ => rw [hj] at hadvErr; cases hadvErr
  | error _ =>
    have hspErr := jStSlotProve_none_refuses P.H Q
      ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hj
    rcases slotProve_cover_sites P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hChecks hspErr with
        ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
    · obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sitesR lr P hPOk head.draws i hi
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
      refine ⟨⟨4, by decide⟩, idx, ?_⟩
      dsimp only [inCSiteExtractorR]; rw [dite_eq_left hnz]
      apply extractorFires_unitZero
      · simp only [Option.bind_eq_bind]
        show (do let c ← inSlotCurR lr P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
        rw [hpi, hCurSlot]; rfl
      · have hlt : incNzList[idx.val].2 < Q.draws i := by
          rw [inV_bp_draws_eqR lr P hPOk.hEmbFold head.draws i]
          exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
        rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
        exact hpz
    · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
      dsimp only [inCSiteExtractorR]
      apply extractorFires_unitZero
      · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
      · exact hc0
    · have hje : j < 36 := lt_of_lt_of_le hjLt (slotShape_e_bound_inCR lr P head.draws i hi)
      have hcnt3 : cursorSiteCounts .inC ⟨3, by decide⟩ = 146 := by decide
      refine ⟨⟨3, by decide⟩, ⟨i * 36 + j, by omega⟩, ?_⟩
      rw [inCSiteExtractor_3_eqR lr P t0 i j hi (by omega) (by omega) (by omega)]
      apply extractorFires_unitDeg
      · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
        have hdefOk' := hdefOk; dsimp only [Q, bp, head, vi, inInstanceVR, StageV.atLog] at hdefOk'
        have htr'' := htr'; dsimp only [Q, bp, head, vi, inInstanceVR, StageV.atLog] at htr''
        rw [hdefOk']; dsimp only; rw [hsel]; dsimp only; exact htr''
      · exact hbad

theorem inc_sel_claims_okR (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (ch : List Fp2) (e i : ℕ) (lane : Lane) (hsel : jIncSel i = some lane) (hist : Hist) (dr : List Fp2)
    (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch)) e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  rw [inQR_define, inVR_pub] at hdf
  exact SlotClaimsHonest.inc_sel_claims_ok P hEmb ch e i lane hsel hist dr df hdf Q rho es terms cl

theorem in_loopErr_some_coverB2R (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : inSlotCurR lr P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jIncSel i = some lane)
    (hRt : ∀ df, (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i)).1 = .ok df →
      (jStRoute P.H (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)) (jIncSel i) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr) = .ok ())
    (hSelDet : ∀ (lane : Lane), jIncSel i = some lane →
      (∃ tk, cur.pairs.take .inC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i))
          (OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).inSlot s (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
            (inEnteredState P st).transcript).draws i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i))
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
        (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')))
    (hChecks : ∀ df,
      (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
          (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i)).1 = .ok df →
      let vi := inInstanceVR lr P
      let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
      let sd := OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).inSlot s head.draws i) lane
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
    (hadvErr : OwnedSchedule.advance P.H ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN) jIncSel
        ((cfgAlgsRC lr P).inSlot s (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s)
          (inEnteredState P st).transcript).draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i cur = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set vi := inInstanceVR lr P
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i) s.prepared .inC lane i
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgsRC lr P).inSlot s head.draws i) s.prepared .inC lane i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).inSlot s head.draws i) lane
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
          obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sitesR lr P hPOk head.draws i hi
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e' hdq
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [inCSiteExtractorR]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind]
            show (do let c ← inSlotCurR lr P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
              rw [inV_bp_draws_eqR lr P hPOk.hEmbFold head.draws i]
              exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
      · rcases slotProve_cover_sites P.H Q _ i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sitesR lr P hPOk head.draws i hi
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [inCSiteExtractorR]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind]
            show (do let c ← inSlotCurR lr P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
              rw [inV_bp_draws_eqR lr P hPOk.hEmbFold head.draws i]
              exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [inCSiteExtractorR]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 36 := lt_of_lt_of_le hjLt (slotShape_e_bound_inCR lr P head.draws i hi)
          have hcnt3 : cursorSiteCounts .inC ⟨3, by decide⟩ = 146 := by decide
          refine ⟨⟨3, by decide⟩, ⟨i * 36 + j, by omega⟩, ?_⟩
          rw [inCSiteExtractor_3_eqR lr P t0 i j hi (by omega) (by omega) (by omega)]
          apply extractorFires_unitDeg
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
            have hdefOk' := hdefOk; dsimp only [Q, bp, head, vi, inInstanceVR, StageV.atLog] at hdefOk'
            have htr'' := htr'; dsimp only [Q, bp, head, vi, inInstanceVR, StageV.atLog] at htr''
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
        obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sitesR lr P hPOk head.draws i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [inCSiteExtractorR]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind]
          show (do let c ← inSlotCurR lr P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
            rw [inV_bp_draws_eqR lr P hPOk.hEmbFold head.draws i]
            exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := inc_sel_claims_okR lr P hPOk.hEmbFold head.draws
          (incElog vi.pub vi.geo.bLogN i) i lane hsel (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r'.draws df hdfOk
          Q r'.rho r'.es r'.terms cur.acc.claims
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of IN-C's four slots; conclusion: at every rule, instance
and context the rule-`lr` record's extension round count at that slot is at most `36`, and (failure control) slot
`4` is past IN-C's slots (`jIncSel 4 = none` and `4 ≮ 4`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 4
  honestAccepts n := ¬ (4 < 4) ∧ jIncSel 4 = none ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (ch : List Fp2) (_ : n < 4),
      (slotShape (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch))
        (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN n)) n).2.1 ≤ 36 ∧ n < 4

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), (show (1 : ℕ) < 4 by decide), by decide, by decide,
    fun lr P ch h => ⟨slotShape_e_bound_inCR lr P ch 1 h, h⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InSlotCoverRJ
