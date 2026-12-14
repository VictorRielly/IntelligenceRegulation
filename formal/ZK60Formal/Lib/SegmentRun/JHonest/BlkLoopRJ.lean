/-
Order b3 (b) of the J8 lane record: **the block slot-loop branch at any leaf rule** (twin of
`BlkCoverG1C.blk_loopErr_coverG`).

At the corrected plan's canonical block state (`traceStateAtRC lr`), with the block sample clause at rule `lr`
(`BlkDetSJ.HonestBlkDetR`) and off the `α` guard (`BlkSitesRJ.blkAlphaGoodAtR`), a refused rule-`lr` slot loop fires a
site of the rule-`lr` block family `BlkSitesRJ.blkSiteExtractorR` (kind 4 `define` zero draw, kind 2 zero CFS challenge,
kind 3 degenerate extension), or contradicts the clause's route / selection / claims facts.

The v1-specific slot facts are moved to the rule-`lr` record through the FINDING 13 transport (`BlkSwapRJ.blkBpR_swap`,
`blkQR_define`, `blkQR_draws`, `blkQR_slotShape`, `blkQR_endpointLogN`; each field read is unchanged by the swap):
`blkDefine_refuses_sitesR`, `blkNz_ltR`, `slotShape_e_bound_blkR`, `blk_sel_claims_okR`, `blkQR_slotDefChecks`,
`blk_loopErr_checksR`. No defeq check meets the two concrete records.

Site family, counts and `kPer` bounds are v1's; the completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance and block, a scheduled slot's extension round
count at the rule-`lr` record is at most `6`; failure control: slot `23` is past the schedule.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverG1C
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSitesRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkDetSJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkLoopRJ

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
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ (swapV atLog_swap slotDefChecks_swap)
open ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ
open ZK60.Lib.SegmentRun.JHonest.BlkSitesRJ
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-! ## 1. v1's slot facts at the rule-`lr` record -/

theorem blkQR_slotDefChecks (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e i : ℕ) (acc : Acc) (df : SlotDef) :
    slotDefChecks (StageV.atLog ((cfgAlgsRC lr P).middle k).P e) i acc df =
      slotDefChecks (StageV.atLog ((cfgAlgs P).middle k).P e) i acc df := by
  rw [blkBpR_swap, atLog_swap, slotDefChecks_swap]

theorem blkDefine_refuses_sitesR (P : NativeWiring.ShieldInstance) (k : Fin blocks)
    (i : ℕ) (hi : i < 23) (hist : Hist) (dr : List Fp2) (hcan : HistCanon hist dr) (e : String)
    (herr : (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN).define i hist dr =
      .error e) :
    ∃ (idx : Fin (cursorSiteCounts (.block k) ⟨4, by decide⟩)),
      ∃ hnz : idx.val < blkU1NzList.length,
        blkU1NzList[idx.val].1 = i ∧ (dr.getD blkU1NzList[idx.val].2 Fp2.zero).isZero = true := by
  rw [blkQR_endpointLogN, blkQR_define] at herr
  exact blkDefine_refuses_sites P k i hi hist dr hcan e herr

theorem blkNz_ltR (P : NativeWiring.ShieldInstance) (k : Fin blocks) (i : ℕ) :
    ∀ p ∈ blkU1NzList, p.1 = i →
      p.2 < (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN).draws i := by
  intro p hp hpi
  rw [blkQR_endpointLogN, blkQR_draws]
  exact blkNz_lt P k i p hp hpi

theorem slotShape_e_bound_blkR (P : NativeWiring.ShieldInstance) (k : Fin blocks) (i : ℕ) (hi : i < 23) :
    (slotShape (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN) i).2.1 ≤ 6 := by
  rw [blkQR_endpointLogN, blkQR_slotShape]
  exact slotShape_e_bound_blk P k i hi

theorem blk_sel_claims_okR (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e i : ℕ) (lane : Lane)
    (hsel : selected k.val i = some lane) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (StageV.atLog ((cfgAlgsRC lr P).middle k).P e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  rw [blkQR_define] at hdf
  exact SlotClaimsHonest.blk_sel_claims_ok P k e i lane hsel hist dr df hdf Q rho es terms cl

/-- **The slot's schedule / hosted-sum / terminal checks never refuse an accepted `define`** at the rule-`lr` record
(v1's `shdU1_blk_slotChecks_ok` at the covered parameters of `jPk_cov`, reached through the swap). -/
theorem blk_loopErr_checksR (P : NativeWiring.ShieldInstance) (k : Fin blocks) (i : ℕ) (hi : i < 23)
    (hist : Hist) (acc : Acc) (hcs : acc.cs.length = i) (hsc : acc.scalars.length = i)
    (dr : List Fp2) (df : SlotDef)
    (hdf : (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN).define i hist dr =
      .ok df)
    (sel sc : Fp2) (rho terms : List Fp2)
    (hrho : rho.length =
      (slotShape (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN) i).1) :
    slotDefChecks (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN) i acc df =
        .ok () ∧ (∃ v, hostedSum acc.scalars sc df.hosted = .ok v) ∧
      (∃ vs, tabVals sel rho terms df.tabs 0 = .ok vs) := by
  rw [blkQR_endpointLogN] at hdf hrho ⊢
  rw [blkQR_define] at hdf
  rw [blkQR_slotShape] at hrho
  rw [blkQR_slotDefChecks]
  have hvP : ((cfgAlgs P).middle k).P = J.Run.jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl
  obtain ⟨Ly, Pb, hvp⟩ := J.Run.jPk_cov P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
  have hvp' : ((cfgAlgs P).middle k).P =
      J.Run.jNoLeg (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) := by
    rw [hvP, hvp]
  have hDefEq : (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN).define =
      (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb).define := by
    rw [hvp']; rfl
  have hShapeEq : slotShape (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i =
      slotShape (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) i := by
    rw [hvp']; rfl
  have hChkEq : slotDefChecks (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i acc df =
      slotDefChecks (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) i acc df := by
    rw [hvp']; rfl
  have hok := shdU1_blk_slotChecks_ok P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb i hi hist acc hcs hsc dr df
    (by rw [← hDefEq]; exact hdf) sel sc rho terms (by rw [← hShapeEq]; exact hrho)
  exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2⟩

/-! ## 2. The slot-loop branch -/

/-- **The block slot-loop branch at rule `lr`** (twin of `BlkCoverG1C.blk_loopErr_coverG`). -/
theorem blk_loopErr_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hrReady : StateReady s.prepared s.unusedJoint t0 (.block k) st)
    (htrace : traceStateAtRC lr P s t0 (.block k) = some st)
    (hDet : HonestBlkDetR lr P t0 s) (hgood : blkAlphaGoodAtR lr P s k st)
    (hloopErr : OwnedSchedule.proveLoop P.H ((cfgAlgsRC lr P).middle k).P
        (fun _ => ((cfgAlgsRC lr P).middle k).P.endpointLogN) (Blk.selected k.val)
        ((cfgAlgsRC lr P).blockSlot s k) s.prepared (.block k.val)
        (blkBgaR lr P s k st).1 (blkBgaR lr P s k st).2.1 (blkBgaR lr P s k st).2.2
        23 0 (blkStartR lr P s k st) = .error ()) :
    ∃ kind idx, extractorFires P (blkSiteExtractorR lr P t0 k kind idx) s := by
  have hkeySt : st.transcript.key = t0.key := hrReady.keyed
  have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
  have hExp : st.owner.pairs.next = expectedPairs (.block k) := hrReady.pairsCount
  have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
  have hInv : CensusInv st.joint.census := hrReady.censusInv
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  have hB := hDet k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv hgood
  have hbgaEq : blkBgaAtR lr P s k st.transcript = blkBgaR lr P s k st := rfl
  have hc0Eq : blkCur0R lr P s k st.transcript st.owner.pairs st.joint.census = blkStartR lr P s k st := rfl
  rw [hbgaEq, hc0Eq] at hB
  unfold BlkBodyQ at hB
  rw [← blkSlotR_eq] at hB
  rcases hB with ⟨_, _, hCursorDet, _⟩
  set Q := StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN with hQ
  set bga := blkBgaR lr P s k st with hbga
  have hBgaCanon : bga.1.Canon ∧ bga.2.2.Canon := RouteBlkJ.jBga_canon _ _ _ _
  obtain ⟨i, hi, cur, hcur, hag', _, _, _, hcs', hsc', hrc', hadvErr⟩ :=
    proveLoop_first_error P.H ((cfgAlgsRC lr P).middle k).P (fun _ => ((cfgAlgsRC lr P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgsRC lr P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
      23 0 (blkStartR lr P s k st) hAg hLen hInv (fun _ h => nomatch h) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs' hsc'
  have hcs : cur.acc.cs.length = i := by simpa [blkStartR] using hcs'
  have hsc : cur.acc.scalars.length = i := by simpa [blkStartR] using hsc'
  have hCurSlot : blkSlotCurR lr P s t0 k i = some cur := by
    unfold blkSlotCurR; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur
  obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
  have hhistCan : HistCanon (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
      (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 :=
    ⟨hBgaCanon.2, hBgaCanon.1, fun l hl => by
      obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hl; exact hrc' rec hrec,
      chalVec_canon _ _ _⟩
  have hChecks : ∀ (sd : SlotData Q) df,
      Q.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 = .ok df →
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
          cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
            (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
    intro sd df hdf
    have hrhoLen : (List.take (slotShape Q i).1
        (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)).length =
        (slotShape Q i).1 := by
      rw [List.length_take, Nat.min_eq_left]
      unfold slotRho slotSP; rw [scChal_length, scProve_rounds_length, slotN]; omega
    exact blk_loopErr_checksR lr P k i hi _ cur.acc hcs hsc _ df hdf _ _ _ _ hrhoLen
  -- the kind-4 site of a `define` refusal
  have hDefSite : ∀ e, Q.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 =
      .error e → ∃ kind idx, extractorFires P (blkSiteExtractorR lr P t0 k kind idx) s := by
    intro e hdefErr
    obtain ⟨idx, hnz, hpi, hpz⟩ := blkDefine_refuses_sitesR lr P k i hi
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ hhistCan e hdefErr
    refine ⟨⟨4, by decide⟩, idx, ?_⟩
    dsimp only [blkSiteExtractorR]; rw [dite_eq_left hnz]
    apply extractorFires_unitZero
    · simp only [Option.bind_eq_bind]
      show (do let c ← blkSlotCurR lr P s t0 k blkU1NzList[idx.val].1; some (drawTrAt P.H c.tr blkU1NzList[idx.val].2)) = _
      rw [hpi, hCurSlot]; rfl
    · have hlt : blkU1NzList[idx.val].2 < Q.draws i :=
        blkNz_ltR lr P k i blkU1NzList[idx.val] (List.getElem_mem hnz) hpi
      rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
      exact hpz
  -- the three site closings of a `slotProve` refusal
  have hCover : ∀ (sd : SlotData Q), (match Blk.selected k.val i with
        | none => (cfgAlgsRC lr P).blockSlot s k i Fp2.zero
        | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).blockSlot s k i) lane
            (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }) = sd →
      slotProve P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr = .error () →
      ∃ kind idx, extractorFires P (blkSiteExtractorR lr P t0 k kind idx) s := by
    intro sd hsd hspErr
    rcases slotProve_cover_sites P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr
        (fun df hdf => hChecks sd df hdf) hspErr with
        ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
    · exact hDefSite e hdefErr
    · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
      dsimp only [blkSiteExtractorR]
      apply extractorFires_unitZero
      · simp only [Option.bind_eq_bind, hCurSlot]; rfl
      · exact hc0
    · have hje : j < 6 := lt_of_lt_of_le hjLt (slotShape_e_bound_blkR lr P k i hi)
      refine ⟨⟨3, by decide⟩, ⟨i * 6 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
      dsimp only [blkSiteExtractorR]
      apply extractorFires_unitDeg
      · subst hsd
        have hdiv : (i * 6 + j) / 6 = i := by omega
        have hmod : (i * 6 + j) % 6 = j := by omega
        simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
        change (match Q.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
        rw [hdefOk]; dsimp only; exact htr'
      · exact hbad
  unfold OwnedSchedule.advance at hadvErr
  cases hsel : Blk.selected k.val i with
  | none =>
    simp only [hsel, Except.map] at hadvErr
    cases hj : jStSlotProve P.H Q ((cfgAlgsRC lr P).blockSlot s k i Fp2.zero) none i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr with
    | ok _ => rw [hj] at hadvErr; cases hadvErr
    | error _ =>
      exact hCover _ (by rw [hsel]) (jStSlotProve_none_refuses P.H Q _ i _ cur.acc cur.tr hj)
  | some lane =>
    simp only [hsel, Except.map] at hadvErr
    cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgsRC lr P).blockSlot s k i) s.prepared (.block k.val) lane i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census with
    | ok _ => rw [hpr] at hadvErr; cases hadvErr
    | error _ =>
      obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
      obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
      have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
      have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
        (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
      rcases proveFromPrepared_refuses P.H Q ((cfgAlgsRC lr P).blockSlot s k i) s.prepared (.block k.val) lane i
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
          hJsErr | ⟨r, hJsOk, hChk⟩
      · rw [hab] at hJsErr
        rcases jStSlotProve_refuses P.H Q
            (OwnedSlot.ownSlotData _ ((cfgAlgsRC lr P).blockSlot s k i) lane
              (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
              { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
            (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hJsErr with
            ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨hdfOk, e, hclErr⟩⟩
        · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
        · exact hCover _ (by rw [hsel]) hspErr
        · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
            unfold HonestClassify.slotProve at hspOk
            cases h0 : Q.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 with
            | error _ => rw [h0] at hspOk; cases hspOk
            | ok df0 =>
              simp only [h0] at hspOk
              split_ifs at hspOk
              all_goals try cases hspOk
              cases h1 : slotDefChecks Q i cur.acc df0 with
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
          exact hDefSite e hdefErr
        · obtain ⟨cl', rs', hclOk⟩ := blk_sel_claims_okR lr P k ((cfgAlgsRC lr P).middle k).P.endpointLogN i lane hsel
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r'.draws df hdfOk Q r'.rho r'.es r'.terms cur.acc.claims
          rw [hclOk] at hclErr; cases hclErr
      · rw [hab] at hJsOk hChk
        obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
        rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
        · rw [hselOk] at hChkErr; cases hChkErr
        · rw [hPushOk] at hPushNone; cases hPushNone

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a slot index; premise: it is one of the block's 23 scheduled slots; conclusion: at every rule,
instance and block, that slot's extension round count at the rule-`lr` record is at most `6` (the bound the kind-3
sites are indexed by), and (failure control) slot `23` is past the schedule. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n < 23
  honestAccepts n := ¬ (23 < 23) ∧ ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (k : Fin blocks),
    (slotShape (StageV.atLog ((cfgAlgsRC lr P).middle k).P ((cfgAlgsRC lr P).middle k).P.endpointLogN) n).2.1 ≤ 6

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (show (0 : ℕ) < 23 by decide), by decide, fun lr P k => slotShape_e_bound_blkR lr P k 0 (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.BlkLoopRJ
