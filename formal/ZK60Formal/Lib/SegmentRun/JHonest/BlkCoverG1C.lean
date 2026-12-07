/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `BlkCoverG1` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The block cover's slot-loop branch restated against `HonestDetOkGC.HonestSampleDetOkG3` (copies; FINDING 7: `hBlkDet` read under `blkAlphaGoodAt`) (`blk_loopErr_coverG`).

A copy of `InstalledCover28Blk.blk_loopErr_cover` (suffix `B`) in which a `jSlotClaims` refusal at a selected slot is
closed by `SlotClaimsHonest.blk_sel_claims_ok` at the definition the installed `define` returned, instead of the
removed `∀ df` clause. Non-vacuity: the original cover's fixture (`InstalledCover28Blk.nonVacuity`); here the
replacement fact's own statement at every block.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC
import ZK60Formal.Lib.SegmentRun.JHonest.SlotClaimsHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkCoverG1C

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

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk (blkSiteExtractor)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC (HonestSampleDetOkG3)
open ZK60.Lib.SegmentRun.JHonest.BlkAlphaSiteJ (blkAlphaGoodAt)
open private blkSlotCur blk_v_rev2 blk_v_twOk blk_v_preChecks blk_v_slotsLen blk_v_maskPath blk_v_maskVerify blk_ro_m blk_jBga_mkCore blk_jHdr_mkCore from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem blk_loopErr_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st)
    (htrace : traceStateAt P s t0 (.block k) = some st)
    (hSOk : HonestSampleDetOkG3 P t0 s) (hgood : blkAlphaGoodAt P s k st.transcript)
    (hloopErr : OwnedSchedule.proveLoop P.H ((cfgAlgs P).middle k).P
        (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
        ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val)
        (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
          ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
          (jStageAbsC P.H P.blockDigest k.val st.transcript)).1.1
        (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
          ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
          (jStageAbsC P.H P.blockDigest k.val st.transcript)).1.2.1
        (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
          ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
          (jStageAbsC P.H P.blockDigest k.val st.transcript)).1.2.2
        23 0
        { recs := [], acc := {}, emitted := [],
          tr := jHdr P.H ((cfgAlgs P).middle k)
            (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
              (((cfgAlgs P).blockRoots s k).h
                (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                  ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                  (jStageAbsC P.H P.blockDigest k.val st.transcript)).1)
              ((cfgAlgs P).blockRoots s k).m)
            (jStageAbsC P.H P.blockDigest k.val st.transcript),
          pairs := st.owner.pairs, census := st.joint.census } = .error ()) :
    ∃ kind idx, extractorFires P (blkSiteExtractor P t0 k kind idx) s := by
        have hrReady : StateReady s.prepared s.unusedJoint t0 (.block k) st := hr
        have hkeySt : st.transcript.key = t0.key := hrReady.keyed
        have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
        have hExp : st.owner.pairs.next = expectedPairs (.block k) := hrReady.pairsCount
        have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
        have hInv : CensusInv st.joint.census := hrReady.censusInv
        have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
        have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census
          hkeySt hAg hExp hLen hInv hgood
        dsimp only at hDet
        rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
        set v := (cfgAlgs P).middle k
        set ro := (cfgAlgs P).blockRoots s k
        set skim := InstalledCover28.blockCore ro.a ro.a ro.m
        set trAbs := jStageAbsC P.H P.blockDigest k.val st.transcript
        set bga := (jBga P.H v skim trAbs).1
        set core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
        let cur0 : OwnedSchedule.SlotCursor :=
          { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs,
            pairs := st.owner.pairs, census := st.joint.census }
        have hBgaCanon : bga.1.Canon ∧ bga.2.1.Canon ∧ bga.2.2.Canon := by
          unfold bga J.Blk.jBga
          exact ⟨canon_challengeFp2Of _, canon_challengeFp2Of _, canon_challengeFp2Of _⟩
        obtain ⟨i, hi, cur, hcur, hag', hlen', hinv', htake', hcs', hsc', hrc', hadvErr⟩ :=
          proveLoop_first_error P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val)
            ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
            23 0 cur0 hAg hLen hInv (fun _ h => nomatch h) hloopErr
        simp only [Nat.zero_add] at hadvErr hcs' hsc'
        have hCurSlot : blkSlotCur P s t0 k i = some cur := by
          unfold blkSlotCur; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur
        obtain ⟨hRt, hSelDet⟩ := hCursorDet i hi cur hcur
        have hChecks : ∀ df, (StageV.atLog v.P v.P.endpointLogN).define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
              (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog v.P v.P.endpointLogN).draws i)).1 = .ok df →
            slotDefChecks (StageV.atLog v.P v.P.endpointLogN) i cur.acc df = .ok () ∧
              (∃ val, hostedSum cur.acc.scalars (slotSP P.H (StageV.atLog v.P v.P.endpointLogN)
                (match Blk.selected k.val i with
                 | none => (cfgAlgs P).blockSlot s k i Fp2.zero
                 | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                     (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                     { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                       c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
                i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
              ∃ vs, tabVals (oneMinusProd (List.drop (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1
                (slotRho P.H (StageV.atLog v.P v.P.endpointLogN)
                  (match Blk.selected k.val i with
                   | none => (cfgAlgs P).blockSlot s k i Fp2.zero
                   | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                       (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                       { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                         c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
                  i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
                (List.take (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1
                  (slotRho P.H (StageV.atLog v.P v.P.endpointLogN)
                    (match Blk.selected k.val i with
                     | none => (cfgAlgs P).blockSlot s k i Fp2.zero
                     | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                         (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                         { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                           c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
                    i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
                (slotSP P.H (StageV.atLog v.P v.P.endpointLogN)
                  (match Blk.selected k.val i with
                   | none => (cfgAlgs P).blockSlot s k i Fp2.zero
                   | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                       (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                       { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                         c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
                  i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
          intro df hdf
          have hrhoLen : ∀ sd, (List.take (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1
              (slotRho P.H (StageV.atLog v.P v.P.endpointLogN) sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)).length =
              (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1 := by
            intro sd
            rw [List.length_take, Nat.min_eq_left]
            unfold slotRho slotSP; rw [scChal_length, scProve_rounds_length, slotN]; omega
          have hvP : v.P = J.Run.jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val := rfl
          obtain ⟨Ly, Pb, hvp⟩ := J.Run.jPk_cov P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val
          have hvp' : v.P = J.Run.jNoLeg (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) := by
            rw [hvP, hvp]
          have hDefEq : (StageV.atLog v.P v.P.endpointLogN).define =
              (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb).define := by
            rw [hvp']; rfl
          have hShapeEq : slotShape (StageV.atLog v.P v.P.endpointLogN) i =
              slotShape (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) i := by
            rw [hvp']; rfl
          have hChkEq : slotDefChecks (StageV.atLog v.P v.P.endpointLogN) i cur.acc df =
              slotDefChecks (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb) i cur.acc df := by
            rw [hvp']; rfl
          let sd :=
            match Blk.selected k.val i with
            | none => (cfgAlgs P).blockSlot s k i Fp2.zero
            | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                  c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
          have hok := shdU1_blk_slotChecks_ok P.stageTag P.ioIn P.ioOut P.checkOpening Ly Pb i hi
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc (by simpa [cur0] using hcs') (by simpa [cur0] using hsc')
            (Tr.challengeFp2Vec P.H cur.tr _).1 df (by rw [← hDefEq]; exact hdf)
            (oneMinusProd (List.drop (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1
              (slotRho P.H (StageV.atLog v.P v.P.endpointLogN) sd i
                (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
            (slotSP P.H (StageV.atLog v.P v.P.endpointLogN) sd i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar
            (List.take (slotShape (StageV.atLog v.P v.P.endpointLogN) i).1
              (slotRho P.H (StageV.atLog v.P v.P.endpointLogN) sd i
                (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
            (slotSP P.H (StageV.atLog v.P v.P.endpointLogN) sd i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms
            (by rw [← hShapeEq]; exact hrhoLen sd)
          exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2⟩
        unfold OwnedSchedule.advance at hadvErr
        cases hsel : Blk.selected k.val i with
        | none =>
          simp only [hsel, Except.map] at hadvErr
          cases hj : jStSlotProve P.H (StageV.atLog v.P v.P.endpointLogN)
              ((cfgAlgs P).blockSlot s k i Fp2.zero) none i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr with
          | ok _ => rw [hj] at hadvErr; cases hadvErr
          | error _ =>
            have hspErr := jStSlotProve_none_refuses P.H (StageV.atLog v.P v.P.endpointLogN)
              ((cfgAlgs P).blockSlot s k i Fp2.zero) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hj
            rcases slotProve_cover_sites P.H (StageV.atLog v.P v.P.endpointLogN)
                ((cfgAlgs P).blockSlot s k i Fp2.zero) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                cur.acc cur.tr (fun df hdf => by simpa [hsel] using hChecks df hdf) hspErr with
                ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
            · have hhistCan : HistCanon (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                  (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog v.P v.P.endpointLogN).draws i)).1 :=
                ⟨hBgaCanon.2.2, hBgaCanon.1, fun l hl => by
                  obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hl; exact hrc' rec hrec,
                  chalVec_canon _ _ _⟩
              obtain ⟨idx, hnz, hpi, hpz⟩ := blkDefine_refuses_sites P k i hi
                (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ hhistCan e hdefErr
              refine ⟨⟨4, by decide⟩, idx, ?_⟩
              dsimp only [blkSiteExtractor]
              rw [dite_eq_left hnz]
              apply extractorFires_unitZero
              · simp only [Option.bind_eq_bind]
                show (do let c ← blkSlotCur P s t0 k blkU1NzList[idx.val].1; some (drawTrAt P.H c.tr blkU1NzList[idx.val].2)) = _
                rw [hpi, hCurSlot]; rfl
              · have hlt : blkU1NzList[idx.val].2 < (StageV.atLog v.P v.P.endpointLogN).draws i :=
                  blkNz_lt P k i blkU1NzList[idx.val] (List.getElem_mem hnz) hpi
                rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
                exact hpz
            · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
              dsimp only [blkSiteExtractor]
              apply extractorFires_unitZero
              · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
              · exact hc0
            · have hje : j < 6 := lt_of_lt_of_le hjLt (slotShape_e_bound_blk P k i hi)
              refine ⟨⟨3, by decide⟩, ⟨i * 6 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
              dsimp only [blkSiteExtractor]
              apply extractorFires_unitDeg
              · have hdiv : (i * 6 + j) / 6 = i := by omega
                have hmod : (i * 6 + j) % 6 = j := by omega
                simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
                change (match v.P.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
                rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
              · exact hbad
        | some lane =>
          simp only [hsel, Except.map] at hadvErr
          cases hpr : OwnedSlot.proveFromPrepared P.H (StageV.atLog v.P v.P.endpointLogN)
              ((cfgAlgs P).blockSlot s k i) s.prepared (.block k.val) lane i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census with
          | ok _ => rw [hpr] at hadvErr; cases hadvErr
          | error _ =>
            obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
            obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
            have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
            have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
              (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
            rcases proveFromPrepared_refuses P.H (StageV.atLog v.P v.P.endpointLogN)
                ((cfgAlgs P).blockSlot s k i) s.prepared (.block k.val) lane i
                (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
                hJsErr | ⟨r, hJsOk, hChk⟩
            · rw [hab] at hJsErr
              rcases jStSlotProve_refuses P.H (StageV.atLog v.P v.P.endpointLogN)
                  (OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot s k i) lane
                    (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
                    { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
                      c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
                  (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hJsErr with
                  ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨hdfOk, e, hclErr⟩⟩
              · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
              · rcases slotProve_cover_sites P.H (StageV.atLog v.P v.P.endpointLogN) _ i
                    (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr
                    (fun df hdf => by simpa [hsel] using hChecks df hdf) hspErr with
                    ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
                · have hhistCan : HistCanon (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                      (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog v.P v.P.endpointLogN).draws i)).1 :=
                    ⟨hBgaCanon.2.2, hBgaCanon.1, fun l hl => by
                      obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hl; exact hrc' rec hrec,
                      chalVec_canon _ _ _⟩
                  obtain ⟨idx, hnz, hpi, hpz⟩ := blkDefine_refuses_sites P k i hi
                    (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ hhistCan e hdefErr
                  refine ⟨⟨4, by decide⟩, idx, ?_⟩
                  dsimp only [blkSiteExtractor]; rw [dite_eq_left hnz]
                  apply extractorFires_unitZero
                  · simp only [Option.bind_eq_bind]
                    show (do let c ← blkSlotCur P s t0 k blkU1NzList[idx.val].1; some (drawTrAt P.H c.tr blkU1NzList[idx.val].2)) = _
                    rw [hpi, hCurSlot]; rfl
                  · have hlt : blkU1NzList[idx.val].2 < (StageV.atLog v.P v.P.endpointLogN).draws i :=
                      blkNz_lt P k i blkU1NzList[idx.val] (List.getElem_mem hnz) hpi
                    rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
                    exact hpz
                · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
                  dsimp only [blkSiteExtractor]
                  apply extractorFires_unitZero
                  · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
                  · exact hc0
                · have hje : j < 6 := lt_of_lt_of_le hjLt (slotShape_e_bound_blk P k i hi)
                  refine ⟨⟨3, by decide⟩, ⟨i * 6 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
                  dsimp only [blkSiteExtractor]
                  apply extractorFires_unitDeg
                  · have hdiv : (i * 6 + j) / 6 = i := by omega
                    have hmod : (i * 6 + j) % 6 = j := by omega
                    simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
                    change (match v.P.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
                    rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
                  · exact hbad
              · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog v.P v.P.endpointLogN).draws i)).1 := by
                  unfold HonestClassify.slotProve at hspOk
                  have hdefAtLog : (StageV.atLog v.P v.P.endpointLogN).define = v.P.define := rfl
                  have hdrAtLog : (StageV.atLog v.P v.P.endpointLogN).draws = v.P.draws := rfl
                  rw [hdefAtLog] at hspOk
                  rw [hdrAtLog] at hspOk ⊢
                  cases h0 : v.P.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                      (Tr.challengeFp2Vec P.H cur.tr (v.P.draws i)).1 with
                  | error _ => rw [h0] at hspOk; cases hspOk
                  | ok df0 =>
                    simp only [h0] at hspOk
                    split_ifs at hspOk
                    all_goals try cases hspOk
                    cases h1 : slotDefChecks v.P i cur.acc df0 with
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
                have hhistCan : HistCanon (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
                    (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog v.P v.P.endpointLogN).draws i)).1 :=
                  ⟨hBgaCanon.2.2, hBgaCanon.1, fun l hl => by
                    obtain ⟨rec, hrec, rfl⟩ := List.mem_map.mp hl; exact hrc' rec hrec,
                    chalVec_canon _ _ _⟩
                obtain ⟨idx, hnz, hpi, hpz⟩ := blkDefine_refuses_sites P k i hi
                  (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ hhistCan e hdefErr
                refine ⟨⟨4, by decide⟩, idx, ?_⟩
                dsimp only [blkSiteExtractor]; rw [dite_eq_left hnz]
                apply extractorFires_unitZero
                · simp only [Option.bind_eq_bind]
                  show (do let c ← blkSlotCur P s t0 k blkU1NzList[idx.val].1; some (drawTrAt P.H c.tr blkU1NzList[idx.val].2)) = _
                  rw [hpi, hCurSlot]; rfl
                · have hlt : blkU1NzList[idx.val].2 < (StageV.atLog v.P v.P.endpointLogN).draws i :=
                    blkNz_lt P k i blkU1NzList[idx.val] (List.getElem_mem hnz) hpi
                  rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
                  exact hpz
              · obtain ⟨cl', rs', hclOk⟩ := SlotClaimsHonest.blk_sel_claims_ok P k v.P.endpointLogN i lane hsel
                  (histOf bga.1 bga.2.1 bga.2.2 cur.recs) r'.draws df hdfOk (StageV.atLog v.P v.P.endpointLogN)
                  r'.rho r'.es r'.terms cur.acc.claims
                rw [hclOk] at hclErr; cases hclErr
            · rw [hab] at hJsOk hChk
              obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
              rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
              · rw [hselOk] at hChkErr; cases hChkErr
              · rw [hPushOk] at hPushNone; cases hPushNone


/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the block slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(19, 1, 4), (19, 1, 4), (7, 1, 3), (14, 1, 4), (19, 1, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (10, 2, 3),
    (10, 2, 3), (12, 1, 2), (12, 1, 2), (12, 1, 2), (14, 1, 2), (19, 1, 5), (19, 1, 4), (17, 1, 4), (19, 1, 4),
    (21, 1, 5), (14, 1, 3), (14, 1, 2), (19, 1, 2), (19, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      HonestSampleDetOkG3 P t0 s → ∀ k : Fin blocks,
        MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun _ _ _ h k => h.hBlkMHonest k), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkCoverG1C
