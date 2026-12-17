/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `BlkCoverGK` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

The block cursor cover restated against `HonestDetOkGC.HonestSampleDetOkG3` (copies of `BlkCoverK`, FINDING 7: `hBlkDet` read under `blkAlphaGoodAt`; `blk_cover_of_detOkGA` adds the `α` site), the corrected tower input
`HonestTowerInputK.TowerOkJK` and the tower witness facts `HonestTowerFacts.TowerFactsJ` (`blk_cover_of_detOkG`).

`BlkCoverB.blk_cover_of_detOkG` with the superseded `HonestTowerInput.TowerOkJ` replaced: the tower refusal is closed by
`hTowerOk.blk` at the producer's own mask transcript, which is keyed (the mask check and the slot loop keep the key of
the run's transcript, `maskField_key`, `jStSlotsLoop_key`), with the block sources' commitment, true and well-formed
source claims (`TowerFactsJ.blkCommit`, `blkClaims`) and shaped coins (`blkCoins`). The slot-loop branch is
`BlkCoverB1.blk_loopErr_coverG`, the writer branch `BlkCoverB.blk_encode_contradictG` (neither reads the tower input).

Non-vacuity: the original cover's fixture (`InstalledCover28Blk.nonVacuity`); here, the coin-shape field read from the
facts.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverGC
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerFacts

import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkCoverGKC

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
open ZK60.Lib.SegmentRun.JHonest.BlkCoverG1C
open ZK60.Lib.SegmentRun.JHonest.BlkCoverGC (blk_encode_contradictG)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.HonestTowerFacts


private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

section BlockLiftK

theorem blk_proveLoopOk_contradictGK (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (hSOk : HonestSampleDetOkG3 P t0 s) (hgood : blkAlphaGoodAt P s k st.transcript) (hTowerOk : TowerOkJK P t0 s)
    (hFacts : TowerFactsJ P t0 s)
    (slots : List SlotProof) (state : OwnedSchedule.SlotCursor)
    (hloopOk : OwnedSchedule.proveLoop P.H ((cfgAlgs P).middle k).P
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
          pairs := st.owner.pairs, census := st.joint.census } = .ok (slots, state))
    (hBlkRest :
      (∃ e, J.Blk.jBlockSlots P.H ((cfgAlgs P).middle k) k.val
          { aRoot := ((cfgAlgs P).blockRoots s k).a,
            hRoot := ((cfgAlgs P).blockRoots s k).h
              (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                (jStageAbsC P.H P.blockDigest k.val st.transcript)).1,
            maskRoot := ((cfgAlgs P).blockRoots s k).m,
            slots := slots,
            maskOpen := { q := [], prox := [], columns := [] },
            aOpen := emptyOZ,
            hOpen := emptyOZ }
          (jStageAbsC P.H P.blockDigest k.val st.transcript) = .error e) ∨
      ∃ native,
        J.Blk.jBlockSlots P.H ((cfgAlgs P).middle k) k.val
          { aRoot := ((cfgAlgs P).blockRoots s k).a,
            hRoot := ((cfgAlgs P).blockRoots s k).h
              (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                (jStageAbsC P.H P.blockDigest k.val st.transcript)).1,
            maskRoot := ((cfgAlgs P).blockRoots s k).m,
            slots := slots,
            maskOpen := { q := [], prox := [], columns := [] },
            aOpen := emptyOZ,
            hOpen := emptyOZ }
          (jStageAbsC P.H P.blockDigest k.val st.transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots state native.2 = .error e) ∨
         ∃ st1, OwnedEndpoints.readSlots state native.2 = .ok st1 ∧
           (¬ (st1.acc.fs ++ st1.acc.hostFs).length = ((cfgAlgs P).middle k).P.nFunctionals ∨
            (∃ e, ((cfgAlgs P).blockOpen s k).mask ((cfgAlgs P).blockRoots s k).m (st1.acc.fs ++ st1.acc.hostFs) st1.tr = .error e) ∨
            ∃ maskProof,
              ((cfgAlgs P).blockOpen s k).mask ((cfgAlgs P).blockRoots s k).m (st1.acc.fs ++ st1.acc.hostFs) st1.tr = .ok maskProof ∧
              ((∃ e, pathsDepth "M" ((cfgAlgs P).middle k).P.maskPath 0 maskProof.columns = .error e) ∨
               (∃ e, ((cfgAlgs P).middle k).P.maskVerify P.H ((cfgAlgs P).blockRoots s k).m
                  (st1.acc.fs ++ st1.acc.hostFs) maskProof st1.tr = .error e) ∨
               ∃ afterMask,
                 ((cfgAlgs P).middle k).P.maskVerify P.H ((cfgAlgs P).blockRoots s k).m
                    (st1.acc.fs ++ st1.acc.hostFs) maskProof st1.tr = .ok afterMask ∧
                 ((∃ e, OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval st1.acc.claims.a
                      (st1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .error e) ∨
                  ∃ src va vh,
                    OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval st1.acc.claims.a
                      (st1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh) ∧
                    ((∃ e, ((cfgAlgs P).blockOpen s k).tower
                        (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                          ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                          (jStageAbsC P.H P.blockDigest k.val st.transcript)).1
                        ((cfgAlgs P).blockRoots s k).a
                        (((cfgAlgs P).blockRoots s k).h
                          (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                            ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                            (jStageAbsC P.H P.blockDigest k.val st.transcript)).1)
                        src va vh afterMask = .error e) ∨
                     ∃ tb,
                       ((cfgAlgs P).blockOpen s k).tower
                          (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                            ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                            (jStageAbsC P.H P.blockDigest k.val st.transcript)).1
                          ((cfgAlgs P).blockRoots s k).a
                          (((cfgAlgs P).blockRoots s k).h
                            (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                              ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                              (jStageAbsC P.H P.blockDigest k.val st.transcript)).1)
                          src va vh afterMask = .ok tb ∧
                       (towerStep P.H ((cfgAlgs P).middle k) ((cfgAlgs P).blockRoots s k).a
                          (((cfgAlgs P).blockRoots s k).h
                            (jBga P.H ((cfgAlgs P).middle k) (InstalledCover28.blockCore ((cfgAlgs P).blockRoots s k).a
                              ((cfgAlgs P).blockRoots s k).a ((cfgAlgs P).blockRoots s k).m)
                              (jStageAbsC P.H P.blockDigest k.val st.transcript)).1)
                          st1.acc.claims.a (st1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) tb afterMask = none ∨
                        (!st1.acc.claims.inp.isEmpty || !st1.acc.claims.out.isEmpty) = true))))))) :
    False := by
        have hrReady : StateReady s.prepared s.unusedJoint t0 (.block k) st := hr
        have hkeySt : st.transcript.key = t0.key := hrReady.keyed
        have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
        have hExp : st.owner.pairs.next = expectedPairs (.block k) := hrReady.pairsCount
        have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
        have hInv : CensusInv st.joint.census := hrReady.censusInv
        have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census
          hkeySt hAg hExp hLen hInv hgood
        dsimp only at hDet
        rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
        have hTw0 := hTowerOk.blk k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv
        have hF0 := hFacts.blkClaims k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv
        have hC0 := hFacts.blkCommit k st.transcript hkeySt
        dsimp only at hTw0 hF0 hC0
        set v := (cfgAlgs P).middle k
        set ro := (cfgAlgs P).blockRoots s k
        set skim := InstalledCover28.blockCore ro.a ro.a ro.m
        set trAbs := jStageAbsC P.H P.blockDigest k.val st.transcript
        set bga := (jBga P.H v skim trAbs).1
        set core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
        let cur0 : OwnedSchedule.SlotCursor :=
          { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs,
            pairs := st.owner.pairs, census := st.joint.census }
        have hSlotsLen := blk_v_slotsLen P k
        obtain ⟨hfsLen, hmTrue, hInpNil, hOutNil, ⟨src, va, vh, hOpenInp⟩⟩ := hPostDet slots state hloopOk
        obtain ⟨ca, ch, hca, hch⟩ := hC0
        obtain ⟨hTA, hTH, hWF⟩ := hF0 slots state hloopOk src va vh hOpenInp ca ch hca hch
        have hTwPost := hTw0 slots state hloopOk src va vh hOpenInp ca ch hca hch hTA hTH hWF (hFacts.blkCoins k)
        have hStSlots : jStSlotsLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) bga.1 bga.2.1 bga.2.2
            [] 0 slots {} [] cur0.tr = .ok (state.recs, state.acc, state.emitted, state.tr) := by
          have hrb := OwnedSchedule.proveLoop_readback P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val)
            ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
            (fun i hi => hdDeg i (by rw [hSlotsLen] at hi; exact hi)) 23 0 cur0 slots state
            (by rw [hSlotsLen]) hLoopArith hloopOk
          exact hrb
        have hjSlots : jSlotsLoop P.H v.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr =
            .ok (state.recs, state.acc, state.emitted, state.tr) :=
          OwnedSchedule.ownBlock_accept_loop P.H v.P k.val bga.1 bga.2.1 bga.2.2 slots [] 0 {} [] cur0.tr _ hStSlots
        let core' : Core :=
          { aRoot := core.aRoot, hRoot := core.hRoot, maskRoot := core.maskRoot, slots := slots,
            maskOpen := core.maskOpen, aOpen := core.aOpen, hOpen := core.hOpen }
        have hjBlockOk : J.Blk.jBlockSlots P.H v k.val core' trAbs =
            .ok (bga, state.recs, state.acc, state.emitted, state.tr) := by
          unfold J.Blk.jBlockSlots
          dsimp only
          have hbgaEq : (jBga P.H v core' trAbs).1 = bga :=
            blk_jBga_mkCore P.H v core.aRoot ro.a core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
          have hhdrEq : jHdr P.H v core' trAbs = cur0.tr :=
            blk_jHdr_mkCore P.H v core.aRoot core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
          dsimp only [core'] at hbgaEq hhdrEq
          rw [hbgaEq, hhdrEq]
          change (match jSlotsLoop P.H v.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr with
            | Except.ok r => Except.ok (bga, r)
            | Except.error e => Except.error e) = _
          rw [hjSlots]
        have hReadOk : OwnedEndpoints.readSlots state (state.recs, state.acc, state.emitted, state.tr) = .ok state := by
          simp [OwnedEndpoints.readSlots]
        dsimp only [core', core, InstalledCover28.blockCore] at hjBlockOk
        rcases hBlkRest with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
        · rw [hjBlockOk] at hjErr; cases hjErr
        · rw [hjBlockOk] at hjEq
          rw [← Except.ok.inj hjEq] at hNatRest
          rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨st1, hRdEq, hSt1Rest⟩
          · rw [hReadOk] at hRdErr; cases hRdErr
          · rw [hReadOk] at hRdEq
            rw [← Except.ok.inj hRdEq] at hSt1Rest
            set fs := state.acc.fs ++ state.acc.hostFs
            have hDm : ((cfgAlgs P).blockOpen s k).mask core.maskRoot fs state.tr =
                .ok (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1 :=
              maskFrom_ok P.H P.stageTag 23 (s.middle k).mask core.maskRoot fs state.tr rfl
            have hmp := blk_v_maskPath P k
            have hDepth : pathsDepth "M" v.P.maskPath 0
                (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1.columns = .ok () := by
              rw [hmp]
              exact HonestOpen.bMask_pathsDepth P.H P.stageTag shdP_U shdP_hbij "M" (s.middle k).mask 23 fs state.tr 0
            have hmVer : v.P.maskVerify P.H core.maskRoot fs
                (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1 state.tr =
                .ok (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 := by
              have h1 := HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU (s.middle k).mask 23
                (hSOk.hBlkMHonest k) fs hmTrue state.tr
              have hmv := blk_v_maskVerify P k
              have hcoreM : core.maskRoot = rootOf P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) := blk_ro_m P s k
              rw [hmv, hcoreM]; exact h1
            have hKeyAfter : (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2.key.isSome =
                true := by
              have h := hmVer
              change (jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).maskVerify P.H _ fs _ state.tr =
                .ok _ at h
              rw [jPk_hPm] at h
              rw [maskField_key P.H P.stageTag 23 _ fs _ state.tr _ h,
                jStSlotsLoop_key P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) bga.1 bga.2.1 bga.2.2
                  [] 0 slots {} [] cur0.tr _ _ _ _ hStSlots]
              have hk0 : cur0.tr.key = st.transcript.key := rfl
              rw [hk0]
              exact hrReady.keySome
            dsimp only [core, InstalledCover28.blockCore] at hDm hmVer
            rcases hSt1Rest with hfsNe | ⟨e3, hMErr⟩ | ⟨maskProof, hMOk, hmRest⟩
            · exact absurd hfsLen hfsNe
            · rw [hDm] at hMErr; cases hMErr
            · rw [hDm] at hMOk
              rw [← Except.ok.inj hMOk] at hmRest
              rcases hmRest with ⟨e4, hDpErr⟩ | ⟨e5, hMVErr⟩ | ⟨afterMask, hMVOk, hamRest⟩
              · rw [hDepth] at hDpErr; cases hDpErr
              · rw [hmVer] at hMVErr; cases hMVErr
              · rw [hmVer] at hMVOk
                rw [← Except.ok.inj hMVOk] at hamRest
                rcases hamRest with ⟨e6, hOpErr⟩ | ⟨src', va', vh', hOpOk, hTwRest⟩
                · rw [hOpenInp] at hOpErr; cases hOpErr
                · rw [hOpenInp] at hOpOk
                  have hSV := (Except.ok.inj hOpOk).symm
                  have hsrc : src' = src := congrArg Prod.fst hSV
                  have hva : va' = va := congrArg (fun p => p.2.1) hSV
                  have hvh : vh' = vh := congrArg (fun p => p.2.2) hSV
                  subst hsrc; subst hva; subst hvh
                  obtain ⟨tb, et, hTbOk, hTwStep⟩ :=
                    hTwPost (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 hKeyAfter
                  dsimp only [core, InstalledCover28.blockCore] at hTbOk hTwStep
                  rcases hTwRest with ⟨e7, hTbErr⟩ | ⟨tb', hTbOk', hTwNone | hBadCl⟩
                  · rw [hTbOk] at hTbErr; cases hTbErr
                  · rw [hTbOk] at hTbOk'
                    rw [← Except.ok.inj hTbOk'] at hTwNone
                    rw [hTwStep] at hTwNone; cases hTwNone
                  · simp [hInpNil, hOutNil] at hBadCl


theorem blk_cover_of_detOkG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (htr : TraceReachable P s t0 (.block k) st)
    (_hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s) (hgood : blkAlphaGoodAt P s k st.transcript) (hTowerOk : TowerOkJK P t0 s)
    (hFacts : TowerFactsJ P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step (.block k) s st = .error ()) :
    ∃ kind idx, extractorFires P (blkSiteExtractor P t0 k kind idx) s := by
  have htrace : traceStateAt P s t0 (.block k) = some st := traceStateAt_of_traceReachable (by simp) htr
  change Except.mapError (fun _ => ())
      (WireRun.emitBlock P.H P.stageTag P.blockDigest (fun k => ((cfgAlgs P).middle k).P.geom)
        (fun k => ((cfgAlgs P).middle k).revision2)
        (OwnedBlock.prove P.H (cfgAlgs P).middle ((cfgAlgs P).blockRoots s) ((cfgAlgs P).blockOpen s)
          ((cfgAlgs P).blockSlot s)) k st) = .error () at hstep
  cases hemit : WireRun.emitBlock P.H P.stageTag P.blockDigest (fun k => ((cfgAlgs P).middle k).P.geom)
      (fun k => ((cfgAlgs P).middle k).revision2)
      (OwnedBlock.prove P.H (cfgAlgs P).middle ((cfgAlgs P).blockRoots s) ((cfgAlgs P).blockOpen s)
        ((cfgAlgs P).blockSlot s)) k st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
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
    have hRev2 := blk_v_rev2 P k
    have hTwOk := blk_v_twOk P k
    have hPreOk := blk_v_preChecks P k
    have hSlotsLen := blk_v_slotsLen P k
    rcases emitBlock_refuses_of_ready P.H P.stageTag P.blockDigest _ _ _ k
        s.prepared s.unusedJoint t0 st hr eEmit hemit with ⟨e1, hBlk⟩ | ⟨f, pairs, census, ending, hBlkOk, hEncErr⟩
    · rcases InstalledCover28.ownedBlock_prove_refuses P.H (cfgAlgs P).middle ((cfgAlgs P).blockRoots s)
          ((cfgAlgs P).blockOpen s) ((cfgAlgs P).blockSlot s) k
          { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
            binding := st.binding, root := st.root, joint := st.joint, owner := st.owner } e1 hBlk with
          hPre | hloopErr | ⟨slots, state, hloopOk, hBlkRest⟩
      · rcases hPre with hrev | ⟨e0, hpreErr⟩ | htw
        · rw [hRev2] at hrev; cases hrev
        · rw [hPreOk] at hpreErr; cases hpreErr
        · rw [hTwOk] at htw; cases htw
      · rw [hSrcEq, hSlotsLen] at hloopErr
        exact blk_loopErr_coverG P t0 k s st hr htrace hSOk hgood hloopErr
      · rw [hSrcEq, hSlotsLen] at hloopOk
        exact absurd hBlkRest (blk_proveLoopOk_contradictGK P t0 k s st hr hSOk hgood hTowerOk hFacts slots state hloopOk)
    · exact absurd hEncErr (blk_encode_contradictG P t0 k s st eEmit hr hSOk hgood f pairs census ending hBlkOk)


/-- **The block cover on the guarded predicate** (FINDING 7), in the site family with the block `α` sites: off the
guard the block's `α` site fires (`BlkAlphaSiteJ.blkAlpha_fires`); on it, the guarded cover's site, which fires in the
new family too (`BlkAlphaSiteJ.firesA_of_fires`). -/
theorem blk_cover_of_detOkGA (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (htr : TraceReachable P s t0 (.block k) st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkG3 P t0 s) (hTowerOk : TowerOkJK P t0 s)
    (hFacts : TowerFactsJ P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step (.block k) s st = .error ()) :
    ∃ kind idx, extractorFires P (BlkAlphaSiteJ.siteExtractorA P t0 (.block k) kind idx) s := by
  by_cases hgood : blkAlphaGoodAt P s k st.transcript
  · obtain ⟨kind, idx, hf⟩ := blk_cover_of_detOkG P t0 k s st hr htr hPOk hSOk hgood hTowerOk hFacts hstep
    exact ⟨kind, idx, BlkAlphaSiteJ.firesA_of_fires P t0 (.block k) kind idx s hf⟩
  · have htrace : traceStateAt P s t0 (.block k) = some st := traceStateAt_of_traceReachable (by simp) htr
    exact ⟨5, BlkAlphaSiteJ.alphaIdx k, BlkAlphaSiteJ.blkAlpha_fires P t0 k s st htrace hgood⟩

end BlockLiftK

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
      TowerFactsJ P t0 s → ∀ k : Fin blocks,
        TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ P)) (ZK60.J.Blk.jCfgV2 P.blockKey 21).later (s.middle k).tower) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun _ _ _ h k => h.blkCoins k), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkCoverGKC
