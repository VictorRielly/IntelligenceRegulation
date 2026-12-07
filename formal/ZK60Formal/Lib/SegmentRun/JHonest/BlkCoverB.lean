/-
The block cursor cover restated against `HonestDetOkB.HonestSampleDetOkB` and the temporary tower input
`HonestTowerInput.TowerOkJ` (`blk_cover_of_detOkB`).

At a reachable block state whose step refuses, some block site extractor (`InstalledCover28Blk.blkSiteExtractor`, the
family the sealed bound counts) fires. The proof is `InstalledCover28Blk.blk_cover_of_detOk`'s with:
* the slot-loop branch from `BlkCoverB1.blk_loopErr_coverB` (`jSlotClaims` by `SlotClaimsHonest.blk_sel_claims_ok`);
* the tower refusal closed by `hTowerOk.blk` (the only premise carrying a conclusion; tower-completeness lane);
* the writer refusal closed by `BlockEncodeHonest.blk_encode_ok` at the producer's own slots, mask opening and tower
  bytes (no clause over other proof objects).
Non-vacuity: the original cover's fixture (`InstalledCover28Blk.nonVacuity`); here, the hTowerOk interface's own
fixture (`HonestTowerInput.nonVacuity`) restated.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkB
import ZK60Formal.Lib.SegmentRun.JHonest.BlkCoverB1
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInput
import ZK60Formal.Lib.SegmentRun.JHonest.BlockEncodeHonest
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkCoverB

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
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkB (HonestSampleDetOkB)
open private blkSlotCur blk_v_rev2 blk_v_twOk blk_v_preChecks blk_v_slotsLen blk_v_maskPath blk_v_maskVerify blk_ro_m blk_jBga_mkCore blk_jHdr_mkCore from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JHonest.BlkCoverB1

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

section BlockLiftB

theorem blk_proveLoopOk_contradictB (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (hSOk : HonestSampleDetOkB P t0 s) (hTowerOk : HonestTowerInput.TowerOkJ P t0 s)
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
          hkeySt hAg hExp hLen hInv
        dsimp only at hDet
        rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
        have hTw0 := hTowerOk.blk k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv
        dsimp only at hTw0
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
        have hTwPost := hTw0 slots state hloopOk src va vh hOpenInp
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
                    hTwPost (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2
                  dsimp only [core, InstalledCover28.blockCore] at hTbOk hTwStep
                  rcases hTwRest with ⟨e7, hTbErr⟩ | ⟨tb', hTbOk', hTwNone | hBadCl⟩
                  · rw [hTbOk] at hTbErr; cases hTbErr
                  · rw [hTbOk] at hTbOk'
                    rw [← Except.ok.inj hTbOk'] at hTwNone
                    rw [hTwStep] at hTwNone; cases hTwNone
                  · simp [hInpNil, hOutNil] at hBadCl


theorem blk_encode_contradictB (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed) (eEmit : String)
    (hr : RunReady P s t0 (.block k) st) (hSOk : HonestSampleDetOkB P t0 s)
    (f : JFrame) (pairs : LivePairs) (census : Census) (ending : Tr)
    (hBlkOk : OwnedBlock.prove P.H (cfgAlgs P).middle ((cfgAlgs P).blockRoots s) ((cfgAlgs P).blockOpen s)
        ((cfgAlgs P).blockSlot s) k
        { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
          binding := st.binding, root := st.root, joint := st.joint, owner := st.owner } =
      .ok (f, pairs, census, ending))
    (hEncErr : BlockWire.encodeInstalledJBlock P.H P.stageTag ((cfgAlgs P).middle k).P.geom
        ((cfgAlgs P).middle k).revision2 k f st.binding (posTag P.H st.transcript) (posTag P.H ending) = .error eEmit) :
    False := by
      have hrReady : StateReady s.prepared s.unusedJoint t0 (.block k) st := hr
      have hkeySt : st.transcript.key = t0.key := hrReady.keyed
      have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
      have hExp : st.owner.pairs.next = expectedPairs (.block k) := hrReady.pairsCount
      have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
      have hInv : CensusInv st.joint.census := hrReady.censusInv
      have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
      have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census
        hkeySt hAg hExp hLen hInv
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
      have hRev2 := blk_v_rev2 P k
      have hTwOk := blk_v_twOk P k
      have hPreOk := blk_v_preChecks P k
      have hSlotsLen := blk_v_slotsLen P k
      unfold OwnedBlock.prove liftLocal asCore at hBlkOk
      dsimp only at hBlkOk
      rw [ite_eq_right (by rw [hRev2]; decide)] at hBlkOk
      simp only [hPreOk, Bind.bind, Except.bind] at hBlkOk
      rw [ite_eq_right (by rw [hTwOk]; decide)] at hBlkOk
      rw [hSrcEq, hSlotsLen] at hBlkOk
      cases hlp : OwnedSchedule.proveLoop P.H ((cfgAlgs P).middle k).P
          (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
          ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 with
      | error _ =>
        dsimp only [v, ro, skim, trAbs, bga, core, cur0, InstalledCover28.blockCore] at hlp
        rw [hlp] at hBlkOk; cases hBlkOk
      | ok sl =>
        rcases sl with ⟨slots, state⟩
        have hlp' := hlp
        dsimp only [v, ro, skim, trAbs, bga, core, cur0, InstalledCover28.blockCore] at hlp'
        rw [hlp'] at hBlkOk; dsimp only at hBlkOk
        let core' : Core :=
          { aRoot := core.aRoot, hRoot := core.hRoot, maskRoot := core.maskRoot, slots := slots,
            maskOpen := core.maskOpen, aOpen := core.aOpen, hOpen := core.hOpen }
        cases hjb : J.Blk.jBlockSlots P.H ((cfgAlgs P).middle k) k.val core' trAbs with
        | error _ =>
          dsimp only [core', v, ro, skim, trAbs, bga, core, InstalledCover28.blockCore] at hjb
          rw [hjb] at hBlkOk; cases hBlkOk
        | ok native =>
          have hjb' := hjb
          dsimp only [core', v, ro, skim, trAbs, bga, core, InstalledCover28.blockCore] at hjb'
          rw [hjb'] at hBlkOk; dsimp only at hBlkOk
          cases hrd : OwnedEndpoints.readSlots state native.2 with
          | error _ => rw [hrd] at hBlkOk; cases hBlkOk
          | ok st1 =>
            rw [hrd] at hBlkOk; dsimp only at hBlkOk
            by_cases hlen : (st1.acc.fs ++ st1.acc.hostFs).length ≠ v.P.nFunctionals
            · rw [ite_eq_left hlen] at hBlkOk; cases hBlkOk
            · rw [ite_eq_right hlen] at hBlkOk
              cases hmk : ((cfgAlgs P).blockOpen s k).mask core.maskRoot (st1.acc.fs ++ st1.acc.hostFs) st1.tr with
              | error _ =>
                dsimp only [ro, skim, bga, core, InstalledCover28.blockCore] at hmk
                rw [hmk] at hBlkOk; cases hBlkOk
              | ok maskProof =>
                have hmk' := hmk
                dsimp only [ro, skim, bga, core, InstalledCover28.blockCore] at hmk'
                rw [hmk'] at hBlkOk; dsimp only at hBlkOk
                cases hdp : pathsDepth "M" v.P.maskPath 0 maskProof.columns with
                | error _ =>
                  dsimp only [v] at hdp
                  rw [hdp] at hBlkOk; cases hBlkOk
                | ok _ =>
                  have hdp' := hdp
                  dsimp only [v] at hdp'
                  rw [hdp'] at hBlkOk; dsimp only at hBlkOk
                  cases hmv : v.P.maskVerify P.H core.maskRoot (st1.acc.fs ++ st1.acc.hostFs) maskProof st1.tr with
                  | error _ =>
                    dsimp only [v, ro, skim, bga, core, InstalledCover28.blockCore] at hmv
                    rw [hmv] at hBlkOk; cases hBlkOk
                  | ok afterMask =>
                    have hmv' := hmv
                    dsimp only [v, ro, skim, bga, core, InstalledCover28.blockCore] at hmv'
                    rw [hmv'] at hBlkOk; dsimp only at hBlkOk
                    cases hop : OwnedBlock.openingInput v.srcEval st1.acc.claims.a (st1.acc.claims.h ++ [v.P.logupSumClaim]) with
                    | error _ =>
                      dsimp only [v] at hop
                      rw [hop] at hBlkOk; cases hBlkOk
                    | ok svh =>
                      rcases svh with ⟨src', va', vh'⟩
                      have hop' := hop
                      dsimp only [v] at hop'
                      rw [hop'] at hBlkOk; dsimp only at hBlkOk
                      cases htwb : ((cfgAlgs P).blockOpen s k).tower bga core.aRoot core.hRoot src' va' vh' afterMask with
                      | error _ =>
                        dsimp only [ro, skim, bga, core, InstalledCover28.blockCore] at htwb
                        rw [htwb] at hBlkOk; cases hBlkOk
                      | ok towerBytes =>
                        have htwb' := htwb
                        dsimp only [ro, skim, bga, core, InstalledCover28.blockCore] at htwb'
                        rw [htwb'] at hBlkOk; dsimp only at hBlkOk
                        cases hts : towerStep P.H v core.aRoot core.hRoot st1.acc.claims.a
                            (st1.acc.claims.h ++ [v.P.logupSumClaim]) towerBytes afterMask with
                        | none =>
                          dsimp only [v, ro, skim, bga, core, InstalledCover28.blockCore] at hts
                          rw [hts] at hBlkOk; cases hBlkOk
                        | some et =>
                          have hts' := hts
                          dsimp only [v, ro, skim, bga, core, InstalledCover28.blockCore] at hts'
                          rw [hts'] at hBlkOk; dsimp only at hBlkOk
                          by_cases hclEmpty : (!st1.acc.claims.inp.isEmpty || !st1.acc.claims.out.isEmpty) = true
                          · rw [ite_eq_left hclEmpty] at hBlkOk; cases hBlkOk
                          · rw [ite_eq_right hclEmpty] at hBlkOk
                            have hfEq := (Prod.mk.inj (Except.ok.inj hBlkOk)).1
                            have hendEq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hBlkOk)).2).2).2
                            have hn : core'.slots.length =
                                (ZK60.J.Run.jPk P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).geom.slots.length := by
                              have h23 := InEncodeHonest.proveLoop_length P.H _ _ _ _ _ _ _ _ _ 23 0 _ slots state hlp
                              exact h23.trans (blk_v_slotsLen P k).symm
                            obtain ⟨bytes, hBytes⟩ := BlockEncodeHonest.blk_encode_ok P.H P.stageTag shdP_U shdP_hbij
                              P.towerTags P.blockKey 21 P.ioIn P.ioOut P.checkOpening P.statement BlockSources.mapShieldClaims
                              k (s.middle k).mask core' trAbs (st1.acc.fs ++ st1.acc.hostFs) st1.tr maskProof
                              st1.acc.claims.a (st1.acc.claims.h ++ [v.P.logupSumClaim]) towerBytes afterMask et
                              st.binding (posTag P.H st.transcript) (posTag P.H et) hn ⟨native, hjb⟩ hmk hts
                            have hf : f = ⟨core'.aRoot, core'.hRoot, core'.maskRoot, core'.slots, maskProof, towerBytes⟩ := by
                              rw [← hfEq]
                              rfl
                            have he : ending = et := by rw [← hendEq]
                            rw [hf, he] at hEncErr
                            have h2 := hBytes.symm.trans hEncErr
                            cases h2

theorem blk_cover_of_detOkB (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (htr : TraceReachable P s t0 (.block k) st)
    (_hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOkB P t0 s) (hTowerOk : HonestTowerInput.TowerOkJ P t0 s)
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
      hkeySt hAg hExp hLen hInv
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
        exact blk_loopErr_coverB P t0 k s st hr htrace hSOk hloopErr
      · rw [hSrcEq, hSlotsLen] at hloopOk
        exact absurd hBlkRest (blk_proveLoopOk_contradictB P t0 k s st hr hSOk hTowerOk slots state hloopOk)
    · exact absurd hEncErr (blk_encode_contradictB P t0 k s st eEmit hr hSOk f pairs census ending hBlkOk)


end BlockLiftB

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises keyed := keyed = true
  honestAccepts keyed := (ProverBlockTower.miniatureBlockRead keyed).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := HonestTowerInput.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.BlkCoverB
