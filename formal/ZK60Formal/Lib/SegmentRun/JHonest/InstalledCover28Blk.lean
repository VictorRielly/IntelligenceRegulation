/-
Block `0..25` stage site extractors and deterministic refusal cover (`blk_cover_of_detOk`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk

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

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

private noncomputable def blkSlotCur (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (k : Fin blocks) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAt P s t0 (.block k)
  let inBlock : WireRun.RunState ProverTower.Committed :=
    { cursor := st.cursor
      transcript := jStageAbsC P.H P.blockDigest k.val st.transcript
      binding := st.binding
      root := st.root
      joint := st.joint
      owner := st.owner }
  let v := (cfgAlgs P).middle k
  let ro := (cfgAlgs P).blockRoots s k
  let skim := InstalledCover28.blockCore ro.a ro.a ro.m
  let bga := (jBga P.H v skim inBlock.transcript).1
  let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
  let beforeSlots := jHdr P.H v core inBlock.transcript
  let st0 : OwnedSchedule.SlotCursor :=
    { recs := [], acc := {}, emitted := [], tr := beforeSlots, pairs := inBlock.owner.pairs, census := inBlock.joint.census }
  proveSlotCursor P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
    inBlock.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 i 0 st0

noncomputable def blkSiteExtractor (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ => idx.elim0
  | ⟨1, _⟩ => idx.elim0
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let cur ← blkSlotCur P s t0 k idx.val
      let v := (cfgAlgs P).middle k
      let Q := StageV.atLog v.P v.P.endpointLogN
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 6
      let j := idx.val % 6
      if hi : i < 23 then do
        let st ← traceStateAt P s t0 (.block k)
        let inBlock : WireRun.RunState ProverTower.Committed :=
          { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
            binding := st.binding, root := st.root, joint := st.joint, owner := st.owner }
        let v := (cfgAlgs P).middle k
        let ro := (cfgAlgs P).blockRoots s k
        let skim := InstalledCover28.blockCore ro.a ro.a ro.m
        let bga := (jBga P.H v skim inBlock.transcript).1
        let cur ← blkSlotCur P s t0 k i
        let Q := StageV.atLog v.P v.P.endpointLogN
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf bga.1 bga.2.1 bga.2.2 cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match Blk.selected k.val i with
            | none => (cfgAlgs P).blockSlot s k i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).blockSlot s k i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < blkU1NzList.length then
      let p := blkU1NzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← blkSlotCur P s t0 k p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ => zeroExtractor (2 ^ 17)
  | ⟨6, _⟩ => zeroExtractor (2 ^ 20 * 2 ^ 40)

theorem blkSiteExtractor_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (kind : Fin 7) (idx : Fin (cursorSiteCounts (.block k) kind)) :
    (blkSiteExtractor P t0 k kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · exact idx.elim0
  · exact idx.elim0
  · simp [blkSiteExtractor, unitZeroExtractor, kPer]
  · simp [blkSiteExtractor, unitDegExtractor, kPer]
  · dsimp only [blkSiteExtractor]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [blkSiteExtractor, zeroExtractor, kPer]
  · simp [blkSiteExtractor, zeroExtractor, kPer]

section BlockLift
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

private theorem blk_v_rev2 (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).revision2 = true := rfl

private theorem blk_v_twOk (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).towerOk = true := rfl

private theorem blk_v_preChecks (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.preChecks = .ok () := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
    J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
  dsimp only
  cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
  | none => rfl
  | some _ =>
    cases P.statement.blks[min k.val 25]? with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

private theorem blk_v_slotsLen (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.geom.slots.length = 23 := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
    J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
  dsimp only
  cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
  | none => rfl
  | some _ =>
    cases P.statement.blks[min k.val 25]? with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

private theorem blk_v_maskPath (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.maskPath = 12 := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
    J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
  dsimp only
  cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
  | none => rfl
  | some _ =>
    cases P.statement.blks[min k.val 25]? with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

private theorem blk_v_maskVerify (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.maskVerify = maskField P.stageTag 23 := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
    J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
  dsimp only
  cases RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
  | none => rfl
  | some _ =>
    cases P.statement.blks[min k.val 25]? with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

private theorem blk_ro_m (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) :
    ((cfgAlgs P).blockRoots s k).m = rootOf P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) := rfl

private theorem blk_jBga_mkCore (H : HIn → Dig)
    (v : JParams B6b.TowerExec.BlockSrc B6b.TowerExec.FirstRungP)
    (a h h' m : Dig) (slots : List SlotProof) (mo : Block.MaskOpening) (ao ho : Block.OpeningZk) (trAbs : Tr) :
    (jBga H v { aRoot := a, hRoot := h', maskRoot := m, slots := slots, maskOpen := mo, aOpen := ao, hOpen := ho } trAbs).1 =
      (jBga H v (InstalledCover28.blockCore a h m) trAbs).1 := rfl

private theorem blk_jHdr_mkCore (H : HIn → Dig)
    (v : JParams B6b.TowerExec.BlockSrc B6b.TowerExec.FirstRungP)
    (a h m : Dig) (slots : List SlotProof) (mo : Block.MaskOpening) (ao ho : Block.OpeningZk) (trAbs : Tr) :
    jHdr H v { aRoot := a, hRoot := h, maskRoot := m, slots := slots, maskOpen := mo, aOpen := ao, hOpen := ho } trAbs =
      jHdr H v (InstalledCover28.blockCore a h m) trAbs := rfl

private theorem blk_loopErr_cover (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st)
    (htrace : traceStateAt P s t0 (.block k) = some st)
    (hSOk : HonestSampleDetOk P t0 s)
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
        have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census st.binding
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
        obtain ⟨hRt, hSelDet, hClmDet⟩ := hCursorDet i hi cur hcur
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
                  ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨_, e, hclErr⟩⟩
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
              · obtain ⟨cl', rs', hclOk⟩ := hClmDet lane df r'.rho r'.es r'.terms cur.acc.claims hsel
                rw [hclOk] at hclErr; cases hclErr
            · rw [hab] at hJsOk hChk
              obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
              rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
              · rw [hselOk] at hChkErr; cases hChkErr
              · rw [hPushOk] at hPushNone; cases hPushNone

private theorem blk_proveLoopOk_contradict (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (hSOk : HonestSampleDetOk P t0 s)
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
        have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census st.binding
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
        have hSlotsLen := blk_v_slotsLen P k
        obtain ⟨hfsLen, hmTrue, hInpNil, hOutNil, ⟨src, va, vh, hOpenInp, hTwPost⟩⟩ := hPostDet slots state hloopOk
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
                  obtain ⟨tb, et, hTbOk, hTwStep, _⟩ :=
                    hTwPost (bMask P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2
                  dsimp only [core, InstalledCover28.blockCore] at hTbOk hTwStep
                  rcases hTwRest with ⟨e7, hTbErr⟩ | ⟨tb', hTbOk', hTwNone | hBadCl⟩
                  · rw [hTbOk] at hTbErr; cases hTbErr
                  · rw [hTbOk] at hTbOk'
                    rw [← Except.ok.inj hTbOk'] at hTwNone
                    rw [hTwStep] at hTwNone; cases hTwNone
                  · simp [hInpNil, hOutNil] at hBadCl

private theorem blk_encode_contradict (P : NativeWiring.ShieldInstance) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed) (eEmit : String)
    (hr : RunReady P s t0 (.block k) st) (hSOk : HonestSampleDetOk P t0 s)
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
      have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census st.binding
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
                            obtain ⟨_, _, _, _, ⟨src, va, vh, hOpenInp, hTwPost⟩⟩ := hPostDet slots state hlp
                            have hjSt : jStSlotsLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) bga.1 bga.2.1 bga.2.2
                                [] 0 slots {} [] cur0.tr = .ok (state.recs, state.acc, state.emitted, state.tr) :=
                              OwnedSchedule.proveLoop_readback P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val)
                                ((cfgAlgs P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
                                (fun i hi => hdDeg i (by rw [hSlotsLen] at hi; exact hi)) 23 0 cur0 slots state
                                (by rw [hSlotsLen]) hLoopArith hlp
                            have hjSl := OwnedSchedule.ownBlock_accept_loop P.H v.P k.val bga.1 bga.2.1 bga.2.2 slots [] 0 {} [] cur0.tr _ hjSt
                            have hjOk : J.Blk.jBlockSlots P.H v k.val core' trAbs =
                                .ok (bga, state.recs, state.acc, state.emitted, state.tr) := by
                              unfold J.Blk.jBlockSlots; dsimp only
                              have hbgaEq : (jBga P.H v core' trAbs).1 = bga :=
                                blk_jBga_mkCore P.H v core.aRoot ro.a core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
                              have hhdrEq : jHdr P.H v core' trAbs = cur0.tr :=
                                blk_jHdr_mkCore P.H v core.aRoot core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
                              dsimp only [core'] at hbgaEq hhdrEq
                              rw [hbgaEq, hhdrEq]
                              change (match jSlotsLoop P.H v.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr with
                                | Except.ok r => Except.ok (bga, r)
                                | Except.error e => Except.error e) = _
                              rw [hjSl]
                            rw [hjOk] at hjb; rw [← Except.ok.inj hjb] at hrd
                            have hRdOk : OwnedEndpoints.readSlots state (state.recs, state.acc, state.emitted, state.tr) = .ok state := by
                              simp [OwnedEndpoints.readSlots]
                            rw [hRdOk] at hrd; have hst1 := Except.ok.inj hrd; subst hst1
                            rw [hOpenInp] at hop
                            have hsv := (Except.ok.inj hop).symm
                            have hs0 : src' = src := congrArg Prod.fst hsv
                            have ha0 : va' = va := congrArg (fun p => p.2.1) hsv
                            have hh0 : vh' = vh := congrArg (fun p => p.2.2) hsv
                            subst hs0; subst ha0; subst hh0
                            obtain ⟨tb, et0, htb0, hts0, hEnc⟩ := hTwPost afterMask
                            rw [htb0] at htwb; rw [← Except.ok.inj htwb] at hts
                            rw [hts0] at hts; have hetEq := Option.some.inj hts; subst hetEq
                            obtain ⟨bytes, hBytes⟩ := hEnc maskProof
                            let jf' : JFrame :=
                              { aRoot := core.aRoot, hRoot := core.hRoot, maskRoot := core.maskRoot,
                                slots := slots, maskOpen := maskProof, tower := tb }
                            have hfEq' : f = jf' := by
                              rw [← hfEq, ← Except.ok.inj htwb]; rfl
                            have hendEq' : ending = et0 := by rw [← hendEq]
                            rw [hfEq', hendEq', hBytes] at hEncErr; cases hEncErr

theorem blk_cover_of_detOk (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (k : Fin blocks) (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 (.block k) st) (htr : TraceReachable P s t0 (.block k) st)
    (_hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOk P t0 s)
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
    have hDet := hSOk.hBlkDet k st.transcript st.owner.pairs st.joint.census st.binding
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
        exact blk_loopErr_cover P t0 k s st hr htrace hSOk hloopErr
      · rw [hSrcEq, hSlotsLen] at hloopOk
        exact absurd hBlkRest (blk_proveLoopOk_contradict P t0 k s st hr hSOk slots state hloopOk)
    · exact absurd hEncErr (blk_encode_contradict P t0 k s st eEmit hr hSOk f pairs census ending hBlkOk)

end BlockLift


/-! ## Discriminating non-vacuity witness (`STRONG`) -/

private def blkFixtureInstance : NativeWiring.ShieldInstance where
  statement :=
    { inp :=
        { V := 131072
          bos := 0
          emb := fun _ _ => 0
          isT := fun _ => false
          kap := fun _ => 0
          ns := 0 }
      blks := []
      out :=
        { limbs := 0
          c := 0
          ceps := 0
          g0 := 0
          cn := 0
          tn := 0
          wΔ := fun _ => 0 }
      row := ⟨0, by decide⟩ }
  embeddingDigest := zeroDig
  embeddingFold := fun _ => []
  weightsDigest := zeroDig
  inRow := 32
  outRow := 34
  verdict := 0
  ioIn := 34
  ioOut := 32
  checkOpening := fun _ _ _ _ => .ok ()
  H := fun _ => zeroDig
  stageTag := .legacy
  towerTags := fun _ => .legacy
  blockKey := zeroDig
  jointKey := zeroDig
  tokenRoot := zeroDig
  statementDigest := fun d => d
  blockDigest := fun _ => zeroDig

private def blkFixtureTr : Tr := ⟨zeroDig, 0, some zeroDig⟩

/-- Discriminating non-vacuity specification referencing `blkSiteExtractor` and `blkSiteExtractor_bound_le`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false ∧
    (blkSiteExtractor blkFixtureInstance blkFixtureTr ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by simp [cursorSiteCounts]⟩).boundK ≤
      kPer gP (2 ^ 17) (2 ^ 20) ⟨2, by decide⟩
  honestAccepts b :=
    (b = false → (blkSiteExtractor blkFixtureInstance blkFixtureTr ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by simp [cursorSiteCounts]⟩).boundK ≠ 0) ∧
      (blkSiteExtractor blkFixtureInstance blkFixtureTr ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by simp [cursorSiteCounts]⟩).boundK = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false,
    ⟨rfl, blkSiteExtractor_bound_le blkFixtureInstance blkFixtureTr ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by simp [cursorSiteCounts]⟩⟩,
    ⟨fun _ => by decide, rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28Blk
