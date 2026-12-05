/-
A successful owned block is not merely a serialized proof candidate.
Its independently read slots, exact census append, M opening and /2
terminal checks give the same decoded-block verdict and ending cut as
the run verifier. The envelope round trip is a separate lemma.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackCensus

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.ReadbackBlock

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (ex_bind_ok_iff)

private def insistOpt (x : Option Tr) : Except String Tr :=
  match x with
  | some t => .ok t
  | none => .error "joint block compact opening did not verify"

private theorem checkedSlotFields (owned read : OwnedSchedule.SlotCursor)
    (native : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : OwnedEndpoints.readSlots owned native = .ok read) :
    read.acc = native.2.1 ∧ read.tr = native.2.2.2 := by
  unfold OwnedEndpoints.readSlots at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

private theorem exceptOk_toBool {ε A : Type} {x : Except ε A} {a : A}
    (h : x = .ok a) : x.toBool = true := by
  rw [h]
  rfl

private theorem compactTerminal_some (x : Option Tr) (t : Tr)
    (h : insistOpt x = .ok t) : x = some t := by
  cases x with
  | none => cases h
  | some y =>
    change Except.ok y = Except.ok t at h
    exact congrArg some (Except.ok.inj h)

private theorem lifted_ok {A : Type} (x : Except Unit A) (y : A)
    (h : (match x with
      | Except.ok a => Except.ok a
      | Except.error _ => Except.error "joint block owned slot failed") = Except.ok y) :
    x = Except.ok y := by
  cases x with
  | error e => cases h
  | ok a =>
    change Except.ok (ε := String) a = Except.ok y at h
    exact congrArg (Except.ok (ε := Unit)) (Except.ok.inj h)

/-- The very `JFrame` and ending transcript handed to the block writer
satisfy the installed decoded proof checker. Its emitted records append
to exactly the same census as the privately owned fold. -/
theorem writtenBlock_replay {Source SrcC FP : Type} (H : HIn → Dig) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (f : JFrame) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hw : OwnedBlock.prove H J roots openers data k before = .ok (f, pairs, c, ending)) :
    ∃ rows, jBlockVerify H (J k) k.val (jCoreOf f) (some f.tower) before.transcript = some (rows, ending) ∧
      pushAll before.joint.census (.block k.val) rows = some c := by
  unfold OwnedBlock.prove at hw
  dsimp only at hw
  split at hw
  · cases hw
  · rename_i hRev
    rw [ex_bind_ok_iff] at hw
    obtain ⟨u, hPre, hw⟩ := hw
    cases u
    split at hw
    · cases hw
    · rename_i hTower
      simp only [ex_bind_ok_iff] at hw
      obtain ⟨⟨slots, produced⟩, hLoop0, native, hNative, read, hRead, hw⟩ := hw
      split at hw
      · cases hw
      · rename_i hCount
        simp only [ex_bind_ok_iff] at hw
        obtain ⟨m, _, u, hPath, afterM, hM, compactData, _, bytes, _, hw⟩ := hw
        cases u
        split at hw
        · rename_i terminal hEnd
          simp only [Bind.bind, Except.bind] at hw
          split at hw
          · cases hw
          · rename_i hEmpty
            simp only [Except.ok.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
            let v := J k
            let ro := roots k
            let pre : Core := ⟨ro.a, ro.a, ro.m, [], ⟨[], [], []⟩, emptyOZ, emptyOZ⟩
            let bga := (jBga H v pre before.transcript).1
            let hdr : Core := { pre with hRoot := ro.h bga }
            let st : OwnedSchedule.SlotCursor :=
              ⟨[], {}, [], jHdr H v hdr before.transcript, before.owner.pairs, before.joint.census⟩
            have hLoop : OwnedSchedule.proveLoop H v.P (fun _ => v.P.endpointLogN) (selected k.val) (data k)
                before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 v.P.geom.slots.length 0 st =
                .ok (slots, produced) := lifted_ok _ _ hLoop0
            have hcensus := ReadbackCensus.proveLoop_readSlots_census H v.P (fun _ => v.P.endpointLogN)
              (selected k.val) (data k) before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
              v.P.geom.slots.length 0 st produced read slots native.2 rfl hLoop hRead
            have ⟨hAcc, hTr⟩ := checkedSlotFields produced read native.2 hRead
            have hRev' : v.revision2 = true := by simpa [v] using hRev
            have hTower' : v.towerOk = true := by simpa [v] using hTower
            refine ⟨native.2.2.2.1, ?_, hcensus⟩
            obtain ⟨b, recs, acc, rows, tr⟩ := native
            change read.acc = acc at hAcc
            change read.tr = tr at hTr
            rw [← hAcc, ← hTr] at hNative
            let written : JFrame := ⟨hdr.aRoot, hdr.hRoot, hdr.maskRoot, slots, m, bytes⟩
            change jBlockVerify H v k.val (jCoreOf written) (some bytes) before.transcript = some (rows, terminal)
            have hSlot : jBlockSlots H v k.val (jCoreOf written) before.transcript =
                .ok (b, recs, read.acc, rows, read.tr) := hNative
            have hMask : v.P.maskVerify H (jCoreOf written).maskRoot (read.acc.fs ++ read.acc.hostFs) (jCoreOf written).maskOpen read.tr =
                .ok afterM := hM
            have hTerm : towerStep H v (jCoreOf written).aRoot (jCoreOf written).hRoot read.acc.claims.a
                (read.acc.claims.h ++ [v.P.logupSumClaim]) bytes afterM = some terminal := hEnd
            have hNoBoundary : read.acc.claims.inp = [] ∧ read.acc.claims.out = [] := by
              simpa [List.isEmpty_iff] using hEmpty
            have hPC : v.P.preChecks.toBool = true := exceptOk_toBool hPre
            have hPath' : (pathsDepth "M" v.P.maskPath 0 (jCoreOf written).maskOpen.columns).toBool = true :=
              exceptOk_toBool hPath
            have hLegacyA : legacyEmpty (jCoreOf written).aOpen = true := rfl
            have hLegacyH : legacyEmpty (jCoreOf written).hOpen = true := rfl
            have hCount' : (read.acc.fs ++ read.acc.hostFs).length = v.P.nFunctionals := by
              simpa [v] using hCount
            have hCountAdd : read.acc.fs.length + read.acc.hostFs.length = v.P.nFunctionals := by
              simpa using hCount'
            simp [jBlockVerify, hRev', hPC, hTower', hLegacyA, hLegacyH, hPath', jb_toOption_ok hSlot,
              hCountAdd, jb_toOption_ok hMask, hTerm, hNoBoundary]

        · simp [Bind.bind, Except.bind] at hw

private def fixtureTr : Tr := StageSlot.fixtureStart

theorem exactTerminal_fixture : insistOpt (some fixtureTr) = .ok fixtureTr ∧
    insistOpt none = .error "joint block compact opening did not verify" := ⟨rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := insistOpt (if x then some fixtureTr else none) = .ok fixtureTr

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, exactTerminal_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ReadbackBlock
