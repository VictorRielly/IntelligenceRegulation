/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)), blocks, part 1: **the written leaf-rule block replays.**

`jBlockVerifyR lr` is J's decoded-block verifier (`J.Blk.jBlockVerify`) with its tower step at the leaf rule
(`LeafRuleExec.towerStepR lr`, the step the corrected block prover runs and the leaf-rule verifier's block tower
`jBlockTowerR lr` checks). `writtenBlockR_replay` is the twin of `ReadbackBlock.writtenBlock_replay` at the corrected
block prover `LeafRuleRunC.ownedBlockProveRC lr H bad`: the frame and ending transcript handed to the block writer pass
`jBlockVerifyR lr` on the incoming transcript, and the emitted records append to the census the owned fold records.
The `bad` branch (the zero-denominator refusal) returns no frame, so a completed block passed it; its probability is
charged on the block site (order b3), not here. The proof is the original's with that one extra branch; the leaf-free
private helpers of `ReadbackBlock` and `ReadbackCensus.proveLoop_readSlots_census` are used as they are.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): with no tower bytes `jBlockVerifyR` refuses every block (failure
control: the verifier reads the bytes the replay supplies).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlock
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private checkedSlotFields exceptOk_toBool lifted_ok from ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlock

/-- **J's decoded-block verifier with the leaf-rule tower step** (twin of `J.Blk.jBlockVerify`). -/
def jBlockVerifyR (lr : LeafRule) (H : HIn → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core)
    (b6b : Option (List UInt8)) (t : Tr) : Option (List (Lane × TermClaim) × Tr) := do
  guard (J.revision2 = true)
  guard (J.P.preChecks.toBool = true)
  let bytes ← b6b
  guard (legacyEmpty core.aOpen = true ∧ legacyEmpty core.hOpen = true)
  guard ((pathsDepth "M" J.P.maskPath 0 core.maskOpen.columns).toBool = true)
  guard (J.towerOk = true)
  let (_, _, acc, ios, t) ← (jBlockSlots H J k core t).toOption
  guard ((acc.fs ++ acc.hostFs).length = J.P.nFunctionals)
  let t ← (J.P.maskVerify H core.maskRoot (acc.fs ++ acc.hostFs) core.maskOpen t).toOption
  let t ← towerStepR lr H J core.aRoot core.hRoot acc.claims.a (acc.claims.h ++ [J.P.logupSumClaim]) bytes t
  guard (acc.claims.inp.isEmpty = true ∧ acc.claims.out.isEmpty = true)
  pure (ios, t)

/-- The very `JFrame` and ending transcript handed to the block writer
satisfy the installed decoded proof checker. Its emitted records append
to exactly the same census as the privately owned fold. -/
theorem writtenBlockR_replay {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (f : JFrame) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hw : ownedBlockProveRC lr H bad J roots openers data k before = .ok (f, pairs, c, ending)) :
    ∃ rows, jBlockVerifyR lr H (J k) k.val (jCoreOf f) (some f.tower) before.transcript = some (rows, ending) ∧
      pushAll before.joint.census (.block k.val) rows = some c := by
  unfold ownedBlockProveRC at hw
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
      split at hw
      · cases hw
      rename_i hBad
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
            change jBlockVerifyR lr H v k.val (jCoreOf written) (some bytes) before.transcript = some (rows, terminal)
            have hSlot : jBlockSlots H v k.val (jCoreOf written) before.transcript =
                .ok (b, recs, read.acc, rows, read.tr) := hNative
            have hMask : v.P.maskVerify H (jCoreOf written).maskRoot (read.acc.fs ++ read.acc.hostFs) (jCoreOf written).maskOpen read.tr =
                .ok afterM := hM
            have hTerm : towerStepR lr H v (jCoreOf written).aRoot (jCoreOf written).hRoot read.acc.claims.a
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
            simp [jBlockVerifyR, hRev', hPC, hTower', hLegacyA, hLegacyH, hPath', jb_toOption_ok hSlot,
              hCountAdd, jb_toOption_ok hMask, hTerm, hNoBoundary]

        · simp [Bind.bind, Except.bind] at hw


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the block's tower bytes; premise: there are none; conclusion: `jBlockVerifyR` refuses the
block at every leaf rule, oracle, parameters, core and transcript (the verifier reads the tower bytes the replay
supplies; failure control). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option (List UInt8)
  premises b := b = none
  honestAccepts b := ∀ (lr : LeafRule) (H : HIn → Dig) (J : JParams Unit Unit) (k : ℕ) (core : Core) (t : Tr),
    jBlockVerifyR lr H J k core b t = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨none, rfl, fun lr H J k core t => ?_⟩
  unfold jBlockVerifyR
  cases J.revision2 <;> cases J.P.preChecks.toBool <;> rfl

end ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ
