/-
D102 Step 7 — J9 Milestone 6: Concrete `InstalledProducer` Custody, Atomic Receipt
Suppression, and Installed-Verifier `54`-Pair Accounting Bridge.

Directly connects J9's privacy stack (`NativeScheduleBridge`, `SamplerBoundary`,
`NativeSourceAndTrace`, `TerminalBridge`, `Leakage`) to Sol's merged 28-segment
concrete producer (`JHonest.InstalledProducer`, `WireRun`, `Bookends`):

1. **Installed verifier parameter pair-count theorem (`jInstalled_verifier_pairCount`):**
   Incorporates Astra's `J9InstalledStagePairCount` proof (`a48ac49d...`, credited)
   directly against `(shdP_incV ...).bp cx`, all 26 `jPk` records, and
   `(shdP_outcV ... verdict).bp`, proving exact `sites = 54` pair consumption with
   ZERO schedule-length premises for arbitrary `cx` and `verdict`.

2. **Entry-seal custody on `InstalledProducer.start` (`jInstalled_start_custody`):**
   Proves that starting `InstalledProducer` from `preparedSourceOf msg hm m` and
   ideal filler `Fp.ofGF ∘ f` commits the exact filled vector carrying `m i` at
   `(maskPair i)` and `f j` at the `524,180` unused filler offsets, leaves `root = none`
   unbound before IN-C bind, starts at cursor `.inC` with `nextPair = 0`, `census = []`,
   and `pairs.agrees (preparedSourceOf msg hm m)`.

3. **Atomic receipt projection on `InstalledProducer.produceTrace` (`jInstalledReceipt`):**
   Maps both entry commitment refusal (`start = none`) and any mid-run refusal
   (`completedFrames tr = .error ()`, including OUT-C after 27 frames) to `(refused, [])`
   (zero private bytes leaked), and emits `(stmt, frames)` with `IsComplete28Trace tr`
   and exact cursor sequence `orderedCursors ++ [.done]` on complete 28-frame success.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.NativeScheduleBridge
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledProducer
import ZK60Formal.JRunInst
import ZK60Formal.RunShieldInstP

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge

open scoped ENNReal BigOperators
open ZK60 ZK60.Circuit ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace
open ZK60.Lib.SegmentRun.JPrivacy.NativeScheduleBridge

/-! ## 1. Installed Verifier Parameter `54`-Pair Conservation -/

/-- **Installed verifier parameter pair-consumption conservation** (incorporating Astra's
`J9InstalledStagePairCount` proof): reading the slot lists directly from the installed
`shdP_incV`, all 26 `jPk` records, and verdict-dependent `shdP_outcV` consumes exactly
`sites = 54` boundary mask pairs for arbitrary `cx : IncCtx` and `verdict : ℕ`, with
ZERO schedule-length premises. -/
theorem jInstalled_verifier_pairCount
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest wDigest : Dig) (embFold : List Fp2 → List Fp2)
    (bInRow bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List ZK60.Exec.Block.ZClaim → Tr → Except String Unit)
    (cx : IncCtx) (verdict : ℕ) :
    scheduledSlotTakes jIncSel ((shdP_incV tag Rp embDigest embFold bInRow).bp cx).geom.slots.length 0 +
      (∑ k : Fin blocks, scheduledSlotTakes (selected k.val)
        (jPk tag ioIn ioOut checkOpening Rp k.val).geom.slots.length 0) +
      scheduledSlotTakes jOutcSel (shdP_outcV tag Rp wDigest bOutRow verdict).bp.geom.slots.length 0 =
        sites := by
  apply jDeployed_total_scheduledSlotTakes
  · rw [← (shdP_hPin tag Rp embDigest embFold bInRow () cx).2,
        shdP_P0in_slots tag Rp embDigest embFold bInRow]
    decide
  · rw [← (shdP_hPout tag Rp wDigest bOutRow () verdict).2,
        shdP_P0out_slots tag Rp wDigest bOutRow]
    decide
  · intro k
    rw [jPk_slots tag ioIn ioOut checkOpening Rp k.val]
    decide

/-! ## 2. `InstalledProducer` Entry-Seal Custody & Atomic Receipt Projection -/

/-- **Entry-seal custody on `InstalledProducer.startWithCommit`**:
starting from `preparedSourceOf msg hm m` and ideal filler `Fp.ofGF ∘ f` commits the exact
filled vector carrying every ideal pair `m i` at `maskPair i` and every unused filler word
`f j` at `planes * width + 2 * sites + j`, starts unbound (`root = none`) at `.inC`, and
initializes linear pair ownership (`next = 0`, `agrees`, `unread.length = 54`, `census = []`). -/
theorem jInstalled_startWithCommit_custody {Source : Type}
    (commit : List Fp → Option Source) (sourceRoot : Source → Dig)
    (binding : Dig) (t : Tr)
    (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF)
    (s₀ : WireRun.RunState Source)
    (h : InstalledProducer.startWithCommit commit sourceRoot binding t
      (preparedSourceOf msg hm m) (Fp.ofGF ∘ f) = some s₀) :
    commit ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f)) = some s₀.owner.sourceSeal.source ∧
      s₀.owner.sourceSeal.root = sourceRoot s₀.owner.sourceSeal.source ∧
      s₀.cursor = .inC ∧
      s₀.root = none ∧
      s₀.joint.nextPair = 0 ∧
      s₀.joint.census = [] ∧
      s₀.owner.pairs.next = 0 ∧
      s₀.owner.pairs.agrees (preparedSourceOf msg hm m) ∧
      s₀.owner.pairs.unread.length = sites ∧
      (∀ i : Fin sites,
        ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f))[(maskPair i).1]? = some (Fp.ofGF (m i).1) ∧
        ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f))[(maskPair i).2]? = some (Fp.ofGF (m i).2)) ∧
      (∀ j : Fin pairFillerCount,
        ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f))[planes * width + 2 * sites + j.val]? =
          some (Fp.ofGF (f j))) := by
  unfold InstalledProducer.startWithCommit at h
  cases hs : Bookends.sealJSource
      (fun data => (commit data).map fun src => (src, sourceRoot src))
      (preparedSourceOf msg hm m) (Fp.ofGF ∘ f) with
  | none => simp [hs] at h
  | some sealed =>
    have hs₀ : s₀ = Bookends.freshJState binding t sealed := by
      simpa [hs] using h.symm
    subst hs₀
    obtain ⟨hcom, hprep, _⟩ := Bookends.sealJSource_reads_filled
      (fun data => (commit data).map fun src => (src, sourceRoot src))
      (preparedSourceOf msg hm m) (Fp.ofGF ∘ f) sealed hs
    cases hc : commit ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f)) with
    | none => simp [hc] at hcom
    | some src =>
      have hpair : (src, sourceRoot src) = (sealed.source, sealed.root) := by
        simpa [hc] using hcom
      have hsrc : src = sealed.source := congrArg Prod.fst hpair
      have hrt : sourceRoot src = sealed.root := congrArg Prod.snd hpair
      have hag := Bookends.freshJState_agrees binding t sealed
      have hlen : (Bookends.freshJState binding t sealed).owner.pairs.unread.length = sites := by
        simp [Bookends.freshJState, PreparedPairSource.start, hprep, preparedSourceOf]
      refine ⟨by simpa [Bookends.freshJState, hsrc] using hc,
        by rw [Bookends.freshJState]; exact hrt.symm.trans (congrArg sourceRoot hsrc),
        rfl, rfl, rfl, rfl, rfl,
        by simpa [hprep] using hag.1,
        hlen,
        fun i => filled_reads_pair msg hm m f i,
        fun j => filled_reads_filler (preparedSourceOf msg hm m) f j⟩

/-- Specialization of `jInstalled_startWithCommit_custody` to `InstalledProducer.start A ω`. -/
theorem jInstalled_start_custody {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP) (ω : Ω)
    (binding : Dig) (t : Tr)
    (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF)
    (s₀ : WireRun.RunState Source)
    (h : InstalledProducer.start A ω binding t
      (preparedSourceOf msg hm m) (Fp.ofGF ∘ f) = some s₀) :
    A.commit ω ((preparedSourceOf msg hm m).filled (Fp.ofGF ∘ f)) = some s₀.owner.sourceSeal.source ∧
      s₀.owner.sourceSeal.root = A.sourceRoot s₀.owner.sourceSeal.source ∧
      s₀.cursor = .inC ∧
      s₀.root = none ∧
      s₀.joint.nextPair = 0 ∧
      s₀.owner.pairs.agrees (preparedSourceOf msg hm m) ∧
      s₀.owner.pairs.unread.length = sites := by
  have hc := jInstalled_startWithCommit_custody (A.commit ω) A.sourceRoot binding t msg hm m f s₀ h
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1⟩

/-- **Atomic public receipt projection for `InstalledProducer.produceTrace`**:
emits `(stmt, frames)` ONLY on complete 28-frame success (`completedFrames = .ok frames`);
both entry commitment refusal (`produceTrace = none`) and any mid-run refusal
(`completedFrames = .error ()`) atomically emit `(refused, [])` with zero private frames. -/
def jInstalledReceipt {Hdr Ω Source SrcC FP Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (L : ∀ c, WireRun.LocalReady Θ
      (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    ClsStmt Hdr × List JRunInterface.Frame :=
  match InstalledProducer.produceTrace A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler with
  | none => (refused, [])
  | some tr => jCompletedReceipt stmt refused tr

/-- On a successful 28-frame `InstalledProducer.produceTrace` execution, `jInstalledReceipt`
emits `(stmt, frames)`, satisfies `IsComplete28Trace tr`, and visits the exact deployed
cursor schedule `orderedCursors ++ [.done]`. -/
theorem jInstalledReceipt_of_ok {Hdr Ω Source SrcC FP Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (L : ∀ c, WireRun.LocalReady Θ
      (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (tr : Trace (WireRun.RunState Source) JRunInterface.Frame)
    (frames : List JRunInterface.Frame)
    (htr : InstalledProducer.produceTrace A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler = some tr)
    (hok : JRunInterface.completedFrames tr = .ok frames) :
    jInstalledReceipt stmt refused A H maskTag tags stmtD bdig tokenRoot key nttLog L
        ω binding t p filler = (stmt, frames) ∧
      IsComplete28Trace tr ∧
      tr.visitedStates.map JRunInterface.State.cursor = JRunInterface.orderedCursors ++ [.done] := by
  unfold InstalledProducer.produceTrace at htr
  cases hs : InstalledProducer.start A ω binding t p filler with
  | none => simp [hs] at htr
  | some s₀ =>
    have htr_eq : WireRun.drive
        (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) L ω s₀ = tr := by
      simpa [hs] using htr
    have hcomp : IsComplete28Trace tr ∧
        tr.visitedStates.map JRunInterface.State.cursor = JRunInterface.orderedCursors ++ [.done] := by
      rw [← htr_eq] at hok ⊢
      exact scheduled_isComplete28Trace _ ω s₀ frames hok
    refine ⟨?_, hcomp.1, hcomp.2⟩
    unfold jInstalledReceipt
    rw [InstalledProducer.produceTrace, hs]
    simp only [Option.map_some, htr_eq, jCompletedReceipt, hok]

/-- On entry commitment refusal (`InstalledProducer.start = none`), `jInstalledReceipt`
atomically emits `(refused, [])` with zero private bytes. -/
theorem jInstalledReceipt_of_start_none {Hdr Ω Source SrcC FP Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (L : ∀ c, WireRun.LocalReady Θ
      (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (hnone : InstalledProducer.start A ω binding t p filler = none) :
    jInstalledReceipt stmt refused A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler = (refused, []) := by
  unfold jInstalledReceipt InstalledProducer.produceTrace
  rw [hnone]
  rfl

/-- On any mid-run refusal (`completedFrames tr = .error ()`, including OUT-C refusal after
27 completed frames), `jInstalledReceipt` atomically suppresses the entire private frame
prefix and emits `(refused, [])`. -/
theorem jInstalledReceipt_of_midrun_refusal {Hdr Ω Source SrcC FP Θ : Type}
    (stmt refused : ClsStmt Hdr)
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (maskTag : MTag) (tags : B6b.TowerExec.Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (L : ∀ c, WireRun.LocalReady Θ
      (InstalledProducer.makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp)
    (tr : Trace (WireRun.RunState Source) JRunInterface.Frame)
    (htr : InstalledProducer.produceTrace A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler = some tr)
    (herr : JRunInterface.completedFrames tr = .error ()) :
    jInstalledReceipt stmt refused A H maskTag tags stmtD bdig tokenRoot key nttLog L
      ω binding t p filler = (refused, []) := by
  unfold jInstalledReceipt
  rw [htr]
  exact jCompletedReceipt_of_abort_suppresses_prefix stmt refused tr herr

/-! ## 3. Owned D103 Non-Vacuity Witness + Discriminating Negative Control -/

private def sampleDig : Dig := ⟨List.replicate 32 7, by simp⟩
private def sampleTr : Tr := ⟨sampleDig, 0, some sampleDig⟩
private def sampleMsg : List Fp := List.replicate (planes * width) Fp.zero
private theorem sampleMsg_len : sampleMsg.length = planes * width := by simp [sampleMsg]
private def samplePairs : Fin sites → GF × GF := fun _ => (0, 0)
private def sampleFiller : Fin pairFillerCount → GF := fun _ => 0

private def sampleStart (permit : Bool) : Option (WireRun.RunState Dig) :=
  InstalledProducer.startWithCommit
    (fun _ => if permit then some sampleDig else none) id sampleDig sampleTr
    (preparedSourceOf sampleMsg sampleMsg_len samplePairs) (Fp.ofGF ∘ sampleFiller)

private def sampleState : WireRun.RunState Dig :=
  Bookends.freshJState sampleDig sampleTr
    ⟨sampleDig, sampleDig, preparedSourceOf sampleMsg sampleMsg_len samplePairs,
      Fp.ofGF ∘ sampleFiller⟩

private theorem sampleStart_true : sampleStart true = some sampleState := rfl

/-- Discriminating negative control: entry commitment refusal (`permit = false`) yields `none`,
blocking any private run trace from being emitted. -/
theorem sampleStart_false_refused : sampleStart false = none := rfl

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises permit := permit = true
  honestAccepts permit :=
    (∃ s₀, sampleStart permit = some s₀ ∧ s₀.cursor = .inC ∧ s₀.root = none ∧
      s₀.owner.pairs.next = 0 ∧ s₀.owner.pairs.unread.length = sites) ∧
    sampleStart false = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨true, rfl, ?_, sampleStart_false_refused⟩
  have hc := jInstalled_startWithCommit_custody
    (fun _ => some sampleDig) id sampleDig sampleTr sampleMsg sampleMsg_len
    samplePairs sampleFiller sampleState sampleStart_true
  exact ⟨sampleState, sampleStart_true, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1⟩

end ZK60.Lib.SegmentRun.JPrivacy.InstalledProducerBridge
