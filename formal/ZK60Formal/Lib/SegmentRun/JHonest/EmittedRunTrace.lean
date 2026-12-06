/-
`EmittedRunAccept`, pieces 4 and 5 at the installed instance: a completed run of the installed honest producer
(`NativeWiring.shieldTrace` at a deployed `ShieldInstance`) is a `RunTrace` of the installed receipt verifier
(`WireVerify.shieldPublic`, at its public run record `JRunSoundClosure.RunPub.runStepsPub`), hence accepted
(`RunReplay.trace_accept`).

* `start_some`: the producer's start is the fresh state over a sealed source whose root is the source's root;
* `emitJIn_keyed`: IN-C emits only from a keyed transcript;
* `jPk_maskDom`: the installed block geometry's mask domain is `4096` (public, by evaluation);
* `stagePub_inC_of_ok`, `stagePub_outC_of_ok`, `toOption_ok`, `wireJointTowerPub_eq`, `statementPreHeader_ok`:
  adapters to the installed record;
* instance equalities at `shieldPublic` (`shieldPublic_blocksAt`, `_input`, `_output`, `_tokenRoot`, `_maskTag`,
  `_stmtDigest`, `_blockDigest`, `_tags`, `_jointKey`, `_nttLog`): each is `rfl`;
* **`emittedRun_trace`**: the `RunTrace`, IN-C (`SlotCanonLaw.emitJIn_readbackN2`), the 26 blocks
  (`BlockRunPub.blockRun_pub`), OUT-C (`SlotCanonLaw.emitJOut_readbackN2`, the census finish and the attached joint
  tower read through `WireVerify.jointTower_verifyWire`), the run invariants (`RunInvariants.drive_run`: binding
  and sealed source constant), and the root identity (the root IN-C binds is the root the joint tower opens);
* **`emittedRun_accept`**: `WireVerify.verifyReceipt` accepts the emitted frames.

Premises: DATA (`TableOk` of the sample's input, token and output tables), the public entry and statement checks
(the entry's flags, its transcript, the IO layout flags, every block's statement loading and checking, every block's
layout flag), and the run's completion. No premise on the producer's output.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a toy start (commitment returning the digest as the source) exists and
`start_some` reads it back as the fresh state over a source whose root is its own; failure fixture: a refusing
commitment has no start (`fxStart_fixture`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockRunPub
import ZK60Formal.Lib.SegmentRun.JHonest.RunInvariants
import ZK60Formal.Lib.SegmentRun.JHonest.RunReplay

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (SiteJ)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance PublicRunData shieldPublic verifyReceipt)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub
  verifyReceipt_pub)
open private stageSteps wireJointTower from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

/-! ## 1. The producer's start and IN-C's keyed entry -/

/-- The producer's start is the fresh state over a sealed source whose root is the source's own root. -/
theorem start_some {Source : Type} (commit : List Fp → Option Source) (sourceRoot : Source → Dig) (binding : Dig)
    (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (x : WireRun.RunState Source)
    (h : InstalledProducer.startWithCommit commit sourceRoot binding t p filler = some x) :
    ∃ sealed : Bookends.SealedJSource Source, x = Bookends.freshJState binding t sealed ∧
      sealed.root = sourceRoot sealed.source := by
  unfold InstalledProducer.startWithCommit at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨sealed, hs, rfl⟩ := h
  obtain ⟨hc, -, -⟩ := Bookends.sealJSource_reads_filled _ p filler sealed hs
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
  obtain ⟨src, -, hsrc, hr⟩ := hc
  subst hsrc
  exact ⟨sealed, rfl, hr.symm⟩

/-- IN-C emits only from a keyed transcript (the producer's own `enterJIn` check). -/
theorem emitJIn_keyed {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (prove : Bookends.LocalEndpoint Source) (before : WireRun.RunState Source) (x : WireRun.RunState Source × List UInt8)
    (h : Bookends.emitJIn H stmtD tag g prove before = .ok x) : before.transcript.key.isSome = true := by
  unfold Bookends.emitJIn at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨opened, hEnter, -⟩ := h
  unfold Bookends.enterJIn at hEnter
  split at hEnter
  · rename_i hc
    exact hc.2.2
  · cases hEnter

/-! ## 2. Public facts and adapters -/

/-- The installed block geometry's mask domain is `4096`, within `2^64` (public, by evaluation). -/
theorem jPk_maskDom (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) :
    (jPk tag ioIn ioOut checkOpening Rp k).geom.maskDom ≤ 2 ^ 64 := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  change 4096 ≤ 2 ^ 64
  norm_num

theorem toOption_ok {ε α : Type} (e : Except ε α) (a : α) (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error x => simp [Except.toOption] at h
  | ok y => simpa [Except.toOption] using h

section Record

variable {PB : Type}

/-- An accepted IN-C stage IS the installed stage record's IN-C step (with the segment's own `B` root). -/
theorem stagePub_inC_of_ok (H : HIn → Dig) (V : PublicInstance PB) (seg : StageSeg) (t t' : Tr)
    (rows : List (Lane × TermClaim)) (h : jIncVerify H V.input V.tokenRoot seg t = .ok ((rows, []), t')) :
    (stageStepsPub H V).inC seg t = some (t', rows, [], seg.bRoot) := by
  simp only [stageStepsPub, stageSteps]
  rw [h]
  rfl

/-- An accepted OUT-C stage IS the installed stage record's OUT-C step. -/
theorem stagePub_outC_of_ok (H : HIn → Dig) (V : PublicInstance PB) (seg : StageSeg) (t t' : Tr)
    (rows : List (Lane × TermClaim)) (h : jOutcVerify H V.output seg t = .ok ((rows, []), t')) :
    (stageStepsPub H V).outC seg t = some (t', rows, []) := by
  simp only [stageStepsPub, stageSteps]
  rw [h]
  rfl

/-- The installed joint tower is `WireVerify.jointTower` at the attachment configuration. -/
theorem wireJointTowerPub_eq (H : HIn → Dig) (V : PublicInstance PB) :
    wireJointTowerPub H V = WireVerify.jointTower H V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog) :=
  rfl

end Record

/-- The public statement prepass accepts when every block statement loads and checks. -/
theorem statementPreHeader_ok {S : Sig} (R : RunSteps S) (n : ℕ)
    (h : ∀ k < n, ∃ b, R.load k = some b ∧ R.stageOk k b = true) :
    RunReplay.statementPreHeader R n = some PUnit.unit := by
  unfold RunReplay.statementPreHeader
  have hmem : ∀ k ∈ List.range n, ∃ b, R.load k = some b ∧ R.stageOk k b = true :=
    fun k hk => h k (List.mem_range.mp hk)
  generalize List.range n = xs at hmem ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, hb, hok⟩ := hmem x List.mem_cons_self
    have ih' := ih (fun k hk => hmem k (List.mem_cons_of_mem _ hk))
    simpa [List.forIn_cons, hb, hok] using ih'

/-! ## 3. Instance equalities at `shieldPublic` (each `rfl`) -/

section Instance

variable {PB : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)

theorem shieldPublic_blocksAt (k : Fin blocks) :
    (shieldPublic P R).blocksAt k.val
      = (NativeWiring.algorithms (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U
          ZK60.ProtocolClassify.shdP_hbij).middle k := rfl

theorem shieldPublic_input : (shieldPublic P R).input = (NativeWiring.shieldConfig P).input := rfl
theorem shieldPublic_output : (shieldPublic P R).output = (NativeWiring.shieldConfig P).output := rfl
theorem shieldPublic_tokenRoot : (shieldPublic P R).tokenRoot = P.tokenRoot := rfl
theorem shieldPublic_maskTag : (shieldPublic P R).maskTag = P.stageTag := rfl
theorem shieldPublic_stmtDigest : (shieldPublic P R).stmtDigest = P.statementDigest := rfl
theorem shieldPublic_blockDigest : (shieldPublic P R).blockDigest = P.blockDigest := rfl
theorem shieldPublic_tags : (shieldPublic P R).tags = P.towerTags := rfl
theorem shieldPublic_jointKey : (shieldPublic P R).jointKey = P.jointKey := rfl
theorem shieldPublic_nttLog : (shieldPublic P R).nttLog = 21 := rfl
theorem shieldPublic_entry : (shieldPublic P R).entry = R.entry := rfl

end Instance

/-! ## 4. The trace of an emitted run -/

/-- The public entry flags `ZK60.J.accept` checks first. -/
def EntryFlags {S : Sig} (E : Entry S) : Prop :=
  E.rulingsBuilt = true ∧ E.tierOk = true ∧ E.minBits ≤ E.floorBits ∧ E.blockCount = blocks ∧ E.fitsNtt = true
    ∧ E.tablesOk = true ∧ E.isJoint = true

/-- **A completed run of the installed honest producer is a `RunTrace` of the installed receipt verifier.** -/
theorem emittedRun_trace {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : List JRunInterface.Frame)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace P L s t = some tr) (hDone : tr.publicView = .ok frames) :
    Nonempty (RunTrace (shieldPublic P R).entry (runStepsPub P.H (shieldPublic P R))
      (jBlockSteps P.H (shieldPublic P R).blocksAt) (stageStepsPub P.H (shieldPublic P R))
      (wireBlockTowerPub P.H (shieldPublic P R)) (wireJointTowerPub P.H (shieldPublic P R)) blocks frames) := by
  -- the run: start, completed steps, invariants
  obtain ⟨st0, hst0, htr⟩ := Option.map_eq_some_iff.mp hRun
  obtain ⟨sealed, rfl, hroot⟩ := start_some _ _ _ _ _ _ _ hst0
  subst htr
  obtain ⟨st, h0, hlen, hstep, hinv⟩ := RunInvariants.drive_run _ L s _ frames hDone
  have hseg : segments = blocks + 2 := rfl
  -- IN-C, position 0
  have hf0 : 0 < frames.length := by rw [hlen, hseg]; omega
  obtain ⟨-, s1, hs1, he1⟩ := hstep 0 .inC frames[0] RunInvariants.cursor_inC (List.getElem?_eq_getElem hf0)
  have hEmitIn := RunInvariants.mapError_ok _ _ _ hs1
  rw [h0] at hEmitIn
  have hkey := emitJIn_keyed _ _ _ _ _ _ _ hEmitIn
  obtain ⟨hblk, hed, henc, hedc⟩ := InstalledPremises.incDims P.stageTag P.statement P.embeddingDigest
    P.embeddingFold P.inRow
  obtain ⟨hDin, hDout, hDblk⟩ := InstalledPremises.algorithms_slotCanon (NativeWiring.shieldConfig P)
    ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij s
  obtain ⟨seg, rows, hDecIn, hVerIn, hPushIn⟩ := SlotCanonLaw.emitJIn_readbackN2 P.H P.statementDigest P.stageTag
    ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij (NativeWiring.shieldConfig P).input s.input s.token
    _ P.tokenRoot _ s1 frames[0] hInA hInH hTok hblk hed henc hedc hDin hEmitIn
  have hBR : seg.bRoot = none := (jIncVerify_ok P.H _ _ seg _ rows [] _ hVerIn).2.1
  -- the blocks, positions 1 to 26
  have hBlocks : ∀ k (hk : k < blocks), Nonempty (BlockRun (runStepsPub P.H (shieldPublic P R))
      (jBlockSteps P.H (shieldPublic P R).blocksAt) (wireBlockTowerPub P.H (shieldPublic P R)) frames (Tr.state t) k
      (st (k + 1)).transcript (st (k + 1)).joint.census (st (k + 1 + 1)).transcript (st (k + 1 + 1)).joint.census) := by
    intro k hk
    have hfk : k + 1 < frames.length := by rw [hlen, hseg]; omega
    obtain ⟨-, s', hs', he'⟩ := hstep (k + 1) (.block ⟨k, hk⟩) frames[k + 1] (RunInvariants.cursor_block ⟨k, hk⟩)
      (List.getElem?_eq_getElem hfk)
    have hEm := RunInvariants.mapError_ok _ _ _ hs'
    obtain ⟨pub, hLoad, hOk⟩ := hStmt k hk
    have hb : (st (k + 1)).binding = Tr.state t := (hinv (k + 1) (by rw [hseg]; omega)).1
    have hR := BlockRunPub.blockRun_pub P.H (shieldPublic P R)
      (NativeWiring.algorithms (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U
        ZK60.ProtocolClassify.shdP_hbij).middle _ _ _ ⟨k, hk⟩ (st (k + 1)) s' frames frames[k + 1] pub rfl
      ⟨rfl, rfl, rfl⟩ (jPk_noLegacy P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k)
      (jPk_maskDom P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k) (hDblk ⟨k, hk⟩)
      (InstalledPremises.algorithms_blockMask (NativeWiring.shieldConfig P) ZK60.ProtocolClassify.shdP_U
        ZK60.ProtocolClassify.shdP_hbij s ⟨k, hk⟩)
      hLoad (fun _ => hOk) (hLayout k hk) (List.getElem?_eq_getElem hfk) hEm
    rw [hb] at hR
    rw [he']
    exact hR
  -- OUT-C, position 27
  have hoi : outIndex = blocks + 1 := rfl
  have hfO : outIndex < frames.length := by rw [hlen, hoi, hseg]; omega
  obtain ⟨-, sO, hsO, heO⟩ := hstep outIndex .outC frames[outIndex] RunInvariants.cursor_outC
    (List.getElem?_eq_getElem hfO)
  have hEmO := RunInvariants.mapError_ok _ _ _ hsO
  obtain ⟨out, hOut, hOutEq⟩ := RunInvariants.exMap_ok _ _ _ hEmO
  simp only [Prod.mk.injEq] at hOutEq
  obtain ⟨-, hFrameO⟩ := hOutEq
  obtain ⟨hoblk, hoenc⟩ := InstalledPremises.outcDims P.stageTag P.statement P.weightsDigest P.outRow P.verdict
  obtain ⟨segO, rowsO, att, hDecO, hAtt, hVerO, hPushO, hJX⟩ := SlotCanonLaw.emitJOut_readbackN2 _ P.H
    (shieldPublic P R) s ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij s.output _ _ out hOutA hOutH
    hoblk hoenc hDout hOut
  -- the census finish and the wide claims, from the producer's own finish
  obtain ⟨segW, pairsW, claimsW, endingW, -, hWrite⟩ := Bookends.emitJOut_local _ _ _ _ _ _ _ _ out hOut
  obtain ⟨-, hFin, -, -, -, -, -, -⟩ := Bookends.writeJOutFrame_cuts _ _ _ _ _ _ _ _ _ _ _ out hWrite
  obtain ⟨hCenFin, hEval, -, -⟩ := Bookends.finishJoint_trace _ _ _ _ _ _ out.finished hFin
  have hCF : censusFinish out.finished.census = some out.finished.census := by
    unfold finishCensusProjection at hCenFin
    split at hCenFin
    · obtain ⟨hc, hl⟩ := censusFinish_eq hCenFin
      rw [hc]
      simp [censusFinish, hl]
    · cases hCenFin
  -- the root the joint tower opens is the root IN-C binds
  have hbO : (st outIndex).binding = Tr.state t ∧ (st outIndex).owner.sourceSeal = sealed :=
    hinv outIndex (by rw [hoi, hseg]; omega)
  have hDecOut : OutWire.decodeJointOut (OutWire.jOutStageGeom (shieldPublic P R).output.pub
      (shieldPublic P R).output.geo.bLogN (shieldPublic P R).output.blk) OutWire.shield3bOutJointGeo
      (RetainedFrontier.expandOut P.H (shieldPublic P R).maskTag (OutWire.jOutStageGeom (shieldPublic P R).output.pub
        (shieldPublic P R).output.geo.bLogN (shieldPublic P R).output.blk))
      (st outIndex).binding (posTag P.H (st outIndex).transcript) out.frame
        = .ok (segO, att, posTag P.H out.state.transcript) := by
    apply toOption_ok
    rw [JRunSoundClosure.RunPub.runStepsPub_decodeOut] at hDecO
    exact hDecO
  have hJ : ZK60.B6b.jointVerify (wireJointTowerPub P.H (shieldPublic P R)) sealed.root out.finished.wide att
      out.finished.afterEndpoint = some out.state.transcript := by
    rw [wireJointTowerPub_eq, WireVerify.jointTower_verifyWire P.H (shieldPublic P R).tags
      (InstalledProducer.attachmentCfg (shieldPublic P R).jointKey (shieldPublic P R).nttLog) _ _ _ _ _ _ _ _ _ _ _
      hDecOut, hAtt, hroot]
    rw [hbO.2] at hJX
    exact hJX
  have hTO : (st (blocks + 1)).transcript = (st outIndex).transcript := rfl
  have hCO : (st (blocks + 1)).joint.census = (st outIndex).joint.census := rfl
  exact ⟨{
    tr0 := t, raw0 := frames[0], inSeg := seg, root := sealed.root, end0 := posTag P.H s1.transcript,
    tr1 := s1.transcript, inRecs := rows, pending := [], c0 := s1.joint.census,
    st := fun k => ((st (k + 1)).transcript, (st (k + 1)).joint.census),
    blk := fun k hk => Classical.choice (hBlocks k hk),
    rawO := frames[outIndex], outSeg := segO, proof := att, endO := posTag P.H out.state.transcript,
    tr2 := out.finished.afterEndpoint, outRecs := rowsO, ic := [], cO := out.finished.census,
    c := out.finished.census, wc := out.finished.wide, trF := out.state.transcript,
    hentry := hEntry, htr0 := hStart, hl := rfl, hsegs := hlen, hb0 := hIO.1,
    hraw0 := List.getElem?_eq_getElem hf0,
    hdecIn := EndpointWireReadbackI.runStepsPub_decodeIn_of_ok P.H (shieldPublic P R) frames[0] _ _ seg _ _ hDecIn,
    htowerOk := rfl, hkeyed := hkey,
    hinC := by rw [← hBR]; exact stagePub_inC_of_ok P.H (shieldPublic P R) seg _ _ rows hVerIn,
    hpending := rfl, hpushIn := hPushIn, htrail0 := rfl,
    hst0 := by dsimp only; rw [he1],
    hwire := rfl, hrawO := List.getElem?_eq_getElem hfO,
    hdecOut := by
      have h := hDecO
      rw [hbO.1, hFrameO] at h
      exact h,
    hbL := hIO.2,
    houtC := by
      dsimp only
      rw [hTO]
      exact stagePub_outC_of_ok P.H (shieldPublic P R) segO _ _ rowsO hVerO,
    hic := rfl,
    hpushOut := by
      dsimp only
      rw [hCO]
      exact hPushO,
    hfin := hCF, heval := hEval, hJ := hJ, htrailF := rfl }⟩

/-- **The installed receipt verifier accepts an emitted run of the installed honest producer.** -/
theorem emittedRun_accept {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : List JRunInterface.Frame)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace P L s t = some tr) (hDone : tr.publicView = .ok frames) :
    verifyReceipt P.H (shieldPublic P R) frames = some () := by
  obtain ⟨T⟩ := emittedRun_trace P R L s t tr frames hInA hInH hTok hOutA hOutH hEntry hStart hIO hStmt hLayout hRun
    hDone
  rw [verifyReceipt_pub]
  exact RunReplay.trace_accept T (fun _ => statementPreHeader_ok _ blocks hStmt)

/-! ## Non-vacuity -/

private def fxPrepared : PreparedPairSource :=
  ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.zero, Fp.zero), by simp, by simp⟩

/-- A small digest and a keyed transcript. -/
def ertD : Dig := ⟨List.replicate 32 9, by simp⟩
def ertT : Tr := ⟨ertD, 0, some ertD⟩

/-- A toy start whose commitment returns the digest itself as the source (`sourceRoot := id`). -/
def fxStart (permit : Bool) : Option (WireRun.RunState Dig) :=
  InstalledProducer.startWithCommit (fun _ => if permit then some ertD else none) id ertD ertT fxPrepared
    (fun _ => Fp.zero)

/-- Witness: the toy start exists, and `start_some` reads it back as the fresh state over a source whose root is the
source's root. Failure fixture: a refusing commitment has no start. -/
theorem fxStart_fixture : (∃ x, fxStart true = some x ∧ ∃ sealed : Bookends.SealedJSource Dig,
      x = Bookends.freshJState ertD ertT sealed ∧ sealed.root = sealed.source) ∧ fxStart false = none := by
  refine ⟨?_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, fxStart true = some x := ⟨_, rfl⟩
  exact ⟨x, hx, start_some _ id ertD ertT fxPrepared _ x hx⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := ∃ x, fxStart b = some x ∧ ∃ sealed : Bookends.SealedJSource Dig,
    x = Bookends.freshJState ertD ertT sealed ∧ sealed.root = sealed.source

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, fxStart_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace
