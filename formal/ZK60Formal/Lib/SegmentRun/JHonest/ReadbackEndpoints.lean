/-
Close both installed endpoint arithmetic replays against the exact
proof objects the sender supplied. The only additional checks are
path geometry, which is determined by the native endpoint reader.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackCensus
import ZK60Formal.Lib.SegmentRun.JHonest.WireRun

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.ReadbackEndpoints

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (ex_bind_ok_iff)

structure EndPaths (d : ℕ) (s : StageSeg) : Prop where
  a : pathsDepth "stage A" d 0 s.core.aOpen.columns = .ok ()
  h : pathsDepth "stage H" d 0 s.core.hOpen.columns = .ok ()
  m : pathsDepth "M" Block.W16R2.maskPath 0 s.core.maskOpen.columns = .ok ()

private theorem samePathCheck (name1 name2 : String) (d i : ℕ) (cols : List Column)
    (h : pathsDepth name1 d i cols = .ok ()) : pathsDepth name2 d i cols = .ok () := by
  induction cols generalizing i with
  | nil => rfl
  | cons c cs ih =>
    by_cases hd : c.path.length = d
    · have hn : pathsDepth name1 d (i + 1) cs = .ok () := by simpa [pathsDepth, hd] using h
      simpa [pathsDepth, hd] using ih (i + 1) hn
    · simp [pathsDepth, hd] at h

private theorem exactSlotReads (trial read : OwnedSchedule.SlotCursor)
    (vals : List SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : OwnedEndpoints.readSlots trial vals = .ok read) : read.acc = vals.2.1 ∧ read.tr = vals.2.2.2 := by
  unfold OwnedEndpoints.readSlots at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

private theorem localSlots_ok {A : Type} (x : Except Unit A) (y : A) (msg : String)
    (h : (match x with
      | Except.ok a => Except.ok a
      | Except.error _ => Except.error msg) = Except.ok y) : x = Except.ok y := by
  cases x with
  | error _ => cases h
  | ok a =>
    change Except.ok (ε := String) a = Except.ok y at h
    exact congrArg (Except.ok (ε := Unit)) (Except.ok.inj h)

private structure OpenedChecks
    (check : Cm → List Block.ZClaim → Tr → Except String Unit)
    (vm : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (vp : Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (n : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) (opened : OwnedEndpoints.Opened) : Prop where
  count : (st.acc.fs ++ st.acc.hostFs).length = n
  mask : vm head.m (st.acc.fs ++ st.acc.hostFs) opened.maskProof st.tr = .ok opened.afterM
  noOut : outStage = true → st.acc.claims.out = []
  checkA : check .a st.acc.claims.a opened.afterM = .ok ()
  readA : vp .a head.a st.acc.claims.a opened.aProof opened.afterM = .ok opened.afterA
  checkH : check .h (st.acc.claims.h ++ [logup]) opened.afterA = .ok ()
  readH : vp .h head.h (st.acc.claims.h ++ [logup]) opened.hProof opened.afterA = .ok opened.afterH

private theorem openedChecks (D : OwnedEndpoints.LocalOpenings)
    (check : Cm → List Block.ZClaim → Tr → Except String Unit)
    (vm : Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (vp : Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (head : EndpointSlotHead) (n : ℕ) (outStage : Bool) (logup : Block.ZClaim)
    (st : OwnedSchedule.SlotCursor) (opened : OwnedEndpoints.Opened)
    (h : OwnedEndpoints.openM_A_H D check vm vp head n outStage logup st = .ok opened) :
    OpenedChecks check vm vp head n outStage logup st opened := by
  unfold OwnedEndpoints.openM_A_H at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hCount
    simp only [ex_bind_ok_iff] at h
    obtain ⟨m, _, tm, hm, h⟩ := h
    split at h
    · cases h
    · rename_i hOut
      simp only [ex_bind_ok_iff] at h
      obtain ⟨u, hca, ap, _, ta, ha, v, hch, hp, _, th, hh, he⟩ := h
      cases u
      cases v
      cases he
      exact ⟨by simpa using hCount, hm, fun h => by simpa [h, List.isEmpty_iff] using hOut, hca, ha, hch, hh⟩

private theorem ownedOutcLoop (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (prepared : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (written : OwnedSchedule.SlotCursor)
    (h : OwnedSchedule.ownedOutcSlots H V roots D prepared pairs census t = .ok (slots, written)) :
    let head := jOutcSlotHead H V roots t
    let ch := OutcV.bga head.draws
    OwnedSchedule.proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared
      .outC ch.1 ch.2.1 ch.2.2 V.lay.ns 0 (OwnedSchedule.slotStart head pairs census) = .ok (slots, written) := by
  unfold OwnedSchedule.ownedOutcSlots at h
  dsimp only at h
  split at h
  · cases h
  · exact h

private theorem openedOutcSlots_eq (H : HIn → Dig) (V : OutcV) (opened : OwnedEndpoints.Opened)
    (head : EndpointSlotHead) (slots : List SlotProof) (t : Tr) :
    jOutcSlots H V (opened.core head slots) t = jOutcSlots H V (head.slotCore slots) t := rfl

private abbrev OutcReads :=
  List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr

private def outcSeg (head : EndpointSlotHead) (slots : List SlotProof)
    (opened : OwnedEndpoints.Opened) : StageSeg :=
  ⟨none, opened.core head slots, []⟩

private theorem outcBoundaries {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings) (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hw : OwnedEndpoints.outc H V roots openings D entered = .ok (seg, pairs, c, ending)) :
    let head := jOutcSlotHead H V roots entered.transcript
    ∃ (slots : List SlotProof) (written : OwnedSchedule.SlotCursor) (native : OutcReads)
      (read : OwnedSchedule.SlotCursor) (opened : OwnedEndpoints.Opened),
      OwnedSchedule.ownedOutcSlots H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
          entered.joint.census entered.transcript = .ok (slots, written) ∧
      jOutcSlots H V (head.slotCore slots) (V.frame H entered.transcript) = .ok native ∧
      OwnedEndpoints.readSlots written native.2 = .ok read ∧
      OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H) head
          V.lay.nFunctionals true V.lay.logupSumClaim read = .ok opened ∧
      read.acc.claims.inp = [] ∧ seg = outcSeg head slots opened ∧ c = read.census ∧ ending = opened.afterH := by
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  generalize hLocal : OwnedSchedule.ownedOutcSlots H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
    entered.joint.census entered.transcript = localResult at hw
  simp only [ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hn, read, hr, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · rename_i hLeft
    simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨hs, _, hc, ht⟩ := hw
    have hValue : localResult = .ok (slots, written) := by
      clear hLocal
      cases localResult with
      | error e => cases hp
      | ok value =>
        cases hp
        rfl
    have hi : read.acc.claims.inp = [] := by simpa [List.isEmpty_iff] using hLeft
    dsimp only
    refine ⟨slots, written, native, read, opened, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hValue
    · exact hn
    · exact hr
    · exact ho
    · exact hi
    · exact hs.symm
    · exact hc.symm
    · exact ht.symm

private theorem outcReadAcc (H : HIn → Dig) (V : OutcV) (t : Tr)
    (head : EndpointSlotHead) (slots : List SlotProof) (opened : OwnedEndpoints.Opened)
    (native : OutcReads) (written read : OwnedSchedule.SlotCursor)
    (hn : jOutcSlots H V (head.slotCore slots) (V.frame H t) = .ok native)
    (hr : OwnedEndpoints.readSlots written native.2 = .ok read) :
    jOutcSlots H V (outcSeg head slots opened).core (V.frame H t) =
      .ok (native.1, native.2.1, read.acc, native.2.2.2.1, read.tr) := by
  obtain ⟨ha, ht⟩ := exactSlotReads written read native.2 hr
  change jOutcSlots H V (opened.core head slots) (V.frame H t) = _
  rw [openedOutcSlots_eq, hn, ha, ht]

private theorem outcVerifyReads (H : HIn → Dig) (V : OutcV) (t : Tr)
    (head : EndpointSlotHead) (slots : List SlotProof) (opened : OwnedEndpoints.Opened)
    (read : OwnedSchedule.SlotCursor) (draws : List Fp2) (recs : List SlotRec) (rows : List (Lane × TermClaim))
    (hPath : EndPaths V.blk.path (outcSeg head slots opened))
    (hRead : jOutcSlots H V (outcSeg head slots opened).core (V.frame H t) =
      .ok (draws, recs, read.acc, rows, read.tr))
    (ho : OpenedChecks (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H) head
      V.lay.nFunctionals true V.lay.logupSumClaim read opened)
    (hin : read.acc.claims.inp = []) :
    jOutcVerify H V (outcSeg head slots opened) t = .ok ((rows, []), opened.afterH) := by
  have hA := samePathCheck "stage A" "stage OUT-C A" _ _ _ hPath.a
  have hH := samePathCheck "stage H" "stage OUT-C H" _ _ _ hPath.h
  have hout := ho.noOut rfl
  have hlen : read.acc.fs.length + read.acc.hostFs.length = V.lay.nFunctionals := by simpa using ho.count
  let seg := outcSeg head slots opened
  have hSA : seg.core.aRoot = head.a := rfl
  have hSH : seg.core.hRoot = head.h := rfl
  have hSM : seg.core.maskRoot = head.m := rfl
  have hOA : seg.core.aOpen = opened.aProof := rfl
  have hOH : seg.core.hOpen = opened.hProof := rfl
  have hOM : seg.core.maskOpen = opened.maskProof := rfl
  have hClose : seg.closes = [] := rfl
  have hRoot : seg.bRoot = none := rfl
  change pathsDepth "stage OUT-C A" V.blk.path 0 seg.core.aOpen.columns = .ok () at hA
  change pathsDepth "stage OUT-C H" V.blk.path 0 seg.core.hOpen.columns = .ok () at hH
  have hM : pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns = .ok () := hPath.m
  change jOutcVerify H V seg t = .ok ((rows, []), opened.afterH)
  change jOutcSlots H V seg.core (V.frame H t) = .ok (draws, recs, read.acc, rows, read.tr) at hRead
  simp only [jOutcVerify, hClose, hRoot, hA, hH, hM, hRead, Bind.bind, Except.bind]
  simp [refuseIf, withPre, hSA, hSH, hSM, hOA, hOH, hOM,
    hlen, ho.mask, hout, ho.checkA, ho.readA, ho.checkH, ho.readH, hin]

private theorem outcPush (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (prepared : PreparedPairSource) (pairs : LivePairs) (census : Census) (t : Tr)
    (slots : List SlotProof) (written read : OwnedSchedule.SlotCursor) (native : OutcReads)
    (hs : OwnedSchedule.ownedOutcSlots H V roots D prepared pairs census t = .ok (slots, written))
    (hr : OwnedEndpoints.readSlots written native.2 = .ok read) :
    pushAll census .outC native.2.2.2.1 = some read.census := by
  let head := jOutcSlotHead H V roots t
  let ch := OutcV.bga head.draws
  exact ReadbackCensus.proveLoop_readSlots_census H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D
    prepared .outC ch.1 ch.2.1 ch.2.2 V.lay.ns 0 (OwnedSchedule.slotStart head pairs census)
    written read slots native.2 rfl (ownedOutcLoop H V roots D prepared pairs census t slots written hs) hr

/-- The successful sender's OUT-C slot proofs, opening chain, emitted
records and ending cut equal the independent OUT-C phase. -/
theorem writtenOutc_replay {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings) (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hPath : EndPaths V.blk.path seg)
    (hw : OwnedEndpoints.outc H V roots openings D entered = .ok (seg, pairs, c, ending)) :
    ∃ rows, jOutcVerify H V seg entered.transcript = .ok ((rows, []), ending) ∧
      pushAll entered.joint.census .outC rows = some c := by
  obtain ⟨slots, written, native, read, opened, hs, hn, hr, ho, hi, he, hc, ht⟩ :=
    outcBoundaries H V roots openings D entered seg pairs c ending hw
  let t := entered.transcript
  let head := jOutcSlotHead H V roots t
  have hS : seg = outcSeg head slots opened := he
  rw [hS] at hPath
  have hR := outcReadAcc H V t head slots opened native written read hn hr
  have hO := openedChecks openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H) head
    V.lay.nFunctionals true V.lay.logupSumClaim read opened ho
  refine ⟨native.2.2.2.1, ?_, ?_⟩
  · rw [hS, ht]
    exact outcVerifyReads H V t head slots opened read native.1 native.2.1 native.2.2.2.1 hPath hR hO hi
  · rw [hc]
    exact outcPush H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
      entered.joint.census t slots written read native hs hr

/-- IN-C verifies the same token endpoint that the sender opens, after
A, M and H on this transcript. The emitted IO rows append to the same
owner census; the reader carries no leftover output claim. -/
theorem writtenInc_replay {Source : Type} (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hPath : EndPaths V.blk.path seg)
    (hToken : pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns = .ok ())
    (hw : OwnedEndpoints.inc H V roots openings D epRoot token entered = .ok (seg, pairs, c, ending)) :
    seg.bRoot = none ∧ ∃ rows, jIncVerify H V epRoot seg entered.transcript = .ok ((rows, []), ending) ∧
      pushAll entered.joint.census .inC rows = some c := by
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hn, read, hr, opened, ho, u, hCheck,
    close, _, afterToken, hReadToken, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · rename_i hLeft
    simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    let head := jIncSlotHead H V roots entered.transcript
    let P := V.bp (incCtx V.pub head.draws)
    let elog := incElog V.pub V.geo.bLogN
    have hLoop : OwnedSchedule.proveLoop H P elog jIncSel (D head.draws) entered.owner.sourceSeal.prepared
        .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0 (OwnedSchedule.slotStart head entered.owner.pairs entered.joint.census) =
        .ok (slots, written) := by
      have h0 : OwnedSchedule.ownedIncSlots H V roots D entered.owner.sourceSeal.prepared entered.owner.pairs
          entered.joint.census entered.transcript = .ok (slots, written) := localSlots_ok _ _ _ hp
      unfold OwnedSchedule.ownedIncSlots at h0
      dsimp only at h0
      split at h0
      · cases h0
      · exact h0
    have hc := ReadbackCensus.proveLoop_readSlots_census H P elog jIncSel (D head.draws)
      entered.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
      (OwnedSchedule.slotStart head entered.owner.pairs entered.joint.census) written read slots native rfl hLoop hr
    have ⟨hAcc, hTr⟩ := exactSlotReads written read native hr
    have ho' := openedChecks openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H) head
      V.lay.nFunctionals false V.lay.logupSumClaim read opened ho
    refine ⟨rfl, native.2.2.1, ?_, hc⟩
    obtain ⟨recs, acc, rows, tr⟩ := native
    change read.acc = acc at hAcc
    change read.tr = tr at hTr
    rw [← hAcc, ← hTr] at hn
    let readSeg : StageSeg := ⟨none, opened.core head slots, [close]⟩
    change jIncVerify H V epRoot readSeg entered.transcript = .ok ((rows, []), afterToken)
    have hRead : jIncSlots H V readSeg.core (jIncFrame H V entered.transcript) = .ok (recs, read.acc, rows, read.tr) := hn
    have hA := samePathCheck "stage A" "stage IN-C A" _ _ _ hPath.a
    have hH := samePathCheck "stage H" "stage IN-C H" _ _ _ hPath.h
    have hout : read.acc.claims.out = [] := by simpa [List.isEmpty_iff] using hLeft
    have hlen : read.acc.fs.length + read.acc.hostFs.length = V.lay.nFunctionals := by simpa using ho'.count
    have hSA : readSeg.core.aRoot = head.a := rfl
    have hSH : readSeg.core.hRoot = head.h := rfl
    have hSM : readSeg.core.maskRoot = head.m := rfl
    have hOA : readSeg.core.aOpen = opened.aProof := rfl
    have hOH : readSeg.core.hOpen = opened.hProof := rfl
    have hOM : readSeg.core.maskOpen = opened.maskProof := rfl
    have hClose : readSeg.closes = [close] := rfl
    have hRoot : readSeg.bRoot = none := rfl
    change pathsDepth "stage IN-C A" V.blk.path 0 readSeg.core.aOpen.columns = .ok () at hA
    change pathsDepth "stage IN-C H" V.blk.path 0 readSeg.core.hOpen.columns = .ok () at hH
    have hM : pathsDepth "M" Block.W16R2.maskPath 0 readSeg.core.maskOpen.columns = .ok () := hPath.m
    have hE : pathsDepth "input token endpoint" V.ed.path 0 (readSeg.closes.headD IncV.ozk0).columns = .ok () := hToken
    simp only [jIncVerify, hA, hH, hM, hE, hRead, Bind.bind, Except.bind]
    simp [refuseIf, withPre, hClose, hRoot, hSA, hSH, hSM, hOA, hOH, hOM,
      hlen, ho'.mask, hout, ho'.checkA, ho'.readA, ho'.checkH, ho'.readH, hCheck, hReadToken]

private def exampleDig : Dig := ⟨List.replicate 32 0, by simp⟩
private def probeEndpointPath (ok : Bool) : Except String Unit :=
  pathsDepth "input token endpoint" (if ok then 1 else 0) 0 [⟨0, [], exampleDig, [exampleDig]⟩]

theorem endpointPath_fixture : probeEndpointPath true = .ok () ∧ (probeEndpointPath false).toBool = false :=
  ⟨rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := probeEndpointPath b = .ok ()

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, endpointPath_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ReadbackEndpoints
