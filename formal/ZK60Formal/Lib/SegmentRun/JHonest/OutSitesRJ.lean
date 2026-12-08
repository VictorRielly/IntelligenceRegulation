/-
Order b4 (a) of the J8 lane record (FINDING 12 ruling (a)): **the OUT-C site extractors at any leaf rule.**

Twins of the OUT-C extractor helpers of `InstalledCover28OutC` (`outHeadBaseTr`, `outSlotCur`, `outCheckATr`,
`outCheckHTr`, `outOpenZeroTr`) and of `outCSiteExtractor` / `outCSiteExtractor_bound_le`, reading the corrected plan's
canonical state `TraceStateRJ.traceStateAtRC lr`, its algorithms `cfgAlgsRC lr` and its OUT-C verifier record
`outInstanceVR lr` in place of v1's. The site family (kinds and counts `cursorSiteCounts .outC`) and the per-site bounds
(`kPer`) are v1's, so the completeness constant is unchanged. The kind-0 / kind-1 sites read the stage record's own
`checkOpening` challenges (a code check the leaf-rule record keeps), not the honest openings' acceptance.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the kind-2 extractor's bound is within `kPer` at every rule, instance and
start; failure control: a kind-6 index does not exist (`cursorSiteCounts .outC 6 = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28OutC

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.OutSitesRJ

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC outInstanceVR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
noncomputable def outHeadBaseTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : Tr :=
  let vo := outInstanceVR lr P
  let roots := (cfgAlgsRC lr P).outRoots s
  Tr.absorb P.H (absorbRoot P.H (vo.frame P.H st.transcript) labA roots.a vo.bp.aRows vo.bp.logCols)
    labM roots.m.toList

noncomputable def outSlotCurR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAtRC lr P s t0 .outC
  let vo := outInstanceVR lr P
  let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  let bga := OutcV.bga head.draws
  proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
    st.owner.sourceSeal.prepared .outC bga.1 bga.2.1 bga.2.2 i 0
    (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)

noncomputable def outCheckATrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAtRC lr P s t0 .outC
  let vo := outInstanceVR lr P
  let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  let r1 ← outSlotCurR lr P s t0 8
  let ops := (cfgAlgsRC lr P).outOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vo.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vo.lay.aProx)

noncomputable def outCheckHTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAtRC lr P s t0 .outC
  let vo := outInstanceVR lr P
  let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
  let r1 ← outSlotCurR lr P s t0 8
  let (afterM, _, _) ← outCheckATrR lr P s t0
  let ops := (cfgAlgsRC lr P).outOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vo.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vo.lay.logupSumClaim]).length, vo.lay.hProx)

noncomputable def outOpenZeroTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (j : ℕ) : Option Tr :=
  if j < 12000 then
    match outCheckATrR lr P s t0 with
    | some (afterM, nA, _) => if j < nA then some (drawTrAt P.H afterM j) else none
    | none => none
  else if j = 12000 then
    match outCheckATrR lr P s t0 with
    | some (afterM, nA, proxA) => some (drawTrAt P.H afterM (nA + proxA))
    | none => none
  else if j < 24001 then
    match outCheckHTrR lr P s t0 with
    | some (afterA, nH, _) => if j - 12001 < nH then some (drawTrAt P.H afterA (j - 12001)) else none
    | none => none
  else if j = 24001 then
    match outCheckHTrR lr P s t0 with
    | some (afterA, nH, proxH) => some (drawTrAt P.H afterA (nH + proxH))
    | none => none
  else none

/-- Canonical site extractor mapping every `(c, kind, idx)` to its pre-squeeze transcript,
pre-squeeze finite context, and finite bad challenge set. -/
noncomputable def outCSiteExtractorR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ =>
    match idx.val with
    | 0 => lineBadExtractor fun s =>
        (outCheckATrR lr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | _ => lineBadExtractor fun s =>
        (outCheckHTrR lr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
  | ⟨1, _⟩ => unitZeroExtractor (fun s => outOpenZeroTrR lr P s t0 idx.val)
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let cur ← outSlotCurR lr P s t0 idx.val
      let vo := outInstanceVR lr P
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 18
      let j := idx.val % 18
      if hi : i < 8 then do
        let st ← traceStateAtRC lr P s t0 .outC
        let vo := outInstanceVR lr P
        let head := jOutcSlotHead P.H vo ((cfgAlgsRC lr P).outRoots s) st.transcript
        let bga := OutcV.bga head.draws
        let cur ← outSlotCurR lr P s t0 i
        let Q := StageV.atLog vo.bp vo.bp.endpointLogN
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf bga.1 bga.2.1 bga.2.2 cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jOutcSel i with
            | none => (cfgAlgsRC lr P).outSlot s i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).outSlot s i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < outcNzList.length then
      let p := outcNzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← outSlotCurR lr P s t0 p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ =>
    { PreCtx := Fp2
      trOf := fun s => (traceStateAtRC lr P s t0 .outC).map fun st => drawTrAt P.H (outHeadBaseTrR lr P s st) 1
      prevOf := fun s => (traceStateAtRC lr P s t0 .outC).map fun st => HonestOpen.drawAt P.H (outHeadBaseTrR lr P s st) 0
      bad := fun gamma => outcAlphaChunkAt gamma idx.val
      boundK := 2 ^ 17
      card_le := fun gamma => outcAlphaChunkAt_card gamma idx.val }
  | ⟨6, _⟩ => idx.elim0

theorem outCSiteExtractorR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) :
    (outCSiteExtractorR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · dsimp only [outCSiteExtractorR]
    rcases idx with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [lineBadExtractor, kPer]
    | succ => simp [lineBadExtractor, kPer]
  · simp [outCSiteExtractorR, unitZeroExtractor, kPer]
  · simp [outCSiteExtractorR, unitZeroExtractor, kPer]
  · simp [outCSiteExtractorR, unitDegExtractor, kPer]
  · dsimp only [outCSiteExtractorR]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [outCSiteExtractorR, kPer]
  · exact idx.elim0


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site kind; premise: it is kind `2`; conclusion: at every rule, instance, start and index
the twin extractor's bound is at most `kPer` of that kind, and (failure control) kind `6` has no OUT-C index. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 7
  premises kd := kd = ⟨2, by decide⟩
  honestAccepts kd := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
      (idx : Fin (cursorSiteCounts .outC kd)),
      (outCSiteExtractorR lr P t0 kd idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kd)
    ∧ cursorSiteCounts .outC ⟨6, by decide⟩ = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨2, by decide⟩, rfl, fun lr P t0 idx => outCSiteExtractorR_bound_le lr P t0 _ idx, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.OutSitesRJ
