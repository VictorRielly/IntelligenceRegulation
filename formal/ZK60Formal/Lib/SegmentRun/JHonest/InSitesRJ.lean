/-
Order b2 (a) of the J8 lane record (FINDING 12 ruling (a)): **the IN-C site extractors at any leaf rule.**

Twins of the IN-C extractor helpers of `InstalledCover28InC` (`inHeadBaseTr`, `inSlotStart`, `inSlotCur`,
`inCheckATr`, `inCheckHTr`, `inCheckEpTr`, `incOpenZeroTr`) and of `inCSiteExtractor` / `inCSiteExtractor_bound_le`,
reading the corrected plan's canonical state `TraceStateRJ.traceStateAtRC lr`, its algorithms `cfgAlgsRC lr` and its
IN-C verifier record `inInstanceVR lr` in place of v1's. The site family (kinds and counts `cursorSiteCounts .inC`) and
the per-site bounds (`kPer`) are v1's, so the completeness constant is unchanged. The kind-0 / kind-1 sites read the
stage record's own `checkOpening` challenges (a code check the leaf-rule record keeps), not the honest openings'
acceptance. The leaf-free `inEnteredState` is used as it is.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the kind-2 extractor's bound is `1`, within `kPer` (`1`), at every
rule, instance and start; failure control: a kind-6 index does not exist (`cursorSiteCounts .inC 6 = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TraceStateRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InSitesRJ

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
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

noncomputable def inHeadBaseTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : Tr :=
  let vi := inInstanceVR lr P
  let roots := (cfgAlgsRC lr P).inRoots s
  let entered := inEnteredState P st
  let frame := jIncFrame P.H vi entered.transcript
  let skim : EndpointSlotHead := { a := roots.a, m := roots.m, h := roots.a, draws := [], beforeSlots := frame }
  vi.headT P.H (skim.slotCore []) frame

noncomputable def inSlotStartR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : OwnedSchedule.SlotCursor :=
  let vi := inInstanceVR lr P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  OwnedSchedule.slotStart head entered.owner.pairs entered.joint.census

noncomputable def inSlotCurR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAtRC lr P s t0 .inC
  let vi := inInstanceVR lr P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  let bp := vi.bp (incCtx vi.pub head.draws)
  proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
    entered.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero i 0 (inSlotStartR lr P s st)

noncomputable def inCheckATrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAtRC lr P s t0 .inC
  let vi := inInstanceVR lr P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  let r1 ← inSlotCurR lr P s t0 4
  let ops := (cfgAlgsRC lr P).inOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vi.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vi.lay.aProx)

noncomputable def inCheckHTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAtRC lr P s t0 .inC
  let vi := inInstanceVR lr P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  let r1 ← inSlotCurR lr P s t0 4
  let (afterM, _, _) ← inCheckATrR lr P s t0
  let ops := (cfgAlgsRC lr P).inOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vi.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vi.lay.logupSumClaim]).length, vi.lay.hProx)

noncomputable def inCheckEpTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option Tr := do
  let st ← traceStateAtRC lr P s t0 .inC
  let vi := inInstanceVR lr P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  let r1 ← inSlotCurR lr P s t0 4
  let (afterA, _, _) ← inCheckHTrR lr P s t0
  let ops := (cfgAlgsRC lr P).inOpen s
  let hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  match ops.h head.draws head.h hs afterA with
  | .error _ => none
  | .ok hProof =>
    match vi.pcsVerify P.H .h head.h hs hProof afterA with
    | .error _ => none
    | .ok afterH => some afterH

noncomputable def incOpenZeroTrR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (j : ℕ) : Option Tr :=
  if j < 16384 then
    match inCheckATrR lr P s t0 with
    | some (afterM, nA, _) => if j < nA then some (drawTrAt P.H afterM j) else none
    | none => none
  else if j = 16384 then
    match inCheckATrR lr P s t0 with
    | some (afterM, nA, proxA) => some (drawTrAt P.H afterM (nA + proxA))
    | none => none
  else if j < 32769 then
    match inCheckHTrR lr P s t0 with
    | some (afterA, nH, _) => if j - 16385 < nH then some (drawTrAt P.H afterA (j - 16385)) else none
    | none => none
  else if j = 32769 then
    match inCheckHTrR lr P s t0 with
    | some (afterA, nH, proxH) => some (drawTrAt P.H afterA (nH + proxH))
    | none => none
  else if j = 32770 then
    match inCheckEpTrR lr P s t0 with
    | some afterH => some (drawTrAt P.H afterH 0)
    | none => none
  else if j = 32771 then
    match inCheckEpTrR lr P s t0 with
    | some afterH => some (drawTrAt P.H afterH (1 + 3))
    | none => none
  else none

noncomputable def inCSiteExtractorR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ =>
    match idx.val with
    | 0 => lineBadExtractor fun s =>
        (inCheckATrR lr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | 1 => lineBadExtractor fun s =>
        (inCheckHTrR lr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | _ => lineBadExtractor fun s =>
        (inCheckEpTrR lr P s t0).map fun t => (drawTrAt P.H t 5, HonestOpen.drawAt P.H t 4)
  | ⟨1, _⟩ => unitZeroExtractor (fun s => incOpenZeroTrR lr P s t0 idx.val)
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let st ← traceStateAtRC lr P s t0 .inC
      let vi := inInstanceVR lr P
      let entered := inEnteredState P st
      let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
      let cur ← inSlotCurR lr P s t0 idx.val
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN idx.val)
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 36
      let j := idx.val % 36
      if hi : i < 4 then do
        let st ← traceStateAtRC lr P s t0 .inC
        let vi := (cfgAlgsRC lr P).input
        let entered := inEnteredState P st
        let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
        let cur ← inSlotCurR lr P s t0 i
        let bp := vi.bp (incCtx vi.pub head.draws)
        let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jIncSel i with
            | none => (cfgAlgsRC lr P).inSlot s head.draws i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).inSlot s head.draws i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < incNzList.length then
      let p := incNzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← inSlotCurR lr P s t0 p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ =>
    { PreCtx := Fin (2 + idx.val) → Fp2
      trOf := fun s => (traceStateAtRC lr P s t0 .inC).map fun st => drawTrAt P.H (inHeadBaseTrR lr P s st) (2 + idx.val)
      prevOf := fun s => (traceStateAtRC lr P s t0 .inC).map fun st =>
        let base := inHeadBaseTrR lr P s st
        let draws := (Tr.challengeFp2Vec P.H base 15).1
        fun j : Fin (2 + idx.val) => draws.getD j.val Fp2.zero
      bad := incAlphaBadAt P idx.val
      boundK := 2 ^ 17
      card_le := incAlphaBadAt_card P idx.val }
  | ⟨6, _⟩ => idx.elim0

theorem inCSiteExtractorR_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) :
    (inCSiteExtractorR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · dsimp only [inCSiteExtractorR]
    rcases idx with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [lineBadExtractor, kPer]
    | succ iv' =>
      cases iv' with
      | zero => simp [lineBadExtractor, kPer]
      | succ => simp [lineBadExtractor, kPer]
  · simp [inCSiteExtractorR, unitZeroExtractor, kPer]
  · simp [inCSiteExtractorR, unitZeroExtractor, kPer]
  · simp [inCSiteExtractorR, unitDegExtractor, kPer]
  · dsimp only [inCSiteExtractorR]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [inCSiteExtractorR, kPer]
  · exact idx.elim0
/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a site kind; premise: it is kind `2`; conclusion: at every rule, instance, start and index
the twin extractor's bound is at most `kPer` of that kind, and (failure control) kind `6` has no IN-C index. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 7
  premises kd := kd = ⟨2, by decide⟩
  honestAccepts kd := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
      (idx : Fin (cursorSiteCounts .inC kd)),
      (inCSiteExtractorR lr P t0 kd idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kd)
    ∧ cursorSiteCounts .inC ⟨6, by decide⟩ = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨2, by decide⟩, rfl, fun lr P t0 idx => inCSiteExtractorR_bound_le lr P t0 _ idx, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.InSitesRJ
