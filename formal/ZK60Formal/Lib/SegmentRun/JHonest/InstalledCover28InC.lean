/-
IN-C stage site extractors and deterministic refusal cover (`inc_cover_of_detOk`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC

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

private noncomputable def inEnteredState (P : NativeWiring.ShieldInstance)
    (st : WireRun.RunState ProverTower.Committed) : WireRun.RunState ProverTower.Committed :=
  { cursor := st.cursor
    transcript := jBindRootC P.H P.statementDigest st.binding st.owner.sourceSeal.root st.transcript
    binding := st.binding
    root := some st.owner.sourceSeal.root
    joint := st.joint
    owner := st.owner }

private noncomputable def inHeadBaseTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : Tr :=
  let vi := inInstanceV P
  let roots := (cfgAlgs P).inRoots s
  let entered := inEnteredState P st
  let frame := jIncFrame P.H vi entered.transcript
  let skim : EndpointSlotHead := { a := roots.a, m := roots.m, h := roots.a, draws := [], beforeSlots := frame }
  vi.headT P.H (skim.slotCore []) frame

private noncomputable def inSlotStart (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : OwnedSchedule.SlotCursor :=
  let vi := inInstanceV P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  OwnedSchedule.slotStart head entered.owner.pairs entered.joint.census

private noncomputable def inSlotCur (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAt P s t0 .inC
  let vi := inInstanceV P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  let bp := vi.bp (incCtx vi.pub head.draws)
  proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
    entered.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero i 0 (inSlotStart P s st)

private noncomputable def inCheckATr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAt P s t0 .inC
  let vi := inInstanceV P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  let r1 ← inSlotCur P s t0 4
  let ops := (cfgAlgs P).inOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vi.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vi.lay.aProx)

private noncomputable def inCheckHTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAt P s t0 .inC
  let vi := inInstanceV P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  let r1 ← inSlotCur P s t0 4
  let (afterM, _, _) ← inCheckATr P s t0
  let ops := (cfgAlgs P).inOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vi.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vi.lay.logupSumClaim]).length, vi.lay.hProx)

private noncomputable def inCheckEpTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option Tr := do
  let st ← traceStateAt P s t0 .inC
  let vi := inInstanceV P
  let entered := inEnteredState P st
  let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  let r1 ← inSlotCur P s t0 4
  let (afterA, _, _) ← inCheckHTr P s t0
  let ops := (cfgAlgs P).inOpen s
  let hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  match ops.h head.draws head.h hs afterA with
  | .error _ => none
  | .ok hProof =>
    match vi.pcsVerify P.H .h head.h hs hProof afterA with
    | .error _ => none
    | .ok afterH => some afterH

private noncomputable def incOpenZeroTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (j : ℕ) : Option Tr :=
  if j < 16384 then
    match inCheckATr P s t0 with
    | some (afterM, nA, _) => if j < nA then some (drawTrAt P.H afterM j) else none
    | none => none
  else if j = 16384 then
    match inCheckATr P s t0 with
    | some (afterM, nA, proxA) => some (drawTrAt P.H afterM (nA + proxA))
    | none => none
  else if j < 32769 then
    match inCheckHTr P s t0 with
    | some (afterA, nH, _) => if j - 16385 < nH then some (drawTrAt P.H afterA (j - 16385)) else none
    | none => none
  else if j = 32769 then
    match inCheckHTr P s t0 with
    | some (afterA, nH, proxH) => some (drawTrAt P.H afterA (nH + proxH))
    | none => none
  else if j = 32770 then
    match inCheckEpTr P s t0 with
    | some afterH => some (drawTrAt P.H afterH 0)
    | none => none
  else if j = 32771 then
    match inCheckEpTr P s t0 with
    | some afterH => some (drawTrAt P.H afterH (1 + 3))
    | none => none
  else none

noncomputable def inCSiteExtractor (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ =>
    match idx.val with
    | 0 => lineBadExtractor fun s =>
        (inCheckATr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | 1 => lineBadExtractor fun s =>
        (inCheckHTr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | _ => lineBadExtractor fun s =>
        (inCheckEpTr P s t0).map fun t => (drawTrAt P.H t 5, HonestOpen.drawAt P.H t 4)
  | ⟨1, _⟩ => unitZeroExtractor (fun s => incOpenZeroTr P s t0 idx.val)
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let st ← traceStateAt P s t0 .inC
      let vi := inInstanceV P
      let entered := inEnteredState P st
      let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
      let cur ← inSlotCur P s t0 idx.val
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN idx.val)
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 36
      let j := idx.val % 36
      if hi : i < 4 then do
        let st ← traceStateAt P s t0 .inC
        let vi := (cfgAlgs P).input
        let entered := inEnteredState P st
        let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
        let cur ← inSlotCur P s t0 i
        let bp := vi.bp (incCtx vi.pub head.draws)
        let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jIncSel i with
            | none => (cfgAlgs P).inSlot s head.draws i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < incNzList.length then
      let p := incNzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← inSlotCur P s t0 p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ =>
    { PreCtx := Fin (2 + idx.val) → Fp2
      trOf := fun s => (traceStateAt P s t0 .inC).map fun st => drawTrAt P.H (inHeadBaseTr P s st) (2 + idx.val)
      prevOf := fun s => (traceStateAt P s t0 .inC).map fun st =>
        let base := inHeadBaseTr P s st
        let draws := (Tr.challengeFp2Vec P.H base 15).1
        fun j : Fin (2 + idx.val) => draws.getD j.val Fp2.zero
      bad := incAlphaBadAt P idx.val
      boundK := 2 ^ 17
      card_le := incAlphaBadAt_card P idx.val }
  | ⟨6, _⟩ => idx.elim0

theorem inCSiteExtractor_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) :
    (inCSiteExtractor P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · dsimp only [inCSiteExtractor]
    rcases idx with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [lineBadExtractor, kPer]
    | succ iv' =>
      cases iv' with
      | zero => simp [lineBadExtractor, kPer]
      | succ => simp [lineBadExtractor, kPer]
  · simp [inCSiteExtractor, unitZeroExtractor, kPer]
  · simp [inCSiteExtractor, unitZeroExtractor, kPer]
  · simp [inCSiteExtractor, unitDegExtractor, kPer]
  · dsimp only [inCSiteExtractor]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [inCSiteExtractor, kPer]
  · exact idx.elim0

private theorem inV_logN (P : NativeWiring.ShieldInstance) : (inInstanceV P).lay.logN = 12 := rfl

private theorem inV_aRows_eq (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).lay.aRows = (inInstanceV P).lay.aProx + 2 := rfl

private theorem inV_hRows_eq (P : NativeWiring.ShieldInstance) :
    (inInstanceV P).lay.hRows = (inInstanceV P).lay.hProx + 2 := rfl

private theorem inV_eq_shdVi (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
  unfold inInstanceV cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig
  dsimp only; rw [hEmb]

private theorem inV_bp_slotsLen (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (ch : List Fp2) :
    ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch)).geom.slots.length = 4 := by
  rw [inV_eq_shdVi P hEmb]; rfl

private theorem inV_bp_draws_eq (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (ch : List Fp2) (i : ℕ) :
    (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i =
    StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
  rw [inV_eq_shdVi P hEmb]; rfl

private theorem inV_atLog_eq (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (ch : List Fp2) (i : ℕ) :
    StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i) =
    StageV.atLog ((shdVi P.stageTag P.statement P.embeddingDigest P.inRow).bp
      (incCtx (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub ch))
      (incElog (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub
        (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo.bLogN i) := by
  rw [inV_eq_shdVi P hEmb]

private theorem shdVi_atLog_define (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (ch : List Fp2) (i : ℕ) :
    (StageV.atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub (shdVi tag Rp embDigest bInRow).geo.bLogN i)).define =
      incDefine (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow)
        (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) ch) := rfl

private theorem shdVi_atLog_draws (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (ch : List Fp2) (i : ℕ) :
    (StageV.atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub (shdVi tag Rp embDigest bInRow).geo.bLogN i)).draws i =
      StageV.incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) i := rfl

private theorem shdVi_atLog_shape (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (ch : List Fp2) (i : ℕ) :
    slotShape (StageV.atLog ((shdVi tag Rp embDigest bInRow).bp (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
      (incElog (shdVi tag Rp embDigest bInRow).pub (shdVi tag Rp embDigest bInRow).geo.bLogN i)) i =
      slotShape ((shdVi tag Rp embDigest bInRow).bp
        (incCtx (shdP_incPub Rp embDigest (embFoldL Rp.inp)) ch)) i := rfl

private theorem in_headCh_len15 (P : NativeWiring.ShieldInstance) (r : EndpointSlotRoots) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceV P) r tr).draws.length = 15 := by
  unfold jIncSlotHead StageV.IncV.headCh; dsimp only; rw [chalVec_length]
  exact (shdP_incPub_logs _ _ _).2.2.2.2

private theorem inV_pub_eq (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    (inInstanceV P).pub = shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp) := by
  rw [inV_eq_shdVi P hEmb]; rfl

private theorem inCSiteExtractor_5 (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin 13) :
    inCSiteExtractor P t0 ⟨5, by decide⟩ ⟨idx.val, by simp [cursorSiteCounts]⟩ =
      { PreCtx := Fin (2 + idx.val) → Fp2
        trOf := fun s => (traceStateAt P s t0 .inC).map fun st => drawTrAt P.H (inHeadBaseTr P s st) (2 + idx.val)
        prevOf := fun s => (traceStateAt P s t0 .inC).map fun st =>
          let base := inHeadBaseTr P s st
          let draws := (Tr.challengeFp2Vec P.H base 15).1
          fun j : Fin (2 + idx.val) => draws.getD j.val Fp2.zero
        bad := incAlphaBadAt P idx.val
        boundK := 2 ^ 17
        card_le := incAlphaBadAt_card P idx.val } := rfl

private theorem inCheckATr_of_ok (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (mProof : Block.MaskOpening) (afterM : Tr)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hinSlot : inSlotCur P s t0 4 = some cur1)
    (hmOp : ((cfgAlgs P).inOpen s).m
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr = .ok mProof)
    (hmVer : (inInstanceV P).maskVerify P.H
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) mProof cur1.tr = .ok afterM) :
    inCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceV P).lay.aProx) := by
  unfold inCheckATr
  simp only [htrace, hinSlot, Bind.bind, Option.bind]
  dsimp only [inEnteredState] at hmOp hmVer ⊢
  rw [hmOp]; dsimp only; rw [hmVer]

private theorem inCheckHTr_of_ok (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (aProof : Block.OpeningZk) (afterA : Tr)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hinSlot : inSlotCur P s t0 4 = some cur1)
    (hinCheckA : inCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceV P).lay.aProx))
    (haOp : ((cfgAlgs P).inOpen s).a
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).a
        cur1.acc.claims.a afterM = .ok aProof)
    (haVer : (inInstanceV P).pcsVerify P.H .a
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).a
        cur1.acc.claims.a aProof afterM = .ok afterA) :
    inCheckHTr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length, (inInstanceV P).lay.hProx) := by
  unfold inCheckHTr
  simp only [htrace, hinSlot, hinCheckA, Bind.bind, Option.bind]
  dsimp only [inEnteredState] at haOp haVer ⊢
  rw [haOp]; dsimp only; rw [haVer]

private theorem in_checkA_refuses_sites (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (gA : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (haLen : cur1.acc.claims.a.length ≤ 16384)
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (inInstanceV P).lay.aRows (inInstanceV P).lay.aSiteRows none (inInstanceV P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (inInstanceV P).lay.logN = .ok gA)
    (hglA : gA.length = incAGroups)
    (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (hinCheckA : inCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceV P).lay.aProx))
    (hchkA : (inInstanceV P).checkOpening P.H .a cur1.acc.claims.a afterM = .error e) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  change checkOpeningExec P.H
      { rows := (inInstanceV P).lay.aRows, siteRows := (inInstanceV P).lay.aSiteRows, sumRows := none,
        prox := (inInstanceV P).lay.aProx, groups := incAGroups }
      (inInstanceV P).lay.logN cur1.acc.claims.a afterM = .error e at hchkA
  unfold checkOpeningExec at hchkA
  rw [inV_logN] at hchkA hgrpA
  simp only [haudA, hgrpA, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglA)] at hchkA
  have hrowA : (inInstanceV P).lay.aProx + 1 < (inInstanceV P).lay.aRows := by
    rw [inV_aRows_eq]; omega
  rcases openingChallenges_to_sites P.H (gA.map Prod.snd) (inInstanceV P).lay.aRows (inInstanceV P).lay.aProx afterM e hrowA hchkA with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumA] at hj
    have hjB : j < 16384 := lt_of_lt_of_le hj haLen
    refine ⟨⟨1, by decide⟩, ⟨j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM j)
    · dsimp only [inCSiteExtractor, unitZeroExtractor, incOpenZeroTr, Fin.val_mk]
      rw [ite_eq_left hjB, hinCheckA]; dsimp only; rw [ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumA] at hz
    refine ⟨⟨1, by decide⟩, ⟨16384, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM (cur1.acc.claims.a.length + (inInstanceV P).lay.aProx))
    · dsimp only [inCSiteExtractor, unitZeroExtractor, incOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (16384 < 16384)), ite_eq_left rfl, hinCheckA]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumA] at hne hline
    rw [drawAt_eq_squeeze] at hline
    refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    refine ⟨drawTrAt P.H afterM (cur1.acc.claims.a.length + (inInstanceV P).lay.aProx + 1),
      HonestOpen.drawAt P.H afterM (cur1.acc.claims.a.length + (inInstanceV P).lay.aProx), ?_, ?_, hline⟩
    · change (lineBadExtractor fun s => (inCheckATr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).trOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckA]; rfl
    · change (lineBadExtractor fun s => (inCheckATr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).prevOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckA]; rfl

private theorem in_checkH_refuses_sites (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterA : Tr) (gH : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (hhLen : (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length ≤ 16384)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (2 ^ 12) (inInstanceV P).lay.hRows
      (inInstanceV P).lay.hSiteRows (some (inInstanceV P).lay.hURows) (inInstanceV P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (inInstanceV P).lay.logN = .ok gH)
    (hglH : gH.length = incHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length)
    (hinCheckH : inCheckHTr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length, (inInstanceV P).lay.hProx))
    (hchkH : (inInstanceV P).checkOpening P.H .h
        (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) afterA = .error e) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set hs := cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]
  change checkOpeningExec P.H
      { rows := (inInstanceV P).lay.hRows, siteRows := (inInstanceV P).lay.hSiteRows, sumRows := some (inInstanceV P).lay.hURows,
        prox := (inInstanceV P).lay.hProx, groups := incHGroups }
      (inInstanceV P).lay.logN hs afterA = .error e at hchkH
  unfold checkOpeningExec at hchkH
  rw [inV_logN] at hchkH hgrpH
  simp only [haudH, hgrpH, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglH)] at hchkH
  have hrowH : (inInstanceV P).lay.hProx + 1 < (inInstanceV P).lay.hRows := by
    rw [inV_hRows_eq]; omega
  rcases openingChallenges_to_sites P.H (gH.map Prod.snd) (inInstanceV P).lay.hRows (inInstanceV P).lay.hProx afterA e hrowH hchkH with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumH] at hj
    have hjB : 16385 + j < 32769 := by omega
    refine ⟨⟨1, by decide⟩, ⟨16385 + j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA j)
    · dsimp only [inCSiteExtractor, unitZeroExtractor, incOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (16385 + j < 16384)),
        ite_eq_right (by omega : ¬ (16385 + j = 16384)),
        ite_eq_left hjB, hinCheckH]
      dsimp only
      have hsub : 16385 + j - 16385 = j := by omega
      rw [hsub, ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumH] at hz
    refine ⟨⟨1, by decide⟩, ⟨32769, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA (hs.length + (inInstanceV P).lay.hProx))
    · dsimp only [inCSiteExtractor, unitZeroExtractor, incOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (32769 < 16384)),
        ite_eq_right (by omega : ¬ (32769 = 16384)),
        ite_eq_right (by omega : ¬ (32769 < 32769)),
        ite_eq_left rfl, hinCheckH]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumH] at hne hline
    rw [drawAt_eq_squeeze] at hline
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    refine ⟨drawTrAt P.H afterA (hs.length + (inInstanceV P).lay.hProx + 1),
      HonestOpen.drawAt P.H afterA (hs.length + (inInstanceV P).lay.hProx), ?_, ?_, hline⟩
    · change (lineBadExtractor fun s => (inCheckHTr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).trOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckH]; rfl
    · change (lineBadExtractor fun s => (inCheckHTr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).prevOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckH]; rfl

private theorem in_openM_A_H_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOk P t0 s)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .inC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (cur1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
      ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = some cur1)
    (hfsLen : (cur1.acc.fs ++ cur1.acc.hostFs).length = (inInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j)
    (hclA : ∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c))
    (hclH : ∀ c ∈ cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws).rows (toZClaim c))
    (haLen : cur1.acc.claims.a.length ≤ 16384)
    (hhLen : (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length ≤ 16384)
    (gA gH : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (inInstanceV P).lay.aRows (inInstanceV P).lay.aSiteRows none (inInstanceV P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (inInstanceV P).lay.logN = .ok gA)
    (hglA : gA.length = incAGroups) (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (2 ^ 12) (inInstanceV P).lay.hRows
      (inInstanceV P).lay.hSiteRows (some (inInstanceV P).lay.hURows) (inInstanceV P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (inInstanceV P).lay.logN = .ok gH)
    (hglH : gH.length = incHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length)
    (href : OpenMAHRefuses ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
      ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
      (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim cur1) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  set ops := (cfgAlgs P).inOpen s
  set fs := cur1.acc.fs ++ cur1.acc.hostFs
  have hDm : ops.m head.m fs cur1.tr = .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs cur1.tr).1 :=
    maskFrom_ok P.H P.stageTag 4 s.input.m head.m fs cur1.tr (in_head_m P s _)
  have hmVer : vi.maskVerify P.H head.m fs (bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs cur1.tr).1 cur1.tr =
      .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs cur1.tr).2 := by
    rw [inV_maskVerify, in_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.input.m 4
      hSOk.hInMHonest fs hmTrue cur1.tr
  have hinSlot : inSlotCur P s t0 4 = some cur1 := by
    unfold inSlotCur inEnteredState
    simp only [htrace, Bind.bind, Option.bind, hSrcEq]
    exact hcur1
  have hinCheckA := inCheckATr_of_ok P s t0 st cur1 _ _ htrace hinSlot hDm hmVer
  rcases href with hne | ⟨e, hmErr⟩ | ⟨m, hmOk, hmCases⟩
  · exact absurd hfsLen hne
  · rw [hDm] at hmErr; cases hmErr
  · rw [hDm] at hmOk
    rw [← Except.ok.inj hmOk] at hmCases
    rcases hmCases with ⟨e, hvErr⟩ | ⟨afterM, hvOk, hRest⟩
    · rw [hmVer] at hvErr; cases hvErr
    · rw [hmVer] at hvOk
      have haMEq := (Except.ok.inj hvOk).symm
      rw [← haMEq] at hinCheckA
      rcases hRest with ⟨hfalse, _⟩ | ⟨e, hchkA⟩ | ⟨e, hDa⟩ | ⟨a, haOk, haCases⟩
      · cases hfalse
      · exact in_checkA_refuses_sites P t0 s cur1 _ gA e haLen haudA hgrpA hglA hsumA hinCheckA hchkA
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.input.a head.a cur1.acc.claims.a afterM (in_head_a P s _)
        rw [hDaOk] at hDa; cases hDa
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.input.a head.a cur1.acc.claims.a afterM (in_head_a P s _)
        rw [hDaOk] at haOk
        rw [← Except.ok.inj haOk] at haCases
        have haVer : vi.pcsVerify P.H .a head.a cur1.acc.claims.a
            (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a cur1.acc.claims.a afterM).1 afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a cur1.acc.claims.a afterM).2 := by
          have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
            s.input.a hSOk.hInAHonest cur1.acc.claims.a hclA afterM
          rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
          have hrows : s.input.a.rows.length = vi.lay.aRows := hSOk.hInARows
          rw [inV_pcsVerify_a, ← hrows, in_head_a]
          exact hpcs
        have hinCheckH := inCheckHTr_of_ok P s t0 st cur1 afterM _ _ htrace hinSlot hinCheckA hDaOk haVer
        rcases haCases with ⟨e, haVErr⟩ | ⟨afterA, haVOk, hHRest⟩
        · rw [haVer] at haVErr; cases haVErr
        · rw [haVer] at haVOk
          have haAEq := (Except.ok.inj haVOk).symm
          rw [← haAEq] at hinCheckH
          set hs := cur1.acc.claims.h ++ [vi.lay.logupSumClaim]
          rcases hHRest with ⟨e, hchkH⟩ | ⟨e, hDh⟩ | ⟨hProof, hhOk, e, hVerH⟩
          · exact in_checkH_refuses_sites P t0 s cur1 _ gH e hhLen haudH hgrpH hglH hsumH hinCheckH hchkH
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.input.h head.draws) head.h hs afterA (in_head_h P s _)
            rw [hDhOk] at hDh; cases hDh
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.input.h head.draws) head.h hs afterA (in_head_h P s _)
            rw [hDhOk] at hhOk
            rw [← Except.ok.inj hhOk] at hVerH
            have hhVer : vi.pcsVerify P.H .h head.h hs
                (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs afterA).1 afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs afterA).2 := by
              have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
                (s.input.h head.draws) (hSOk.hInHHonest head.draws) hs hclH afterA
              rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
              have hrows : (s.input.h head.draws).rows.length = vi.lay.hRows := hSOk.hInHRows head.draws
              rw [inV_pcsVerify_h, ← hrows, in_head_h]
              exact hpcs
            rw [hhVer] at hVerH; cases hVerH

private theorem in_tokenOpen_eq (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (root : Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (cfgAlgs P).tokenOpen s root cl tr =
      OpeningBackends.pcsFrom P.H P.stageTag ⟨8, 11, 256⟩ s.token root cl tr := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig OpeningBackends.tokenFrom; rfl

private theorem except_bind_ok_left {α β γ} {x : Except α β} {f : β → Except α γ}
    {a : β} {b : γ} (hx : x = .ok a) (hbind : (x >>= f) = .ok b) : f a = .ok b := by
  rw [hx] at hbind; exact hbind

private theorem in_openM_A_H_afterH (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOk P t0 s)
    (st : WireRun.RunState ProverTower.Committed)
    (r1 : OwnedSchedule.SlotCursor)
    (hfsLen : (r1.acc.fs ++ r1.acc.hostFs).length = (inInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((r1.acc.fs ++ r1.acc.hostFs).map toMF).length,
      (((r1.acc.fs ++ r1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((r1.acc.fs ++ r1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j)
    (hclA : ∀ c ∈ r1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c))
    (hclH : ∀ c ∈ r1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12
        (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws).rows
        (toZClaim c))
    (opened : OwnedEndpoints.Opened)
    (hOpenOk : OwnedEndpoints.openM_A_H ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
      ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
      (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1 = .ok opened) :
    opened.afterH =
      (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14
        (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        (r1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim])
        (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a r1.acc.claims.a
          (bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 (r1.acc.fs ++ r1.acc.hostFs) r1.tr).2).2).2 := by
  set vi := inInstanceV P
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  set ops := (cfgAlgs P).inOpen s
  set fs := r1.acc.fs ++ r1.acc.hostFs
  set hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  set bm := bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs r1.tr
  set afterM := bm.2
  set ba := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a r1.acc.claims.a afterM
  set afterA := ba.2
  set bh := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs afterA
  set afterH := bh.2
  have hDm : ops.m head.m fs r1.tr = .ok bm.1 :=
    maskFrom_ok P.H P.stageTag 4 s.input.m head.m fs r1.tr (in_head_m P s _)
  have hmVer : vi.maskVerify P.H head.m fs bm.1 r1.tr = .ok afterM := by
    rw [inV_maskVerify, in_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.input.m 4
      hSOk.hInMHonest fs hmTrue r1.tr
  have hDaOk : ops.a head.a r1.acc.claims.a afterM = .ok ba.1 :=
    pcsFrom_ok_14 P.H P.stageTag s.input.a head.a r1.acc.claims.a afterM (in_head_a P s _)
  have haVer : vi.pcsVerify P.H .a head.a r1.acc.claims.a ba.1 afterM = .ok afterA := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      s.input.a hSOk.hInAHonest r1.acc.claims.a hclA afterM
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : s.input.a.rows.length = vi.lay.aRows := hSOk.hInARows
    rw [inV_pcsVerify_a, ← hrows, in_head_a]; exact hpcs
  have hDhOk : ops.h head.draws head.h hs afterA = .ok bh.1 :=
    pcsFrom_ok_14 P.H P.stageTag (s.input.h head.draws) head.h hs afterA (in_head_h P s _)
  have hhVer : vi.pcsVerify P.H .h head.h hs bh.1 afterA = .ok afterH := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      (s.input.h head.draws) (hSOk.hInHHonest head.draws) hs hclH afterA
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : (s.input.h head.draws).rows.length = vi.lay.hRows := hSOk.hInHRows head.draws
    rw [inV_pcsVerify_h, ← hrows, in_head_h]; exact hpcs
  unfold OwnedEndpoints.openM_A_H at hOpenOk
  dsimp only at hOpenOk
  rw [ite_eq_right (not_not.mpr hfsLen)] at hOpenOk
  have h1 := except_bind_ok_left hDm hOpenOk
  have h2 := except_bind_ok_left hmVer h1
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
  cases hcA : vi.checkOpening P.H .a r1.acc.claims.a afterM with
  | error _ => rw [hcA] at h2; cases h2
  | ok uA =>
    have h3 := except_bind_ok_left hcA h2
    have h4 := except_bind_ok_left hDaOk h3
    have h5 := except_bind_ok_left haVer h4
    cases hcH : vi.checkOpening P.H .h hs afterA with
    | error _ => rw [hcH] at h5; cases h5
    | ok uH =>
      have h6 := except_bind_ok_left hcH h5
      have h7 := except_bind_ok_left hDhOk h6
      have h8 := except_bind_ok_left hhVer h7
      rw [← Except.ok.inj h8]

private theorem in_afterH_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOk P t0 s)
    (r1 : OwnedSchedule.SlotCursor) (afterH : Tr)
    (hinCheckEp : inCheckEpTr P s t0 = some afterH)
    (hclTok : ∀ c ∈ r1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c))
    (hOutNil : r1.acc.claims.out = [])
    (cTok : Block.ZClaim) (p0 p1 p2 : Block.ZPart)
    (hTokEq : r1.acc.claims.inp = [cTok]) (hTokParts : cTok.parts = [p0, p1, p2])
    (hp0 : StageV.partRows p0 (inInstanceV P).pub.epN = (0, (inInstanceV P).geo.epDataRows))
    (hp1 : StageV.partRows p1 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows, (inInstanceV P).geo.epDataRows + 1))
    (hp2 : StageV.partRows p2 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows + 1, (inInstanceV P).geo.epDataRows + 2))
    (hTokNz : (cTok.parts.all fun p => !p.coef.isZero) = true)
    (hTokRest : (∃ e3, StageV.checkTokenEp P.H r1.acc.claims.inp (inInstanceV P).geo.epDataRows (inInstanceV P).pub.epN afterH = .error e3) ∨
      (∃ e4, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp afterH = .error e4) ∨
      (∃ close e5, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp afterH = .ok close ∧
        (inInstanceV P).epVerify P.H P.tokenRoot r1.acc.claims.inp close afterH = .error e5) ∨
      r1.acc.claims.out ≠ []) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  rcases hTokRest with ⟨e3, hTokEpErr⟩ | ⟨e4, hTokOpenErr⟩ | ⟨close, e5, hTokOpenOk, hEpVerErr⟩ | hOutNotEmpty
  · unfold StageV.checkTokenEp at hTokEpErr
    rw [hTokEq] at hTokEpErr; dsimp only at hTokEpErr
    rw [hTokParts] at hTokEpErr hTokNz; dsimp only at hTokEpErr
    have hcond : StageV.partRows p0 vi.pub.epN = (0, vi.geo.epDataRows) ∧
        StageV.partRows p1 vi.pub.epN = (vi.geo.epDataRows, vi.geo.epDataRows + 1) ∧
        StageV.partRows p2 vi.pub.epN = (vi.geo.epDataRows + 1, vi.geo.epDataRows + 2) ∧
        ([p0, p1, p2].all fun p => !p.coef.isZero) = true :=
      ⟨hp0, hp1, hp2, hTokNz⟩
    rw [ite_eq_left hcond] at hTokEpErr
    have hrowEp : vi.geo.epDataRows + 2 + 1 < vi.geo.epDataRows + StageV.epMaskRows := by
      change 1 + 2 + 1 < 1 + 5; omega
    rcases openingChallenges_to_sites P.H [1] (vi.geo.epDataRows + StageV.epMaskRows)
        (vi.geo.epDataRows + 2) afterH e3 hrowEp hTokEpErr with ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
    · have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      refine ⟨⟨1, by decide⟩, ⟨32770, by decide⟩, ?_⟩
      apply extractorFires_unitZero P _ s (drawTrAt P.H afterH 0)
      · unfold incOpenZeroTr
        simp only [ite_eq_right (by omega : ¬ (32770 < 16384)), ite_eq_right (by omega : ¬ (32770 = 16384)),
          ite_eq_right (by omega : ¬ (32770 < 32769)), ite_eq_right (by omega : ¬ (32770 = 32769)),
          ite_true, hinCheckEp]
      · rw [drawAt_eq_squeeze] at hjz; exact hjz
    · refine ⟨⟨1, by decide⟩, ⟨32771, by decide⟩, ?_⟩
      apply extractorFires_unitZero P _ s (drawTrAt P.H afterH (1 + 3))
      · unfold incOpenZeroTr
        simp only [ite_eq_right (by omega : ¬ (32771 < 16384)), ite_eq_right (by omega : ¬ (32771 = 16384)),
          ite_eq_right (by omega : ¬ (32771 < 32769)), ite_eq_right (by omega : ¬ (32771 = 32769)),
          ite_eq_right (by omega : ¬ (32771 = 32770)), ite_true, hinCheckEp]
      · have hsum4 : [1].sum + (vi.geo.epDataRows + 2) = 1 + 3 := rfl
        rw [hsum4, drawAt_eq_squeeze] at hz; exact hz
    · refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ?_⟩
      have hsum4 : [1].sum + (vi.geo.epDataRows + 2) = 4 := rfl
      rw [hsum4] at hne hline
      rw [drawAt_eq_squeeze] at hline
      refine ⟨drawTrAt P.H afterH (4 + 1), HonestOpen.drawAt P.H afterH 4, ?_, ?_, hline⟩
      · change (lineBadExtractor fun s => (inCheckEpTr P s t0).map fun t =>
            (drawTrAt P.H t 5, HonestOpen.drawAt P.H t 4)).trOf s = _
        dsimp only [lineBadExtractor]; rw [hinCheckEp]; rfl
      · change (lineBadExtractor fun s => (inCheckEpTr P s t0).map fun t =>
            (drawTrAt P.H t 5, HonestOpen.drawAt P.H t 4)).prevOf s = _
        dsimp only [lineBadExtractor]; rw [hinCheckEp]; rfl
  · have hTokOk : (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp afterH =
        .ok (bOpen P.H P.stageTag ⟨8, 2 ^ 3, 256, 256⟩ 11 s.token r1.acc.claims.inp afterH).1 := by
      rw [in_tokenOpen_eq]
      exact pcsFrom_ok_11 P.H P.stageTag s.token P.tokenRoot r1.acc.claims.inp afterH hSOk.hTokenRoot
    rw [hTokOk] at hTokOpenErr; cases hTokOpenErr
  · have hTokOk : (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp afterH =
        .ok (bOpen P.H P.stageTag ⟨8, 2 ^ 3, 256, 256⟩ 11 s.token r1.acc.claims.inp afterH).1 := by
      rw [in_tokenOpen_eq]
      exact pcsFrom_ok_11 P.H P.stageTag s.token P.tokenRoot r1.acc.claims.inp afterH hSOk.hTokenRoot
    rw [hTokOk] at hTokOpenOk
    rw [← Except.ok.inj hTokOpenOk] at hEpVerErr
    have hEpVerOk : vi.epVerify P.H P.tokenRoot r1.acc.claims.inp
        (bOpen P.H P.stageTag ⟨8, 2 ^ 3, 256, 256⟩ 11 s.token r1.acc.claims.inp afterH).1 afterH =
        .ok (bOpen P.H P.stageTag ⟨8, 2 ^ 3, 256, 256⟩ 11 s.token r1.acc.claims.inp afterH).2 := by
      have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 8 3 256 (by norm_num) (by norm_num)
        s.token hSOk.hTokHonest r1.acc.claims.inp hclTok afterH
      rw [show (8 + 3 : ℕ) = 11 from rfl] at hpcs
      have hrows : s.token.rows.length = vi.geo.epRows := hSOk.hTokRows
      rw [inV_epVerify, hSOk.hTokenRoot, ← hrows]; exact hpcs
    rw [hEpVerOk] at hEpVerErr; cases hEpVerErr
  · simp [hOutNil] at hOutNotEmpty

section EndpointLift
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private theorem inc_ok_inv {Source : Type} (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (before : WireRun.RunState Source)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOk : OwnedEndpoints.inc H V roots openings D epRoot token before = .ok (seg, pairs, claims, ending)) :
    ∃ slots r1 native r1' opened close afterToken,
      OwnedSchedule.ownedIncSlots H V roots D before.owner.sourceSeal.prepared before.owner.pairs
        before.joint.census before.transcript = .ok (slots, r1) ∧
      jIncSlots H V ((jIncSlotHead H V roots before.transcript).slotCore slots) (jIncFrame H V before.transcript) = .ok native ∧
      OwnedEndpoints.readSlots r1 native = .ok r1' ∧
      OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
        (jIncSlotHead H V roots before.transcript) V.lay.nFunctionals false V.lay.logupSumClaim r1' = .ok opened ∧
      StageV.checkTokenEp H r1'.acc.claims.inp V.geo.epDataRows V.pub.epN opened.afterH = .ok () ∧
      token epRoot r1'.acc.claims.inp opened.afterH = .ok close ∧
      V.epVerify H epRoot r1'.acc.claims.inp close opened.afterH = .ok afterToken ∧
      seg = { bRoot := none, core := opened.core (jIncSlotHead H V roots before.transcript) slots, closes := [close] } ∧
      ending = afterToken := by
  unfold OwnedEndpoints.inc liftLocal at hOk
  dsimp only at hOk
  obtain ⟨ow0, hOw0⟩ : ∃ x, OwnedSchedule.ownedIncSlots H V roots D before.owner.sourceSeal.prepared
      before.owner.pairs before.joint.census before.transcript = x := ⟨_, rfl⟩
  rw [hOw0] at hOk
  cases ow0 with
  | error _ => cases hOk
  | ok ow =>
    rcases ow with ⟨slots, r1⟩
    simp only [Bind.bind, Except.bind] at hOk
    obtain ⟨nat0, hjInc0⟩ : ∃ x, jIncSlots H V ((jIncSlotHead H V roots before.transcript).slotCore slots)
        (jIncFrame H V before.transcript) = x := ⟨_, rfl⟩
    rw [hjInc0] at hOk
    cases nat0 with
    | error _ => cases hOk
    | ok native =>
      dsimp only at hOk
      obtain ⟨rd0, hRd0⟩ : ∃ x, OwnedEndpoints.readSlots r1 native = x := ⟨_, rfl⟩
      rw [hRd0] at hOk
      cases rd0 with
      | error _ => cases hOk
      | ok r1' =>
        dsimp only at hOk
        obtain ⟨op0, hOp0⟩ : ∃ x, OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
            (jIncSlotHead H V roots before.transcript) V.lay.nFunctionals false V.lay.logupSumClaim r1' = x := ⟨_, rfl⟩
        rw [hOp0] at hOk
        cases op0 with
        | error _ => cases hOk
        | ok opened =>
          dsimp only at hOk
          obtain ⟨tkEp0, hTkEp0⟩ : ∃ x, StageV.checkTokenEp H r1'.acc.claims.inp V.geo.epDataRows V.pub.epN opened.afterH = x := ⟨_, rfl⟩
          rw [hTkEp0] at hOk
          cases tkEp0 with
          | error _ => cases hOk
          | ok u =>
            cases u
            dsimp only at hOk
            obtain ⟨tk0, hTk0⟩ : ∃ x, token epRoot r1'.acc.claims.inp opened.afterH = x := ⟨_, rfl⟩
            rw [hTk0] at hOk
            cases tk0 with
            | error _ => cases hOk
            | ok close =>
              dsimp only at hOk
              obtain ⟨epV0, hEpV0⟩ : ∃ x, V.epVerify H epRoot r1'.acc.claims.inp close opened.afterH = x := ⟨_, rfl⟩
              rw [hEpV0] at hOk
              cases epV0 with
              | error _ => cases hOk
              | ok afterToken =>
                dsimp only at hOk
                by_cases hOutNe : (!r1'.acc.claims.out.isEmpty) = true
                · rw [ite_eq_left hOutNe] at hOk; cases hOk
                · rw [ite_eq_right hOutNe] at hOk
                  have hp := Except.ok.inj hOk
                  have hSeg := (Prod.mk.inj hp).1
                  have hEnd := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).2).2
                  exact ⟨slots, r1, native, r1', opened, close, afterToken,
                    hOw0, hjInc0, hRd0, hOp0, hTkEp0, hTk0, hEpV0,
                    hSeg.symm, hEnd.symm⟩

private theorem in_encode_contradict (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) (eEmit : String)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hIncOk : OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
        ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s) (inEnteredState P st) =
      .ok (seg, pairs, claims, ending))
    (hEncErr : InWire.encodeInstalledJIn P.H P.stageTag (InWire.jInStageGeom (inInstanceV P)) seg
        st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H ending) = .error eEmit)
    (hPostDet : ∀ slots cur1,
      OwnedSchedule.proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = .ok (slots, cur1) →
      (let fs := cur1.acc.fs ++ cur1.acc.hostFs
       let hs := cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]
       fs.length = (inInstanceV P).lay.nFunctionals ∧
       (∀ j : Fin (fs.map toMF).length,
         ((fs.map toMF).get j).value.toK shdP_U =
           mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 4)
             (mA shdP_U s.input.m 4) j) ∧
       (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c)) ∧
       (∀ c ∈ hs, ClaimTrue shdP_U (2 ^ 12) 12
         (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws).rows (toZClaim c)) ∧
       (∀ c ∈ cur1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c)) ∧
       cur1.acc.claims.a.length ≤ 16384 ∧ hs.length ≤ 16384 ∧
       cur1.acc.claims.out = [] ∧
       (∃ c p0 p1 p2, cur1.acc.claims.inp = [c] ∧ c.parts = [p0, p1, p2] ∧
         StageV.partRows p0 (inInstanceV P).pub.epN = (0, (inInstanceV P).geo.epDataRows) ∧
         StageV.partRows p1 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows, (inInstanceV P).geo.epDataRows + 1) ∧
         StageV.partRows p2 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows + 1, (inInstanceV P).geo.epDataRows + 2) ∧
         (c.parts.all fun p => !p.coef.isZero) = true) ∧
       (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims cur1.acc.claims.a (2 ^ 12) (inInstanceV P).lay.aRows (inInstanceV P).lay.aSiteRows none (inInstanceV P).lay.aProx = .ok () ∧
         openingGroupsAt cur1.acc.claims.a (inInstanceV P).lay.logN = .ok gA ∧ gA.length = incAGroups ∧
         (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
       (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
         auditClaims hs (2 ^ 12) (inInstanceV P).lay.hRows (inInstanceV P).lay.hSiteRows (some (inInstanceV P).lay.hURows) (inInstanceV P).lay.hProx = .ok () ∧
         openingGroupsAt hs (inInstanceV P).lay.logN = .ok gH ∧ gH.length = incHGroups ∧
         (gH.map Prod.snd).sum = hs.length) ∧
       (∀ (mProof : Block.MaskOpening) (aProof hProof epClose : Block.OpeningZk) (afterToken : Tr),
         let opened : OwnedEndpoints.Opened :=
           { maskProof := mProof, aProof := aProof, hProof := hProof,
             afterM := afterToken, afterA := afterToken, afterH := afterToken }
         let seg : StageSeg :=
           { bRoot := none
             core := opened.core (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript) slots
             closes := [epClose] }
         ∃ bytes, InWire.encodeInstalledJIn P.H P.stageTag (InWire.jInStageGeom (inInstanceV P)) seg
           st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H afterToken) = .ok bytes))) :
    False := by
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := inSlotStart P s st
  obtain ⟨slots, r1, _, _, opened, close, afterToken, hOw, _, _, _, _, _, _, hSegEq, hEndEq⟩ :=
    inc_ok_inv P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s) ((cfgAlgs P).inSlot s)
      P.tokenRoot ((cfgAlgs P).tokenOpen s) (inEnteredState P st) seg pairs claims ending hIncOk
  have hloopOk : OwnedSchedule.proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
      ((cfgAlgs P).inSlot s head.draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedIncSlots at hOw
    dsimp only at hOw
    cases hba : incAlphaBad (incCtx (inInstanceV P).pub head.draws)
    · rw [hba] at hOw
      dsimp only [head, entered, inEnteredState] at hOw ⊢
      rw [ite_eq_right (by simp), hSrcEq] at hOw
      exact hOw
    · rw [hba] at hOw; simp only [↓reduceIte] at hOw; cases hOw
  have hPost := (hPostDet slots r1 hloopOk).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨bytes, hBytes⟩ := hPost opened.maskProof opened.aProof opened.hProof close afterToken
  let opDummy : OwnedEndpoints.Opened :=
    { maskProof := opened.maskProof, aProof := opened.aProof, hProof := opened.hProof,
      afterM := afterToken, afterA := afterToken, afterH := afterToken }
  have hcoreEq : opDummy.core (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript) slots =
      opened.core (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript) slots := rfl
  have hEq : InWire.encodeInstalledJIn P.H P.stageTag (InWire.jInStageGeom (inInstanceV P)) seg
      st.owner.sourceSeal.root st.binding (posTag P.H st.transcript) (posTag P.H ending) = .ok bytes := by
    rw [hSegEq, hEndEq, ← hcoreEq]; exact hBytes
  rw [hEq] at hEncErr; cases hEncErr

private theorem in_alphaBad_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (hbad : incAlphaBad (incCtx (inInstanceV P).pub
      (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws) = true) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  have hchLen : head.draws.length = 15 := in_headCh_len15 P ((cfgAlgs P).inRoots s) entered.transcript
  have hchCan : ∀ a ∈ head.draws, a.Canon := by
    unfold head jIncSlotHead StageV.IncV.headCh; dsimp only; exact chalVec_canon _ _ _
  have hbad' : incAlphaBad (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws) = true := by
    rw [← inV_pub_eq P hPOk.hEmbFold]; exact hbad
  obtain ⟨idx, hidx⟩ := incAlphaBad_eq_true_iff P.statement hPOk.hIn hPOk.hV P.embeddingDigest head.draws hchLen hchCan hbad'
  have hcnt5 : cursorSiteCounts .inC ⟨5, by decide⟩ = 13 := rfl
  refine ⟨⟨5, by decide⟩, ⟨idx.val, by omega⟩, ?_⟩
  rw [inCSiteExtractor_5]
  refine ⟨drawTrAt P.H (inHeadBaseTr P s st) (2 + idx.val),
    fun j => (Tr.challengeFp2Vec P.H (inHeadBaseTr P s st) 15).1.getD j.val Fp2.zero, ?_, ?_, ?_⟩
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only [incAlphaBadAt]
    rw [dite_eq_left hPOk.hV, dite_eq_left idx.isLt]
    have hheq : head.draws = (Tr.challengeFp2Vec P.H (inHeadBaseTr P s st) 15).1 := by
      unfold head jIncSlotHead StageV.IncV.headCh; dsimp only
      have h15' : incHeadDraws vi.pub = 15 := by
        rw [inV_pub_eq P hPOk.hEmbFold]; exact (shdP_incPub_logs _ _ _).2.2.2.2
      rw [h15']; rfl
    have h15 : 2 + idx.val < 15 := by omega
    have hd := challengeFp2Vec_getD_eq_squeeze P.H 15 (2 + idx.val) (inHeadBaseTr P s st) h15
    rw [← hheq] at hd
    rw [← hd]
    convert hidx using 2
    apply List.map_congr_left
    intro j _
    rw [hheq]

private theorem in_loopErr_checks (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor)
    (hcs : cur.acc.cs.length = i)
    (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df) :
    let vi := inInstanceV P
    let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
    let bp := vi.bp (incCtx vi.pub head.draws)
    let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
    let sd := match jIncSel i with
      | none => (cfgAlgs P).inSlot s head.draws i Fp2.zero
      | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
    slotDefChecks Q i cur.acc df = .ok () ∧
      (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
      ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
        (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
        (List.take (slotShape Q i).1
          (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
        (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
  intro vi head bp Q sd
  have hch15 : head.draws.length = 15 := in_headCh_len15 P ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  have hlenDr : (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1.length =
      StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
    rw [chalVec_length, inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
  have hcanDr := chalVec_canon P.H (Q.draws i) cur.tr
  have hrhoLen : ∀ sd0, (List.take (slotShape Q i).1
      (slotRho P.H Q sd0 i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)).length =
      (slotShape Q i).1 := by
    intro sd0
    rw [List.length_take, Nat.min_eq_left]
    unfold slotRho slotSP
    rw [scChal_length, scProve_rounds_length, slotN]
    omega
  have hAtLogEq := inV_atLog_eq P hPOk.hEmbFold head.draws i
  have hDefEq : (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).define =
      incDefine (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) (shdP_incGeo P.inRow)
        (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws) := by
    change (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define = _
    rw [congrArg (fun X => X.define) hAtLogEq, shdVi_atLog_define]
  have hDrEq : (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).draws i =
      StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
    change (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i = _
    rw [congrArg (fun X => X.draws i) hAtLogEq, shdVi_atLog_draws]
  have hShapeEq : slotShape Q i = slotShape ((shdVi P.stageTag P.statement P.embeddingDigest P.inRow).bp
        (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws)) i := by
    change slotShape (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub head.draws))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) i = _
    rw [congrArg (fun X => slotShape X i) hAtLogEq, shdVi_atLog_shape]
  have hChkEq := congrArg (fun X => slotDefChecks X i cur.acc df) hAtLogEq
  have hok := shdP_inc_slotChecks_ok P.stageTag P.statement P.embeddingDigest P.inRow head.draws hch15 i hi
    (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc hcs
    (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 hlenDr hcanDr df
    (by
      have hdf' := hdf
      dsimp only [Q] at hdf'
      rw [hDefEq, hDrEq] at hdf'
      exact hdf')
    (oneMinusProd (List.drop (slotShape Q i).1
      (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
    (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar
    (List.take (slotShape Q i).1
      (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
    (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms
    (by rw [← hShapeEq]; exact hrhoLen sd)
  exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2⟩

private theorem inCSiteExtractor_3_eq (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (i j : ℕ) (hi : i < 4) (hlt : i * 36 + j < cursorSiteCounts .inC ⟨3, by decide⟩)
    (hdiv : (i * 36 + j) / 36 = i) (hmod : (i * 36 + j) % 36 = j) :
    inCSiteExtractor P t0 ⟨3, by decide⟩ ⟨i * 36 + j, hlt⟩ =
      (unitDegExtractor fun s => do
        let st ← traceStateAt P s t0 .inC
        let vi := (cfgAlgs P).input
        let entered := inEnteredState P st
        let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
        let cur ← inSlotCur P s t0 i
        let bp := vi.bp (incCtx vi.pub head.draws)
        let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jIncSel i with
            | none => (cfgAlgs P).inSlot s head.draws i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)) := by
  have aux : ∀ i' j' : ℕ, i' = i → j' = j →
      (unitDegExtractor fun s =>
        if hi' : i' < 4 then do
          let st ← traceStateAt P s t0 .inC
          let vi := inInstanceV P
          let entered := inEnteredState P st
          let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
          let cur ← inSlotCur P s t0 i'
          let bp := vi.bp (incCtx vi.pub head.draws)
          let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i')
          let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i')).1
          let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
          match Q.define i' hist dr with
          | .error _ => none
          | .ok df =>
            let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
            let sd := match jIncSel i' with
              | none => (cfgAlgs P).inSlot s head.draws i' Fp2.zero
              | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i') lane
                  (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
            let sp := slotSP P.H Q sd i' hist cur.acc cur.tr df
            scChalTrAt P.H sp.rounds (slotT4 P.H Q i' cur.tr sp.scalar) ((slotShape Q i').1 + j')
        else none) =
      (unitDegExtractor fun s => do
        let st ← traceStateAt P s t0 .inC
        let vi := (cfgAlgs P).input
        let entered := inEnteredState P st
        let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
        let cur ← inSlotCur P s t0 i
        let bp := vi.bp (incCtx vi.pub head.draws)
        let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jIncSel i with
            | none => (cfgAlgs P).inSlot s head.draws i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)) := by
    rintro i' j' rfl rfl
    dsimp only [inInstanceV]
    congr 1; funext s; rw [dite_eq_left hi]
  exact aux ((i * 36 + j) / 36) ((i * 36 + j) % 36) hdiv hmod

private theorem in_loopErr_none_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor)
    (hCurSlot : inSlotCur P s t0 i = some cur)
    (hsel : jIncSel i = none)
    (hChecks : ∀ df,
      (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df →
      let vi := inInstanceV P
      let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i
              (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
          (inEnteredState P st).transcript).draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i cur = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hj : jStSlotProve P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) none i
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr with
  | ok _ => rw [hj] at hadvErr; cases hadvErr
  | error _ =>
    have hspErr := jStSlotProve_none_refuses P.H Q
      ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hj
    rcases slotProve_cover_sites P.H Q ((cfgAlgs P).inSlot s head.draws i Fp2.zero) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hChecks hspErr with
        ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
    · obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
      refine ⟨⟨4, by decide⟩, idx, ?_⟩
      dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
      apply extractorFires_unitZero
      · simp only [Option.bind_eq_bind]
        show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
        rw [hpi, hCurSlot]; rfl
      · have hlt : incNzList[idx.val].2 < Q.draws i := by
          rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
          exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
        rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
        exact hpz
    · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
      dsimp only [inCSiteExtractor]
      apply extractorFires_unitZero
      · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
      · exact hc0
    · have hje : j < 36 := lt_of_lt_of_le hjLt (slotShape_e_bound_inC P head.draws i hi)
      have hcnt3 : cursorSiteCounts .inC ⟨3, by decide⟩ = 146 := by decide
      refine ⟨⟨3, by decide⟩, ⟨i * 36 + j, by omega⟩, ?_⟩
      rw [inCSiteExtractor_3_eq P t0 i j hi (by omega) (by omega) (by omega)]
      apply extractorFires_unitDeg
      · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
        have hdefOk' := hdefOk; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at hdefOk'
        have htr'' := htr'; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at htr''
        rw [hdefOk']; dsimp only; rw [hsel]; dsimp only; exact htr''
      · exact hbad

private theorem in_loopErr_some_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (i : ℕ) (hi : i < 4) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : inSlotCur P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jIncSel i = some lane)
    (hRt : (jStRoute P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (jIncSel i) i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.tr) = .ok ())
    (hSelDet : ∀ (lane : Lane), jIncSel i = some lane →
      (∃ tk, cur.pairs.take .inC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
            (inEnteredState P st).transcript).draws i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
        (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')))
    (hClmDet : ∀ (l : Lane) (df : SlotDef) (rho es terms : List Fp2)
        (cl : Claims4), jIncSel i = some l →
        ∃ cl' rs', jSlotClaims (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (some l) rho es terms df.tabs 0 cl [] = .ok (cl', rs'))
    (hChecks : ∀ df,
      (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub
          (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df →
      let vi := inInstanceV P
      let head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
      let bp := vi.bp (incCtx vi.pub head.draws)
      let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
      let sd := OwnedSlot.ownSlotData Q ((cfgAlgs P).inSlot s head.draws i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ v, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok v) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s)
          (inEnteredState P st).transcript).draws) s.prepared .inC Fp2.zero Fp2.zero Fp2.zero i cur = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgs P).inSlot s head.draws i) s.prepared .inC lane i
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgs P).inSlot s head.draws i) s.prepared .inC lane i
        (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot s head.draws i) lane
            (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
          (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr hJsErr with
          ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨_, e, hclErr⟩⟩
      · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
      · rcases slotProve_cover_sites P.H Q _ i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
            (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind]
            show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
              rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
              exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [inCSiteExtractor]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 36 := lt_of_lt_of_le hjLt (slotShape_e_bound_inC P head.draws i hi)
          have hcnt3 : cursorSiteCounts .inC ⟨3, by decide⟩ = 146 := by decide
          refine ⟨⟨3, by decide⟩, ⟨i * 36 + j, by omega⟩, ?_⟩
          rw [inCSiteExtractor_3_eq P t0 i j hi (by omega) (by omega) (by omega)]
          apply extractorFires_unitDeg
          · simp only [htrace, Option.bind_eq_bind, Option.bind_some, hCurSlot]
            have hdefOk' := hdefOk; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at hdefOk'
            have htr'' := htr'; dsimp only [Q, bp, head, vi, inInstanceV, StageV.atLog] at htr''
            rw [hdefOk']; dsimp only; rw [hsel]; dsimp only; exact htr''
          · exact hbad
      · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
          unfold HonestClassify.slotProve at hspOk
          cases h0 : Q.define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) (Tr.challengeFp2Vec P.H cur.tr _).1 with
          | error _ => rw [h0] at hspOk; cases hspOk
          | ok df0 =>
            simp only [h0] at hspOk
            split_ifs at hspOk
            cases h1 : slotDefChecks _ i cur.acc df0 with
              | error _ => rw [h1] at hspOk; cases hspOk
              | ok _ =>
                rw [h1] at hspOk; dsimp only at hspOk
                cases h2 : hostedSum _ _ _ with
                | error _ => rw [h2] at hspOk; cases hspOk
                | ok _ =>
                  rw [h2] at hspOk; dsimp only at hspOk
                  cases h3 : tabVals _ _ _ _ 0 with
                  | error _ => rw [h3] at hspOk; cases hspOk
                  | ok _ =>
                    rw [h3] at hspOk; dsimp only at hspOk
                    rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hspOk)).2).1]
        rw [hdr] at hdefErr
        obtain ⟨idx, hnz, hpi, hpz⟩ := incDefine_refuses_sites P hPOk head.draws i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [inCSiteExtractor]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind]
          show (do let c ← inSlotCur P s t0 incNzList[idx.val].1; some (drawTrAt P.H c.tr incNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : incNzList[idx.val].2 < Q.draws i := by
            rw [inV_bp_draws_eq P hPOk.hEmbFold head.draws i]
            exact incNz_lt P i incNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := hClmDet lane df r'.rho r'.es r'.terms cur.acc.claims hsel
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

private theorem in_loopErr_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOk P t0 s)
    (hloopErr : OwnedSchedule.proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hInDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv
  dsimp only at hDet
  rcases hDet with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', hlen', hinv', htake', hcs', _, _, hadvErr⟩ :=
    proveLoop_first_error P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs'
  have hCurSlot : inSlotCur P s t0 i = some cur := by
    unfold inSlotCur inEnteredState; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet, hClmDet⟩ := hCursorDet i hi cur hcur
  have hChecks : ∀ df, (StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).define i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog bp (incElog vi.pub vi.geo.bLogN i)).draws i)).1 = .ok df →
      _ := in_loopErr_checks P s st hPOk i hi cur (by simpa [cur0, OwnedSchedule.slotStart] using hcs')
  cases hsel : jIncSel i with
  | none =>
    exact in_loopErr_none_cover P t0 s st htrace hPOk i hi cur hCurSlot hsel
      (fun df hdf => by simpa [hsel] using hChecks df hdf) hadvErr
  | some lane =>
    have hChecks' := hChecks
    dsimp only [vi, head, entered, bp] at hChecks'
    exact in_loopErr_some_cover P t0 s st htrace hPOk i hi cur lane hCurSlot hag' hsel
      hRt hSelDet hClmDet (fun df hdf => by simpa [hsel] using hChecks' df hdf) hadvErr

private theorem in_ownedOk_afterH_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (hSOk : HonestSampleDetOk P t0 s)
    (r1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel
        ((cfgAlgs P).inSlot s (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws)
        s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = some r1)
    (hfsLen : (r1.acc.fs ++ r1.acc.hostFs).length = (inInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((r1.acc.fs ++ r1.acc.hostFs).map toMF).length,
      (((r1.acc.fs ++ r1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((r1.acc.fs ++ r1.acc.hostFs).map toMF) 4)
          (mA shdP_U s.input.m 4) j)
    (hclA : ∀ c ∈ r1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c))
    (hclH : ∀ c ∈ r1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12
        (s.input.h (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).draws).rows
        (toZClaim c))
    (hclTok : ∀ c ∈ r1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c))
    (hOutNil : r1.acc.claims.out = [])
    (cTok : Block.ZClaim) (p0 p1 p2 : Block.ZPart)
    (hTokEq : r1.acc.claims.inp = [cTok]) (hTokParts : cTok.parts = [p0, p1, p2])
    (hp0 : StageV.partRows p0 (inInstanceV P).pub.epN = (0, (inInstanceV P).geo.epDataRows))
    (hp1 : StageV.partRows p1 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows, (inInstanceV P).geo.epDataRows + 1))
    (hp2 : StageV.partRows p2 (inInstanceV P).pub.epN = ((inInstanceV P).geo.epDataRows + 1, (inInstanceV P).geo.epDataRows + 2))
    (hTokNz : (cTok.parts.all fun p => !p.coef.isZero) = true)
    (opened : OwnedEndpoints.Opened)
    (hOpenOk : OwnedEndpoints.openM_A_H ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
        ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
        (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
        (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1 = .ok opened)
    (hTokRest : (∃ e, StageV.checkTokenEp P.H r1.acc.claims.inp (inInstanceV P).geo.epDataRows
          (inInstanceV P).pub.epN opened.afterH = .error e) ∨
        (∃ e, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e) ∨
        (∃ close e,
          (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
          (inInstanceV P).epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e) ∨
        r1.acc.claims.out.isEmpty = false) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set ops := (cfgAlgs P).inOpen s
  set fs := r1.acc.fs ++ r1.acc.hostFs
  set hs := r1.acc.claims.h ++ [vi.lay.logupSumClaim]
  set bm := bMask P.H P.stageTag shdP_U shdP_hbij s.input.m 4 fs r1.tr
  set ba := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.input.a r1.acc.claims.a bm.2
  set bh := bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.input.h head.draws) hs ba.2
  have hDm : ops.m head.m fs r1.tr = .ok bm.1 :=
    maskFrom_ok P.H P.stageTag 4 s.input.m head.m fs r1.tr (in_head_m P s _)
  have hmVer : vi.maskVerify P.H head.m fs bm.1 r1.tr = .ok bm.2 := by
    rw [inV_maskVerify, in_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.input.m 4
      hSOk.hInMHonest fs hmTrue r1.tr
  have hDaOk : ops.a head.a r1.acc.claims.a bm.2 = .ok ba.1 :=
    pcsFrom_ok_14 P.H P.stageTag s.input.a head.a r1.acc.claims.a _ (in_head_a P s _)
  have haVer : vi.pcsVerify P.H .a head.a r1.acc.claims.a ba.1 bm.2 = .ok ba.2 := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      s.input.a hSOk.hInAHonest r1.acc.claims.a hclA bm.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : s.input.a.rows.length = vi.lay.aRows := hSOk.hInARows
    rw [inV_pcsVerify_a, ← hrows, in_head_a]; exact hpcs
  have hDhOk : ops.h head.draws head.h hs ba.2 = .ok bh.1 :=
    pcsFrom_ok_14 P.H P.stageTag (s.input.h head.draws) head.h hs _ (in_head_h P s _)
  have hhVer : vi.pcsVerify P.H .h head.h hs bh.1 ba.2 = .ok bh.2 := by
    have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
      (s.input.h head.draws) (hSOk.hInHHonest head.draws) hs hclH ba.2
    rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
    have hrows : (s.input.h head.draws).rows.length = vi.lay.hRows := hSOk.hInHRows head.draws
    rw [inV_pcsVerify_h, ← hrows, in_head_h]; exact hpcs
  have haHEq := in_openM_A_H_afterH P t0 s hSOk st r1 hfsLen hmTrue hclA hclH opened hOpenOk
  have hinSlot : inSlotCur P s t0 4 = some r1 := by
    unfold inSlotCur inEnteredState; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have hinCheckA := inCheckATr_of_ok P s t0 st r1 bm.1 bm.2 htrace hinSlot hDm hmVer
  have hinCheckH := inCheckHTr_of_ok P s t0 st r1 bm.2 ba.1 ba.2 htrace hinSlot hinCheckA hDaOk haVer
  have hinCheckEp : inCheckEpTr P s t0 = some opened.afterH := by
    unfold inCheckEpTr; simp only [htrace, hinSlot, hinCheckH, Bind.bind, Option.bind]
    dsimp only [ops, head, hs, vi, entered] at hDhOk hhVer ⊢
    rw [hDhOk]; dsimp only; rw [hhVer]; dsimp only
    exact congrArg some haHEq.symm
  have hTokRest' : (∃ e3, StageV.checkTokenEp P.H r1.acc.claims.inp vi.geo.epDataRows vi.pub.epN opened.afterH = .error e3) ∨
      (∃ e4, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .error e4) ∨
      (∃ close e5, (cfgAlgs P).tokenOpen s P.tokenRoot r1.acc.claims.inp opened.afterH = .ok close ∧
        vi.epVerify P.H P.tokenRoot r1.acc.claims.inp close opened.afterH = .error e5) ∨
      r1.acc.claims.out ≠ [] := by
    rcases hTokRest with h1 | h2 | ⟨close, e5, htk, he5⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨close, e5, htk, he5⟩))
    · exact Or.inr (Or.inr (Or.inr (by simp_all)))
  exact in_afterH_cover P t0 s hSOk r1 opened.afterH hinCheckEp hclTok hOutNil
    cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz hTokRest'

private theorem jIncSlots_of_proveLoop (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (StageV.atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (prepared : PreparedPairSource) (t : Tr) (pairs : LivePairs) (census : Census)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hbpLen : (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws)).geom.slots.length = 4)
    (hdDeg : ∀ i < 4,
      1 ≤ slotD (StageV.atLog (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws)) (incElog V.pub V.geo.bLogN i)) i ∧
      slotD (StageV.atLog (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws)) (incElog V.pub V.geo.bLogN i)) i < gP)
    (hLoopArith : OwnedSchedule.LoopArithmetic H (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws))
      (incElog V.pub V.geo.bLogN) jIncSel (D (jIncSlotHead H V roots t).draws) prepared .inC
      Fp2.zero Fp2.zero Fp2.zero shdP_U 4 0 (OwnedSchedule.slotStart (jIncSlotHead H V roots t) pairs census))
    (hloopOk : OwnedSchedule.proveLoop H (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws))
      (incElog V.pub V.geo.bLogN) jIncSel (D (jIncSlotHead H V roots t).draws) prepared .inC
      Fp2.zero Fp2.zero Fp2.zero 4 0 (OwnedSchedule.slotStart (jIncSlotHead H V roots t) pairs census) =
      .ok (slots, r1)) :
    jIncSlots H V ((jIncSlotHead H V roots t).slotCore slots) (jIncFrame H V t) =
      .ok (r1.recs, r1.acc, r1.emitted, r1.tr) := by
  exact OwnedSchedule.proveLoop_readback H (V.bp (incCtx V.pub (jIncSlotHead H V roots t).draws))
    (incElog V.pub V.geo.bLogN) jIncSel (D (jIncSlotHead H V roots t).draws) prepared .inC
    Fp2.zero Fp2.zero Fp2.zero shdP_U shdP_hU (fun i hi => hdDeg i (by omega)) 4 0
    (OwnedSchedule.slotStart (jIncSlotHead H V roots t) pairs census) slots r1 (by omega) hLoopArith hloopOk

private theorem in_ownedOk_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st)
    (htrace : traceStateAt P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOk P t0 s)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedIncSlots P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inSlot s)
        (inEnteredState P st).owner.sourceSeal.prepared (inEnteredState P st).owner.pairs
        (inEnteredState P st).joint.census (inEnteredState P st).transcript = .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jIncSlots P.H (inInstanceV P)
          ((jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).slotCore slots)
          (jIncFrame P.H (inInstanceV P) (inEnteredState P st).transcript) = .error e) ∨
      ∃ native,
        jIncSlots P.H (inInstanceV P)
          ((jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript).slotCore slots)
          (jIncFrame P.H (inInstanceV P) (inEnteredState P st).transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
              ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
              (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
              (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1') ∨
            ∃ opened,
              OwnedEndpoints.openM_A_H ((cfgAlgs P).inOpen s) ((inInstanceV P).checkOpening P.H)
                ((inInstanceV P).maskVerify P.H) ((inInstanceV P).pcsVerify P.H)
                (jIncSlotHead P.H (inInstanceV P) ((cfgAlgs P).inRoots s) (inEnteredState P st).transcript)
                (inInstanceV P).lay.nFunctionals false (inInstanceV P).lay.logupSumClaim r1' = .ok opened ∧
              ((∃ e, StageV.checkTokenEp P.H r1'.acc.claims.inp (inInstanceV P).geo.epDataRows
                  (inInstanceV P).pub.epN opened.afterH = .error e) ∨
               (∃ e, (cfgAlgs P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .error e) ∨
               (∃ close e,
                  (cfgAlgs P).tokenOpen s P.tokenRoot r1'.acc.claims.inp opened.afterH = .ok close ∧
                  (inInstanceV P).epVerify P.H P.tokenRoot r1'.acc.claims.inp close opened.afterH = .error e) ∨
               r1'.acc.claims.out.isEmpty = false)))) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vi := inInstanceV P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgs P).inRoots s) entered.transcript
  set bp := vi.bp (incCtx vi.pub head.draws)
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hInDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv
  dsimp only at hDet
  rcases hDet with ⟨hdDeg, hLoopArith, _, hPostDet⟩
  have hbadFalse : incAlphaBad (incCtx vi.pub head.draws) = false := by
    unfold OwnedSchedule.ownedIncSlots at hOwnedOk
    dsimp only at hOwnedOk
    cases hba : incAlphaBad (incCtx vi.pub head.draws)
    · rfl
    · rw [hba] at hOwnedOk; simp only [↓reduceIte] at hOwnedOk; cases hOwnedOk
  have hloopOk : OwnedSchedule.proveLoop P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedIncSlots at hOwnedOk
    dsimp only at hOwnedOk
    rw [hbadFalse] at hOwnedOk
    have hns : vi.lay.ns = 4 := rfl
    dsimp only [entered, inEnteredState] at hOwnedOk
    rw [ite_eq_right (by simp), hSrcEq, show (inInstanceV P).lay.ns = 4 from rfl] at hOwnedOk
    exact hOwnedOk
  have hcur1 : proveSlotCursor P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 (inSlotStart P s st) = some r1 :=
    proveSlotCursor_complete_eq P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgs P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 0 cur0 r1 slots hloopOk
  obtain ⟨hfsLen, hmTrue, hclA, hclH, hclTok, haLen, hhLen, hOutNil,
      ⟨cTok, p0, p1, p2, hTokEq, hTokParts, hp0, hp1, hp2, hTokNz⟩,
      ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩, _⟩ :=
    hPostDet slots r1 hloopOk
  have hjIncOk : jIncSlots P.H vi (head.slotCore slots) (jIncFrame P.H vi entered.transcript) =
      .ok (r1.recs, r1.acc, r1.emitted, r1.tr) :=
    jIncSlots_of_proveLoop P.H vi ((cfgAlgs P).inRoots s) ((cfgAlgs P).inSlot s) s.prepared entered.transcript
      st.owner.pairs st.joint.census slots r1 (inV_bp_slotsLen P hPOk.hEmbFold head.draws)
      hdDeg hLoopArith hloopOk
  have hReadOk : OwnedEndpoints.readSlots r1 (r1.recs, r1.acc, r1.emitted, r1.tr) = .ok r1 := by
    simp [OwnedEndpoints.readSlots]
  rcases hSlotsErr with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
  · rw [hjIncOk] at hjErr; cases hjErr
  · rw [hjIncOk] at hjEq
    have hnEq := Except.ok.inj hjEq
    rw [← hnEq] at hNatRest
    rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨r1', hRdEq, hr1Rest⟩
    · rw [hReadOk] at hRdErr; cases hRdErr
    · rw [hReadOk] at hRdEq
      have hr1Eq := Except.ok.inj hRdEq
      rw [← hr1Eq] at hr1Rest
      rcases hr1Rest with hrefMAH | ⟨opened, hOpenOk, hTokRest⟩
      · exact in_openM_A_H_cover P t0 s hSOk st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen
          gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
      · exact in_ownedOk_afterH_cover P t0 s st htrace hSrcEq hSOk r1 hcur1 hfsLen hmTrue hclA hclH hclTok hOutNil
          cTok p0 p1 p2 hTokEq hTokParts hp0 hp1 hp2 hTokNz opened hOpenOk hTokRest

theorem inc_cover_of_detOk (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .inC st) (htr : TraceReachable P s t0 .inC st)
    (hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOk P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step .inC s st = .error ()) :
    ∃ kind idx, extractorFires P (inCSiteExtractor P t0 kind idx) s := by
  have htrace : traceStateAt P s t0 .inC = some st := traceStateAt_of_traceReachable (by simp) htr
  change Except.mapError (fun _ => ())
      (Bookends.emitJIn P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P))
        (OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
          ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s)) st) = .error () at hstep
  cases hemit : Bookends.emitJIn P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P))
      (OwnedEndpoints.inc P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
        ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hrReady : StateReady s.prepared s.unusedJoint t0 .inC st := hr
    have hkeySt : st.transcript.key = t0.key := hrReady.keyed
    have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
    have hExp : st.owner.pairs.next = expectedPairs .inC := hrReady.pairsCount
    have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
    have hInv : CensusInv st.joint.census := hrReady.censusInv
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
    have hDet := hSOk.hInDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.root
      hkeySt hAg hExp hLen hInv
    dsimp only at hDet
    rcases hDet with ⟨_, _, _, hPostDet⟩
    rcases emitJIn_refuses_of_ready P.H P.statementDigest P.stageTag (InWire.jInStageGeom (inInstanceV P)) _
        s.prepared s.unusedJoint t0 st hr eEmit hemit with ⟨e1, hInc⟩ | ⟨seg, pairs, claims, ending, hIncOk, hEncErr⟩
    · rcases InstalledCover28.ownedEndpoints_inc_refuses P.H (inInstanceV P) ((cfgAlgs P).inRoots s) ((cfgAlgs P).inOpen s)
          ((cfgAlgs P).inSlot s) P.tokenRoot ((cfgAlgs P).tokenOpen s) (inEnteredState P st) e1 hInc with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact in_alphaBad_cover P t0 s st htrace hPOk hbad
      · dsimp only [inEnteredState] at hloopErr
        rw [hSrcEq] at hloopErr
        exact in_loopErr_cover P t0 s st hr htrace hPOk hSOk hloopErr
      · exact in_ownedOk_cover P t0 s st hr htrace hPOk hSOk slots r1 hOwnedOk hSlotsErr
    · exact False.elim (in_encode_contradict P s st eEmit hSrcEq seg pairs claims ending hIncOk hEncErr hPostDet)

end EndpointLift


/-! ## Discriminating non-vacuity witness (`STRONG`) -/

private def inCFixtureInstance : NativeWiring.ShieldInstance where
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

private def inCFixtureTr : Tr := ⟨zeroDig, 0, some zeroDig⟩

/-- Discriminating non-vacuity specification referencing `inCSiteExtractor` and `inCSiteExtractor_bound_le`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false ∧
    (inCSiteExtractor inCFixtureInstance inCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK ≤
      kPer gP (2 ^ 17) (2 ^ 20) ⟨2, by decide⟩
  honestAccepts b :=
    (b = false → (inCSiteExtractor inCFixtureInstance inCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK ≠ 0) ∧
      (inCSiteExtractor inCFixtureInstance inCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false,
    ⟨rfl, inCSiteExtractor_bound_le inCFixtureInstance inCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩⟩,
    ⟨fun _ => by decide, rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC
