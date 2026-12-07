/-
OUT-C stage site extractors and deterministic refusal cover (`outc_cover_of_detOk`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC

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

private noncomputable def outHeadBaseTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (st : WireRun.RunState ProverTower.Committed) : Tr :=
  let vo := outInstanceV P
  let roots := (cfgAlgs P).outRoots s
  Tr.absorb P.H (absorbRoot P.H (vo.frame P.H st.transcript) labA roots.a vo.bp.aRows vo.bp.logCols)
    labM roots.m.toList

private noncomputable def outSlotCur (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (i : ℕ) : Option OwnedSchedule.SlotCursor := do
  let st ← traceStateAt P s t0 .outC
  let vo := outInstanceV P
  let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  let bga := OutcV.bga head.draws
  proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
    st.owner.sourceSeal.prepared .outC bga.1 bga.2.1 bga.2.2 i 0
    (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)

private noncomputable def outCheckATr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAt P s t0 .outC
  let vo := outInstanceV P
  let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  let r1 ← outSlotCur P s t0 8
  let ops := (cfgAlgs P).outOpen s
  let fs := r1.acc.fs ++ r1.acc.hostFs
  match ops.m head.m fs r1.tr with
  | .error _ => none
  | .ok mProof =>
    match vo.maskVerify P.H head.m fs mProof r1.tr with
    | .error _ => none
    | .ok afterM => some (afterM, r1.acc.claims.a.length, vo.lay.aProx)

private noncomputable def outCheckHTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) : Option (Tr × ℕ × ℕ) := do
  let st ← traceStateAt P s t0 .outC
  let vo := outInstanceV P
  let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  let r1 ← outSlotCur P s t0 8
  let (afterM, _, _) ← outCheckATr P s t0
  let ops := (cfgAlgs P).outOpen s
  match ops.a head.a r1.acc.claims.a afterM with
  | .error _ => none
  | .ok aProof =>
    match vo.pcsVerify P.H .a head.a r1.acc.claims.a aProof afterM with
    | .error _ => none
    | .ok afterA => some (afterA, (r1.acc.claims.h ++ [vo.lay.logupSumClaim]).length, vo.lay.hProx)

private noncomputable def outOpenZeroTr (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (j : ℕ) : Option Tr :=
  if j < 12000 then
    match outCheckATr P s t0 with
    | some (afterM, nA, _) => if j < nA then some (drawTrAt P.H afterM j) else none
    | none => none
  else if j = 12000 then
    match outCheckATr P s t0 with
    | some (afterM, nA, proxA) => some (drawTrAt P.H afterM (nA + proxA))
    | none => none
  else if j < 24001 then
    match outCheckHTr P s t0 with
    | some (afterA, nH, _) => if j - 12001 < nH then some (drawTrAt P.H afterA (j - 12001)) else none
    | none => none
  else if j = 24001 then
    match outCheckHTr P s t0 with
    | some (afterA, nH, proxH) => some (drawTrAt P.H afterA (nH + proxH))
    | none => none
  else none

/-- Canonical site extractor mapping every `(c, kind, idx)` to its pre-squeeze transcript,
pre-squeeze finite context, and finite bad challenge set. -/
noncomputable def outCSiteExtractor (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) : SiteExtractor :=
  match kind with
  | ⟨0, _⟩ =>
    match idx.val with
    | 0 => lineBadExtractor fun s =>
        (outCheckATr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
    | _ => lineBadExtractor fun s =>
        (outCheckHTr P s t0).map fun p => (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))
  | ⟨1, _⟩ => unitZeroExtractor (fun s => outOpenZeroTr P s t0 idx.val)
  | ⟨2, _⟩ => unitZeroExtractor fun s => do
      let cur ← outSlotCur P s t0 idx.val
      let vo := outInstanceV P
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      some (slotT2 P.H Q idx.val cur.tr)
  | ⟨3, _⟩ => unitDegExtractor fun s =>
      let i := idx.val / 18
      let j := idx.val % 18
      if hi : i < 8 then do
        let st ← traceStateAt P s t0 .outC
        let vo := outInstanceV P
        let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
        let bga := OutcV.bga head.draws
        let cur ← outSlotCur P s t0 i
        let Q := StageV.atLog vo.bp vo.bp.endpointLogN
        let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i)).1
        let hist := histOf bga.1 bga.2.1 bga.2.2 cur.recs
        match Q.define i hist dr with
        | .error _ => none
        | .ok df =>
          let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
          let sd := match jOutcSel i with
            | none => (cfgAlgs P).outSlot s i Fp2.zero
            | some lane => OwnedSlot.ownSlotData Q ((cfgAlgs P).outSlot s i) lane
                (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          let sp := slotSP P.H Q sd i hist cur.acc cur.tr df
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)
      else none
  | ⟨4, _⟩ =>
    if hnz : idx.val < outcNzList.length then
      let p := outcNzList[idx.val]
      unitZeroExtractor fun s => do
        let cur ← outSlotCur P s t0 p.1
        some (drawTrAt P.H cur.tr p.2)
    else zeroExtractor 1
  | ⟨5, _⟩ =>
    { PreCtx := Fp2
      trOf := fun s => (traceStateAt P s t0 .outC).map fun st => drawTrAt P.H (outHeadBaseTr P s st) 1
      prevOf := fun s => (traceStateAt P s t0 .outC).map fun st => HonestOpen.drawAt P.H (outHeadBaseTr P s st) 0
      bad := fun gamma => outcAlphaChunkAt gamma idx.val
      boundK := 2 ^ 17
      card_le := fun gamma => outcAlphaChunkAt_card gamma idx.val }
  | ⟨6, _⟩ => idx.elim0

theorem outCSiteExtractor_bound_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) :
    (outCSiteExtractor P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  fin_cases kind
  · dsimp only [outCSiteExtractor]
    rcases idx with ⟨iv, hiv⟩
    cases iv with
    | zero => simp [lineBadExtractor, kPer]
    | succ => simp [lineBadExtractor, kPer]
  · simp [outCSiteExtractor, unitZeroExtractor, kPer]
  · simp [outCSiteExtractor, unitZeroExtractor, kPer]
  · simp [outCSiteExtractor, unitDegExtractor, kPer]
  · dsimp only [outCSiteExtractor]
    split
    · simp [unitZeroExtractor, kPer]
    · simp [zeroExtractor, kPer]
  · simp [outCSiteExtractor, kPer]
  · exact idx.elim0

private theorem outV_logN (P : NativeWiring.ShieldInstance) : (outInstanceV P).lay.logN = 12 := rfl

private theorem outV_aRows_eq (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).lay.aRows = (outInstanceV P).lay.aProx + 2 := rfl

private theorem outV_hRows_eq (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).lay.hRows = (outInstanceV P).lay.hProx + 2 := rfl

private theorem outV_atLog_eq (P : NativeWiring.ShieldInstance) :
    StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN =
      (shdVo P.stageTag P.statement P.weightsDigest P.outRow P.verdict).bp := rfl

private theorem outV_bp_slotsLen (P : NativeWiring.ShieldInstance) :
    (outInstanceV P).bp.geom.slots.length = 8 := rfl

private theorem outV_atLog_define (P : NativeWiring.ShieldInstance) :
    (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define = (outInstanceV P).bp.define := rfl

private theorem outV_atLog_draws (P : NativeWiring.ShieldInstance) :
    (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws = (outInstanceV P).bp.draws := rfl

private theorem outV_checkOpening_a (P : NativeWiring.ShieldInstance) (cl : List Block.ZClaim) (t : Tr) :
    (outInstanceV P).checkOpening P.H .a cl t =
      checkOpeningExec P.H
        { rows := (outInstanceV P).lay.aRows, siteRows := (outInstanceV P).lay.aSiteRows, sumRows := none,
          prox := (outInstanceV P).lay.aProx, groups := outcAGroups }
        (outInstanceV P).lay.logN cl t := rfl

private theorem outV_checkOpening_h (P : NativeWiring.ShieldInstance) (cl : List Block.ZClaim) (t : Tr) :
    (outInstanceV P).checkOpening P.H .h cl t =
      checkOpeningExec P.H
        { rows := (outInstanceV P).lay.hRows, siteRows := (outInstanceV P).lay.hSiteRows, sumRows := some (outInstanceV P).lay.hURows,
          prox := (outInstanceV P).lay.hProx, groups := outcHGroups }
        (outInstanceV P).lay.logN cl t := rfl

private theorem outCSiteExtractor_0_0 (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    outCSiteExtractor P t0 ⟨0, by decide⟩ ⟨0, by decide⟩ =
      lineBadExtractor (fun s => (outCheckATr P s t0).map fun p =>
        (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))) := rfl

private theorem outCSiteExtractor_0_1 (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    outCSiteExtractor P t0 ⟨0, by decide⟩ ⟨1, by decide⟩ =
      lineBadExtractor (fun s => (outCheckHTr P s t0).map fun p =>
        (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))) := rfl

private theorem extractorFires_lineBad (P : NativeWiring.ShieldInstance)
    (pairOf : NativeWiring.NativeSample → Option (Tr × Fp2))
    (s : NativeWiring.NativeSample) (tr : Tr) (x : Fp2)
    (hp : pairOf s = some (tr, x))
    (hbad : (challengeFp2Of (P.H (squeezeIn tr))).toK shdP_U ∈ lineBad shdP_U x) :
    extractorFires P (lineBadExtractor pairOf) s :=
  ⟨tr, x, by simp [lineBadExtractor, hp], by simp [lineBadExtractor, hp], hbad⟩

private theorem outCheckATr_of_ok (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (mProof : Block.MaskOpening) (afterM : Tr)
    (htrace : traceStateAt P s t0 .outC = some st)
    (houtSlot : outSlotCur P s t0 8 = some cur1)
    (hmOp : ((cfgAlgs P).outOpen s).m
        (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr = .ok mProof)
    (hmVer : (outInstanceV P).maskVerify P.H
        (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) mProof cur1.tr = .ok afterM) :
    outCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceV P).lay.aProx) := by
  unfold outCheckATr
  simp only [htrace, houtSlot, Bind.bind, Option.bind]
  rw [hmOp]; dsimp only; rw [hmVer]

private theorem outCheckHTr_of_ok (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (aProof : Block.OpeningZk) (afterA : Tr)
    (htrace : traceStateAt P s t0 .outC = some st)
    (houtSlot : outSlotCur P s t0 8 = some cur1)
    (houtCheckA : outCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceV P).lay.aProx))
    (haOp : ((cfgAlgs P).outOpen s).a
        (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).a
        cur1.acc.claims.a afterM = .ok aProof)
    (haVer : (outInstanceV P).pcsVerify P.H .a
        (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).a
        cur1.acc.claims.a aProof afterM = .ok afterA) :
    outCheckHTr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length, (outInstanceV P).lay.hProx) := by
  unfold outCheckHTr
  simp only [htrace, houtSlot, houtCheckA, Bind.bind, Option.bind]
  rw [haOp]; dsimp only; rw [haVer]

private theorem out_checkA_refuses_sites (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (gA : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (haLen : cur1.acc.claims.a.length ≤ 12000)
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceV P).lay.aRows (outInstanceV P).lay.aSiteRows none (outInstanceV P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (outInstanceV P).lay.logN = .ok gA)
    (hglA : gA.length = outcAGroups)
    (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (houtCheckA : outCheckATr P s t0 = some (afterM, cur1.acc.claims.a.length, (outInstanceV P).lay.aProx))
    (hchkA : (outInstanceV P).checkOpening P.H .a cur1.acc.claims.a afterM = .error e) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  rw [outV_checkOpening_a] at hchkA
  unfold checkOpeningExec at hchkA
  rw [outV_logN] at hchkA hgrpA
  simp only [haudA, hgrpA, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglA)] at hchkA
  have hrowA : (outInstanceV P).lay.aProx + 1 < (outInstanceV P).lay.aRows := by
    rw [outV_aRows_eq]; omega
  rcases openingChallenges_to_sites P.H (gA.map Prod.snd) (outInstanceV P).lay.aRows (outInstanceV P).lay.aProx afterM e hrowA hchkA with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumA] at hj
    have hjB : j < 12000 := lt_of_lt_of_le hj haLen
    refine ⟨⟨1, by decide⟩, ⟨j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM j)
    · dsimp only [outCSiteExtractor, unitZeroExtractor, outOpenZeroTr, Fin.val_mk]
      rw [ite_eq_left hjB, houtCheckA]; dsimp only; rw [ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumA] at hz
    refine ⟨⟨1, by decide⟩, ⟨12000, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM (cur1.acc.claims.a.length + (outInstanceV P).lay.aProx))
    · dsimp only [outCSiteExtractor, unitZeroExtractor, outOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (12000 < 12000)), ite_eq_left rfl, houtCheckA]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumA] at hne hline
    have hline' : Fp2.toK shdP_U (challengeFp2Of (P.H (squeezeIn (drawTrAt P.H afterM
          (cur1.acc.claims.a.length + (outInstanceV P).lay.aProx + 1))))) ∈
        lineBad shdP_U (HonestOpen.drawAt P.H afterM (cur1.acc.claims.a.length + (outInstanceV P).lay.aProx)) := by
      rw [← drawAt_eq_squeeze]; exact hline
    refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    rw [outCSiteExtractor_0_0]
    exact extractorFires_lineBad P _ s _ _ (by rw [houtCheckA]; rfl) hline'

private theorem out_checkH_refuses_sites (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterA : Tr) (gH : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (hhLen : (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length ≤ 12000)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (2 ^ 12) (outInstanceV P).lay.hRows
      (outInstanceV P).lay.hSiteRows (some (outInstanceV P).lay.hURows) (outInstanceV P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (outInstanceV P).lay.logN = .ok gH)
    (hglH : gH.length = outcHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length)
    (houtCheckH : outCheckHTr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length, (outInstanceV P).lay.hProx))
    (hchkH : (outInstanceV P).checkOpening P.H .h
        (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) afterA = .error e) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set hs := cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]
  rw [outV_checkOpening_h] at hchkH
  unfold checkOpeningExec at hchkH
  rw [outV_logN] at hchkH hgrpH
  simp only [haudH, hgrpH, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglH)] at hchkH
  have hrowH : (outInstanceV P).lay.hProx + 1 < (outInstanceV P).lay.hRows := by
    rw [outV_hRows_eq]; omega
  rcases openingChallenges_to_sites P.H (gH.map Prod.snd) (outInstanceV P).lay.hRows (outInstanceV P).lay.hProx afterA e hrowH hchkH with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumH] at hj
    have hjB : 12001 + j < 24001 := by omega
    refine ⟨⟨1, by decide⟩, ⟨12001 + j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA j)
    · dsimp only [outCSiteExtractor, unitZeroExtractor, outOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (12001 + j < 12000)),
        ite_eq_right (by omega : ¬ (12001 + j = 12000)),
        ite_eq_left hjB, houtCheckH]
      dsimp only
      have hsub : 12001 + j - 12001 = j := by omega
      rw [hsub, ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumH] at hz
    refine ⟨⟨1, by decide⟩, ⟨24001, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA (hs.length + (outInstanceV P).lay.hProx))
    · dsimp only [outCSiteExtractor, unitZeroExtractor, outOpenZeroTr, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (24001 < 12000)),
        ite_eq_right (by omega : ¬ (24001 = 12000)),
        ite_eq_right (by omega : ¬ (24001 < 24001)),
        ite_eq_left rfl, houtCheckH]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumH] at hne hline
    have hline' : Fp2.toK shdP_U (challengeFp2Of (P.H (squeezeIn (drawTrAt P.H afterA
          (hs.length + (outInstanceV P).lay.hProx + 1))))) ∈
        lineBad shdP_U (HonestOpen.drawAt P.H afterA (hs.length + (outInstanceV P).lay.hProx)) := by
      rw [← drawAt_eq_squeeze]; exact hline
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    rw [outCSiteExtractor_0_1]
    exact extractorFires_lineBad P _ s _ _ (by rw [houtCheckH]; rfl) hline'

private theorem out_openM_A_H_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOk P t0 s)
    (st : WireRun.RunState ProverTower.Committed) (htrace : traceStateAt P s t0 .outC = some st)
    (hSrcEq : st.owner.sourceSeal.prepared = s.prepared)
    (cur1 : OwnedSchedule.SlotCursor)
    (hcur1 : proveSlotCursor P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
      (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 8 0
      (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript) st.owner.pairs st.joint.census) = some cur1)
    (hfsLen : (cur1.acc.fs ++ cur1.acc.hostFs).length = (outInstanceV P).lay.nFunctionals)
    (hmTrue : ∀ j : Fin ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).length,
      (((cur1.acc.fs ++ cur1.acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((cur1.acc.fs ++ cur1.acc.hostFs).map toMF) 8)
          (mA shdP_U s.output.m 8) j)
    (hclA : ∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c))
    (hclH : ∀ c ∈ cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).rows (toZClaim c))
    (haLen : cur1.acc.claims.a.length ≤ 12000)
    (hhLen : (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length ≤ 12000)
    (hOutNil : cur1.acc.claims.out = [])
    (gA gH : List ((List Fp2 × ℕ × ℕ) × ℕ))
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceV P).lay.aRows (outInstanceV P).lay.aSiteRows none (outInstanceV P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (outInstanceV P).lay.logN = .ok gA)
    (hglA : gA.length = outcAGroups) (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (2 ^ 12) (outInstanceV P).lay.hRows
      (outInstanceV P).lay.hSiteRows (some (outInstanceV P).lay.hURows) (outInstanceV P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (outInstanceV P).lay.logN = .ok gH)
    (hglH : gH.length = outcHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length)
    (href : OpenMAHRefuses ((cfgAlgs P).outOpen s) ((outInstanceV P).checkOpening P.H)
      ((outInstanceV P).maskVerify P.H) ((outInstanceV P).pcsVerify P.H)
      (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
      (outInstanceV P).lay.nFunctionals true (outInstanceV P).lay.logupSumClaim cur1) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set ops := (cfgAlgs P).outOpen s
  set fs := cur1.acc.fs ++ cur1.acc.hostFs
  have hDm : ops.m head.m fs cur1.tr = .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 :=
    maskFrom_ok P.H P.stageTag 8 s.output.m head.m fs cur1.tr (out_head_m P s _)
  have hmVer : vo.maskVerify P.H head.m fs (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).1 cur1.tr =
      .ok (bMask P.H P.stageTag shdP_U shdP_hbij s.output.m 8 fs cur1.tr).2 := by
    rw [outV_maskVerify, out_head_m]
    exact HonestOpen.maskField_of_prove P.H P.stageTag shdP_U shdP_hbij shdP_hU s.output.m 8
      hSOk.hOutMHonest fs hmTrue cur1.tr
  have houtSlot : outSlotCur P s t0 8 = some cur1 := by
    unfold outSlotCur; simp only [htrace, Bind.bind, Option.bind, hSrcEq]; exact hcur1
  have houtCheckA := outCheckATr_of_ok P s t0 st cur1 _ _ htrace houtSlot hDm hmVer
  rcases href with hne | ⟨e, hmErr⟩ | ⟨m, hmOk, hmCases⟩
  · exact absurd hfsLen hne
  · rw [hDm] at hmErr; cases hmErr
  · rw [hDm] at hmOk
    rw [← Except.ok.inj hmOk] at hmCases
    rcases hmCases with ⟨e, hvErr⟩ | ⟨afterM, hvOk, hRest⟩
    · rw [hmVer] at hvErr; cases hvErr
    · rw [hmVer] at hvOk
      have haMEq := (Except.ok.inj hvOk).symm
      rw [← haMEq] at houtCheckA
      rcases hRest with ⟨_, hBadOut⟩ | ⟨e, hchkA⟩ | ⟨e, hDa⟩ | ⟨a, haOk, haCases⟩
      · exact absurd hOutNil hBadOut
      · exact out_checkA_refuses_sites P t0 s cur1 _ gA e haLen haudA hgrpA hglA hsumA houtCheckA hchkA
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_a P s _)
        rw [hDaOk] at hDa; cases hDa
      · have hDaOk : ops.a head.a cur1.acc.claims.a afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 :=
          pcsFrom_ok_14 P.H P.stageTag s.output.a head.a cur1.acc.claims.a afterM (out_head_a P s _)
        rw [hDaOk] at haOk
        rw [← Except.ok.inj haOk] at haCases
        have haVer : vo.pcsVerify P.H .a head.a cur1.acc.claims.a
            (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).1 afterM =
            .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 s.output.a cur1.acc.claims.a afterM).2 := by
          have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
            s.output.a hSOk.hOutAHonest cur1.acc.claims.a hclA afterM
          rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
          have hrows : s.output.a.rows.length = vo.lay.aRows := hSOk.hOutARows
          rw [outV_pcsVerify_a, ← hrows, out_head_a]; exact hpcs
        have houtCheckH := outCheckHTr_of_ok P s t0 st cur1 afterM _ _ htrace houtSlot houtCheckA hDaOk haVer
        rcases haCases with ⟨e, haVErr⟩ | ⟨afterA, haVOk, hHRest⟩
        · rw [haVer] at haVErr; cases haVErr
        · rw [haVer] at haVOk
          have haAEq := (Except.ok.inj haVOk).symm
          rw [← haAEq] at houtCheckH
          set hs := cur1.acc.claims.h ++ [vo.lay.logupSumClaim]
          rcases hHRest with ⟨e, hchkH⟩ | ⟨e, hDh⟩ | ⟨hProof, hhOk, e, hVerH⟩
          · exact out_checkH_refuses_sites P t0 s cur1 _ gH e hhLen haudH hgrpH hglH hsumH houtCheckH hchkH
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_h P s _)
            rw [hDhOk] at hDh; cases hDh
          · have hDhOk : ops.h head.draws head.h hs afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 :=
              pcsFrom_ok_14 P.H P.stageTag (s.output.h head.draws) head.h hs afterA (out_head_h P s _)
            rw [hDhOk] at hhOk
            rw [← Except.ok.inj hhOk] at hVerH
            have hhVer : vo.pcsVerify P.H .h head.h hs
                (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).1 afterA =
                .ok (bOpen P.H P.stageTag ⟨12, 2 ^ 2, 256, 256⟩ 14 (s.output.h head.draws) hs afterA).2 := by
              have hpcs := HonestOpen.pcsAt_of_prove P.H P.stageTag shdP_U shdP_hU 12 2 256 (by norm_num) (by norm_num)
                (s.output.h head.draws) (hSOk.hOutHHonest head.draws) hs hclH afterA
              rw [show (12 + 2 : ℕ) = 14 from rfl] at hpcs
              have hrows : (s.output.h head.draws).rows.length = vo.lay.hRows := hSOk.hOutHRows head.draws
              rw [outV_pcsVerify_h, ← hrows, out_head_h]; exact hpcs
            rw [hhVer] at hVerH; cases hVerH

section EndpointLiftOut
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private theorem outCSiteExtractor_5 (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin 24) :
    outCSiteExtractor P t0 ⟨5, by decide⟩ ⟨idx.val, by simp [cursorSiteCounts]⟩ =
      { PreCtx := Fp2
        trOf := fun s => (traceStateAt P s t0 .outC).map fun st => drawTrAt P.H (outHeadBaseTr P s st) 1
        prevOf := fun s => (traceStateAt P s t0 .outC).map fun st => HonestOpen.drawAt P.H (outHeadBaseTr P s st) 0
        bad := fun gamma => outcAlphaChunkAt gamma idx.val
        boundK := 2 ^ 17
        card_le := fun gamma => outcAlphaChunkAt_card gamma idx.val } := rfl

private theorem outc_do_inv {α β γ δ ρ : Type}
    (head0 : ρ)
    (x1 : Except Unit (List SlotProof × OwnedSchedule.SlotCursor))
    (f2 : ρ → List SlotProof → Except String α)
    (f3 : OwnedSchedule.SlotCursor → α → Except String β)
    (f4 : ρ → β → Except String γ)
    (f5 : ρ → List SlotProof → β → γ → Except String δ)
    (res : δ)
    (h : (have head := head0; do
      let __x ← liftLocal "joint OUT-C owned slot failed" x1
      match __x with
      | (slots, r) => do
        let native ← f2 head slots
        let r ← f3 r native
        let opened ← f4 head r
        f5 head slots r opened) = .ok res) :
    ∃ slots r native r' opened,
      x1 = .ok (slots, r) ∧ f2 head0 slots = .ok native ∧ f3 r native = .ok r' ∧ f4 head0 r' = .ok opened ∧
        f5 head0 slots r' opened = .ok res := by
  dsimp only at h
  cases x1 with
  | error _ => cases h
  | ok p =>
    rcases p with ⟨slots, r⟩
    dsimp only [liftLocal, Bind.bind, Except.bind] at h
    cases h2 : f2 head0 slots with
    | error _ => rw [h2] at h; cases h
    | ok native =>
      rw [h2] at h; dsimp only at h
      cases h3 : f3 r native with
      | error _ => rw [h3] at h; cases h
      | ok r' =>
        rw [h3] at h; dsimp only at h
        cases h4 : f4 head0 r' with
        | error _ => rw [h4] at h; cases h
        | ok opened =>
          rw [h4] at h; dsimp only at h; exact ⟨slots, r, native, r', opened, rfl, h2, h3, h4, h⟩

private theorem outc_ok_inv {Source : Type} (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → SlotData (StageV.atLog V.bp V.bp.endpointLogN))
    (before : WireRun.RunState Source)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOk : OwnedEndpoints.outc H V roots openings D before = .ok (seg, pairs, claims, ending)) :
    ∃ slots r1 native r1' opened,
      OwnedSchedule.ownedOutcSlots H V roots D before.owner.sourceSeal.prepared before.owner.pairs
        before.joint.census before.transcript = .ok (slots, r1) ∧
      jOutcSlots H V ((jOutcSlotHead H V roots before.transcript).slotCore slots) (V.frame H before.transcript) = .ok native ∧
      OwnedEndpoints.readSlots r1 native.2 = .ok r1' ∧
      OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
        (jOutcSlotHead H V roots before.transcript) V.lay.nFunctionals true V.lay.logupSumClaim r1' = .ok opened ∧
      r1'.pairs = r1.pairs ∧
      r1'.census = r1.census ∧
      seg = { bRoot := none, core := opened.core (jOutcSlotHead H V roots before.transcript) slots, closes := [] } ∧
      pairs = r1'.pairs ∧ claims = r1'.census ∧ ending = opened.afterH := by
  obtain ⟨slots, r1, native, r1', opened, hOw0, hjOut0, hRd0, hOp0, hOk4⟩ :=
    outc_do_inv
      (jOutcSlotHead H V roots before.transcript)
      (OwnedSchedule.ownedOutcSlots H V roots D before.owner.sourceSeal.prepared before.owner.pairs
        before.joint.census before.transcript)
      (fun head slots => jOutcSlots H V (head.slotCore slots) (V.frame H before.transcript))
      (fun r native => OwnedEndpoints.readSlots r native.2)
      (fun head r => OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
        head V.lay.nFunctionals true V.lay.logupSumClaim r)
      (fun head slots r opened =>
        if !r.acc.claims.inp.isEmpty then .error "unexpected legacy OUT-C input boundary claim"
        else .ok (({ bRoot := none, core := opened.core head slots, closes := [] } : StageSeg),
          r.pairs, r.census, opened.afterH))
      (seg, pairs, claims, ending) hOk
  by_cases hr1Ne : (!r1'.acc.claims.inp.isEmpty) = true
  · rw [ite_eq_left hr1Ne] at hOk4; cases hOk4
  · rw [ite_eq_right hr1Ne] at hOk4
    have hp := Except.ok.inj hOk4
    have hSeg := (Prod.mk.inj hp).1
    have hp1 := (Prod.mk.inj hp).2
    have hpairs := (Prod.mk.inj hp1).1
    have hclaims := (Prod.mk.inj (Prod.mk.inj hp1).2).1
    have hEnd := (Prod.mk.inj (Prod.mk.inj hp1).2).2
    have hr1pc := OwnedEndpoints.readSlots_custody r1 r1' native.2 hRd0
    exact ⟨slots, r1, native, r1', opened, hOw0, hjOut0, hRd0, hOp0,
      hr1pc.2.1, hr1pc.2.2.1, hSeg.symm, hpairs.symm, hclaims.symm, hEnd.symm⟩

private theorem out_localInv (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) (hSOk : HonestSampleDetOk P t0 s) :
    ∀ seg pairs claims ending,
      OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
          ((cfgAlgs P).outSlot s) st = .ok (seg, pairs, claims, ending) →
        pairs.next = sites ∧ claims.length = sites ∧ CensusInv claims := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
  have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
  have hInv : CensusInv st.joint.census := hrReady.censusInv
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  intro seg pairs claims ending hOk
  obtain ⟨slots, r1, _, r1', _, hOw, _, _, _, hr1p, hr1c, _, hpairs, hclaims, _⟩ :=
    outc_ok_inv P.H vo ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st seg pairs claims ending hOk
  have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
    unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
    cases hba : outcAlphaBad head.draws
    · rw [hba] at hOw
      rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
      exact hOw
    · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
  obtain ⟨htake, hlen', hinv'⟩ := proveLoop_pair_inv P.H (cfgAlgs P).output.bp
    (fun _ => (cfgAlgs P).output.bp.endpointLogN) jOutcSel
    ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hAg hLen hInv hloopOk
  have hsites : cur0.pairs.next + OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = sites := by
    have : expectedPairs .outC = 53 := rfl
    have : sites = 54 := rfl
    have : OwnedSchedule.scheduledSlotTakes jOutcSel 8 0 = 1 := by decide
    have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
    show st.owner.pairs.next + _ = _; omega
  rw [hpairs, hclaims, hr1p, hr1c, htake, hsites]
  exact ⟨rfl, by omega, hinv'⟩

private theorem out_alphaBad_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .outC = some st)
    (hbad : outcAlphaBad (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws = true) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  have hchCan : (head.draws.getD 1 Fp2.zero).Canon := by
    unfold head jOutcSlotHead; dsimp only
    exact Fp2.canon_getD (chalVec_canon _ _ _) 1
  obtain ⟨idx, hidx⟩ := outcAlphaBad_eq_true_iff_chunk head.draws hchCan hbad
  have hcnt5 : cursorSiteCounts .outC ⟨5, by decide⟩ = 24 := rfl
  refine ⟨⟨5, by decide⟩, ⟨idx.val, by omega⟩, ?_⟩
  rw [outCSiteExtractor_5]
  refine ⟨drawTrAt P.H (outHeadBaseTr P s st) 1, HonestOpen.drawAt P.H (outHeadBaseTr P s st) 0, ?_, ?_, ?_⟩
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only [outcAlphaChunkAt]
    rw [dif_pos idx.isLt]
    have h0 : head.draws.getD 0 Fp2.zero = HonestOpen.drawAt P.H (outHeadBaseTr P s st) 0 :=
      challengeFp2Vec_getD_eq_squeeze P.H 2 0 (outHeadBaseTr P s st) (by omega)
    have h1 : head.draws.getD 1 Fp2.zero = challengeFp2Of (P.H (squeezeIn (drawTrAt P.H (outHeadBaseTr P s st) 1))) :=
      challengeFp2Vec_getD_eq_squeeze P.H 2 1 (outHeadBaseTr P s st) (by omega)
    rw [← h0, ← h1]; exact hidx

private theorem out_loopErr_checks (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor)
    (hcs : cur.acc.cs.length = i)
    (hsc : cur.acc.scalars.length = i)
    (df : SlotDef)
    (hdf : (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws i)).1 = .ok df) :
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
    let bga := OutcV.bga head.draws
    let Q := StageV.atLog vo.bp vo.bp.endpointLogN
    let sd := match jOutcSel i with
      | none => (cfgAlgs P).outSlot s i Fp2.zero
      | some lane => OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
    slotDefChecks Q i cur.acc df = .ok () ∧
      (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
      ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
        (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
        (List.take (slotShape Q i).1
          (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
        (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs := by
  intro vo head bga Q sd
  have hrhoLen : ∀ sd0, (List.take (slotShape Q i).1
      (slotRho P.H Q sd0 i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)).length =
      (slotShape Q i).1 := by
    intro sd0
    rw [List.length_take, Nat.min_eq_left]
    unfold slotRho slotSP; rw [scChal_length, scProve_rounds_length, slotN]; omega
  have hatLog := outV_atLog_eq P
  have hDefEq := congrArg (fun X => X.define) hatLog
  have hDrEq := congrArg (fun X => X.draws i) hatLog
  have hShapeEq := congrArg (fun X => slotShape X i) hatLog
  have hChkEq := congrArg (fun X => slotDefChecks X i cur.acc df) hatLog
  have hok := shdP_outc_slotChecks_ok P.stageTag P.statement P.weightsDigest P.outRow P.verdict i hi
    (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc hcs hsc
    (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 (chalVec_length _ _ _) (chalVec_canon _ _ _) df
    (by rw [hDefEq, hDrEq] at hdf; exact hdf)
    (oneMinusProd (List.drop (slotShape Q i).1
      (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
    (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar
    (List.take (slotShape Q i).1
      (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
    (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms
    (by rw [← hShapeEq]; exact hrhoLen sd)
  exact ⟨by rw [hChkEq]; exact hok.1, hok.2.1, hok.2.2.1⟩

private theorem out_loopErr_none_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .outC = some st)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor)
    (hCurSlot : outSlotCur P s t0 i = some cur)
    (hsel : jOutcSel i = none)
    (hChecks : ∀ df, (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws i)).1 = .ok df →
      let vo := outInstanceV P
      let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
      let bga := OutcV.bga head.draws
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
              (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN)
        jOutcSel ((cfgAlgs P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2
        i cur = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set Q := StageV.atLog vo.bp vo.bp.endpointLogN
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hj : jStSlotProve P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) none i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr with
  | ok _ => rw [hj] at hadvErr; cases hadvErr
  | error _ =>
    have hspErr := jStSlotProve_none_refuses P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hj
    rcases slotProve_cover_sites P.H Q ((cfgAlgs P).outSlot s i Fp2.zero) i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hChecks hspErr with
        ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
    · obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sites P i hi
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
      refine ⟨⟨4, by decide⟩, idx, ?_⟩
      dsimp only [outCSiteExtractor]; rw [dif_pos hnz]
      apply extractorFires_unitZero
      · simp only [Option.bind_eq_bind, Option.bind_some]
        show (do let c ← outSlotCur P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
        rw [hpi, hCurSlot]; rfl
      · have hlt : outcNzList[idx.val].2 < Q.draws i :=
          outcNz_lt P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
        rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt]
        exact hpz
    · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
      dsimp only [outCSiteExtractor]
      apply extractorFires_unitZero
      · simp only [htrace, Option.bind_some, hCurSlot]; rfl
      · exact hc0
    · have hje : j < 18 := lt_of_lt_of_le hjLt (slotShape_e_bound_outC P i hi)
      refine ⟨⟨3, by decide⟩, ⟨i * 18 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
      dsimp only [outCSiteExtractor]
      apply extractorFires_unitDeg
      · have hdiv : (i * 18 + j) / 18 = i := by omega
        have hmod : (i * 18 + j) % 18 = j := by omega
        simp only [hdiv, hmod, dif_pos hi, htrace, Option.bind_some, hCurSlot]
        change (match vo.bp.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
        rw [outV_atLog_define P] at hdefOk
        rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
      · exact hbad

private theorem out_loopErr_some_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAt P s t0 .outC = some st)
    (i : ℕ) (hi : i < 8) (cur : OwnedSchedule.SlotCursor) (lane : Lane)
    (hCurSlot : outSlotCur P s t0 i = some cur)
    (hag' : cur.pairs.agrees s.prepared)
    (hsel : jOutcSel i = some lane)
    (hRt : jStRoute P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) (jOutcSel i) i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        cur.tr = .ok ())
    (hSelDet : ∀ (lane : Lane), jOutcSel i = some lane →
      (∃ tk, cur.pairs.take .outC lane = some tk) ∧
      (∀ r, let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
        jStSlotProve P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := ab.1, c1 := ab.2 })
          (some lane) i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
          cur.acc cur.tr = .ok r →
        (∃ sel, OwnedSlot.checkSelected (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
          lane i
          (histOf
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
            (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
          r = .ok sel) ∧
        (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')))
    (hClmDet : ∀ (l : Lane) (df : SlotDef) (rho es terms : List Fp2)
        (cl : Claims4), jOutcSel i = some l →
        ∃ cl' rs', jSlotClaims (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) (some l)
          rho es terms df.tabs 0 cl [] = .ok (cl', rs'))
    (hChecks : ∀ df, (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define i
        (histOf
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
          (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2 cur.recs)
        (Tr.challengeFp2Vec P.H cur.tr ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws i)).1 = .ok df →
      let vo := outInstanceV P
      let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
      let bga := OutcV.bga head.draws
      let Q := StageV.atLog vo.bp vo.bp.endpointLogN
      let sd := OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane
          (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
          { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
            c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 }
      slotDefChecks Q i cur.acc df = .ok () ∧
        (∃ val, hostedSum cur.acc.scalars (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).scalar df.hosted = .ok val) ∧
        ∃ vs, tabVals (oneMinusProd (List.drop (slotShape Q i).1
          (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df)))
          (List.take (slotShape Q i).1
            (slotRho P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df))
          (slotSP P.H Q sd i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr df).terms df.tabs 0 = .ok vs)
    (hadvErr : OwnedSchedule.advance P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN)
        jOutcSel ((cfgAlgs P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2
        i cur = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set Q := StageV.atLog vo.bp vo.bp.endpointLogN
  unfold OwnedSchedule.advance at hadvErr
  rw [hsel] at hadvErr
  dsimp only at hadvErr
  cases hpr : OwnedSlot.proveFromPrepared P.H Q ((cfgAlgs P).outSlot s i) s.prepared .outC lane i
      (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census with
  | ok _ => rw [hpr] at hadvErr; cases hadvErr
  | error _ =>
    obtain ⟨⟨tk, htk⟩, hSlotDet⟩ := hSelDet lane hsel
    obtain ⟨hsite, hlt⟩ := livePairs_take_spec htk
    have hlt' : cur.pairs.next < s.prepared.pairs.length := by rw [s.prepared.pairCount]; exact hlt
    have hab : s.prepared.pairs[cur.pairs.next]'hlt' = s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero) :=
      (List.getD_eq_getElem s.prepared.pairs (Fp.zero, Fp.zero) hlt').symm
    rcases proveFromPrepared_refuses P.H Q ((cfgAlgs P).outSlot s i) s.prepared .outC lane i
        (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr cur.pairs cur.census hag' hsite hlt hpr with
        hJsErr | ⟨r, hJsOk, hChk⟩
    · rw [hab] at hJsErr
      rcases jStSlotProve_refuses P.H Q
          (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot s i) lane (OwnedSlot.sourcePlane s.prepared cur.pairs.next)
            { c0 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).1,
              c1 := (s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)).2 })
          (some lane) i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr hJsErr with
          ⟨e, hRtErr⟩ | hspErr | ⟨sp, r', acc', t', df, hspOk, ⟨e, hdefErr⟩ | ⟨_, e, hclErr⟩⟩
      · rw [hsel] at hRt; rw [hRt] at hRtErr; cases hRtErr
      · rcases slotProve_cover_sites P.H Q _ i (histOf bga.1 bga.2.1 bga.2.2 cur.recs) cur.acc cur.tr
            hChecks hspErr with ⟨e, hdefErr⟩ | hc0 | ⟨df, hdefOk, j, hjLt, tr', htr', hbad⟩
        · obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sites P i hi
            (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
          refine ⟨⟨4, by decide⟩, idx, ?_⟩
          dsimp only [outCSiteExtractor]; rw [dite_eq_left hnz]
          apply extractorFires_unitZero
          · simp only [Option.bind_eq_bind, Option.bind_some]
            show (do let c ← outSlotCur P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
            rw [hpi, hCurSlot]; rfl
          · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
              outcNz_lt P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
            rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
            exact hpz
        · refine ⟨⟨2, by decide⟩, ⟨i, hi⟩, ?_⟩
          dsimp only [outCSiteExtractor]
          apply extractorFires_unitZero
          · simp only [htrace, Option.bind_some, hCurSlot]; rfl
          · exact hc0
        · have hje : j < 18 := lt_of_lt_of_le hjLt (slotShape_e_bound_outC P i hi)
          refine ⟨⟨3, by decide⟩, ⟨i * 18 + j, by simp only [cursorSiteCounts]; omega⟩, ?_⟩
          dsimp only [outCSiteExtractor]
          apply extractorFires_unitDeg
          · have hdiv : (i * 18 + j) / 18 = i := by omega
            have hmod : (i * 18 + j) % 18 = j := by omega
            simp only [hdiv, hmod, dite_eq_left hi, htrace, Option.bind_some, hCurSlot]
            change (match vo.bp.define i _ _ with | .error _ => none | .ok df' => _) = some tr'
            rw [outV_atLog_define P] at hdefOk
            rw [hdefOk]; dsimp only; rw [hsel]; exact htr'
          · exact hbad
      · have hdr : r'.draws = (Tr.challengeFp2Vec P.H cur.tr (Q.draws i)).1 := by
          unfold HonestClassify.slotProve at hspOk
          rw [outV_atLog_define P] at hspOk
          rw [outV_atLog_draws P] at hspOk ⊢
          cases h0 : vo.bp.define i (histOf bga.1 bga.2.1 bga.2.2 cur.recs)
              (Tr.challengeFp2Vec P.H cur.tr (vo.bp.draws i)).1 with
          | error _ => rw [h0] at hspOk; cases hspOk
          | ok df0 =>
            rw [h0] at hspOk; dsimp only at hspOk
            split_ifs at hspOk
            all_goals try cases hspOk
            cases h1 : slotDefChecks vo.bp i cur.acc df0 with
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
        obtain ⟨idx, hnz, hpi, hpz⟩ := outcDefine_refuses_sites P i hi
          (histOf bga.1 bga.2.1 bga.2.2 cur.recs) _ (chalVec_length _ _ _) (chalVec_canon _ _ _) e hdefErr
        refine ⟨⟨4, by decide⟩, idx, ?_⟩
        dsimp only [outCSiteExtractor]; rw [dite_eq_left hnz]
        apply extractorFires_unitZero
        · simp only [Option.bind_eq_bind, Option.bind_some]
          show (do let c ← outSlotCur P s t0 outcNzList[idx.val].1; some (drawTrAt P.H c.tr outcNzList[idx.val].2)) = _
          rw [hpi, hCurSlot]; rfl
        · have hlt2 : outcNzList[idx.val].2 < Q.draws i :=
            outcNz_lt P i outcNzList[idx.val] (List.getElem_mem hnz) hpi
          rw [← challengeFp2Vec_getD_eq_squeeze P.H _ _ cur.tr hlt2]
          exact hpz
      · obtain ⟨cl', rs', hclOk⟩ := hClmDet lane df r'.rho r'.es r'.terms cur.acc.claims hsel
        rw [hclOk] at hclErr; cases hclErr
    · rw [hab] at hJsOk hChk
      obtain ⟨⟨sel, hselOk⟩, ⟨cen', hPushOk⟩⟩ := hSlotDet r hJsOk
      rcases hChk with hChkErr | ⟨sel', _, hPushNone⟩
      · rw [hselOk] at hChkErr; cases hChkErr
      · rw [hPushOk] at hPushNone; cases hPushNone

private theorem out_loopErr_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st)
    (htrace : traceStateAt P s t0 .outC = some st)
    (hSOk : HonestSampleDetOk P t0 s)
    (hloopErr : OwnedSchedule.proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN)
        jOutcSel ((cfgAlgs P).outSlot s) s.prepared .outC
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.1
        (OutcV.bga (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).draws).2.2
        8 0 (OwnedSchedule.slotStart (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
          st.owner.pairs st.joint.census) = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
  set vo := outInstanceV P
  set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
  set bga := OutcV.bga head.draws
  set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
  have hDet := hSOk.hOutDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.source
    hrReady.keyed hrReady.pairsAgrees hrReady.pairsCount hrReady.censusLen hrReady.censusInv
  dsimp only at hDet
  rcases hDet with ⟨_, _, hCursorDet, _⟩
  obtain ⟨i, hi, cur, hcur, hag', _, _, _, hcs', hsc', _, hadvErr⟩ :=
    proveLoop_first_error P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 hrReady.pairsAgrees hrReady.censusLen hrReady.censusInv
      (by simp [cur0, OwnedSchedule.slotStart]) hloopErr
  simp only [Nat.zero_add] at hadvErr hcs' hsc'
  have hCurSlot : outSlotCur P s t0 i = some cur := by
    unfold outSlotCur; simp only [htrace, Bind.bind, Option.bind, hrReady.prepared]; exact hcur
  obtain ⟨hRt, hSelDet, hClmDet⟩ := hCursorDet i hi cur hcur
  have hChecks := out_loopErr_checks P s st i hi cur
    (by simpa [cur0, OwnedSchedule.slotStart] using hcs')
    (by simpa [cur0, OwnedSchedule.slotStart] using hsc')
  cases hsel : jOutcSel i with
  | none =>
    exact out_loopErr_none_cover P t0 s st htrace i hi cur hCurSlot hsel
      (fun df hdf => by have h := hChecks df hdf; rw [hsel] at h; exact h) hadvErr
  | some lane =>
    have hChecks' := hChecks
    dsimp only [vo, head, bga] at hChecks'
    exact out_loopErr_some_cover P t0 s st htrace i hi cur lane hCurSlot hag' hsel
      hRt hSelDet hClmDet (fun df hdf => by have h := hChecks' df hdf; rw [hsel] at h; exact h) hadvErr

private theorem out_ownedOk_cover (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st)
    (htrace : traceStateAt P s t0 .outC = some st)
    (hSOk : HonestSampleDetOk P t0 s)
    (slots : List SlotProof) (r1 : OwnedSchedule.SlotCursor)
    (hOwnedOk : OwnedSchedule.ownedOutcSlots P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outSlot s)
        st.owner.sourceSeal.prepared st.owner.pairs st.joint.census st.transcript = .ok (slots, r1))
    (hSlotsErr :
      (∃ e, jOutcSlots P.H (outInstanceV P)
          ((jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceV P).frame P.H st.transcript) = .error e) ∨
      ∃ native,
        jOutcSlots P.H (outInstanceV P)
          ((jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript).slotCore slots)
          ((outInstanceV P).frame P.H st.transcript) = .ok native ∧
        ((∃ e, OwnedEndpoints.readSlots r1 native.2 = .error e) ∨
         ∃ r1', OwnedEndpoints.readSlots r1 native.2 = .ok r1' ∧
           ((OpenMAHRefuses ((cfgAlgs P).outOpen s) ((outInstanceV P).checkOpening P.H)
              ((outInstanceV P).maskVerify P.H) ((outInstanceV P).pcsVerify P.H)
              (jOutcSlotHead P.H (outInstanceV P) ((cfgAlgs P).outRoots s) st.transcript)
              (outInstanceV P).lay.nFunctionals true (outInstanceV P).lay.logupSumClaim r1') ∨
            r1'.acc.claims.inp.isEmpty = false))) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
        have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
        have hkeySt : st.transcript.key = t0.key := hrReady.keyed
        have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
        have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
        have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
        have hInv : CensusInv st.joint.census := hrReady.censusInv
        have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
        set vo := outInstanceV P
        set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
        set bga := OutcV.bga head.draws
        set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
        have hDet := hSOk.hOutDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.source
          hkeySt hAg hExp hLen hInv
        dsimp only at hDet
        rcases hDet with ⟨hdDeg, hLoopArith, hCursorDet, hPostDet⟩
        have hbadFalse : outcAlphaBad head.draws = false := by
          unfold OwnedSchedule.ownedOutcSlots at hOwnedOk; dsimp only at hOwnedOk
          cases hba : outcAlphaBad head.draws
          · rfl
          · rw [hba] at hOwnedOk; simp only [↓reduceIte] at hOwnedOk; cases hOwnedOk
        have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
          unfold OwnedSchedule.ownedOutcSlots at hOwnedOk; dsimp only at hOwnedOk
          rw [hbadFalse] at hOwnedOk
          simp only [Bool.false_eq_true, ↓reduceIte, hSrcEq] at hOwnedOk
          exact hOwnedOk
        have hcur1 : proveSlotCursor P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 (OwnedSchedule.slotStart head st.owner.pairs st.joint.census) = some r1 :=
          proveSlotCursor_complete_eq P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
            s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 r1 slots hloopOk
        obtain ⟨hfsLen, hmTrue, hclA, hclH, haLen, hhLen, hInpNil, hOutNil,
            ⟨gA, haudA, hgrpA, hglA, hsumA⟩, ⟨gH, haudH, hgrpH, hglH, hsumH⟩, _⟩ := hPostDet slots r1 hloopOk
        have hjOutOk : jOutcSlots P.H vo (head.slotCore slots) (vo.frame P.H st.transcript) =
            .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr) := by
          have hrb := OwnedSchedule.proveLoop_readback P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
            ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
            (fun i hi => hdDeg i (by rw [outV_bp_slotsLen P] at hi; exact hi)) 8 0 cur0 slots r1
            (by rw [outV_bp_slotsLen P]) hLoopArith hloopOk
          dsimp only [cur0, OwnedSchedule.slotStart] at hrb
          change (match jStSlotsLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
              bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] head.beforeSlots with
            | .ok out => Except.ok (head.draws, out)
            | .error e => Except.error e) = .ok (head.draws, r1.recs, r1.acc, r1.emitted, r1.tr)
          rw [hrb]
        have hReadOk : OwnedEndpoints.readSlots r1 (r1.recs, r1.acc, r1.emitted, r1.tr) = .ok r1 := by
          simp [OwnedEndpoints.readSlots]
        rcases hSlotsErr with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
        · rw [hjOutOk] at hjErr; cases hjErr
        · rw [hjOutOk] at hjEq
          have hnEq := Except.ok.inj hjEq
          rw [← hnEq] at hNatRest
          rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨r1', hRdEq, hrefMAH | hBadInp⟩
          · rw [hReadOk] at hRdErr; cases hRdErr
          · rw [hReadOk] at hRdEq
            have hr1Eq := Except.ok.inj hRdEq
            rw [← hr1Eq] at hrefMAH
            exact out_openM_A_H_cover P t0 s hSOk st htrace hSrcEq r1 hcur1 hfsLen hmTrue hclA hclH haLen hhLen hOutNil
              gA gH haudA hgrpA hglA hsumA haudH hgrpH hglH hsumH hrefMAH
          · rw [hReadOk] at hRdEq
            have hr1Eq := Except.ok.inj hRdEq
            rw [← hr1Eq] at hBadInp
            rw [hInpNil] at hBadInp; cases hBadInp

private theorem out_outOk_extract (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) (hSOk : HonestSampleDetOk P t0 s)
    (seg : StageSeg) (pairs : LivePairs) (claims : Census) (ending : Tr)
    (hOutOk : OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
        ((cfgAlgs P).outSlot s) st = .ok (seg, pairs, claims, ending)) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN
        (outInstanceV P).blk) seg = .ok () ∧
      ∃ proof afterTower bytes,
        InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s
            st.owner.sourceSeal.source (List.map WideExec.projectSite claims) ending =
          some (proof, afterTower) ∧
        OutWire.encodeInstalledJOut (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN
            (outInstanceV P).blk) OutWire.shield3bOutJointGeo
            (RetainedFrontier.packOut P.H P.stageTag
              (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk))
            seg proof st.binding (posTag P.H st.transcript) (posTag P.H afterTower) = .ok bytes := by
      have hrReady : StateReady s.prepared s.unusedJoint t0 .outC st := hr
      have hkeySt : st.transcript.key = t0.key := hrReady.keyed
      have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
      have hExp : st.owner.pairs.next = expectedPairs .outC := hrReady.pairsCount
      have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
      have hInv : CensusInv st.joint.census := hrReady.censusInv
      have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
      set vo := outInstanceV P
      set head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) st.transcript
      set bga := OutcV.bga head.draws
      set cur0 := OwnedSchedule.slotStart head st.owner.pairs st.joint.census
      have hDet := hSOk.hOutDet st.transcript st.owner.pairs st.joint.census st.binding st.owner.sourceSeal.source
        hkeySt hAg hExp hLen hInv
      dsimp only at hDet
      rcases hDet with ⟨_, _, _, hPostDet⟩
      obtain ⟨slots, r1, _, r1', opened, hOw, _, _, _, _, hr1c, hSegEq, _, hCl, hEndEq⟩ :=
        outc_ok_inv P.H vo ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st
          seg pairs claims ending hOutOk
      have hloopOk : OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel
          ((cfgAlgs P).outSlot s) s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, r1) := by
        unfold OwnedSchedule.ownedOutcSlots at hOw; dsimp only at hOw
        cases hba : outcAlphaBad head.draws
        · rw [hba] at hOw
          rw [ite_eq_right (by simp), hSrcEq, show vo.lay.ns = 8 from rfl] at hOw
          exact hOw
        · rw [hba] at hOw; rw [ite_eq_left (by simp)] at hOw; cases hOw
      have hPost := (hPostDet slots r1 hloopOk).2.2.2.2.2.2.2.2.2.2
      obtain ⟨hVal, hAtt⟩ := hPost opened.maskProof opened.aProof opened.hProof opened.afterH
      have hClEq : claims = r1.census := by rw [hCl, hr1c]
      obtain ⟨proof, afterTower, bytes, hAttOk, hEncOk⟩ := hAtt (List.map WideExec.projectSite r1.census) rfl
      rw [hSegEq, hEndEq]
      exact ⟨hVal, proof, afterTower, bytes, by rw [hClEq]; exact hAttOk, hEncOk⟩

theorem outc_cover_of_detOk (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : RunReady P s t0 .outC st) (htr : TraceReachable P s t0 .outC st)
    (_hPOk : ShieldInstanceOk P) (hSOk : HonestSampleDetOk P t0 s)
    (hstep : (NativeWiring.shieldPlan P).step .outC s st = .error ()) :
    ∃ kind idx, extractorFires P (outCSiteExtractor P t0 kind idx) s := by
  have htrace : traceStateAt P s t0 .outC = some st := traceStateAt_of_traceReachable (by simp) htr
  change Except.mapError (fun _ => ()) (Except.map (fun out => (out.state, out.frame))
      (Bookends.emitJOut P.H P.stageTag (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
        OutWire.shield3bOutJointGeo WideExec.projectWide
        (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s)
        (OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
          ((cfgAlgs P).outSlot s)) st)) = .error () at hstep
  cases hemit : Bookends.emitJOut P.H P.stageTag
      (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s)
      (OwnedEndpoints.outc P.H (outInstanceV P) ((cfgAlgs P).outRoots s) ((cfgAlgs P).outOpen s)
        ((cfgAlgs P).outSlot s)) st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hr.prepared
    rcases emitJOut_refuses_of_ready P.H P.stageTag
        (OutWire.jOutStageGeom (outInstanceV P).pub (outInstanceV P).geo.bLogN (outInstanceV P).blk)
        (InstalledProducer.attachVerified (cfgAlgs P) P.H P.towerTags P.jointKey 21 s) _
        s.prepared s.unusedJoint t0 st hr (out_localInv P t0 s st hr hSOk) eEmit hemit with
        ⟨e1, hOutErr⟩ | ⟨seg, pairs, claims, ending, hOutOk, hWireRest⟩
    · rcases InstalledCover28.ownedEndpoints_outc_refuses P.H (outInstanceV P) ((cfgAlgs P).outRoots s)
          ((cfgAlgs P).outOpen s) ((cfgAlgs P).outSlot s) st e1 hOutErr with
          hbad | hloopErr | ⟨slots, r1, hOwnedOk, hSlotsErr⟩
      · exact out_alphaBad_cover P t0 s st htrace hbad
      · have hns : (outInstanceV P).lay.ns = 8 := rfl
        rw [hSrcEq, hns] at hloopErr
        exact out_loopErr_cover P t0 s st hr htrace hSOk hloopErr
      · exact out_ownedOk_cover P t0 s st hr htrace hSOk slots r1 hOwnedOk hSlotsErr
    · obtain ⟨hVal, proof, afterTower, bytes, hAttOk, hEncOk⟩ :=
        out_outOk_extract P t0 s st hr hSOk seg pairs claims ending hOutOk
      rcases hWireRest with ⟨e2, hValErr⟩ | hAttNone | ⟨proof', afterTower', hAttOk', hEncErr⟩
      · rw [hVal] at hValErr; cases hValErr
      · rw [hAttOk] at hAttNone; cases hAttNone
      · rw [hAttOk] at hAttOk'
        have hpa := Option.some.inj hAttOk'
        have hp' := congrArg Prod.fst hpa
        have ha' := congrArg Prod.snd hpa
        subst hp'; subst ha'
        rw [hEncOk] at hEncErr; cases hEncErr

end EndpointLiftOut

/-! ## Discriminating non-vacuity witness (`STRONG`) -/

private def outCFixtureInstance : NativeWiring.ShieldInstance where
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

private def outCFixtureTr : Tr := ⟨zeroDig, 0, some zeroDig⟩

/-- Discriminating non-vacuity specification referencing `outCSiteExtractor` and `outCSiteExtractor_bound_le`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false ∧
    (outCSiteExtractor outCFixtureInstance outCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK ≤
      kPer gP (2 ^ 17) (2 ^ 20) ⟨2, by decide⟩
  honestAccepts b :=
    (b = false → (outCSiteExtractor outCFixtureInstance outCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK ≠ 0) ∧
      (outCSiteExtractor outCFixtureInstance outCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩).boundK = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨false,
    ⟨rfl, outCSiteExtractor_bound_le outCFixtureInstance outCFixtureTr ⟨2, by decide⟩ ⟨0, by decide⟩⟩,
    ⟨fun _ => by decide, rfl⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28OutC
