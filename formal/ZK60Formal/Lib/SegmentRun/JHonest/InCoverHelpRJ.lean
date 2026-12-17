/-
Order b2 (b) of the J8 lane record (FINDING 12 ruling (a)), part 1: **the IN-C cover helpers at any leaf rule.**

Twins of the private IN-C cover helpers of `InstalledCover28InC` (`inV_*`, `in_headCh_len15`, `inCSiteExtractor_5`,
`inCheckATr_of_ok`, `inCheckHTr_of_ok`, `in_checkA_refuses_sites`, `in_checkH_refuses_sites`, `in_tokenOpen_eq`,
`in_alphaBad_cover`, `inCSiteExtractor_3_eq`; suffix `R`), stated at the
corrected plan's canonical state `TraceStateRJ.traceStateAtRC lr`, its algorithms `cfgAlgsRC lr`, its IN-C verifier
record `inInstanceVR lr` and the twin extractors of `InSitesRJ`. The leaf rule enters only through the record's three
opening-check fields and the token opener (`tokenFromR lr`); every other field is v1's, so the proofs are the
originals' (`inV_eq_shdViR`: the record is `shdP_incVR lr`, whose stage parameters are `shdVi`'s). Not here: the
slot-level helpers `in_loopErr_checks` / `in_loopErr_none_cover`. The stage block parameters `IncV.bp` carry the
record's verify fields, so `atLog ((inInstanceVR lr P).bp _) _` is NOT `shdVi`'s (a cross-record `rfl` is false, and a
cross-record defeq check sent the kernel into deep recursion at about 20 GiB); those twins go through field lemmas. The kind-0 / kind-1
sites read the stage record's own `checkOpening` challenge checks (a code check), never an honest opening's acceptance.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the twin record's IN-C layout has `logN = 12`
and `aRows = aProx + 2`; failure control: `aRows ≠ aProx` (the two proximity rows are real).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InSitesRJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCoverHelpRJ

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule shdP_incVR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (pcsFromR tokenFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.InSitesRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private inEnteredState from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

variable (lr : LeafRule)

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem inV_logNR (P : NativeWiring.ShieldInstance) : (inInstanceVR lr P).lay.logN = 12 := rfl

theorem inV_aRows_eqR (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).lay.aRows = (inInstanceVR lr P).lay.aProx + 2 := rfl

theorem inV_hRows_eqR (P : NativeWiring.ShieldInstance) :
    (inInstanceVR lr P).lay.hRows = (inInstanceVR lr P).lay.hProx + 2 := rfl

theorem inV_eq_shdViR (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    inInstanceVR lr P =
      shdP_incVR lr P.stageTag P.statement P.embeddingDigest (embFoldL P.statement.inp) P.inRow := by
  unfold inInstanceVR cfgAlgsRC algorithmsR shieldConfigR
  dsimp only; rw [hEmb]

theorem inV_bp_slotsLenR (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (ch : List Fp2) :
    ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch)).geom.slots.length = 4 := by
  rw [inV_eq_shdViR lr P hEmb]; rfl

theorem inV_bp_draws_eqR (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (ch : List Fp2) (i : ℕ) :
    (StageV.atLog ((inInstanceVR lr P).bp (incCtx (inInstanceVR lr P).pub ch))
      (incElog (inInstanceVR lr P).pub (inInstanceVR lr P).geo.bLogN i)).draws i =
    StageV.incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) i := by
  rw [inV_eq_shdViR lr P hEmb]; rfl

theorem in_headCh_len15R (P : NativeWiring.ShieldInstance) (r : EndpointSlotRoots) (tr : Tr) :
    (jIncSlotHead P.H (inInstanceVR lr P) r tr).draws.length = 15 := by
  unfold jIncSlotHead StageV.IncV.headCh; dsimp only; rw [chalVec_length]
  exact (shdP_incPub_logs _ _ _).2.2.2.2

theorem inV_pub_eqR (P : NativeWiring.ShieldInstance)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) :
    (inInstanceVR lr P).pub = shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp) := by
  rw [inV_eq_shdViR lr P hEmb]; rfl

theorem inCSiteExtractor_5R (P : NativeWiring.ShieldInstance) (t0 : Tr) (idx : Fin 13) :
    inCSiteExtractorR lr P t0 ⟨5, by decide⟩ ⟨idx.val, by simp [cursorSiteCounts]⟩ =
      { PreCtx := Fin (2 + idx.val) → Fp2
        trOf := fun s => (traceStateAtRC lr P s t0 .inC).map fun st => drawTrAt P.H (inHeadBaseTrR lr P s st) (2 + idx.val)
        prevOf := fun s => (traceStateAtRC lr P s t0 .inC).map fun st =>
          let base := inHeadBaseTrR lr P s st
          let draws := (Tr.challengeFp2Vec P.H base 15).1
          fun j : Fin (2 + idx.val) => draws.getD j.val Fp2.zero
        bad := incAlphaBadAt P idx.val
        boundK := 2 ^ 17
        card_le := incAlphaBadAt_card P idx.val } := rfl

theorem inCheckATr_of_okR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (mProof : Block.MaskOpening) (afterM : Tr)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hinSlot : inSlotCurR lr P s t0 4 = some cur1)
    (hmOp : ((cfgAlgsRC lr P).inOpen s).m
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) cur1.tr = .ok mProof)
    (hmVer : (inInstanceVR lr P).maskVerify P.H
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).m
        (cur1.acc.fs ++ cur1.acc.hostFs) mProof cur1.tr = .ok afterM) :
    inCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceVR lr P).lay.aProx) := by
  unfold inCheckATrR
  simp only [htrace, hinSlot, Bind.bind, Option.bind]
  dsimp only [inEnteredState] at hmOp hmVer ⊢
  rw [hmOp]; dsimp only; rw [hmVer]

theorem inCheckHTr_of_okR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (t0 : Tr) (st : WireRun.RunState ProverTower.Committed) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (aProof : Block.OpeningZk) (afterA : Tr)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hinSlot : inSlotCurR lr P s t0 4 = some cur1)
    (hinCheckA : inCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceVR lr P).lay.aProx))
    (haOp : ((cfgAlgsRC lr P).inOpen s).a
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).a
        cur1.acc.claims.a afterM = .ok aProof)
    (haVer : (inInstanceVR lr P).pcsVerify P.H .a
        (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).a
        cur1.acc.claims.a aProof afterM = .ok afterA) :
    inCheckHTrR lr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]).length, (inInstanceVR lr P).lay.hProx) := by
  unfold inCheckHTrR
  simp only [htrace, hinSlot, hinCheckA, Bind.bind, Option.bind]
  dsimp only [inEnteredState] at haOp haVer ⊢
  rw [haOp]; dsimp only; rw [haVer]

theorem in_checkA_refuses_sitesR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterM : Tr) (gA : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (haLen : cur1.acc.claims.a.length ≤ 16384)
    (haudA : auditClaims cur1.acc.claims.a (2 ^ 12) (inInstanceVR lr P).lay.aRows (inInstanceVR lr P).lay.aSiteRows none (inInstanceVR lr P).lay.aProx = .ok ())
    (hgrpA : openingGroupsAt cur1.acc.claims.a (inInstanceVR lr P).lay.logN = .ok gA)
    (hglA : gA.length = incAGroups)
    (hsumA : (gA.map Prod.snd).sum = cur1.acc.claims.a.length)
    (hinCheckA : inCheckATrR lr P s t0 = some (afterM, cur1.acc.claims.a.length, (inInstanceVR lr P).lay.aProx))
    (hchkA : (inInstanceVR lr P).checkOpening P.H .a cur1.acc.claims.a afterM = .error e) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  change checkOpeningExec P.H
      { rows := (inInstanceVR lr P).lay.aRows, siteRows := (inInstanceVR lr P).lay.aSiteRows, sumRows := none,
        prox := (inInstanceVR lr P).lay.aProx, groups := incAGroups }
      (inInstanceVR lr P).lay.logN cur1.acc.claims.a afterM = .error e at hchkA
  unfold checkOpeningExec at hchkA
  rw [inV_logNR] at hchkA hgrpA
  simp only [haudA, hgrpA, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglA)] at hchkA
  have hrowA : (inInstanceVR lr P).lay.aProx + 1 < (inInstanceVR lr P).lay.aRows := by
    rw [inV_aRows_eqR]; omega
  rcases openingChallenges_to_sites P.H (gA.map Prod.snd) (inInstanceVR lr P).lay.aRows (inInstanceVR lr P).lay.aProx afterM e hrowA hchkA with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumA] at hj
    have hjB : j < 16384 := lt_of_lt_of_le hj haLen
    refine ⟨⟨1, by decide⟩, ⟨j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM j)
    · dsimp only [inCSiteExtractorR, unitZeroExtractor, incOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_left hjB, hinCheckA]; dsimp only; rw [ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumA] at hz
    refine ⟨⟨1, by decide⟩, ⟨16384, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterM (cur1.acc.claims.a.length + (inInstanceVR lr P).lay.aProx))
    · dsimp only [inCSiteExtractorR, unitZeroExtractor, incOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (16384 < 16384)), ite_eq_left rfl, hinCheckA]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumA] at hne hline
    rw [drawAt_eq_squeeze] at hline
    refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    refine ⟨drawTrAt P.H afterM (cur1.acc.claims.a.length + (inInstanceVR lr P).lay.aProx + 1),
      HonestOpen.drawAt P.H afterM (cur1.acc.claims.a.length + (inInstanceVR lr P).lay.aProx), ?_, ?_, hline⟩
    · change (lineBadExtractor fun s => (inCheckATrR lr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).trOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckA]; rfl
    · change (lineBadExtractor fun s => (inCheckATrR lr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).prevOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckA]; rfl

theorem in_checkH_refuses_sitesR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (cur1 : OwnedSchedule.SlotCursor)
    (afterA : Tr) (gH : List ((List Fp2 × ℕ × ℕ) × ℕ)) (e : String)
    (hhLen : (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]).length ≤ 16384)
    (haudH : auditClaims (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]) (2 ^ 12) (inInstanceVR lr P).lay.hRows
      (inInstanceVR lr P).lay.hSiteRows (some (inInstanceVR lr P).lay.hURows) (inInstanceVR lr P).lay.hProx = .ok ())
    (hgrpH : openingGroupsAt (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]) (inInstanceVR lr P).lay.logN = .ok gH)
    (hglH : gH.length = incHGroups)
    (hsumH : (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]).length)
    (hinCheckH : inCheckHTrR lr P s t0 =
      some (afterA, (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]).length, (inInstanceVR lr P).lay.hProx))
    (hchkH : (inInstanceVR lr P).checkOpening P.H .h
        (cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]) afterA = .error e) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set hs := cur1.acc.claims.h ++ [(inInstanceVR lr P).lay.logupSumClaim]
  change checkOpeningExec P.H
      { rows := (inInstanceVR lr P).lay.hRows, siteRows := (inInstanceVR lr P).lay.hSiteRows, sumRows := some (inInstanceVR lr P).lay.hURows,
        prox := (inInstanceVR lr P).lay.hProx, groups := incHGroups }
      (inInstanceVR lr P).lay.logN hs afterA = .error e at hchkH
  unfold checkOpeningExec at hchkH
  rw [inV_logNR] at hchkH hgrpH
  simp only [haudH, hgrpH, Bind.bind, Except.bind, ite_eq_right (not_not.mpr hglH)] at hchkH
  have hrowH : (inInstanceVR lr P).lay.hProx + 1 < (inInstanceVR lr P).lay.hRows := by
    rw [inV_hRows_eqR]; omega
  rcases openingChallenges_to_sites P.H (gH.map Prod.snd) (inInstanceVR lr P).lay.hRows (inInstanceVR lr P).lay.hProx afterA e hrowH hchkH with
      ⟨j, hj, hjz⟩ | hz | ⟨hne, hline⟩
  · rw [hsumH] at hj
    have hjB : 16385 + j < 32769 := by omega
    refine ⟨⟨1, by decide⟩, ⟨16385 + j, Nat.lt_of_lt_of_le hjB (by decide)⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA j)
    · dsimp only [inCSiteExtractorR, unitZeroExtractor, incOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (16385 + j < 16384)),
        ite_eq_right (by omega : ¬ (16385 + j = 16384)),
        ite_eq_left hjB, hinCheckH]
      dsimp only
      have hsub : 16385 + j - 16385 = j := by omega
      rw [hsub, ite_eq_left hj]
    · rw [drawAt_eq_squeeze] at hjz; exact hjz
  · rw [hsumH] at hz
    refine ⟨⟨1, by decide⟩, ⟨32769, by decide⟩, ?_⟩
    apply extractorFires_unitZero P _ s (drawTrAt P.H afterA (hs.length + (inInstanceVR lr P).lay.hProx))
    · dsimp only [inCSiteExtractorR, unitZeroExtractor, incOpenZeroTrR, Fin.val_mk]
      rw [ite_eq_right (by omega : ¬ (32769 < 16384)),
        ite_eq_right (by omega : ¬ (32769 = 16384)),
        ite_eq_right (by omega : ¬ (32769 < 32769)),
        ite_eq_left rfl, hinCheckH]
    · rw [drawAt_eq_squeeze] at hz; exact hz
  · rw [hsumH] at hne hline
    rw [drawAt_eq_squeeze] at hline
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    refine ⟨drawTrAt P.H afterA (hs.length + (inInstanceVR lr P).lay.hProx + 1),
      HonestOpen.drawAt P.H afterA (hs.length + (inInstanceVR lr P).lay.hProx), ?_, ?_, hline⟩
    · change (lineBadExtractor fun s => (inCheckHTrR lr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).trOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckH]; rfl
    · change (lineBadExtractor fun s => (inCheckHTrR lr P s t0).map fun p =>
          (drawTrAt P.H p.1 (p.2.1 + p.2.2 + 1), HonestOpen.drawAt P.H p.1 (p.2.1 + p.2.2))).prevOf s = _
      dsimp only [lineBadExtractor]; rw [hinCheckH]; rfl

theorem in_tokenOpen_eqR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (root : Dig) (cl : List Block.ZClaim) (tr : Tr) :
    (cfgAlgsRC lr P).tokenOpen s root cl tr =
      pcsFromR lr P.H P.stageTag ⟨8, 11, 256⟩ s.token root cl tr := by
  unfold cfgAlgsRC algorithmsR shieldConfigR tokenFromR; rfl


theorem in_alphaBad_coverR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (htrace : traceStateAtRC lr P s t0 .inC = some st)
    (hPOk : ShieldInstanceOk P)
    (hbad : incAlphaBad (incCtx (inInstanceVR lr P).pub
      (jIncSlotHead P.H (inInstanceVR lr P) ((cfgAlgsRC lr P).inRoots s) (inEnteredState P st).transcript).draws) = true) :
    ∃ kind idx, extractorFires P (inCSiteExtractorR lr P t0 kind idx) s := by
  set vi := inInstanceVR lr P
  set entered := inEnteredState P st
  set head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
  have hchLen : head.draws.length = 15 := in_headCh_len15R lr P ((cfgAlgsRC lr P).inRoots s) entered.transcript
  have hchCan : ∀ a ∈ head.draws, a.Canon := by
    unfold head jIncSlotHead StageV.IncV.headCh; dsimp only; exact chalVec_canon _ _ _
  have hbad' : incAlphaBad (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) head.draws) = true := by
    rw [← inV_pub_eqR lr P hPOk.hEmbFold]; exact hbad
  obtain ⟨idx, hidx⟩ := incAlphaBad_eq_true_iff P.statement hPOk.hIn hPOk.hV P.embeddingDigest head.draws hchLen hchCan hbad'
  have hcnt5 : cursorSiteCounts .inC ⟨5, by decide⟩ = 13 := rfl
  refine ⟨⟨5, by decide⟩, ⟨idx.val, by omega⟩, ?_⟩
  rw [inCSiteExtractor_5R]
  refine ⟨drawTrAt P.H (inHeadBaseTrR lr P s st) (2 + idx.val),
    fun j => (Tr.challengeFp2Vec P.H (inHeadBaseTrR lr P s st) 15).1.getD j.val Fp2.zero, ?_, ?_, ?_⟩
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only; simp only [htrace, Option.map_some]
  · dsimp only [incAlphaBadAt]
    rw [dite_eq_left hPOk.hV, dite_eq_left idx.isLt]
    have hheq : head.draws = (Tr.challengeFp2Vec P.H (inHeadBaseTrR lr P s st) 15).1 := by
      unfold head jIncSlotHead StageV.IncV.headCh; dsimp only
      have h15' : incHeadDraws vi.pub = 15 := by
        rw [inV_pub_eqR lr P hPOk.hEmbFold]; exact (shdP_incPub_logs _ _ _).2.2.2.2
      rw [h15']; rfl
    have h15 : 2 + idx.val < 15 := by omega
    have hd := challengeFp2Vec_getD_eq_squeeze P.H 15 (2 + idx.val) (inHeadBaseTrR lr P s st) h15
    rw [← hheq] at hd
    rw [← hd]
    convert hidx using 2
    apply List.map_congr_left
    intro j _
    rw [hheq]

theorem inCSiteExtractor_3_eqR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (i j : ℕ) (hi : i < 4) (hlt : i * 36 + j < cursorSiteCounts .inC ⟨3, by decide⟩)
    (hdiv : (i * 36 + j) / 36 = i) (hmod : (i * 36 + j) % 36 = j) :
    inCSiteExtractorR lr P t0 ⟨3, by decide⟩ ⟨i * 36 + j, hlt⟩ =
      (unitDegExtractor fun s => do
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
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)) := by
  have aux : ∀ i' j' : ℕ, i' = i → j' = j →
      (unitDegExtractor fun s =>
        if hi' : i' < 4 then do
          let st ← traceStateAtRC lr P s t0 .inC
          let vi := inInstanceVR lr P
          let entered := inEnteredState P st
          let head := jIncSlotHead P.H vi ((cfgAlgsRC lr P).inRoots s) entered.transcript
          let cur ← inSlotCurR lr P s t0 i'
          let bp := vi.bp (incCtx vi.pub head.draws)
          let Q := StageV.atLog bp (incElog vi.pub vi.geo.bLogN i')
          let dr := (cur.tr.challengeFp2Vec P.H (Q.draws i')).1
          let hist := histOf Fp2.zero Fp2.zero Fp2.zero cur.recs
          match Q.define i' hist dr with
          | .error _ => none
          | .ok df =>
            let ab := s.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
            let sd := match jIncSel i' with
              | none => (cfgAlgsRC lr P).inSlot s head.draws i' Fp2.zero
              | some lane => OwnedSlot.ownSlotData Q ((cfgAlgsRC lr P).inSlot s head.draws i') lane
                  (OwnedSlot.sourcePlane s.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
            let sp := slotSP P.H Q sd i' hist cur.acc cur.tr df
            scChalTrAt P.H sp.rounds (slotT4 P.H Q i' cur.tr sp.scalar) ((slotShape Q i').1 + j')
        else none) =
      (unitDegExtractor fun s => do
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
          scChalTrAt P.H sp.rounds (slotT4 P.H Q i cur.tr sp.scalar) ((slotShape Q i).1 + j)) := by
    rintro i' j' rfl rfl
    dsimp only [inInstanceVR]
    congr 1; funext s; rw [dite_eq_left hi]
  exact aux ((i * 36 + j) / 36) ((i * 36 + j) % 36) hdiv hmod

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a pair of row counts; premise: it is the twin IN-C record's `(aRows, aProx)` shape `(n + 2, n)`
at some `n`; conclusion: at every rule and instance the twin record's layout has `logN = 12` and `aRows = aProx + 2`,
and (failure control) `aRows ≠ aProx`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.1 = p.2 + 2
  honestAccepts p := p.1 ≠ p.2 ∧ ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
    (inInstanceVR lr P).lay.logN = 12 ∧ (inInstanceVR lr P).lay.aRows = (inInstanceVR lr P).lay.aProx + 2 ∧
      (inInstanceVR lr P).lay.aRows ≠ (inInstanceVR lr P).lay.aProx

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(2, 0), rfl, by decide, fun lr P => ⟨inV_logNR lr P, inV_aRows_eqR lr P, by rw [inV_aRows_eqR lr P]; omega⟩⟩

end ZK60.Lib.SegmentRun.JHonest.InCoverHelpRJ
