/-
Copy of the `R` file against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 9 of the J8 lane record, ruling (a): an opening-group count other than the schedule's is allowed when two designated keys collide (`CollFireJ.KeyColl`); the collision is a charged kind-1 site of `CollFireJ.siteExtractorC`).

Copy of `InCoverG1` against `HonestDetOkGC.HonestSampleDetOkG3` (FINDING 8 of the J8 lane record, option (a): the IN-C route clause is required only where the slot's `define` accepts; a `define` refusal is the charged kind-4 site). Proofs unchanged except the IN-C route branch (`InCoverBR.in_loopErr_some_coverB2`).

Data-only IN-C cover lemmas (copies of `InCoverB1`), restated against `HonestDetOkGC.HonestSampleDetOkG3`.

Copies of `InstalledCover28InC.in_openM_A_H_cover`, `in_openM_A_H_afterH` and `in_afterH_cover` (suffix `B`), which read
only data fields of the honest-sample predicate (mask and table honesty, row counts, the token root); the field names
are unchanged, so the proofs are the originals'. Their non-vacuity is the original cover's
(`InstalledCover28InC.nonVacuity`); this module's fixture records the data projection they read.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC
import ZK60Formal.Lib.SegmentRun.JHonest.HonestDetOkGC

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.InCoverG1C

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

open ZK60.Lib.SegmentRun.JHonest.InstalledCover28InC (inCSiteExtractor)
open ZK60.Lib.SegmentRun.JHonest.HonestDetOkGC (HonestSampleDetOkG3)
open private inEnteredState inHeadBaseTr inSlotStart inSlotCur inCheckATr inCheckHTr inCheckEpTr incOpenZeroTr inV_logN inV_aRows_eq inV_hRows_eq inV_eq_shdVi inV_bp_slotsLen inV_bp_draws_eq inV_atLog_eq shdVi_atLog_define shdVi_atLog_draws shdVi_atLog_shape in_headCh_len15 inV_pub_eq inCSiteExtractor_5 inCheckATr_of_ok inCheckHTr_of_ok in_checkA_refuses_sites in_checkH_refuses_sites in_tokenOpen_eq except_bind_ok_left inc_ok_inv in_alphaBad_cover in_loopErr_checks inCSiteExtractor_3_eq in_loopErr_none_cover jIncSlots_of_proveLoop from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28InC

private noncomputable instance instFintypeFp : Fintype Fp :=
  Fintype.ofEquiv UInt64 ⟨Fp.mk, Fp.v, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private noncomputable instance instFintypeFp2 : Fintype Fp2 :=
  Fintype.ofEquiv (Fp × Fp) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.c0, a.c1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

theorem in_openM_A_H_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOkG3 P t0 s)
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


theorem in_openM_A_H_afterHG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOkG3 P t0 s)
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

theorem in_afterH_coverG (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (s : NativeWiring.NativeSample) (hSOk : HonestSampleDetOkG3 P t0 s)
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


/-! ## Non-vacuity -/

/-- Non-vacuity: the module's statement, plus the IN-C slot schedule `(m, k, d)` as the concrete fixture
(every scheduled slot has degree `≥ 1`); failure control: past the schedule the degree is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L =
    [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
  honestAccepts L := (∀ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample),
      HonestSampleDetOkG3 P t0 s → P.tokenRoot = HonestOpen.rootOf P.H P.stageTag 11 s.token) ∧
    (∀ i < L.length, 1 ≤ (L.getD i (0, 0, 0)).2.2) ∧ ¬ 1 ≤ (L.getD L.length (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  refine ⟨(fun _ _ _ h => h.hTokenRoot), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.InCoverG1C
