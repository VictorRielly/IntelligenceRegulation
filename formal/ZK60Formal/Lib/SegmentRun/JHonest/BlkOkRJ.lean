/-
Order b3 (c) and the prover part of (e) of the J8 lane record: **the corrected block prover's refusals at any leaf rule
fire a site of the rule-`lr` block family with the `α` site** (twins of `BlkCoverGKC.blk_proveLoopOk_contradictGK` and
the prover branch of `blk_cover_of_detOkGA`).

* `BlkFactsR lr P t0 s`: the block witness facts at rule `lr` (twin of the block fields of
  `HonestTowerFacts.TowerFactsJ` plus `hBlkMHonest`): tower coin shapes, the leaf-rule block sources' commitment, the
  claims fact `ClaimsRJ.BlkClaimsJR lr` (true and well formed on the committed union), honest mask tables. No field
  mentions a proof object, a verifier's acceptance or a prover's output.
* **`blk_prove_coverR`**: at the canonical block state of the corrected plan, a refusal of
  `ownedBlockProveRC lr P.H (shieldBad P)` fires a site of `BlkSitesRJ.blkSiteAR lr`:
  - the configuration guards never refuse (`BlkDecompRJ.blkR_rev2`, `blkR_preChecks`, `blkR_towerOk`);
  - the zero-denominator refusal fires the block `α` site (`BlkSitesRJ.tabBad_firesR`, premise
    `ShieldU1Run P.statement`);
  - off the `α` guard the `α` site fires (`blkAlpha_firesR`); on it, a slot-loop refusal is `BlkLoopRJ`'s cover;
  - after an accepted slot loop every step accepts: native replay, read-back, the leaf-rule mask opener
    (`InOpenRJ.maskFromR_fwd`), its path depth (`OpenerLawsRJ.bMaskR_laws`), the leaf-rule `M` field
    (`OpenRJ.maskFieldR_of_prove`, keyed by `KeyRJ.maskFieldR_key`), `openingInput` (the sample clause), the
    leaf-rule tower opener and `towerStepR lr` (`TowerOkR.towerOkJK_holdsR`, no premise), the boundary claims.
  No honest opening goes through `checkOpening`. The completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the block mask tables of every admissible sample are honest (the
`blkMHonest` field has a witness at every rule-free admissible sample); failure control: a refusing mask check is not
the leaf-rule field at the honest opening (`maskFieldR` accepts it, a constant refusal does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkDecompRJ
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.TowerOkR
import ZK60Formal.Lib.SegmentRun.JHonest.InOpenRJ
import ZK60Formal.Lib.SegmentRun.JHonest.KeyRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLawsRJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkOkRJ

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerCoinsOk blockGeoJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR bMaskR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC shieldBad)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.TowerOkR (cfgAlgsR blockSourceAR blockSourceHR towerOkJK_holdsR)
open ZK60.Lib.SegmentRun.JHonest.ClaimsRJ (BlkClaimsJR)
open ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ (BlkBodyQ blkSlotR_eq)
open ZK60.Lib.SegmentRun.JHonest.BlkSitesRJ
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ
open ZK60.Lib.SegmentRun.JHonest.BlkLoopRJ (blk_loopErr_coverR)
open ZK60.Lib.SegmentRun.JHonest.BlkDecompRJ
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private blk_jBga_mkCore blk_jHdr_mkCore from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Blk

variable (lr : LeafRule)

/-! ## 1. The block witness facts at rule `lr` -/

/-- **The block witness facts at rule `lr`** (the block fields of `TowerFactsJ` at the leaf-rule producer, and the
honest mask tables). -/
structure BlkFactsR (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  blkCoins : ∀ k : Fin blocks,
    TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ P)) (ZK60.J.Blk.jCfgV2 P.blockKey 21).later
      (s.middle k).tower
  blkCommit : ∀ (k : Fin blocks) (bga : Fp2 × Fp2 × Fp2),
    ∃ ca ch, blockSourceAR lr P s k = some ca ∧ blockSourceHR lr P s k bga = some ch
  blkClaims : BlkClaimsJR lr P t0 s
  blkMHonest : ∀ k : Fin blocks, MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23

/-! ## 2. The corrected block prover's refusals -/

/-- **A refusal of the corrected block prover fires a site of `blkSiteAR lr`.** -/
theorem blk_prove_coverR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (t0 : Tr) (k : Fin blocks)
    (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hrReady : StateReady s.prepared s.unusedJoint t0 (.block k) st)
    (htrace : traceStateAtRC lr P s t0 (.block k) = some st)
    (hDet : HonestBlkDetR lr P t0 s) (hF : BlkFactsR lr P t0 s) (e1 : String)
    (hblk : ownedBlockProveRC lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
      ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k
      { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
        binding := st.binding, root := st.root, joint := st.joint, owner := st.owner } = .error e1) :
    ∃ kind idx, extractorFires P (blkSiteAR lr P t0 k kind idx) s := by
  have hSrcEq : st.owner.sourceSeal.prepared = s.prepared := hrReady.prepared
  rcases ownedBlockRC_refuses lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
      ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k
      { cursor := st.cursor, transcript := jStageAbsC P.H P.blockDigest k.val st.transcript,
        binding := st.binding, root := st.root, joint := st.joint, owner := st.owner } e1 hblk with
      hPre | hbad | hloopErr | ⟨slots, state, hloopOk, hBlkRest⟩
  · rcases hPre with hrev | ⟨e0, hpreErr⟩ | htw
    · rw [blkR_rev2] at hrev; cases hrev
    · rw [blkR_preChecks] at hpreErr; cases hpreErr
    · rw [blkR_towerOk] at htw; cases htw
  · refine ⟨5, BlkAlphaSiteJ.alphaIdx k, ?_⟩
    rw [blkSiteAR_alpha]
    exact tabBad_firesR lr P hR t0 k s st htrace hbad
  · by_cases hgood : blkAlphaGoodAtR lr P s k st
    · rw [hSrcEq, blkR_slotsLen] at hloopErr
      obtain ⟨kind, idx, hf⟩ := blk_loopErr_coverR lr P t0 k s st hrReady htrace hDet hgood hloopErr
      exact ⟨kind, idx, firesAR_of_fires lr P t0 k kind idx s hf⟩
    · refine ⟨5, BlkAlphaSiteJ.alphaIdx k, ?_⟩
      rw [blkSiteAR_alpha]
      exact blkAlpha_firesR lr P t0 k s st htrace hgood
  · by_cases hgood : blkAlphaGoodAtR lr P s k st
    swap
    · refine ⟨5, BlkAlphaSiteJ.alphaIdx k, ?_⟩
      rw [blkSiteAR_alpha]
      exact blkAlpha_firesR lr P t0 k s st htrace hgood
    exfalso
    rw [hSrcEq, blkR_slotsLen] at hloopOk
    have hkeySt : st.transcript.key = t0.key := hrReady.keyed
    have hAg : st.owner.pairs.agrees s.prepared := hrReady.pairsAgrees
    have hExp : st.owner.pairs.next = expectedPairs (.block k) := hrReady.pairsCount
    have hLen : st.owner.pairs.next = st.joint.census.length := hrReady.censusLen
    have hInv : CensusInv st.joint.census := hrReady.censusInv
    have hB := hDet k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv hgood
    unfold BlkBodyQ at hB
    rw [← blkSlotR_eq] at hB
    rcases hB with ⟨hdDeg, hLoopArith, _, hPostDet⟩
    have hTw0 := (towerOkJK_holdsR lr P t0 s).blk k st.transcript st.owner.pairs st.joint.census
      hkeySt hAg hExp hLen hInv
    have hF0 := hF.blkClaims k st.transcript st.owner.pairs st.joint.census hkeySt hAg hExp hLen hInv
    dsimp only at hTw0 hF0
    set v := (cfgAlgsRC lr P).middle k
    set ro := (cfgAlgsRC lr P).blockRoots s k
    set skim := InstalledCover28.blockCore ro.a ro.a ro.m
    set trAbs := jStageAbsC P.H P.blockDigest k.val st.transcript
    set bga := (jBga P.H v skim trAbs).1
    set core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs,
        pairs := st.owner.pairs, census := st.joint.census }
    have hSlotsLen := blkR_slotsLen lr P k
    obtain ⟨hfsLen, hmTrue, hInpNil, hOutNil, ⟨src, va, vh, hOpenInp⟩⟩ := hPostDet slots state hloopOk
    obtain ⟨ca, ch, hca, hch⟩ := hF.blkCommit k bga
    obtain ⟨hTA, hTH, hWF⟩ := hF0 slots state hloopOk src va vh hOpenInp ca ch hca hch
    have hOpenInp' : OwnedBlock.openingInput v.srcEval state.acc.claims.a
        (state.acc.claims.h ++ [v.P.logupSumClaim]) = .ok (src, va, vh) := hOpenInp
    have hTwPost := hTw0 slots state hloopOk src va vh hOpenInp ca ch hca hch hTA hTH hWF (hF.blkCoins k)
    have hStSlots : jStSlotsLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) bga.1 bga.2.1 bga.2.2
        [] 0 slots {} [] cur0.tr = .ok (state.recs, state.acc, state.emitted, state.tr) := by
      have hrb := OwnedSchedule.proveLoop_readback P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val)
        ((cfgAlgsRC lr P).blockSlot s k) s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 shdP_U shdP_hU
        (fun i hi => hdDeg i (by rw [hSlotsLen] at hi; exact hi)) 23 0 cur0 slots state
        (by rw [hSlotsLen]) hLoopArith hloopOk
      exact hrb
    have hjSlots : jSlotsLoop P.H v.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr =
        .ok (state.recs, state.acc, state.emitted, state.tr) :=
      OwnedSchedule.ownBlock_accept_loop P.H v.P k.val bga.1 bga.2.1 bga.2.2 slots [] 0 {} [] cur0.tr _ hStSlots
    let core' : Core :=
      { aRoot := core.aRoot, hRoot := core.hRoot, maskRoot := core.maskRoot, slots := slots,
        maskOpen := core.maskOpen, aOpen := core.aOpen, hOpen := core.hOpen }
    have hjBlockOk : J.Blk.jBlockSlots P.H v k.val core' trAbs =
        .ok (bga, state.recs, state.acc, state.emitted, state.tr) := by
      unfold J.Blk.jBlockSlots
      dsimp only
      have hbgaEq : (jBga P.H v core' trAbs).1 = bga :=
        blk_jBga_mkCore P.H v core.aRoot ro.a core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
      have hhdrEq : jHdr P.H v core' trAbs = cur0.tr :=
        blk_jHdr_mkCore P.H v core.aRoot core.hRoot core.maskRoot slots core.maskOpen core.aOpen core.hOpen trAbs
      dsimp only [core'] at hbgaEq hhdrEq
      rw [hbgaEq, hhdrEq]
      change (match jSlotsLoop P.H v.P k.val bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] cur0.tr with
        | Except.ok r => Except.ok (bga, r)
        | Except.error e => Except.error e) = _
      rw [hjSlots]
    have hReadOk : OwnedEndpoints.readSlots state (state.recs, state.acc, state.emitted, state.tr) = .ok state := by
      simp [OwnedEndpoints.readSlots]
    have hT : (show WireRun.RunState ProverTower.Committed from
        ⟨st.cursor, trAbs, st.binding, st.root, st.joint, st.owner⟩).transcript = trAbs := rfl
    rw [hT] at hBlkRest
    rcases hBlkRest with ⟨e1', hjErr⟩ | ⟨native, hjEq, hNatRest⟩
    · rw [hjBlockOk] at hjErr; cases hjErr
    · rw [hjBlockOk] at hjEq
      rw [← Except.ok.inj hjEq] at hNatRest
      rcases hNatRest with ⟨e2', hRdErr⟩ | ⟨st1, hRdEq, hSt1Rest⟩
      · rw [hReadOk] at hRdErr; cases hRdErr
      · rw [hReadOk] at hRdEq
        rw [← Except.ok.inj hRdEq] at hSt1Rest
        set fs := state.acc.fs ++ state.acc.hostFs
        have hroot : core.maskRoot = rootOfR lr P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) :=
          blkR_ro_m lr P s k
        have hDm : ((cfgAlgsRC lr P).blockOpen s k).mask core.maskRoot fs state.tr =
            .ok (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1 :=
          InOpenRJ.maskFromR_fwd lr P.H P.stageTag 23 (s.middle k).mask core.maskRoot fs state.tr hroot
        have hDepth : pathsDepth "M" v.P.maskPath 0
            (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1.columns = .ok () := by
          rw [blkR_maskPath]
          exact (OpenerLawsRJ.bMaskR_laws lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs
            state.tr).2.2 "M" 0
        have hmVer : v.P.maskVerify P.H core.maskRoot fs
            (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).1 state.tr =
            .ok (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 := by
          rw [blkR_maskVerify, hroot]
          exact OpenRJ.maskFieldR_of_prove lr P.H P.stageTag shdP_U shdP_hbij shdP_hU (s.middle k).mask 23
            (hF.blkMHonest k) fs hmTrue state.tr
        have hKeyAfter : (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2.key.isSome =
            true := by
          have h := hmVer
          rw [blkR_maskVerify] at h
          rw [KeyRJ.maskFieldR_key lr P.H P.stageTag 23 _ fs _ state.tr _ h,
            jStSlotsLoop_key P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) bga.1 bga.2.1 bga.2.2
              [] 0 slots {} [] cur0.tr _ _ _ _ hStSlots]
          have hk0 : cur0.tr.key = st.transcript.key := rfl
          rw [hk0]
          exact hrReady.keySome
        rcases hSt1Rest with hfsNe | ⟨e3, hMErr⟩ | ⟨maskProof, hMOk, hmRest⟩
        · exact hfsNe hfsLen
        · rw [hDm] at hMErr; cases hMErr
        · rw [hDm] at hMOk
          rw [← Except.ok.inj hMOk] at hmRest
          rcases hmRest with ⟨e4, hDpErr⟩ | ⟨e5, hMVErr⟩ | ⟨afterMask, hMVOk, hamRest⟩
          · rw [hDepth] at hDpErr; cases hDpErr
          · rw [hmVer] at hMVErr; cases hMVErr
          · rw [hmVer] at hMVOk
            rw [← Except.ok.inj hMVOk] at hamRest
            rcases hamRest with ⟨e6, hOpErr⟩ | ⟨src', va', vh', hOpOk, hTwRest⟩
            · rw [hOpenInp'] at hOpErr; cases hOpErr
            · rw [hOpenInp'] at hOpOk
              have hSV := (Except.ok.inj hOpOk).symm
              have hsrc : src' = src := congrArg Prod.fst hSV
              have hva : va' = va := congrArg (fun p => p.2.1) hSV
              have hvh : vh' = vh := congrArg (fun p => p.2.2) hSV
              subst hsrc; subst hva; subst hvh
              obtain ⟨tb, et, hTbOk0, hTwStep0⟩ :=
                hTwPost (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 hKeyAfter
              have hTbOk : ((cfgAlgsRC lr P).blockOpen s k).tower bga core.aRoot core.hRoot src' va' vh'
                  (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 = .ok tb := hTbOk0
              have hTwStep : towerStepR lr P.H v core.aRoot core.hRoot state.acc.claims.a
                  (state.acc.claims.h ++ [v.P.logupSumClaim]) tb
                  (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs state.tr).2 = some et := hTwStep0
              rcases hTwRest with ⟨e7, hTbErr⟩ | ⟨tb', hTbOk', hTwNone | hBadCl⟩
              · rw [hTbOk] at hTbErr; cases hTbErr
              · rw [hTbOk] at hTbOk'
                rw [← Except.ok.inj hTbOk'] at hTwNone
                rw [hTwStep] at hTwNone; cases hTwNone
              · simp [hInpNil, hOutNil] at hBadCl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block; premise: it is block `0`; conclusion: at every rule, instance and sample whose
block mask tables are honest, the leaf-rule `M` field accepts the honest leaf-rule opening of block `k`'s mask at every
true functional list (the `blkMHonest` field is what the mask branch of `blk_prove_coverR` reads), and (failure
control) the rule-`lr` corrected block prover with the always-bad predicate refuses at every state. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k := (∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample),
      MHonest shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) (s.middle k).mask 23 →
      ∀ (fs : List Block.MaskFunctional),
        (∀ i : Fin (fs.map toMF).length, ((fs.map toMF).get i).value.toK shdP_U =
          mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U (fs.map toMF) 23)
            (mA shdP_U (s.middle k).mask 23) i) → ∀ t : Tr,
        ((cfgAlgsRC lr P).middle k).P.maskVerify P.H ((cfgAlgsRC lr P).blockRoots s k).m fs
            (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs t).1 t =
          .ok (bMaskR lr P.H P.stageTag shdP_U shdP_hbij (s.middle k).mask 23 fs t).2) ∧
    ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
      (before : WireRun.RunState ProverTower.Committed),
      ∃ e, ownedBlockProveRC lr P.H (fun _ _ => true) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
        ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k before = .error e

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨0, by decide⟩, rfl, fun lr P s hM fs htrue t => ?_, fun lr P s before =>
    ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.ownedBlockProveRC_refuses lr P.H _ _ _ _ _ before
      (blkR_rev2 lr P _) (blkR_preChecks lr P _) (blkR_towerOk lr P _)⟩
  rw [blkR_maskVerify, blkR_ro_m]
  exact OpenRJ.maskFieldR_of_prove lr P.H P.stageTag shdP_U shdP_hbij shdP_hU (s.middle _).mask 23 hM fs htrue t

end ZK60.Lib.SegmentRun.JHonest.BlkOkRJ
