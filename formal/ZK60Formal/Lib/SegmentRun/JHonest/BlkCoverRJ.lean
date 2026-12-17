/-
Order b3 (d)-(e) of the J8 lane record: **the block cover at any leaf rule** (twin of
`InstalledCover28Blk.blk_cover_of_detOk` / `BlkCoverGR.blk_cover_of_detOkG` at the corrected plan).

* `emitBlockR_refuses_of_ready` (twin of `OwnedSlotRefusal.emitBlock_refuses_of_ready`): at a ready block state the
  rule-`lr` block emitter refuses only in the block prover or in the rule-`lr` writer (the cursor/root check passes);
* `ownedBlockRC_ok`: an accepting corrected block prover ran its slot loop, an accepting `jBlockSlots`, a successful
  `M` opener and an accepting `towerStepR lr`, and wrote `⟨aRoot, hRoot, maskRoot, slots, maskProof, towerBytes⟩`;
* `blk_encode_contradictR`: the rule-`lr` writer never refuses what the corrected prover returns
  (`BlkEncodeRJ.blk_encode_okR`; no honesty premise);
* **`blk_cover_of_detOkR`**: at a reachable block state of the corrected plan (`RefusalFrameRJ.TraceReachableRC lr`)
  whose step `planStepR lr (shieldPlanRC lr P) (.block k)` refuses, a site of `BlkSitesRJ.blkSiteAR lr` fires.
  Premises: `ShieldU1Run P.statement` (public run shape), `StateReady`, `TraceReachableRC lr`, the block sample clause
  `BlkDetSJ.HonestBlkDetR lr` and the block witness facts `BlkOkRJ.BlkFactsR lr`; both hold at S
  (`BlkDetSJ.honestBlkDetR_S`, `BlkFactsSJ.blkFactsR_S`).
No honest opening goes through `checkOpening`. Site family, counts and `kPer` bounds are v1's with the `α` site; the
completeness constant (`≤ 2^-40`) is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule and instance the rule-`lr` block record has revision 2 and
J's installed block geometry (the writer facts `blk_encode_contradictR` reads); failure control: the corrected plan's
block step refuses at a state whose cursor is not that block's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkOkRJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkEncodeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkCoverRJ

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
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (blockCore)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (planStepR emitBlockR encodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC shieldBad shieldPlanRC)
open ZK60.Lib.SegmentRun.JHonest.RefusalFrameRJ (TraceReachableRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC traceStateAtRC_of_traceReachable)
open ZK60.Lib.SegmentRun.JHonest.BlkSitesRJ (blkSiteAR)
open ZK60.Lib.SegmentRun.JHonest.BlkDetSJ (HonestBlkDetR)
open ZK60.Lib.SegmentRun.JHonest.BlkOkRJ (BlkFactsR blk_prove_coverR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private blockLiftLocal_ok_eq from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28

variable (lr : LeafRule)

/-! ## 1. The rule-`lr` block emitter at a ready state -/

/-- **Exact refusal decomposition of the rule-`lr` block emitter** at a `StateReady` `.block k` state: the cursor/root
check passes, so a refusal fires ONLY in `prove k` or the rule-`lr` writer. -/
theorem emitBlockR_refuses_of_ready {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) (t0 : Tr)
    (st : WireRun.RunState Source) (hr : StateReady prep fill t0 (.block k) st) (e : String)
    (h : emitBlockR lr H tag bdig geom rev2 prove k st = .error e) :
    let inBlock : WireRun.RunState Source :=
      { st with transcript := jStageAbsC H bdig k.val st.transcript }
    (∃ e1, prove k inBlock = .error e1)
    ∨ ∃ f pairs census ending,
        prove k inBlock = .ok (f, pairs, census, ending) ∧
        encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f st.binding
          (posTag H st.transcript) (posTag H ending) = .error e := by
  intro inBlock
  have hchk : ¬ (st.cursor ≠ .block k ∨ st.root ≠ some st.owner.sourceSeal.root) := by
    push Not
    exact ⟨hr.cursor, by simpa using hr.root⟩
  unfold emitBlockR at h
  rw [ite_eq_right hchk] at h
  dsimp only at h
  cases hp : prove k inBlock with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok res =>
    rcases res with ⟨f, pairs, census, ending⟩
    rw [hp] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases henc : encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f st.binding
        (posTag H st.transcript) (posTag H ending) with
    | error e2 =>
      rw [henc] at h
      have heq : e2 = e := Except.error.inj h
      rw [← heq]
      exact Or.inr ⟨f, pairs, census, ending, rfl, henc⟩
    | ok bytes =>
      rw [henc] at h
      cases h

/-! ## 2. What an accepting corrected block prover ran -/

private theorem bind_okR {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **The ok-decomposition of the corrected block prover**: an accepting run ran its slot loop (as many slots as the
geometry has), an accepting `jBlockSlots`, a successful `M` opener and an accepting `towerStepR lr`, and its frame is
the block core's roots, the loop's slots, the `M` opening and the tower bytes. -/
theorem ownedBlockRC_ok {Source SrcC FP : Type} (H : HIn → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (J : Fin blocks → JParams SrcC FP) (roots : Fin blocks → OwnedBlock.Roots)
    (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (f : JFrame) (pairs : LivePairs) (census : Census)
    (ending : Tr)
    (h : ownedBlockProveRC lr H bad J roots openers data k before = .ok (f, pairs, census, ending)) :
    let v := J k
    let ro := roots k
    let skim := blockCore ro.a ro.a ro.m
    let bga := (jBga H v skim before.transcript).1
    let core := blockCore ro.a (ro.h bga) ro.m
    let st0 : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], jHdr H v core before.transcript, before.owner.pairs, before.joint.census⟩
    ∃ slots state,
      OwnedSchedule.proveLoop H v.P (fun _ => v.P.endpointLogN) (selected k.val) (data k)
        before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
        v.P.geom.slots.length 0 st0 = .ok (slots, state) ∧
      (∃ native, jBlockSlots H v k.val { core with slots := slots } before.transcript = .ok native) ∧
      ∃ (fs : List Block.MaskFunctional) (tM : Tr) (maskProof : Block.MaskOpening) (csA csH : List Block.ZClaim)
        (tb : List UInt8) (tA : Tr),
        (openers k).mask core.maskRoot fs tM = .ok maskProof ∧
        towerStepR lr H v core.aRoot core.hRoot csA csH tb tA = some ending ∧
        f = ⟨core.aRoot, core.hRoot, core.maskRoot, slots, maskProof, tb⟩ := by
  intro v ro skim bga core st0
  unfold ownedBlockProveRC at h
  by_cases hrev : (!v.revision2) = true
  · rw [ite_eq_left hrev] at h
    cases h
  rw [ite_eq_right hrev] at h
  obtain ⟨_, _, h1⟩ := bind_okR h
  by_cases htow : (!v.towerOk) = true
  · rw [ite_eq_left htow] at h1
    cases h1
  rw [ite_eq_right htow] at h1
  have h1' : (if bad k bga = true then (Except.error "joint block table denominator is zero" :
      Except String _) else _) = .ok (f, pairs, census, ending) := h1
  by_cases hbad : bad k bga = true
  · rw [ite_eq_left hbad] at h1'
    cases h1'
  rw [ite_eq_right hbad] at h1'
  obtain ⟨⟨slots, state⟩, hLoopOk, h2⟩ := bind_okR h1'
  refine ⟨slots, state, blockLiftLocal_ok_eq hLoopOk, ?_⟩
  obtain ⟨native, hNatOk, h3⟩ := bind_okR h2
  refine ⟨⟨native, hNatOk⟩, ?_⟩
  obtain ⟨st1, -, h4⟩ := bind_okR h3
  dsimp only at h4
  by_cases hfs : (st1.acc.fs ++ st1.acc.hostFs).length ≠ v.P.nFunctionals
  · rw [ite_eq_left hfs] at h4
    cases h4
  rw [ite_eq_right hfs] at h4
  obtain ⟨maskProof, hMaskOk, h5⟩ := bind_okR h4
  obtain ⟨_, -, h6⟩ := bind_okR h5
  obtain ⟨afterMask, -, h7⟩ := bind_okR h6
  obtain ⟨⟨src, va, vh⟩, -, h8⟩ := bind_okR h7
  obtain ⟨tb, -, h9⟩ := bind_okR h8
  split at h9
  · rename_i t hTS
    dsimp only [Bind.bind, Except.bind] at h9
    by_cases hbd : (!st1.acc.claims.inp.isEmpty || !st1.acc.claims.out.isEmpty) = true
    · rw [ite_eq_left hbd] at h9
      cases h9
    rw [ite_eq_right hbd] at h9
    have hq := Except.ok.inj h9
    simp only [Prod.mk.injEq] at hq
    obtain ⟨hf, -, -, he⟩ := hq
    refine ⟨st1.acc.fs ++ st1.acc.hostFs, st1.tr, maskProof, st1.acc.claims.a,
      st1.acc.claims.h ++ [v.P.logupSumClaim], tb, afterMask, hMaskOk, ?_, hf.symm⟩
    rw [← he]
    exact hTS
  · dsimp only [Bind.bind, Except.bind] at h9
    cases h9

/-! ## 3. The writer branch -/

/-- **The rule-`lr` writer never refuses what the corrected block prover returns.** -/
theorem blk_encode_contradictR (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (st : WireRun.RunState ProverTower.Committed) (eEmit : String)
    (f : JFrame) (pairs : LivePairs) (census : Census) (ending : Tr)
    (hBlkOk : ownedBlockProveRC lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
        ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k
        { st with transcript := jStageAbsC P.H P.blockDigest k.val st.transcript } = .ok (f, pairs, census, ending))
    (hEncErr : encodeInstalledJBlockR lr P.H P.stageTag ((cfgAlgsRC lr P).middle k).P.geom
        ((cfgAlgsRC lr P).middle k).revision2 k f st.binding (posTag P.H st.transcript) (posTag P.H ending) =
          .error eEmit) :
    False := by
  obtain ⟨slots, state, hLoop, ⟨native, hJS⟩, fs, tM, maskProof, csA, csH, tb, tA, hMask, hTS, hf⟩ :=
    ownedBlockRC_ok lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
      ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k _ f pairs census ending hBlkOk
  have hn := InEncodeHonest.proveLoop_length P.H _ _ _ _ _ _ _ _ _ _ 0 _ slots state hLoop
  obtain ⟨bytes, hBytes⟩ := BlkEncodeRJ.blk_encode_okR lr P.H P.stageTag shdP_U shdP_hbij _ _ _
    P.ioIn P.ioOut P.checkOpening P.statement _ k (s.middle k).mask _ _ fs tM maskProof csA csH tb tA ending
    st.binding (posTag P.H st.transcript) (posTag P.H ending) hn ⟨native, hJS⟩ hMask hTS
  rw [hf] at hEncErr
  have h2 := hBytes.symm.trans hEncErr
  cases h2

/-! ## 4. The block cover at rule `lr` -/

/-- **The block cover at any leaf rule**: at a reachable block state of the corrected plan whose step refuses, a site
of `BlkSitesRJ.blkSiteAR lr` fires. -/
theorem blk_cover_of_detOkR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (t0 : Tr)
    (k : Fin blocks) (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed)
    (hr : StateReady s.prepared s.unusedJoint t0 (.block k) st) (htr : TraceReachableRC lr P s t0 (.block k) st)
    (hDet : HonestBlkDetR lr P t0 s) (hF : BlkFactsR lr P t0 s)
    (hstep : planStepR lr (shieldPlanRC lr P) (.block k) s st = .error ()) :
    ∃ kind idx, extractorFires P (blkSiteAR lr P t0 k kind idx) s := by
  have htrace : traceStateAtRC lr P s t0 (.block k) = some st :=
    traceStateAtRC_of_traceReachable lr (by simp) htr
  change Except.mapError (fun _ => ())
      (emitBlockR lr P.H P.stageTag P.blockDigest (fun k => ((cfgAlgsRC lr P).middle k).P.geom)
        (fun k => ((cfgAlgsRC lr P).middle k).revision2)
        (ownedBlockProveRC lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
          ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s)) k st) = .error () at hstep
  cases hemit : emitBlockR lr P.H P.stageTag P.blockDigest (fun k => ((cfgAlgsRC lr P).middle k).P.geom)
      (fun k => ((cfgAlgsRC lr P).middle k).revision2)
      (ownedBlockProveRC lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
        ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s)) k st with
  | ok _ => rw [hemit] at hstep; cases hstep
  | error eEmit =>
    rcases emitBlockR_refuses_of_ready lr P.H P.stageTag P.blockDigest _ _ _ k s.prepared s.unusedJoint t0 st hr
        eEmit hemit with ⟨e1, hBlk⟩ | ⟨f, pairs, census, ending, hBlkOk, hEncErr⟩
    · exact blk_prove_coverR lr P hR t0 k s st hr htrace hDet hF e1 hBlk
    · exact False.elim (blk_encode_contradictR lr P s k st eEmit f pairs census ending hBlkOk hEncErr)

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block; premise: it is block `0`; conclusion: at every rule and instance the rule-`lr` block
record has revision 2 and J's installed block geometry, and (failure control) at every sample the corrected plan's
block step refuses at a state whose cursor is `.done`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k := ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
    ((cfgAlgsRC lr P).middle k).revision2 = true ∧
      ((cfgAlgsRC lr P).middle k).P.geom = BlockEncodeHonest.jBlkGeom ∧
      ∀ (s : NativeWiring.NativeSample) (st : WireRun.RunState ProverTower.Committed), st.cursor = .done →
        planStepR lr (shieldPlanRC lr P) (.block k) s st = .error ()

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨0, by decide⟩, rfl, fun lr P => ⟨BlkDecompRJ.blkR_rev2 lr P _, ?_, fun s st hdone => ?_⟩⟩
  · rw [BlkSwapRJ.blkPR_nf]
    exact BlkEncodeRJ.jPkR_geom lr _ _ _ _ _ _
  · have hchk : st.cursor ≠ .block ⟨0, by decide⟩ ∨ st.root ≠ some st.owner.sourceSeal.root :=
      Or.inl (by rw [hdone]; simp)
    change Except.mapError (fun _ => ())
        (emitBlockR lr P.H P.stageTag P.blockDigest (fun k => ((cfgAlgsRC lr P).middle k).P.geom)
          (fun k => ((cfgAlgsRC lr P).middle k).revision2)
          (ownedBlockProveRC lr P.H (shieldBad P) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
            ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s)) ⟨0, by decide⟩ st) = .error ()
    unfold emitBlockR
    rw [ite_eq_left hchk]
    rfl

end ZK60.Lib.SegmentRun.JHonest.BlkCoverRJ
