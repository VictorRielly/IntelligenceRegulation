/-
Order b3 (c)-(e) of the J8 lane record, part 1: **the corrected block prover's refusal decomposition, and the rule-`lr`
block record's fields in single-sided normal form.**

* **`ownedBlockRC_refuses`** (twin of `InstalledCover28.ownedBlock_prove_refuses` at
  `LeafRuleRunC.ownedBlockProveRC lr H bad`): a refusal is a configuration guard, the zero-denominator refusal
  `bad k bga` right after the draws, the slot loop, or one of the post-loop steps (native replay, read-back, functional
  count, mask opener, mask path depth, mask check, `openingInput`, tower opener, `towerStepR lr`, boundary claims).
* `blkR_rev2`, `blkR_towerOk`, `blkR_preChecks`, `blkR_slotsLen`, `blkR_maskPath`, **`blkR_maskVerify`**
  (`maskFieldR lr P.stageTag 23`), `blkR_ro_m` (the mask root is `rootOfR lr` of the sample's mask table): the
  rule-`lr` block record and roots, each by `SBPar.jPkR_cov2` at `lr` only (no v1 record is mentioned).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, instance and block the rule-`lr` block record runs 23
slots with mask path depth 12 and its pre-checks accept; failure control: with the always-bad predicate the corrected
prover refuses every revision-2, pre-checked, tower-ready block (`LeafRuleRunC.ownedBlockProveRC_refuses`), here at
the zero-denominator disjunct.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkLoopRJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.BlkDecompRJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (blockCore)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR maskFieldR towerStepR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR)
open ZK60.HonestOpen (mTab)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC)
open ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ (blkPR_nf)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private except_bind_error blockLiftLocal_error_eq blockLiftLocal_ok_eq
  from ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28

variable (lr : LeafRule)

/-! ## 1. The corrected block prover's refusals -/

/-- **Exact refusal decomposition of the corrected block prover** (twin of
`InstalledCover28.ownedBlock_prove_refuses`, with the zero-denominator refusal and `towerStepR lr`). -/
theorem ownedBlockRC_refuses {Source SrcC FP : Type} (H : HIn → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (J : Fin blocks → JParams SrcC FP) (roots : Fin blocks → OwnedBlock.Roots)
    (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (e : String)
    (h : ownedBlockProveRC lr H bad J roots openers data k before = .error e) :
    let v := J k
    let ro := roots k
    let skim := blockCore ro.a ro.a ro.m
    let bga := (jBga H v skim before.transcript).1
    let core := blockCore ro.a (ro.h bga) ro.m
    let beforeSlots := jHdr H v core before.transcript
    let st0 : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], beforeSlots, before.owner.pairs, before.joint.census⟩
    ((!v.revision2) = true ∨ (∃ e0, v.P.preChecks = .error e0) ∨ (!v.towerOk) = true)
    ∨ bad k bga = true
    ∨ OwnedSchedule.proveLoop H v.P (fun _ => v.P.endpointLogN) (selected k.val) (data k)
        before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
        v.P.geom.slots.length 0 st0 = .error ()
    ∨ ∃ slots state,
        OwnedSchedule.proveLoop H v.P (fun _ => v.P.endpointLogN) (selected k.val) (data k)
          before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2
          v.P.geom.slots.length 0 st0 = .ok (slots, state) ∧
        ((∃ e1, jBlockSlots H v k.val { core with slots := slots } before.transcript = .error e1)
          ∨ ∃ native,
              jBlockSlots H v k.val { core with slots := slots } before.transcript = .ok native ∧
              ((∃ e2, OwnedEndpoints.readSlots state native.2 = .error e2)
                ∨ ∃ st1, OwnedEndpoints.readSlots state native.2 = .ok st1 ∧
                    let acc := st1.acc
                    let fs := acc.fs ++ acc.hostFs
                    let csA := acc.claims.a
                    let csH := acc.claims.h ++ [v.P.logupSumClaim]
                    (fs.length ≠ v.P.nFunctionals
                      ∨ (∃ e3, (openers k).mask core.maskRoot fs st1.tr = .error e3)
                      ∨ ∃ maskProof,
                          (openers k).mask core.maskRoot fs st1.tr = .ok maskProof ∧
                          ((∃ e4, pathsDepth "M" v.P.maskPath 0 maskProof.columns = .error e4)
                            ∨ (∃ e5, v.P.maskVerify H core.maskRoot fs maskProof st1.tr = .error e5)
                            ∨ ∃ afterMask,
                                v.P.maskVerify H core.maskRoot fs maskProof st1.tr = .ok afterMask ∧
                                ((∃ e6, OwnedBlock.openingInput v.srcEval csA csH = .error e6)
                                  ∨ ∃ src va vh,
                                      OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) ∧
                                      ((∃ e7, (openers k).tower bga core.aRoot core.hRoot src va vh afterMask =
                                          .error e7)
                                        ∨ ∃ towerBytes,
                                            (openers k).tower bga core.aRoot core.hRoot src va vh afterMask =
                                              .ok towerBytes ∧
                                            (towerStepR lr H v core.aRoot core.hRoot csA csH towerBytes afterMask =
                                                none
                                              ∨ (!acc.claims.inp.isEmpty || !acc.claims.out.isEmpty) = true))))))) := by
  intro v ro skim bga core beforeSlots st0
  unfold ownedBlockProveRC at h
  by_cases hrev : (!v.revision2) = true
  · exact Or.inl (Or.inl hrev)
  · rw [ite_eq_right hrev] at h
    rcases except_bind_error h with ⟨e0, hPreE⟩ | ⟨_, _, h1⟩
    · exact Or.inl (Or.inr (Or.inl ⟨e0, hPreE⟩))
    · by_cases htow : (!v.towerOk) = true
      · exact Or.inl (Or.inr (Or.inr htow))
      · rw [ite_eq_right htow] at h1
        by_cases hbad : bad k bga = true
        · exact Or.inr (Or.inl hbad)
        refine Or.inr (Or.inr ?_)
        have h1' : (if bad k bga = true then (Except.error "joint block table denominator is zero" :
            Except String _) else _) = .error e := h1
        rw [ite_eq_right hbad] at h1'
        rcases except_bind_error h1' with ⟨_, hLoopE⟩ | ⟨⟨slots, state⟩, hLoopOk, h2⟩
        · exact Or.inl (blockLiftLocal_error_eq hLoopE)
        · refine Or.inr ⟨slots, state, blockLiftLocal_ok_eq hLoopOk, ?_⟩
          rcases except_bind_error h2 with ⟨e1, hNatE⟩ | ⟨native, hNatOk, h3⟩
          · exact Or.inl ⟨e1, hNatE⟩
          · refine Or.inr ⟨native, hNatOk, ?_⟩
            rcases except_bind_error h3 with ⟨e2, hRdE⟩ | ⟨st1, hRdOk, h4⟩
            · exact Or.inl ⟨e2, hRdE⟩
            · refine Or.inr ⟨st1, hRdOk, ?_⟩
              dsimp only
              by_cases hfs : (st1.acc.fs ++ st1.acc.hostFs).length ≠ v.P.nFunctionals
              · exact Or.inl hfs
              · rw [ite_eq_right hfs] at h4
                rcases except_bind_error h4 with ⟨e3, hMaskE⟩ | ⟨maskProof, hMaskOk, h5⟩
                · exact Or.inr (Or.inl ⟨e3, hMaskE⟩)
                · refine Or.inr (Or.inr ⟨maskProof, hMaskOk, ?_⟩)
                  rcases except_bind_error h5 with ⟨e4, hDepE⟩ | ⟨_, _, h6⟩
                  · exact Or.inl ⟨e4, hDepE⟩
                  · rcases except_bind_error h6 with ⟨e5, hMVerE⟩ | ⟨afterMask, hMVerOk, h7⟩
                    · exact Or.inr (Or.inl ⟨e5, hMVerE⟩)
                    · refine Or.inr (Or.inr ⟨afterMask, hMVerOk, ?_⟩)
                      rcases except_bind_error h7 with ⟨e6, hInE⟩ | ⟨⟨src, va, vh⟩, hInOk, h8⟩
                      · exact Or.inl ⟨e6, hInE⟩
                      · refine Or.inr ⟨src, va, vh, hInOk, ?_⟩
                        rcases except_bind_error h8 with ⟨e7, hTE⟩ | ⟨towerBytes, hTOk, h9⟩
                        · exact Or.inl ⟨e7, hTE⟩
                        · refine Or.inr ⟨towerBytes, hTOk, ?_⟩
                          dsimp only at h9
                          split at h9
                          · dsimp only [Bind.bind, Except.bind] at h9
                            by_cases hbd : (!st1.acc.claims.inp.isEmpty || !st1.acc.claims.out.isEmpty) = true
                            · exact Or.inr hbd
                            · rw [ite_eq_right hbd] at h9
                              cases h9
                          · rename_i hTS
                            exact Or.inl hTS

/-! ## 2. The rule-`lr` block record and roots (single-sided) -/

theorem blkR_rev2 (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).revision2 = true := rfl

theorem blkR_towerOk (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).towerOk = true := rfl

theorem blkR_preChecks (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P.preChecks = .ok () := by
  rw [blkPR_nf]
  obtain ⟨Ly, Pb, e1, -⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_cov2 lr P.stageTag P.ioIn P.ioOut
    P.checkOpening P.statement lr k.val
  rw [e1]; rfl

theorem blkR_slotsLen (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P.geom.slots.length = 23 := by
  rw [blkPR_nf]
  obtain ⟨Ly, Pb, e1, -⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_cov2 lr P.stageTag P.ioIn P.ioOut
    P.checkOpening P.statement lr k.val
  rw [e1]; rfl

theorem blkR_maskPath (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P.maskPath = 12 := by
  rw [blkPR_nf]
  obtain ⟨Ly, Pb, e1, -⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_cov2 lr P.stageTag P.ioIn P.ioOut
    P.checkOpening P.statement lr k.val
  rw [e1]; rfl

/-- **The rule-`lr` block record's mask check is the leaf-rule `M` field** at `23` slots. -/
theorem blkR_maskVerify (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    ((cfgAlgsRC lr P).middle k).P.maskVerify = maskFieldR lr P.stageTag 23 := by
  rw [blkPR_nf]
  obtain ⟨Ly, Pb, e1, -⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar.jPkR_cov2 lr P.stageTag P.ioIn P.ioOut
    P.checkOpening P.statement lr k.val
  rw [e1]; rfl

/-- **The rule-`lr` block mask root** is the leaf-rule root of the sample's mask table. -/
theorem blkR_ro_m (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) :
    ((cfgAlgsRC lr P).blockRoots s k).m =
      rootOfR lr P.H P.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask) := rfl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block; premise: it is block `0`; conclusion: at every rule and instance the rule-`lr`
block record runs 23 slots with mask path depth 12 and its pre-checks accept, and (failure control) with the always-bad
predicate the corrected rule-`lr` block prover refuses at every sample and state. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k := ∀ (lr : LeafRule) (P : NativeWiring.ShieldInstance),
    ((cfgAlgsRC lr P).middle k).P.geom.slots.length = 23 ∧ ((cfgAlgsRC lr P).middle k).P.maskPath = 12 ∧
      ((cfgAlgsRC lr P).middle k).P.preChecks = .ok () ∧
      ∀ (s : NativeWiring.NativeSample) (before : WireRun.RunState ProverTower.Committed),
        ∃ e, ownedBlockProveRC lr P.H (fun _ _ => true) (cfgAlgsRC lr P).middle ((cfgAlgsRC lr P).blockRoots s)
          ((cfgAlgsRC lr P).blockOpen s) ((cfgAlgsRC lr P).blockSlot s) k before = .error e

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, fun lr P => ⟨blkR_slotsLen lr P _, blkR_maskPath lr P _, blkR_preChecks lr P _,
    fun s before => ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC.ownedBlockProveRC_refuses lr P.H _ _ _ _ _ before
      (blkR_rev2 lr P _) (blkR_preChecks lr P _) (blkR_towerOk lr P _)⟩⟩

end ZK60.Lib.SegmentRun.JHonest.BlkDecompRJ
