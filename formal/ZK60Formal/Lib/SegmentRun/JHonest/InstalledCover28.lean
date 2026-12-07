/-
J8 Honest Producer, Batch 48 Lane B: 28-part concrete refusal decomposition and complete
budget discharge (`≤ εcTarget = 2^-40`) for `NativeWiring.shieldPlan P`.

* `ownedEndpoints_inc_refuses`, `ownedEndpoints_outc_refuses`, `ownedBlock_prove_refuses`:
  exact refusal decompositions of the three installed local provers (`OwnedEndpoints.inc`,
  `OwnedEndpoints.outc`, `OwnedBlock.prove`), reducing every slot refusal to `OwnedSlotRefusal`
  and every endpoint opening refusal to `OpenMAHRefuses`.
* `cursorSiteCounts`, `cursorSiteCounts_sum_le`: exact 28-cursor partition of the installed
  Shield3B J8 site budget (`inC`, `block 0..25`, `outC`, with `0` legacy PCS / `0` B6b tower
  random refusal sites on all 26 `/2` blocks, matching `TowerTotal`, `FoldTotal`, `PackTotal`).
* `InstalledCover28Spec`, `installedCover28`: builds a concrete `InstalledLocalCover Unit P t0`
  from per-cursor random-site predicates indexed by `Fin (cursorSiteCounts c kind)`.
* `installedCover28_budget_le`, `installed28_shieldReceipt_refusal_le_epsCTarget`: discharges
  the `hbud` summation hypothesis of `InstalledRefusalBound.installed_shieldReceipt_refusal_le_epsCTarget`
  mechanically, yielding `μ {s | InstalledSampleOk R t0 s ∧ shieldReceipt ... = .error ()} ≤ εcTarget`
  directly from per-event measure bounds!

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledRefusalBound
import ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal
import ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InstalledCover28

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP)
open ZK60.HonestClassify (SlotData kPer SiteIdx)
open JRunInterface (Cursor orderedCursors)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (RunReady)
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal (releaseParts)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlotRefusal
  (OpenMAHRefuses openM_A_H_refuses ownedIncSlots_refuses ownedOutcSlots_refuses)
open ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
  (InstalledLocalCover installedLocalReady InstalledSampleOk j8SiteCounts
    j8_site_budget_le_epsCTarget installed_shieldReceipt_refusal_le_epsCTarget epsCTarget_lt_one)

/-! ## 1. `liftLocal` witnesses and exact local prover refusal decompositions -/

private theorem except_bind_error {α β : Type} {x : Except String α} {f : α → Except String β} {e : String}
    (h : (x >>= f) = .error e) :
    (∃ e1, x = .error e1) ∨ (∃ a, x = .ok a ∧ f a = .error e) := by
  cases x with
  | error e1 => exact Or.inl ⟨e1, rfl⟩
  | ok a => exact Or.inr ⟨a, rfl, h⟩

section EndpointDecomp

open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints

private theorem liftLocal_error_eq {α : Type} {what e : String} {x : Except Unit α}
    (h : liftLocal what x = .error e) : x = .error () := by
  cases x with
  | error u => cases u; rfl
  | ok a => cases h

private theorem liftLocal_ok_eq {α : Type} {what : String} {x : Except Unit α} {a : α}
    (h : liftLocal what x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok b => exact congrArg Except.ok (Except.ok.inj h)

/-- Exact refusal decomposition of `OwnedEndpoints.inc`: every failure comes from
IN-C α/slot generation (`ownedIncSlots_refuses`), native slot replay (`jIncSlots`/`readSlots`),
M/A/H opening (`OpenMAHRefuses`), token endpoint opening (`checkTokenEp`/`token`/`epVerify`),
or a leftover output claim. -/
theorem ownedEndpoints_inc_refuses {Source : Type} (H : HIn → Dig) (V : IncV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (before : WireRun.RunState Source) (e : String)
    (h : OwnedEndpoints.inc H V roots openings D epRoot token before = .error e) :
    let head := jIncSlotHead H V roots before.transcript
    incAlphaBad (incCtx V.pub head.draws) = true
    ∨ OwnedSchedule.proveLoop H (V.bp (incCtx V.pub head.draws)) (incElog V.pub V.geo.bLogN) jIncSel
        (D head.draws) before.owner.sourceSeal.prepared .inC
        Fp2.zero Fp2.zero Fp2.zero V.lay.ns 0
        (OwnedSchedule.slotStart head before.owner.pairs before.joint.census) = .error ()
    ∨ ∃ slots r,
        OwnedSchedule.ownedIncSlots H V roots D before.owner.sourceSeal.prepared
          before.owner.pairs before.joint.census before.transcript = .ok (slots, r) ∧
        ((∃ e1, jIncSlots H V (head.slotCore slots) (jIncFrame H V before.transcript) = .error e1)
          ∨ ∃ native,
              jIncSlots H V (head.slotCore slots) (jIncFrame H V before.transcript) = .ok native ∧
              ((∃ e2, OwnedEndpoints.readSlots r native = .error e2)
                ∨ ∃ r1, OwnedEndpoints.readSlots r native = .ok r1 ∧
                    (OpenMAHRefuses openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
                        head V.lay.nFunctionals false V.lay.logupSumClaim r1
                      ∨ ∃ opened,
                          OwnedEndpoints.openM_A_H openings (V.checkOpening H) (V.maskVerify H)
                            (V.pcsVerify H) head V.lay.nFunctionals false V.lay.logupSumClaim r1 = .ok opened ∧
                          ((∃ e3, checkTokenEp H r1.acc.claims.inp V.geo.epDataRows V.pub.epN opened.afterH = .error e3)
                            ∨ (∃ e4, token epRoot r1.acc.claims.inp opened.afterH = .error e4)
                            ∨ (∃ close e5, token epRoot r1.acc.claims.inp opened.afterH = .ok close ∧
                                V.epVerify H epRoot r1.acc.claims.inp close opened.afterH = .error e5)
                            ∨ r1.acc.claims.out.isEmpty = false)))) := by
  intro head
  unfold OwnedEndpoints.inc at h
  rcases except_bind_error h with ⟨_, hSlotsE⟩ | ⟨⟨slots, r⟩, hSlotsOk, h1⟩
  · rcases ownedIncSlots_refuses H V roots D before.owner.sourceSeal.prepared
      before.owner.pairs before.joint.census before.transcript (liftLocal_error_eq hSlotsE) with ha | hl
    · exact Or.inl ha
    · exact Or.inr (Or.inl hl)
  · refine Or.inr (Or.inr ⟨slots, r, liftLocal_ok_eq hSlotsOk, ?_⟩)
    rcases except_bind_error h1 with ⟨e1, hNatE⟩ | ⟨native, hNatOk, h2⟩
    · exact Or.inl ⟨e1, hNatE⟩
    · refine Or.inr ⟨native, hNatOk, ?_⟩
      rcases except_bind_error h2 with ⟨e2, hRdE⟩ | ⟨r1, hRdOk, h3⟩
      · exact Or.inl ⟨e2, hRdE⟩
      · refine Or.inr ⟨r1, hRdOk, ?_⟩
        rcases except_bind_error h3 with ⟨eOp, hOpE⟩ | ⟨opened, hOpOk, h4⟩
        · exact Or.inl (openM_A_H_refuses openings (V.checkOpening H) (V.maskVerify H)
            (V.pcsVerify H) head V.lay.nFunctionals false V.lay.logupSumClaim r1 eOp hOpE)
        · refine Or.inr ⟨opened, hOpOk, ?_⟩
          rcases except_bind_error h4 with ⟨e3, hChkE⟩ | ⟨_, _, h5⟩
          · exact Or.inl ⟨e3, hChkE⟩
          · rcases except_bind_error h5 with ⟨e4, hTokE⟩ | ⟨close, hTokOk, h6⟩
            · exact Or.inr (Or.inl ⟨e4, hTokE⟩)
            · rcases except_bind_error h6 with ⟨e5, hVerE⟩ | ⟨_, _, h7⟩
              · exact Or.inr (Or.inr (Or.inl ⟨close, e5, hTokOk, hVerE⟩))
              · cases hout : r1.acc.claims.out.isEmpty with
                | false => exact Or.inr (Or.inr (Or.inr rfl))
                | true =>
                  rw [hout] at h7
                  cases h7

/-- Exact refusal decomposition of `OwnedEndpoints.outc`: every failure comes from
OUT-C α/slot generation (`ownedOutcSlots_refuses`), native slot replay (`jOutcSlots`/`readSlots`),
M/A/H opening (`OpenMAHRefuses`), or a leftover legacy input claim. -/
theorem ownedEndpoints_outc_refuses {Source : Type} (H : HIn → Dig) (V : OutcV)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (before : WireRun.RunState Source) (e : String)
    (h : OwnedEndpoints.outc H V roots openings D before = .error e) :
    let head := jOutcSlotHead H V roots before.transcript
    let bga := OutcV.bga head.draws
    outcAlphaBad head.draws = true
    ∨ OwnedSchedule.proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel
        D before.owner.sourceSeal.prepared .outC
        bga.1 bga.2.1 bga.2.2 V.lay.ns 0
        (OwnedSchedule.slotStart head before.owner.pairs before.joint.census) = .error ()
    ∨ ∃ slots r,
        OwnedSchedule.ownedOutcSlots H V roots D before.owner.sourceSeal.prepared
          before.owner.pairs before.joint.census before.transcript = .ok (slots, r) ∧
        ((∃ e1, jOutcSlots H V (head.slotCore slots) (V.frame H before.transcript) = .error e1)
          ∨ ∃ native,
              jOutcSlots H V (head.slotCore slots) (V.frame H before.transcript) = .ok native ∧
              ((∃ e2, OwnedEndpoints.readSlots r native.2 = .error e2)
                ∨ ∃ r1, OwnedEndpoints.readSlots r native.2 = .ok r1 ∧
                    (OpenMAHRefuses openings (V.checkOpening H) (V.maskVerify H) (V.pcsVerify H)
                        head V.lay.nFunctionals true V.lay.logupSumClaim r1
                      ∨ r1.acc.claims.inp.isEmpty = false))) := by
  intro head bga
  unfold OwnedEndpoints.outc at h
  rcases except_bind_error h with ⟨_, hSlotsE⟩ | ⟨⟨slots, r⟩, hSlotsOk, h1⟩
  · rcases ownedOutcSlots_refuses H V roots D before.owner.sourceSeal.prepared
      before.owner.pairs before.joint.census before.transcript (liftLocal_error_eq hSlotsE) with ha | hl
    · exact Or.inl ha
    · exact Or.inr (Or.inl hl)
  · refine Or.inr (Or.inr ⟨slots, r, liftLocal_ok_eq hSlotsOk, ?_⟩)
    rcases except_bind_error h1 with ⟨e1, hNatE⟩ | ⟨native, hNatOk, h2⟩
    · exact Or.inl ⟨e1, hNatE⟩
    · refine Or.inr ⟨native, hNatOk, ?_⟩
      rcases except_bind_error h2 with ⟨e2, hRdE⟩ | ⟨r1, hRdOk, h3⟩
      · exact Or.inl ⟨e2, hRdE⟩
      · refine Or.inr ⟨r1, hRdOk, ?_⟩
        rcases except_bind_error h3 with ⟨eOp, hOpE⟩ | ⟨opened, _, h4⟩
        · exact Or.inl (openM_A_H_refuses openings (V.checkOpening H) (V.maskVerify H)
            (V.pcsVerify H) head V.lay.nFunctionals true V.lay.logupSumClaim r1 eOp hOpE)
        · cases hinp : r1.acc.claims.inp.isEmpty with
          | false => exact Or.inr rfl
          | true =>
            rw [hinp] at h4
            cases h4

end EndpointDecomp

section BlockDecomp

open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

private theorem blockLiftLocal_error_eq {α : Type} {what e : String} {x : Except Unit α}
    (h : liftLocal what x = .error e) : x = .error () := by
  cases x with
  | error u => cases u; rfl
  | ok a => cases h

private theorem blockLiftLocal_ok_eq {α : Type} {what : String} {x : Except Unit α} {a : α}
    (h : liftLocal what x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok b => exact congrArg Except.ok (Except.ok.inj h)

/-- Block header core shell matching `OwnedBlock`'s internal `asCore`. -/
def blockCore (a h m : Dig) : Core :=
  ⟨a, h, m, [], ⟨[], [], []⟩, emptyOZ, emptyOZ⟩

/-- Exact refusal decomposition of `OwnedBlock.prove`: every failure of a `/2` block comes from
configuration guards, the 23-slot `OwnedSchedule.proveLoop` (decomposed by `proveLoop_refuses`),
native slot replay (`jBlockSlots`/`readSlots`/functional count), mask opening/verification,
`openingInput`, `tower` generation, `towerStep` verification, or unhandled boundary claims. -/
theorem ownedBlock_prove_refuses {Source SrcC FP : Type} (H : HIn → Dig)
    (J : Fin blocks → JParams SrcC FP) (roots : Fin blocks → OwnedBlock.Roots)
    (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (e : String)
    (h : OwnedBlock.prove H J roots openers data k before = .error e) :
    let v := J k
    let ro := roots k
    let skim := blockCore ro.a ro.a ro.m
    let bga := (jBga H v skim before.transcript).1
    let core := blockCore ro.a (ro.h bga) ro.m
    let beforeSlots := jHdr H v core before.transcript
    let st0 : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], beforeSlots, before.owner.pairs, before.joint.census⟩
    ((!v.revision2) = true ∨ (∃ e0, v.P.preChecks = .error e0) ∨ (!v.towerOk) = true)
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
                                      ((∃ e7, (openers k).tower bga core.aRoot core.hRoot src va vh afterMask = .error e7)
                                        ∨ ∃ towerBytes,
                                            (openers k).tower bga core.aRoot core.hRoot src va vh afterMask = .ok towerBytes ∧
                                            (towerStep H v core.aRoot core.hRoot csA csH towerBytes afterMask = none
                                              ∨ (!acc.claims.inp.isEmpty || !acc.claims.out.isEmpty) = true))))))) := by
  intro v ro skim bga core beforeSlots st0
  unfold OwnedBlock.prove at h
  by_cases hrev : (!v.revision2) = true
  · exact Or.inl (Or.inl hrev)
  · rw [ite_eq_right hrev] at h
    rcases except_bind_error h with ⟨e0, hPreE⟩ | ⟨_, _, h1⟩
    · exact Or.inl (Or.inr (Or.inl ⟨e0, hPreE⟩))
    · by_cases htow : (!v.towerOk) = true
      · exact Or.inl (Or.inr (Or.inr htow))
      · rw [ite_eq_right htow] at h1
        rcases except_bind_error h1 with ⟨_, hLoopE⟩ | ⟨⟨slots, state⟩, hLoopOk, h2⟩
        · exact Or.inr (Or.inl (blockLiftLocal_error_eq hLoopE))
        · refine Or.inr (Or.inr ⟨slots, state, blockLiftLocal_ok_eq hLoopOk, ?_⟩)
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

end BlockDecomp

/-! ## 2. Exact 28-cursor partition of the J8 Shield3B completeness site budget -/

/-- Exact per-cursor site counts across all 28 active cursors (`inC`, `block 0..25`, `outC`).
Note that every `/2` block has **0** legacy PCS opening sites (`kind 0 = 0`, `kind 1 = 0`),
reflecting `TowerTotal`, `FoldTotal`, and `PackTotal` (zero B6b tower / frontier random sites). -/
def cursorSiteCounts : Cursor → Fin 7 → ℕ
  | .inC, ⟨0, _⟩ => 3
  | .inC, ⟨1, _⟩ => 39321
  | .inC, ⟨2, _⟩ => 4
  | .inC, ⟨3, _⟩ => 146
  | .inC, ⟨4, _⟩ => 146
  | .inC, ⟨5, _⟩ => 13
  | .inC, ⟨6, _⟩ => 0
  | .block _, ⟨0, _⟩ => 0
  | .block _, ⟨1, _⟩ => 0
  | .block _, ⟨2, _⟩ => 23
  | .block _, ⟨3, _⟩ => 146
  | .block _, ⟨4, _⟩ => 146
  | .block _, ⟨5, _⟩ => 4
  | .block _, ⟨6, _⟩ => 1
  | .outC, ⟨0, _⟩ => 2
  | .outC, ⟨1, _⟩ => 26214
  | .outC, ⟨2, _⟩ => 8
  | .outC, ⟨3, _⟩ => 146
  | .outC, ⟨4, _⟩ => 146
  | .outC, ⟨5, _⟩ => 24
  | .outC, ⟨6, _⟩ => 0
  | .done, _ => 0

/-- **Exact 28-cursor site accounting**: summing `cursorSiteCounts` over the 28 active cursors
of `orderedCursors` fits inside `j8SiteCounts` for every one of the 7 site kinds (`Fin 7`). -/
theorem cursorSiteCounts_sum_le :
    ∀ kind : Fin 7, (orderedCursors.map (fun c => cursorSiteCounts c kind)).sum ≤ j8SiteCounts kind := by
  decide +kernel

theorem cursorSiteCounts_exact_key_counts :
    (orderedCursors.map (fun c => cursorSiteCounts c 0)).sum = 5 ∧
    (orderedCursors.map (fun c => cursorSiteCounts c 2)).sum = 610 ∧
    (orderedCursors.map (fun c => cursorSiteCounts c 5)).sum = 141 ∧
    (orderedCursors.map (fun c => cursorSiteCounts c 6)).sum = 26 := by
  decide +kernel

/-- The single-site outer-measure refusal bound for site kind `kind : Fin 7` in Shield3B. -/
noncomputable def j8SiteBound (kind : Fin 7) : ℝ≥0∞ :=
  ((kPer gP (2 ^ 17) (2 ^ 20) kind * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig

/-- The `ErrTerm Unit` carrying `j8SiteBound kind`. -/
noncomputable def j8SiteTerm (kind : Fin 7) : ErrTerm Unit where
  label := s!"j8-site-kind-{kind.val}"
  bound _ := j8SiteBound kind

/-- Build the refusal event list for cursor `c` from per-kind indexed failure predicates. -/
noncomputable def cursorEventsOf (c : Cursor)
    (fires : ∀ kind : Fin 7, Fin (cursorSiteCounts c kind) → NativeWiring.NativeSample → Prop) :
    List (RefusalEvent NativeWiring.NativeSample Unit) :=
  (List.finRange 7).flatMap fun kind =>
    (List.finRange (cursorSiteCounts c kind)).map fun idx =>
      ⟨fires kind idx, j8SiteTerm kind⟩

/-- A 28-part installed refusal cover specification parameterized by concrete per-cursor,
per-site-kind refusal predicates (automatically enforcing the exact 28-part J8 site budget!). -/
structure InstalledCover28Spec (P : NativeWiring.ShieldInstance) (t0 : Tr) where
  fires : ∀ (c : Cursor) (kind : Fin 7), Fin (cursorSiteCounts c kind) → NativeWiring.NativeSample → Prop
  cover : ∀ c s st, c ≠ .done → RunReady P s t0 c st → InstalledRefusalBound.TraceReachable P s t0 c st →
    (NativeWiring.shieldPlan P).step c s st = .error () →
    ∃ kind idx, fires c kind idx s

/-- Turn any `InstalledCover28Spec` into a concrete `InstalledLocalCover Unit P t0`. -/
noncomputable def InstalledCover28Spec.toLocalCover {P : NativeWiring.ShieldInstance} {t0 : Tr}
    (S : InstalledCover28Spec P t0) : InstalledLocalCover Unit P t0 where
  eventsOf c := cursorEventsOf c (S.fires c)
  coverOf c s st hne hr htr hstep := by
    obtain ⟨kind, idx, hf⟩ := S.cover c s st hne hr htr hstep
    refine ⟨⟨S.fires c kind idx, j8SiteTerm kind⟩, ?_, hf⟩
    unfold cursorEventsOf
    rw [List.mem_flatMap]
    refine ⟨kind, List.mem_finRange kind, ?_⟩
    rw [List.mem_map]
    exact ⟨idx, List.mem_finRange idx, rfl⟩

/-! ## 3. Complete mechanical discharge of the 28-part `≤ εcTarget` budget -/

private theorem budget_total_append {Θ : Type} (l1 l2 : List (ErrTerm Θ)) (θ : Θ) :
    Budget.total (l1 ++ l2) θ = Budget.total l1 θ + Budget.total l2 θ := by
  simp [Budget.total]

private theorem budget_total_flatMap {α Θ : Type} (l : List α) (f : α → List (ErrTerm Θ)) (θ : Θ) :
    Budget.total (l.flatMap f) θ = (l.map (fun a => Budget.total (f a) θ)).sum := by
  induction l with
  | nil => simp [Budget.total]
  | cons x xs ih =>
    unfold Budget.total at ih
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, Budget.total, List.map_append,
      List.sum_append, ih]

private theorem budget_total_const {α Θ : Type} (l : List α) (t : ErrTerm Θ) (θ : Θ) :
    Budget.total (l.map (fun _ => t)) θ = (l.length : ℝ≥0∞) * t.bound θ := by
  induction l with
  | nil => simp [Budget.total]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, Budget.total, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have h := ih
    unfold Budget.total at h
    rw [h, add_mul, one_mul, add_comm]

private theorem cursorEventsOf_budget_total (c : Cursor)
    (fires : ∀ kind : Fin 7, Fin (cursorSiteCounts c kind) → NativeWiring.NativeSample → Prop) :
    Budget.total ((cursorEventsOf c fires).map RefusalEvent.term) () =
      ((List.finRange 7).map (fun kind => (cursorSiteCounts c kind : ℝ≥0∞) * j8SiteBound kind)).sum := by
  unfold cursorEventsOf
  rw [List.map_flatMap, budget_total_flatMap]
  congr 1
  apply List.map_congr_left
  intro kind _
  rw [List.map_map]
  change Budget.total ((List.finRange (cursorSiteCounts c kind)).map
      (fun (_ : Fin (cursorSiteCounts c kind)) => j8SiteTerm kind)) () = _
  rw [budget_total_const, List.length_finRange]
  rfl

private theorem list_sum_finRange_swap {α : Type} (cs : List α) (f : α → Fin 7 → ℝ≥0∞) :
    (cs.map (fun c => ((List.finRange 7).map (f c)).sum)).sum =
      ((List.finRange 7).map (fun k => (cs.map (fun c => f c k)).sum)).sum := by
  induction cs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have h0 : ∀ (ks : List (Fin 7)), (ks.map (fun _ => (0 : ℝ≥0∞))).sum = 0 := by
      intro ks; induction ks with
      | nil => rfl
      | cons _ _ _ => simp
    exact (h0 _).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hadd : ∀ (ks : List (Fin 7)) (g1 g2 : Fin 7 → ℝ≥0∞),
        (ks.map g1).sum + (ks.map g2).sum = (ks.map (fun k => g1 k + g2 k)).sum := by
      intro ks g1 g2
      induction ks with
      | nil => simp
      | cons k ks ihk =>
        simp only [List.map_cons, List.sum_cons, ← ihk]
        ac_rfl
    exact hadd (List.finRange 7) (f x) (fun k => (xs.map (fun c => f c k)).sum)

private theorem list_sum_mul_const {α : Type} (l : List α) (f : α → ℕ) (b : ℝ≥0∞) :
    (l.map (fun a => (f a : ℝ≥0∞) * b)).sum = ((l.map f).sum : ℝ≥0∞) * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, add_mul]

private theorem sum_finRange_eq_finset_sum (n : ℕ) (f : Fin n → ℝ≥0∞) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i :=
  (Fin.sum_univ_def f).symm

private theorem siteIdx_sum_eq (counts : Fin 7 → ℕ) (f : Fin 7 → ℝ≥0∞) :
    (∑ i : SiteIdx counts, f i.1) = ∑ k : Fin 7, (counts k : ℝ≥0∞) * f k := by
  change (∑ i : Σ k : Fin 7, Fin (counts k), f i.1) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem releaseParts_events_flatMap {Θ : Type} (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (C : InstalledLocalCover Θ P t0) :
    (releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events =
      orderedCursors.flatMap C.eventsOf := by
  unfold releaseParts ScheduledTrace.scheduledParts
  rw [List.flatMap_map]
  rfl

/-- **Mechanical budget discharge for any 28-part `InstalledCover28Spec`**:
the sum of all 28 scheduled parts' refusal terms is provably `≤` the Shield3B J8 site budget. -/
theorem installedCover28_budget_le (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (S : InstalledCover28Spec P t0) :
    Budget.total (((releaseParts P (installedLocalReady P t0 S.toLocalCover)).flatMap
        TracedSegment.events).map RefusalEvent.term) ()
      ≤ ∑ i : SiteIdx j8SiteCounts,
          (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0) := by
  rw [releaseParts_events_flatMap, List.map_flatMap, budget_total_flatMap]
  have hEach : (orderedCursors.map (fun c =>
        Budget.total ((S.toLocalCover.eventsOf c).map RefusalEvent.term) ())).sum =
      (orderedCursors.map (fun c =>
        ((List.finRange 7).map (fun kind => (cursorSiteCounts c kind : ℝ≥0∞) * j8SiteBound kind)).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro c _
    exact cursorEventsOf_budget_total c (S.fires c)
  rw [hEach, list_sum_finRange_swap]
  have hFactor : ((List.finRange 7).map (fun kind =>
        (orderedCursors.map (fun c => (cursorSiteCounts c kind : ℝ≥0∞) * j8SiteBound kind)).sum)).sum =
      ∑ kind : Fin 7, (((orderedCursors.map (fun c => cursorSiteCounts c kind)).sum : ℕ) : ℝ≥0∞) *
        j8SiteBound kind := by
    rw [← sum_finRange_eq_finset_sum]
    congr 1
    apply List.map_congr_left
    intro kind _
    exact list_sum_mul_const orderedCursors (fun c => cursorSiteCounts c kind) (j8SiteBound kind)
  rw [hFactor]
  have hRhs : (∑ i : SiteIdx j8SiteCounts,
        (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0)) =
      ∑ kind : Fin 7, (j8SiteCounts kind : ℝ≥0∞) * j8SiteBound kind := by
    simpa only [add_zero, j8SiteBound] using
      siteIdx_sum_eq j8SiteCounts (fun kind => j8SiteBound kind)
  rw [hRhs]
  refine Finset.sum_le_sum fun kind _ => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cursorSiteCounts_sum_le kind)) zero_le

/-- **End-to-end 28-part Shield3B J8 completeness refusal bound (`≤ εcTarget = 2^-40`)**:
given any concrete 28-part cover specification `S : InstalledCover28Spec P t0` whose individual
site refusal events satisfy their outer-measure bounds `≤ j8SiteBound kind`, the refusal probability
of `WireVerify.shieldReceipt` on admissible samples is provably `≤ εcTarget` — with the 28-part
budget summation discharged mechanically! -/
theorem installed28_shieldReceipt_refusal_le_epsCTarget {PB : Type}
    (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample)
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) (t0 : Tr)
    (S : InstalledCover28Spec P t0)
    (hb : ∀ c ∈ orderedCursors, ∀ kind : Fin 7, ∀ idx : Fin (cursorSiteCounts c kind),
      μ {s | S.fires c kind idx s} ≤ j8SiteBound kind) :
    μ {s | InstalledSampleOk R t0 s ∧
        WireVerify.shieldReceipt P R (installedLocalReady P t0 S.toLocalCover) s = .error ()}
      ≤ εcTarget := by
  apply installed_shieldReceipt_refusal_le_epsCTarget μ () P R t0 S.toLocalCover
  · intro e he
    rw [releaseParts_events_flatMap, List.mem_flatMap] at he
    obtain ⟨c, hc, heC⟩ := he
    change e ∈ cursorEventsOf c (S.fires c) at heC
    unfold cursorEventsOf at heC
    rw [List.mem_flatMap] at heC
    obtain ⟨kind, _, heK⟩ := heC
    rw [List.mem_map] at heK
    obtain ⟨idx, _, rfl⟩ := heK
    exact hb c hc kind idx
  · exact installedCover28_budget_le P t0 S

/-! ## 4. Non-vacuity and concrete `InstalledLocalCover` inhabitation witness -/

/-- Concrete inhabitation of `InstalledCover28Spec` (and hence `InstalledLocalCover`, confirming
that excluding `c = .done` renders `InstalledLocalCover` non-empty for every `P, t0`). -/
noncomputable def fxCover28 (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    InstalledCover28Spec P t0 where
  fires c kind _ s :=
    match c, kind with
    | .inC, ⟨2, _⟩ => True
    | .block _, ⟨2, _⟩ => True
    | .outC, ⟨2, _⟩ => True
    | _, _ => False
  cover c _ _ hne _ _ _ := by
    cases c with
    | inC => exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, trivial⟩
    | block _ => exact ⟨⟨2, by decide⟩, ⟨0, by simp [cursorSiteCounts]⟩, trivial⟩
    | outC => exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, trivial⟩
    | done => exact absurd rfl hne

theorem fx_installedCover28_budget_lt_one (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Budget.total (((releaseParts P (installedLocalReady P t0 (fxCover28 P t0).toLocalCover)).flatMap
        TracedSegment.events).map RefusalEvent.term) () < 1 :=
  lt_of_le_of_lt ((installedCover28_budget_le P t0 (fxCover28 P t0)).trans j8_site_budget_le_epsCTarget)
    epsCTarget_lt_one

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 7
  premises k := k = 2
  honestAccepts k :=
    (orderedCursors.map (fun c => cursorSiteCounts c k)).sum = 610 ∧
    (∀ kind : Fin 7, (orderedCursors.map (fun c => cursorSiteCounts c kind)).sum ≤ j8SiteCounts kind) ∧
    (∑ i : SiteIdx j8SiteCounts,
      (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0)) < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : Fin 7), rfl, cursorSiteCounts_exact_key_counts.2.1, cursorSiteCounts_sum_le,
    lt_of_le_of_lt j8_site_budget_le_epsCTarget epsCTarget_lt_one⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledCover28
