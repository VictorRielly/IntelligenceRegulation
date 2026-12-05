/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2a: **one block's replay as an oracle
computation, and the replay premise `JcBlkRep` (`Replay.lean`) reduced to the two oracle-reading parts of the block.**

`JcBlkRep` asks, on every accepted block stage `Bk` (a `BlockRun` at the run transcript `tr`), that the block's
computation at the stage's frame and `tr` return the block's `pb-run-*` absorbs with its operations `jBlkOps` and the
transcript after the stage. `jBlkOps` is J's sixteen root operations, the slots' operations, `M`'s steps (all three
FIXED by the frame: `jcPreOps`), then the tower's operations `jTowerOps aRoot hRoot va vh term`, whose source-claim
values `va`, `vh` (from the slot loop's challenges and `srcEval`) and terminal `term` (the inner tower transcript) read
the oracle beyond replayed operations.

Here the block's computation `jcBlkOC` is CONSTRUCTED: the two `pb-run-*` absorbs (`jOpsOC`), a source-claims part
`srcOC` from the transcript after them, the frame-determined operations (`jOpsOC`, capped at `nB j`), a terminal part
`termOC` from the transcript after `M`, and the tower's operations (`jOpsOC`, capped at `nB j`). **`jcBlkRep_of`**
proves `JcBlkRep` from TWO local premises, each about one block verifier at one incoming transcript:
* `JcSrcRep`: on every accepted block stage, `srcOC` at the frame and the transcript after the `pb-run-*` absorbs
  returns the stage's source claims `Bk.sc` (the tower's index, the A values, the H values);
* `JcTermRep`: on every accepted block stage, `termOC` at the frame, the source claims and the transcript after `M`
  (`Bk.tM`) returns the tower's terminal as `jBlkOps` reads it;
and the deterministic facts: `M`'s field (`hPm`), every slot of degree at least one (`hd`), the `pb-run-*` absorbs as
`jStageAbsC` (`hRs`, as `jrun_knowledge_rep`'s), and the cap `JcLenRep` (block `j`'s operations at most `nB j`; at
J's frame shape `blockRun_ops_length` gives `jBlkLen`). `jcBlkOC_bounded`: the block's computation asks at most
`2 + (qs j + (nB j + (qt j + (nB j + 0))))` queries.

Not here (next steps R2b, R2c, record): `srcOC` (the slot loop's challenges and claim values as an oracle computation)
and `termOC` (the tower's `bindBlock`, `context`, the first rung's replay and `laterChain`), discharging `JcSrcRep`
and `JcTermRep`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete block computation (`L = 256`, a one-slot block shape, caps
`0`, constant source and terminal parts) returns the `pb-run-*` absorbs, the frame's operations and the tower's
operations with the transcript after the two absorbs (`ncBlkOC_run`); it is bounded by `2` (`ncBlkOC_bounded`) and NOT
by `0` (`ncBlkOC_not_bounded0`: the first `pb-run-*` absorb, `68` bytes, is asked). The fixture exercises the
construction and its budget, not `JcSrcRep`/`JcTermRep` (those are R2b/R2c's).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The frame-determined operations and the transcript after `M` -/

section Frame

variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **Block `j`'s operations fixed by its frame**: J's sixteen root operations, the slots' operations, `M`'s steps. -/
def jcPreOps (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (j : ℕ) (fr : Core × Option (List UInt8)) : List Op :=
  jRootOps (J j).srcA (J j).srcH fr.1 ++ fullOps (J j).P 0 fr.1.slots
    ++ ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS j) fr.1.maskOpen)

/-- `jBlkOps` is the frame's operations, then the tower's. -/
theorem jcBlkOps_split (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes} {binding : Dig}
    {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') :
    jBlkOps H J tags cfg first mS Bk = jcPreOps J mS k Bk.fr ++ jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1
      Bk.sc.2.2 ((jTowerTerm H tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
        Bk.proof).getD Bk.tM) := rfl

/-- **The transcript after `M` is the frame's operations run from the transcript after the `pb-run-*` absorbs**
(`blockRun_ops`' first half: the root operations, the slots, `M`'s field). -/
theorem jc_tM (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c')
    (hd : ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J k).P i).2.2) :
    Bk.tM = runOps H (R.absorbStage k tr) (jcPreOps J mS k Bk.fr) := by
  obtain ⟨hH, rs, accW, hW, -, -⟩ := blockRun_slots H J tags cfg first R segs binding k tr c tr' c' Bk
  have hS : Bk.tS = runOps H Bk.tH (fullOps (J k).P 0 Bk.fr.1.slots) :=
    ZK60.Exec.Link.slotsLoop_tr H (J k).P _ _ _ Bk.fr.1.slots [] 0 {} Bk.tH rs accW Bk.tS
      (fun i hi => by rw [Nat.zero_add]; exact hd i hi) hW
  have hm := Bk.hmask
  simp only [jBlockSteps] at hm
  have hcnt : (Bk.acc.fs ++ Bk.acc.hostFs).length = (J k).P.nFunctionals := by
    by_contra hn
    rw [List.length_append] at hn
    simp [hn] at hm
  simp only [hcnt, ↓reduceIte] at hm
  have hmv := except_toOption_some hm
  rw [hPm k] at hmv
  obtain ⟨th, rs', idx, hmt⟩ := maskField_transcript (mtag k) (mS k) H _ _ _ _ _ hmv
  have hM : Bk.tM = runOps H Bk.tS (ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS k) Bk.fr.1.maskOpen)) :=
    (ZK60.Exec.Link.maskTranscript_runOps H (mS k) Bk.fr.1.maskOpen _ th rs' idx Bk.tM hmt).2.2.2.1
  rw [hM, hS, hH, jcPreOps]
  simp only [runOps_append]

end Frame

/-! ## 2. The block's computation and its budget -/

section Comp

variable {L : ℕ} {SrcC FP : Type}

/-- **Block `j`'s computation**: the `pb-run-*` absorbs, the source claims (`srcOC`, from the transcript after them),
the frame's operations (capped at `nB j`), the terminal (`termOC`, from the transcript after `M`), the tower's
operations (capped at `nB j`); the output is the block's operations and the transcript after them. -/
def jcBlkOC (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB L) Dig (List Op × Tr) :=
  (jcOpsN 2 t (jStageOps j (bdig0 j))).bind fun t0 =>
    (srcOC j fr t0).bind fun sc =>
      (jcOpsN (nB j) t0 (jcPreOps J mS j fr)).bind fun tM =>
        (termOC j fr sc tM).bind fun term =>
          (jcOpsN (nB j) tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)).bind fun t' =>
            .ret (jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term),
              t')

/-- **The block's budget**: the two `pb-run-*` absorbs, the source part's `qs j`, the frame's `nB j`, the terminal
part's `qt j`, the tower's `nB j`. -/
theorem jcBlkOC_bounded (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (qs qt : ℕ → ℕ) (hqs : ∀ j fr t, (srcOC j fr t).Bounded (qs j)) (hqt : ∀ j fr sc t, (termOC j fr sc t).Bounded (qt j))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    (jcBlkOC J mS bdig0 nB srcOC termOC j fr t).Bounded (2 + (qs j + (nB j + (qt j + (nB j + 0))))) :=
  OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t0 =>
    OC.Bounded.bind (hqs j fr t0) fun sc =>
      OC.Bounded.bind (jcOpsN_bounded _ _ _) fun tM =>
        OC.Bounded.bind (hqt j fr sc tM) fun _ =>
          OC.Bounded.bind (jcOpsN_bounded _ _ _) fun _ => (trivial : OC.Bounded (.ret _) 0)

end Comp

/-! ## 3. `JcBlkRep` from the source and terminal parts -/

section Rep

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The source part's premise**: on every accepted block stage, `srcOC` at the frame and the transcript after the
`pb-run-*` absorbs returns the stage's source claims. -/
def JcSrcRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2)) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
    (srcOC j Bk.fr ((R G).absorbStage j tr)).run G = Bk.sc

/-- **The terminal part's premise**: on every accepted block stage, `termOC` at the frame, the source claims and the
transcript after `M` returns the tower's terminal as `jBlkOps` reads it. -/
def JcTermRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
    (termOC j Bk.fr Bk.sc Bk.tM).run G = (jTowerTerm (liftH G) tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot
      Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM

/-- **The cap**: on every accepted block stage, block `j`'s operations number at most `nB j`. -/
def JcLenRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
    (jBlkOps (liftH G) J tags cfg first mS Bk).length ≤ nB j

/-- **THE BLOCK'S COMPUTATION MEETS `JcBlkRep`**: with `M`'s field, every slot of degree at least one, the `pb-run-*`
absorbs as `jStageAbsC`, the cap, and the source and terminal parts' premises, `jcBlkOC` returns on every accepted
block stage the stage's `pb-run-*` absorbs with `jBlkOps` and the transcript after the stage. -/
theorem jcBlkRep_of (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRep R J tags cfg first mS nB)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (hsrc : JcSrcRep R J tags cfg first srcOC)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hterm : JcTermRep R J tags cfg first termOC) :
    JcBlkRep R J tags cfg first mS bdig0 (jcBlkOC J mS bdig0 nB srcOC termOC) := by
  intro G s b j hj tr c tr' c' Bk
  have hst : (R G).absorbStage j tr = runOps (liftH G) tr (jStageOps j (bdig0 j)) := by
    rw [hRs G]
    exact jStageAbsC_ops (liftH G) bdig0 j tr
  have hops := blockRun_ops (liftH G) J tags cfg first mtag mS hPm (R G) s b j tr c tr' c' Bk
    (hd G s b j tr c tr' c' Bk)
  have htM := jc_tM (liftH G) J tags cfg first mtag mS hPm (R G) s b j tr c tr' c' Bk (hd G s b j tr c tr' c' Bk)
  have hsplit := jcBlkOps_split (liftH G) J tags cfg first mS Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  rw [hsplit, List.length_append] at hlen
  have hle1 : (jcPreOps J mS j Bk.fr).length ≤ nB j := by omega
  have hle2 : (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 ((jTowerTerm (liftH G) tags cfg
      (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM)).length ≤ nB j := by
    omega
  have e1 : (jcOpsN (L := L) 2 tr (jStageOps j (bdig0 j))).run G = (R G).absorbStage j tr := by
    rw [jcOpsN_run G 2 tr _ (by simp [jStageOps]), hst]
  have e3 : (jcOpsN (L := L) (nB j) ((R G).absorbStage j tr) (jcPreOps J mS j Bk.fr)).run G = Bk.tM := by
    rw [jcOpsN_run G (nB j) _ _ hle1, htM]
  have e5 : (jcOpsN (L := L) (nB j) Bk.tM (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
      ((jTowerTerm (liftH G) tags cfg (first Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
        Bk.proof).getD Bk.tM))).run G = tr' := by
    rw [jcOpsN_run G (nB j) _ _ hle2]
    refine Eq.trans ?_ hops.symm
    rw [hsplit, runOps_append, ← htM]
  simp only [jcBlkOC, OC.run_bind, e1, hsrc G s b j hj tr c tr' c' Bk, e3, hterm G s b j hj tr c tr' c' Bk, e5, OC.run]
  rw [hsplit]

end Rep

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture's block parameters: J's slot shape `oneSlotP`, zero source shapes, J's tower configuration at a zero
key, legacy tags, a first rung that never decodes. -/
def ncJP : JParams Unit Unit :=
  ⟨oneSlotP, true, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, true, fun _ _ _ => none, jCfgV2 zeroDig 0, fun _ => MTag.legacy,
    fun _ => ⟨fun _ _ _ => none, fun _ => zeroDig, fun _ _ _ _ _ => none⟩⟩

/-- The fixture's block computation (`L = 256`): caps `0`, a constant source part, the terminal part returning the
transcript after `M`, block `0`, zero digests. -/
def ncBlkOC (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB 256) Dig (List Op × Tr) :=
  jcBlkOC (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 0) (fun _ _ _ => .ret ((), [], []))
    (fun _ _ _ t => .ret t) 0 fr t

/-- **The block's computation returns the `pb-run-*` absorbs, the frame's and the tower's operations, and the
transcript after the two absorbs** (the caps `0` run none of the rest). -/
theorem ncBlkOC_run (fr : Core × Option (List UInt8)) (t : Tr) (G : QB 256 → Dig) :
    (ncBlkOC fr t).run G = (jStageOps 0 zeroDig ++ (jcPreOps (fun _ => ncJP) (fun _ => 0) 0 fr
      ++ jTowerOps fr.1.aRoot fr.1.hRoot [] [] (runOps (liftH G) t (jStageOps 0 zeroDig))),
      runOps (liftH G) t (jStageOps 0 zeroDig)) := by
  simp only [ncBlkOC, jcBlkOC, OC.run_bind, OC.run]
  rw [jcOpsN_run G 2 t _ (by simp [jStageOps])]
  simp [jcOpsN, jOpsOC, OC.run]

theorem ncBlkOC_bounded (fr : Core × Option (List UInt8)) (t : Tr) : (ncBlkOC fr t).Bounded 2 :=
  OC.Bounded.mono (jcBlkOC_bounded (L := 256) (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 0)
    (fun _ _ _ => .ret ((), [], [])) (fun _ _ _ t => .ret t) (fun _ => 0) (fun _ => 0) (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial) 0 fr t) (by simp)

/-- **Failure fixture**: the block's computation is NOT bounded by `0` (its first `pb-run-*` absorb, `68 ≤ 256`
bytes, is asked). -/
theorem ncBlkOC_not_bounded0 (fr : Core × Option (List UInt8)) (t : Tr) : ¬ (ncBlkOC fr t).Bounded 0 := by
  have h : (absorbMsg t.state ZK60.ProtocolClassify.labRunStage (le64 1)).length ≤ 256 := by
    simp only [absorbMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [ZK60.ProtocolClassify.labRunStage]
  simp [ncBlkOC, jcBlkOC, jcOpsN, jStageOps, jOpsOC, h, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): the concrete block computation returns its operations and the
transcript after the `pb-run-*` absorbs, is bounded by `2`, and is not bounded by `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (Core × Option (List UInt8)) × Tr
  premises _ := True
  honestAccepts x := (∀ G : QB 256 → Dig, (ncBlkOC x.1 x.2).run G
      = (jStageOps 0 zeroDig ++ (jcPreOps (fun _ => ncJP) (fun _ => 0) 0 x.1
        ++ jTowerOps x.1.1.aRoot x.1.1.hRoot [] [] (runOps (liftH G) x.2 (jStageOps 0 zeroDig))),
        runOps (liftH G) x.2 (jStageOps 0 zeroDig)))
    ∧ (ncBlkOC x.1 x.2).Bounded 2 ∧ ¬ (ncBlkOC x.1 x.2).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((ncCore, none), ⟨zeroDig, 0, none⟩), trivial, ncBlkOC_run _ _, ncBlkOC_bounded _ _, ncBlkOC_not_bounded0 _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
