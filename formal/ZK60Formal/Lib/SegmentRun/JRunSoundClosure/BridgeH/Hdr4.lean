/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 9: **the run–block bridge
`hBr` of the four-cut endpoint at the oracle-indexed first rung, DISCHARGED from the replay on the H-tower**
(`JRunHdr.lean`, `Br.lean`, `FourCut/*` untouched).

* **`jcHdr4H`**: every replayed four-cut block (`hbiA`: the adversary then `jcRep … k`) meets `HdrOK` against every
  trace of the H-tower, at the schedule's fixed header length (`hhl`): `JRunHdr.jhdrOK_of_replays` (pointwise in the
  trace, so it applies at `first := fH (liftH G)`) with `Replays` from `Rep4.jcRep_runH` (premise `JcBlkRepH`).
* **`jcBr4H`**: `End4.jrun_knowledge_4cNH`'s `hBr` (`Run.JcBrH` at the bases), by `Br.jBr_of_hdrH` on `jcHdr4H`.
* `JcSrcRepH` (`BlkRep.JcSrcRep` on the H-tower) and **`jcBlkRep_ofH`** (`BlkRep.jcBlkRep_of`'s twin): the block
  computation `jcBlkOC J mS bdig0 nB srcOC termOC` meets `JcBlkRepH` from `JcSrcRepH`, `Base.JcLenRepH`,
  `Base.JcTermRepH` (the last DISCHARGED by `Base.jcTermRepH` at `termOC := jcTermOCH tags cfg F nB`), at a `FirstOC`
  `F` (its rung `F.fH`); proof: `jcBlkRep_of`'s, pointwise at the stage's oracle.

Added premises (named, the schedule facts of `JRunHdr.jrun_knowledge_rt`): `hPm`, `hgeom`, `hdefA`, `hdefH`, `hdecS`,
`hL104`, and `hfitB` on traces of the H-tower; `hJt` (J's blocks carry the run's tags and configuration), `hjp`
(block `k`'s parameters are `J k`), `hhl` (block `k`'s header length is the schedule's).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Blk4`'s (constant family; the oracle-indexed parameters keep `P`,
`srcA`, `srcH`, move the first rung); the premise `JcBlkRepH` reduces to `JcBlkRep` at a constant family
(`Rep4.jcBlkRepH_const`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Hdr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`HdrOK` for J's replayed four-cut blocks on every trace of the H-tower**: block `k`'s prover (the adversary,
then `jcRep … k`) meets `HdrOK` at the schedule's fixed header length. -/
theorem jcHdr4H (key : Option Dig) (domain : List UInt8)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ)
    -- J's run schedule and the block shape facts (`jrun_knowledge_rt`'s)
    (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hL104 : 104 ≤ L)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (hfitB : ∀ G (T : JTrace E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G) j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    -- the replay's components (`jcRep_runH`)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    -- the blocks
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jBlkLen J mS cntA cntH) k) :
    ∀ G (T : ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G)
        (jBlockTower (liftH G) tags cfg (fH (liftH G))) (JT G) l (jcSegs Adv G)) k (hk : k < ZK60.J.blocks),
      HdrOK key domain (bi k).base.hdrLen G ((bi k).base.A.run G) (R G) k (T.st k).1 (T.blk k hk).fr := by
  intro G T k hk
  show HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr
  rw [hhl k]
  refine jhdrOK_of_replays Rt mtag mS cntA cntH hPm hgeom hdefA hdefH hdecS hL104 G T (hfitB G T) (bi k).A k hk ?_
  show (bi k).A.run G = _
  rw [hbiA k, jcProver_run]
  exact jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 G T k hk

/-- **`hBr` of `jrun_knowledge_4cNH`, DISCHARGED**: on every accepted run of the H-tower, block `k`'s replayed prover
passes J's block verifier with the first rung `fH (liftH G)`, and its records are the run's (`jBr_of_hdrH` on
`jcHdr4H`). -/
theorem jcBr4H (key : Option Dig) (domain : List UInt8)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ)
    (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hL104 : 104 ≤ L)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (hfitB : ∀ G (T : JTrace E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G) j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jBlkLen J mS cntA cntH) k) :
    JcBrH key domain E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) (fun k => (bi k).base) fH :=
  jBr_of_hdrH key domain E R I JT J tags cfg fH hJt l (jcSegs Adv) (fun k => (bi k).base) hjp
    (jcHdr4H key domain J tags cfg fH l Rt mtag mS cntA cntH hL104 hPm hgeom hdefA hdefH hdecS Adv hfitB stmtD0 hsd
      bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 bi hbiA hhl)

end Hdr

section RepOf

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The source part's premise on the H-tower** (`BlkRep.JcSrcRep` with the tower `jBlockTower (liftH G) tags cfg
(F.fH (liftH G))` at the stage's oracle). -/
def JcSrcRepH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2)) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (F.fH (liftH G))) s b
      j tr c tr' c'),
    (srcOC j Bk.fr ((R G).absorbStage j tr)).run G = Bk.sc

/-- **THE BLOCK'S COMPUTATION MEETS `JcBlkRepH`** (`jcBlkRep_of`'s twin on the H-tower of a `FirstOC`). -/
theorem jcBlkRep_ofH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (F.fH (liftH G))) s b j tr c tr'
        c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRepH R J tags cfg F mS nB)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (hsrc : JcSrcRepH R J tags cfg F srcOC)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hterm : JcTermRepH R J tags cfg F termOC) :
    JcBlkRepH R J tags cfg F.fH mS bdig0 (jcBlkOC J mS bdig0 nB srcOC termOC) := by
  intro G s b j hj tr c tr' c' Bk
  have hst : (R G).absorbStage j tr = runOps (liftH G) tr (jStageOps j (bdig0 j)) := by
    rw [hRs G]
    exact jStageAbsC_ops (liftH G) bdig0 j tr
  have hops := blockRun_ops (liftH G) J tags cfg (F.fH (liftH G)) mtag mS hPm (R G) s b j tr c tr' c' Bk
    (hd G s b j tr c tr' c' Bk)
  have htM := jc_tM (liftH G) J tags cfg (F.fH (liftH G)) mtag mS hPm (R G) s b j tr c tr' c' Bk
    (hd G s b j tr c tr' c' Bk)
  have hsplit := jcBlkOps_split (liftH G) J tags cfg (F.fH (liftH G)) mS Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  rw [hsplit, List.length_append] at hlen
  have hle1 : (jcPreOps J mS j Bk.fr).length ≤ nB j := by omega
  have hle2 : (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 ((jTowerTerm (liftH G) tags cfg
      (F.fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM)).length
      ≤ nB j := by
    omega
  have e1 : (jcOpsN (L := L) 2 tr (jStageOps j (bdig0 j))).run G = (R G).absorbStage j tr := by
    rw [jcOpsN_run G 2 tr _ (by simp [jStageOps]), hst]
  have e3 : (jcOpsN (L := L) (nB j) ((R G).absorbStage j tr) (jcPreOps J mS j Bk.fr)).run G = Bk.tM := by
    rw [jcOpsN_run G (nB j) _ _ hle1, htM]
  have e5 : (jcOpsN (L := L) (nB j) Bk.tM (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
      ((jTowerTerm (liftH G) tags cfg (F.fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
        Bk.proof).getD Bk.tM))).run G = tr' := by
    rw [jcOpsN_run G (nB j) _ _ hle2]
    refine Eq.trans ?_ hops.symm
    rw [hsplit, runOps_append, ← htM]
  simp only [jcBlkOC, OC.run_bind, e1, hsrc G s b j hj tr c tr' c' Bk, e3, hterm G s b j hj tr c tr' c' Bk, e5, OC.run]
  rw [hsplit]

/-- **`JcBlkRepH` with the terminal part DISCHARGED** (`Base.jcTermRepH` from the cap). -/
theorem jcBlkRep_ofH_term (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L SrcC FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (F.fH (liftH G))) s b j tr c tr'
        c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRepH R J tags cfg F mS nB)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (hsrc : JcSrcRepH R J tags cfg F srcOC) :
    JcBlkRepH R J tags cfg F.fH mS bdig0 (jcBlkOC J mS bdig0 nB srcOC (jcTermOCH tags cfg F nB)) :=
  jcBlkRep_ofH R J tags cfg F mtag mS hPm bdig0 hRs hd nB hnB srcOC hsrc _ (jcTermRepH R J tags cfg F mS nB hnB)

end RepOf

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `Blk4`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Hdr4
