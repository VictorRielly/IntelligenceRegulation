/-
Profile J v2 (D109), the J7 bundle at S, item 2 (part): **FINDING 22's check (A) at the generic trace layer**: the
rung gate holds, with equality at its bounds, wherever the recording pass replays an accepted run whose block tower is
`SBVer.jBlockTowerG` at any later chains `LC` (S: `laterChainR lrV2`). Twin of `SBGate`'s section on v1 traces, over
`SBTrace.JTraceG`, `preOpsG`, `jBlkOpsG`.

* **`PassRepG`** (the bridge's conclusion per block at the generic trace), `blkLen_traceG`, `framePre_leG`,
  `preOps_succ_lengthG`;
* **`passRep_lo_eqG`**, **`passRep_hi_eqG`**: EXACT equalities with `WdOkJ.loJ` / `hiJ` (`SBTrace.jpre_lengthG`);
* **`gateR_of_traceG`**: `RungGJ.GateR` at `lo := loJ`, `hi := hiJ`, any cap `nB j ≥ jBlkLen j`, any rekey predicate
  `false` everywhere, from `PassRepG` at blocks `j ≤ k`; **`gateR_tightG`**: at `lo := loJ + 1` the gate FAILS;
* **`jBr_of_replaysG`**: the bridge `SBBr.JcBrHG` from the block provers' replays (`SBTrace.ReplaysG`) at the fixed
  header lengths `Rt.hdrLen (jBlkLen …) k` (`jhdrOK_of_replaysG` into `jBr_of_hdrG`; twin of the `hHdr` step of
  `JRunHdr.jrun_knowledge_rt`).

No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBGate`'s (the replay-shaped output meets the gate at `lo = hi = 2` and
fails it at `lo = 3`; the gate predicate is the same).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBGate
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBGateS

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (loJ hiJ)
open ZK60.Lib.SegmentRun.JTower (fits_opItems)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Circuit (GF)

section Rep

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof Oo : Type}
  {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **The pass replays the trace at block `j`**: block `j`'s `JOut` in the pass output `o` is the run's operations
before block `j` with block `j`'s two stage absorbs and the frame the run decoded, and the pass's per-block operations
for block `j` are the run's operations before block `j + 1`. -/
def PassRepG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (j : ℕ) (hj : j < ZK60.J.blocks) : Prop :=
  o.1.1.1.getD j o0 = ((preOpsG Rt mS T j ++ jStageOps j (Rt.bdig G j), (T.blk j hj).fr.2), (T.blk j hj).fr.1)
  ∧ o.1.2.1.getD j [] = preOpsG Rt mS T (j + 1)

variable (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
  (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
  (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
  (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
    (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
      ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)

include hdefA hdefH hdecS in
/-- Block `j`'s operations on a trace have the fixed count `jBlkLen j`. -/
theorem blkLen_traceG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj)).length = jBlkLen J mS cntA cntH j := by
  obtain ⟨hsl, hrd⟩ := hdecS G j _ _ _ _ _ (T.blk j hj).hdec
  exact blockRun_ops_lengthG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS cntA cntH hdefA hdefH (R G) (segs G) _ j _ _ _ _
    (T.blk j hj) hsl hrd

include hdefA hdefH hdecS in
/-- Block `j`'s frame operations (the first part of `jBlkOps`) are at most `jBlkLen j`. -/
theorem framePre_leG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (jcPreOps J mS j (T.blk j hj).fr).length ≤ jBlkLen J mS cntA cntH j := by
  have e := blkLen_traceG mS cntA cntH hdefA hdefH hdecS T j hj
  rw [jcBlkOps_splitG, List.length_append] at e
  omega

include hdefA hdefH hdecS in
/-- The run's operations before block `j + 1`: those before block `j`, two stage absorbs, block `j`'s. -/
theorem preOps_succ_lengthG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (preOpsG Rt mS T (j + 1)).length = (preOpsG Rt mS T j).length + 2 + jBlkLen J mS cntA cntH j := by
  rw [preOpsG_succ Rt mS T j hj, List.length_append, List.length_append,
    blkLen_traceG mS cntA cntH hdefA hdefH hdecS T j hj]
  simp only [jStageOps, List.length_cons, List.length_nil]
  omega

include hdefA hdefH hdecS in
/-- **The lower bound is the honest count**: under `PassRep`, block `k`'s `JOut` carries exactly `loJ k` operations. -/
theorem passRep_lo_eqG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRepG Rt mS T o0 o k hk) :
    (o.1.1.1.getD k o0).1.1.length = loJ Rt (jBlkLen J mS cntA cntH) k := by
  rw [h.1]
  show (preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k)).length = Rt.hdrLen (jBlkLen J mS cntA cntH) k
  rw [List.length_append, jpre_lengthG Rt mS cntA cntH hdefA hdefH hdecS T k hk.le, JRt.hdrLen]
  simp only [jStageOps, List.length_cons, List.length_nil]

include hdefA hdefH hdecS in
/-- **The upper bound is the honest count**: under `PassRep`, block `k`'s per-block operations plus the terminal
room `2` are exactly `hiJ k`. -/
theorem passRep_hi_eqG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRepG Rt mS T o0 o k hk) :
    (o.1.2.1.getD k []).length + 2 = hiJ Rt (jBlkLen J mS cntA cntH) k := by
  rw [h.2]
  show (preOpsG Rt mS T (k + 1)).length + 2 = Rt.hdrLen (jBlkLen J mS cntA cntH) (k + 1)
  rw [jpre_lengthG Rt mS cntA cntH hdefA hdefH hdecS T (k + 1) hk, JRt.hdrLen]

include hdefA hdefH hdecS in
/-- **FINDING 22's CHECK (A)**: wherever the pass replays the trace at blocks `0 … k`, the rung gate holds at
`lo := loJ`, `hi := hiJ`, a cap `nB j ≥ jBlkLen j` and a rekey predicate that is `false` everywhere. -/
theorem gateR_of_traceG (hL104 : 104 ≤ L) (hL64 : L < 2 ^ 64) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) (fun _ => 23) (T.blk j hj),
      op.len ≤ L)
    (nB : ℕ → ℕ) (hnB : ∀ j, jBlkLen J (fun _ => 23) cntA cntH j ≤ nB j)
    (Rk : List UInt8 → Bool) (hRk : ∀ l, Rk l = false) (kR : Option Dig) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (hrep : ∀ j (hj : j < ZK60.J.blocks), j ≤ k → PassRepG Rt (fun _ => 23) T o0 o j hj) :
    GateR (L := L) Rk kR J nB (loJ Rt (jBlkLen J (fun _ => 23) cntA cntH))
      (hiJ Rt (jBlkLen J (fun _ => 23) cntA cntH)) o0 k o := by
  have hk' := hrep k hk le_rfl
  refine ⟨(passRep_lo_eqG Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk hk').ge, ?_, ?_, ?_, ?_⟩
  · intro j hjk
    have hj : j < ZK60.J.blocks := lt_trans hjk hk
    have hj' := hrep j hj hjk.le
    right
    have hfr := framePre_leG (fun _ => 23) cntA cntH hdefA hdefH hdecS T j hj
    have hsu := preOps_succ_lengthG Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T j hj
    have hn := hnB j
    rw [hj'.1, hj'.2]
    refine ⟨hfr.trans hn, ?_⟩
    show (preOpsG Rt (fun _ => 23) T (j + 1)).length
      ≤ (preOpsG Rt (fun _ => 23) T j ++ jStageOps j (Rt.bdig G j)).length
        + (jcPreOps J (fun _ => 23) j (T.blk j hj).fr).length + nB j
    rw [List.length_append, hsu]
    simp only [jStageOps, List.length_cons, List.length_nil]
    omega
  · rw [hk'.1]
    exact (framePre_leG (fun _ => 23) cntA cntH hdefA hdefH hdecS T k hk).trans (hnB k)
  · exact (passRep_hi_eqG Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk hk').le
  · rw [hk'.2]
    refine fits_opItems Rk L hL64 kR 0 _ (fun op hop => jpre_fitG Rt (fun _ => 23) hL104 T hfitB (k + 1) op
      (List.mem_append_left _ hop)) (fun l' x _ h => ?_)
    rw [hRk l'] at h
    exact Bool.false_ne_true h.1

include hdefA hdefH hdecS in
/-- **The gate's lower bound is tight**: at `lo := loJ + 1` a replaying pass FAILS the gate, so the honest value is
exactly `loJ` (the gate is not met with slack it does not need). -/
theorem gateR_tightG {G : QB L → Dig} (T : JTraceG E R I JT J LC tags cfg fH l segs G)
    (nB : ℕ → ℕ) (Rk : List UInt8 → Bool) (kR : Option Dig) (hi : ℕ → ℕ) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRepG Rt (fun _ => 23) T o0 o k hk) :
    ¬ GateR (L := L) Rk kR J nB (fun j => loJ Rt (jBlkLen J (fun _ => 23) cntA cntH) j + 1) hi o0 k o := by
  rintro ⟨hlo, -⟩
  have e := passRep_lo_eqG Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk h
  have hlo' : loJ Rt (jBlkLen J (fun _ => 23) cntA cntH) k + 1 ≤ (o.1.1.1.getD k o0).1.1.length := hlo
  omega

end Rep

/-! ## The bridge from the replays -/

section BrRep

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`JcBrHG` from the replays**: if every block's prover replays the run (`ReplaysG`) and has the schedule's fixed
header length, the bridge holds at the later chains `LC` (`jhdrOK_of_replaysG`, `SBBr.jBr_of_hdrG`). -/
theorem jBr_of_replaysG (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hL104 : 104 ≤ L)
    (hfitB : ∀ G (T : JTraceG E R I JT J LC tags cfg fH l segs G) j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hhl : ∀ k, (bi k).hdrLen = Rt.hdrLen (jBlkLen J mS cntA cntH) k)
    (hRp : ∀ G (T : JTraceG E R I JT J LC tags cfg fH l segs G) k (hk : k < ZK60.J.blocks),
      ReplaysG Rt mS (bi k).A G T k hk) :
    SBBr.JcBrHG LC key domain E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => SBVer.jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs bi fH :=
  SBBr.jBr_of_hdrG LC key domain E R I JT J tags cfg fH hJt l segs bi hjp (fun G T k hk => by
    rw [hhl k]
    exact jhdrOK_of_replaysG Rt mS cntA cntH hM hgeom hdefA hdefH hdecS hL104 G T (hfitB G T) (bi k).A k hk
      (hRp G T k hk))

end BrRep

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBGate.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBGate.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBGateS
