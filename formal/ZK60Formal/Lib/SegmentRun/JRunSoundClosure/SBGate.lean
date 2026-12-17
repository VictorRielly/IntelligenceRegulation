/-
Profile J v2 (D109; D108), the J7 bundle at S, item 2 (part): **FINDING 22's check (A) in Lean: the rung gate holds,
with equality at its bounds, wherever the recording pass replays an accepted run**.

`RungGJ.GateR` gates block `k`'s rung heads on the pass's own output. The rung covers (`hcFirst`, `hcLater`) read those
heads, so the gate must hold on every accepted run the bound counts. This file proves it from the pass-to-trace bridge's
conclusion, stated per block as **`PassRep`**: block `j`'s `JOut` in the pass output is the run's operations before
block `j` with its two stage absorbs and the frame the run decoded (`JRunHdr.Replays`' value), and the pass's per-block
operations for block `j` are the run's operations before block `j + 1`.

* `blkLen_trace` (`JRunHdr.blockRun_ops_length` at a trace), `framePre_le` (block `j`'s frame operations, the first
  part of `jBlkOps` by `BlkRep.jcBlkOps_split`, are at most `jBlkLen j`), `preOps_succ_length`;
* **`passRep_lo_eq`**, **`passRep_hi_eq`**: under `PassRep`, block `k`'s `JOut` carries EXACTLY `WdOkJ.loJ k`
  operations and its per-block operations plus `2` are EXACTLY `WdOkJ.hiJ k` (`JRunHdr.jpre_length`);
* **`gateR_of_trace`**: `GateR` at `lo := loJ`, `hi := hiJ`, any cap `nB j ≥ jBlkLen j`, any rekey predicate that is
  `false` everywhere (the ruling `Rm := fun _ => false`), from `PassRep` at blocks `j ≤ k`, the decoder's shape and
  table counts (`hdefA`, `hdefH`, `hdecS`, as `jpre_length`), the blocks' fits (`hfitB`, as `jpre_fit`), `104 ≤ L`,
  `L < 2^64`;
* **`gateR_tight`**: at `lo := loJ + 1` the gate FAILS under `PassRep` (so `loJ` is the exact honest value, no slack);
* **`rungHdG_eq`**: under the gate the gated heads are `RungHdJ.rungHd`.

`PassRep` is the conclusion of the bridge `hBr` (next item: the rule-`lrV2` pass decodes the trace's frames and its
block computation replays them); no premise here carries a conclusion of the bundle. No probability bound; the constant
is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a replay-shaped output (block `0`'s `JOut` with the two stage absorbs,
per-block operations empty) meets the gate at `lo 0 = 2`, `hi 0 = 2`, and fails it at `lo 0 = 3` (the failure
control: the bound is exact).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungGJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdOkJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBGate

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps jcBlkOps_split ncJP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPassJ (NBo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (GateR rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungHdJ (rungHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (loJ hiJ)
open ZK60.Lib.SegmentRun.JTower (fits_opItems)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-! ## 1. The gate from operation counts (no trace, no tower) -/

section Core

variable {L : ℕ} {SrcC FP Oo : Type}

/-- **THE GATE FROM THE RUN'S OPERATION COUNTS** (generic: no trace and no tower; the S instance supplies the counts
from its own trace layer). If the pass's block `j` output is `(P j ++ st j, frame j)` and its per-block operations are
`P (j + 1)` for `j ≤ k`, the run's operations before block `j` number `c0 + jBlksLen bl j`, the stage absorbs number
`2`, block `j`'s frame operations are at most `bl j ≤ nB j`, and the operations before block `k + 1` fit `L`, then the
gate holds at `lo k = c0 + jBlksLen bl k + 2`, `hi k = c0 + jBlksLen bl (k + 1) + 2` for a rekey predicate that is
`false` everywhere. -/
theorem gateR_of_ops (J : ℕ → JParams SrcC FP) (P st : ℕ → List Op) (fr : ℕ → Core × Option (List UInt8))
    (c0 : ℕ) (bl nB : ℕ → ℕ) (hL64 : L < 2 ^ 64) (Rk : List UInt8 → Bool) (hRk : ∀ l, Rk l = false)
    (kR : Option Dig) (o0 : JOut) (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ)
    (hP : ∀ j, j ≤ k + 1 → (P j).length = c0 + jBlksLen bl j) (hSt : ∀ j, (st j).length = 2)
    (hFr : ∀ j, j ≤ k → (jcPreOps J (fun _ => 23) j (fr j)).length ≤ bl j) (hnB : ∀ j, bl j ≤ nB j)
    (hfit : ∀ op ∈ P (k + 1), op.len ≤ L)
    (hO : ∀ j, j ≤ k → o.1.1.1.getD j o0 = ((P j ++ st j, (fr j).2), (fr j).1) ∧ o.1.2.1.getD j [] = P (j + 1)) :
    GateR (L := L) Rk kR J nB (fun j => c0 + jBlksLen bl j + 2) (fun j => c0 + jBlksLen bl (j + 1) + 2) o0 k o := by
  have hk := hO k le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show c0 + jBlksLen bl k + 2 ≤ (o.1.1.1.getD k o0).1.1.length
    rw [hk.1]
    show c0 + jBlksLen bl k + 2 ≤ (P k ++ st k).length
    rw [List.length_append, hP k (Nat.le_succ k), hSt k]
  · intro j hjk
    have hj := hO j hjk.le
    right
    rw [hj.1, hj.2]
    have hf := hFr j hjk.le
    have hn := hnB j
    refine ⟨hf.trans hn, ?_⟩
    show (P (j + 1)).length ≤ (P j ++ st j).length + (jcPreOps J (fun _ => 23) j (fr j)).length + nB j
    rw [List.length_append, hP (j + 1) (by omega), hP j (by omega), hSt j]
    show c0 + (jBlksLen bl j + (2 + bl j)) ≤ c0 + jBlksLen bl j + 2 + _ + nB j
    omega
  · rw [hk.1]
    exact (hFr k le_rfl).trans (hnB k)
  · show (o.1.2.1.getD k []).length + 2 ≤ c0 + jBlksLen bl (k + 1) + 2
    rw [hk.2, hP (k + 1) le_rfl]
  · rw [hk.2]
    refine fits_opItems Rk L hL64 kR 0 _ hfit (fun l' x _ h => ?_)
    rw [hRk l'] at h
    exact Bool.false_ne_true h.1

/-- **The lower bound is exact** (generic): at `lo k + 1` the gate FAILS on such an output. -/
theorem gateR_tight_ops (J : ℕ → JParams SrcC FP) (P st : ℕ → List Op) (fr : ℕ → Core × Option (List UInt8))
    (c0 : ℕ) (bl nB : ℕ → ℕ) (Rk : List UInt8 → Bool) (kR : Option Dig) (hi : ℕ → ℕ) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ)
    (hPk : (P k).length = c0 + jBlksLen bl k) (hSt : (st k).length = 2)
    (hO : o.1.1.1.getD k o0 = ((P k ++ st k, (fr k).2), (fr k).1)) :
    ¬ GateR (L := L) Rk kR J nB (fun j => c0 + jBlksLen bl j + 2 + 1) hi o0 k o := by
  rintro ⟨hlo, -⟩
  rw [hO] at hlo
  have e : (P k ++ st k).length = c0 + jBlksLen bl k + 2 := by rw [List.length_append, hPk, hSt]
  change c0 + jBlksLen bl k + 2 + 1 ≤ (P k ++ st k).length at hlo
  omega

end Core

/-! ## 2. At a trace of the v1 tower (`JRunHdr.JTrace`) -/

section Rep

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof Oo : Type}
  {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **The pass replays the trace at block `j`**: block `j`'s `JOut` in the pass output `o` is the run's operations
before block `j` with block `j`'s two stage absorbs and the frame the run decoded, and the pass's per-block operations
for block `j` are the run's operations before block `j + 1`. -/
def PassRep (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (j : ℕ) (hj : j < ZK60.J.blocks) : Prop :=
  o.1.1.1.getD j o0 = ((Rt.preOps mS T j ++ jStageOps j (Rt.bdig G j), (T.blk j hj).fr.2), (T.blk j hj).fr.1)
  ∧ o.1.2.1.getD j [] = Rt.preOps mS T (j + 1)

variable (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
  (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
  (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
  (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
    (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
      ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)

include hdefA hdefH hdecS in
/-- Block `j`'s operations on a trace have the fixed count `jBlkLen j`. -/
theorem blkLen_trace {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (jBlkOps (liftH G) J tags cfg first mS (T.blk j hj)).length = jBlkLen J mS cntA cntH j := by
  obtain ⟨hsl, hrd⟩ := hdecS G j _ _ _ _ _ (T.blk j hj).hdec
  exact blockRun_ops_length (liftH G) J tags cfg first mS cntA cntH hdefA hdefH (R G) (segs G) _ j _ _ _ _
    (T.blk j hj) hsl hrd

include hdefA hdefH hdecS in
/-- Block `j`'s frame operations (the first part of `jBlkOps`) are at most `jBlkLen j`. -/
theorem framePre_le {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (jcPreOps J mS j (T.blk j hj).fr).length ≤ jBlkLen J mS cntA cntH j := by
  have e := blkLen_trace mS cntA cntH hdefA hdefH hdecS T j hj
  rw [jcBlkOps_split, List.length_append] at e
  omega

include hdefA hdefH hdecS in
/-- The run's operations before block `j + 1`: those before block `j`, two stage absorbs, block `j`'s. -/
theorem preOps_succ_length {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (j : ℕ)
    (hj : j < ZK60.J.blocks) :
    (Rt.preOps mS T (j + 1)).length = (Rt.preOps mS T j).length + 2 + jBlkLen J mS cntA cntH j := by
  rw [Rt.preOps_succ mS T j hj, List.length_append, List.length_append,
    blkLen_trace mS cntA cntH hdefA hdefH hdecS T j hj]
  simp only [jStageOps, List.length_cons, List.length_nil]
  omega

include hdefA hdefH hdecS in
/-- **The lower bound is the honest count**: under `PassRep`, block `k`'s `JOut` carries exactly `loJ k` operations. -/
theorem passRep_lo_eq {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRep Rt mS T o0 o k hk) :
    (o.1.1.1.getD k o0).1.1.length = loJ Rt (jBlkLen J mS cntA cntH) k := by
  rw [h.1]
  show (Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k)).length = Rt.hdrLen (jBlkLen J mS cntA cntH) k
  rw [List.length_append, jpre_length Rt mS cntA cntH hdefA hdefH hdecS T k hk.le, JRt.hdrLen]
  simp only [jStageOps, List.length_cons, List.length_nil]

include hdefA hdefH hdecS in
/-- **The upper bound is the honest count**: under `PassRep`, block `k`'s per-block operations plus the terminal
room `2` are exactly `hiJ k`. -/
theorem passRep_hi_eq {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRep Rt mS T o0 o k hk) :
    (o.1.2.1.getD k []).length + 2 = hiJ Rt (jBlkLen J mS cntA cntH) k := by
  rw [h.2]
  show (Rt.preOps mS T (k + 1)).length + 2 = Rt.hdrLen (jBlkLen J mS cntA cntH) (k + 1)
  rw [jpre_length Rt mS cntA cntH hdefA hdefH hdecS T (k + 1) hk, JRt.hdrLen]

include hdefA hdefH hdecS in
/-- **FINDING 22's CHECK (A)**: wherever the pass replays the trace at blocks `0 … k`, the rung gate holds at
`lo := loJ`, `hi := hiJ`, a cap `nB j ≥ jBlkLen j` and a rekey predicate that is `false` everywhere. -/
theorem gateR_of_trace (hL104 : 104 ≤ L) (hL64 : L < 2 ^ 64) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first (fun _ => 23) (T.blk j hj),
      op.len ≤ L)
    (nB : ℕ → ℕ) (hnB : ∀ j, jBlkLen J (fun _ => 23) cntA cntH j ≤ nB j)
    (Rk : List UInt8 → Bool) (hRk : ∀ l, Rk l = false) (kR : Option Dig) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (hrep : ∀ j (hj : j < ZK60.J.blocks), j ≤ k → PassRep Rt (fun _ => 23) T o0 o j hj) :
    GateR (L := L) Rk kR J nB (loJ Rt (jBlkLen J (fun _ => 23) cntA cntH))
      (hiJ Rt (jBlkLen J (fun _ => 23) cntA cntH)) o0 k o := by
  have hk' := hrep k hk le_rfl
  refine ⟨(passRep_lo_eq Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk hk').ge, ?_, ?_, ?_, ?_⟩
  · intro j hjk
    have hj : j < ZK60.J.blocks := lt_trans hjk hk
    have hj' := hrep j hj hjk.le
    right
    have hfr := framePre_le (fun _ => 23) cntA cntH hdefA hdefH hdecS T j hj
    have hsu := preOps_succ_length Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T j hj
    have hn := hnB j
    rw [hj'.1, hj'.2]
    refine ⟨hfr.trans hn, ?_⟩
    show (Rt.preOps (fun _ => 23) T (j + 1)).length
      ≤ (Rt.preOps (fun _ => 23) T j ++ jStageOps j (Rt.bdig G j)).length
        + (jcPreOps J (fun _ => 23) j (T.blk j hj).fr).length + nB j
    rw [List.length_append, hsu]
    simp only [jStageOps, List.length_cons, List.length_nil]
    omega
  · rw [hk'.1]
    exact (framePre_le (fun _ => 23) cntA cntH hdefA hdefH hdecS T k hk).trans (hnB k)
  · exact (passRep_hi_eq Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk hk').le
  · rw [hk'.2]
    refine fits_opItems Rk L hL64 kR 0 _ (fun op hop => jpre_fit Rt (fun _ => 23) hL104 T hfitB (k + 1) op
      (List.mem_append_left _ hop)) (fun l' x _ h => ?_)
    rw [hRk l'] at h
    exact Bool.false_ne_true h.1

include hdefA hdefH hdecS in
/-- **The gate's lower bound is tight**: at `lo := loJ + 1` a replaying pass FAILS the gate, so the honest value is
exactly `loJ` (the gate is not met with slack it does not need). -/
theorem gateR_tight {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G)
    (nB : ℕ → ℕ) (Rk : List UInt8 → Bool) (kR : Option Dig) (hi : ℕ → ℕ) (o0 : JOut)
    (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : PassRep Rt (fun _ => 23) T o0 o k hk) :
    ¬ GateR (L := L) Rk kR J nB (fun j => loJ Rt (jBlkLen J (fun _ => 23) cntA cntH) j + 1) hi o0 k o := by
  rintro ⟨hlo, -⟩
  have e := passRep_lo_eq Rt (fun _ => 23) cntA cntH hdefA hdefH hdecS T o0 o k hk h
  have hlo' : loJ Rt (jBlkLen J (fun _ => 23) cntA cntH) k + 1 ≤ (o.1.1.1.getD k o0).1.1.length := hlo
  omega

end Rep

/-! ## 2. The gated heads under the gate -/

section Heads

variable {L : ℕ} {SrcC FP Oo : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- **Under the gate the gated rung heads are `RungHdJ.rungHd`.** -/
theorem rungHdG_eq (S : Steps (ItF R Ks L)) (kO : Dig) (hk : Ks (some kO)) (W : UInt64 → ℕ)
    (sHd sEnt nH mH : ℕ) (key : Option Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (lo hi : ℕ → ℕ) (o0 : JOut)
    (k : ℕ) (o : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op))
    (hg : GateR (L := L) R key J nB lo hi o0 k o) :
    rungHdG R Ks S kO hk W sHd sEnt nH mH key J nB lo hi o0 k o = rungHd R Ks S kO hk W sHd sEnt nH mH k o := by
  unfold rungHdG
  exact ite_cond_eq_true _ _ (eq_true hg)

end Heads

/-! ## 3. Non-vacuity -/

section NonVac

/-- A replay-shaped output: block `0`'s `JOut` carries the two stage absorbs (empty run before it), no per-block
operations, no records. -/
def fxOutR : ((List JOut × Unit) × List (List Op) × List Op) × List (List Op) :=
  ((([((jStageOps 0 zeroDig, none), ncCore)], ()), [], []), [])

/-- The component's non-vacuity: the replay-shaped output meets the gate at `lo 0 = 2` (the two stage absorbs) and
`hi 0 = 2`, and fails it at `lo 0 = 3` (failure control: the bound is exact). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ((List JOut × Unit) × List (List Op) × List Op) × List (List Op)
  premises o := o = fxOutR
  honestAccepts o := GateR (L := 64) (fun _ => false) none (fun _ => ncJP) (fun _ => 1000) (fun _ => 2)
      (fun _ => 2) ((([] : List Op), none), ncCore) 0 o
    ∧ ¬ GateR (L := 64) (fun _ => false) none (fun _ => ncJP) (fun _ => 1000) (fun _ => 3) (fun _ => 2)
      ((([] : List Op), none), ncCore) 0 o

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxOutR, rfl, ⟨le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, le_refl _, ?_⟩, ?_⟩
  · decide +kernel
  · intro t ht
    cases ht
  · rintro ⟨h, -⟩
    revert h
    decide +kernel

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBGate
