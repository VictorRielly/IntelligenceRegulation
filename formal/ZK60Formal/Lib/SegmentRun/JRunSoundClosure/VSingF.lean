/-
D102 step 7, lane J7 closure (coordinator ruling on closure B's FINDING 13 (i)): **the single pass that also returns
every block's final operations**. `VSing.vSingOC` (and `FinJ.vOCJs`) keep, per block, only the operations BEFORE the
block (in its `JOut`); the operations after the last block, which OUT-C's run-rule windows read, are dropped. This file
adds a twin; `VSing.lean`, `FinJ.lean` and their gated lemmas are unchanged.

* `spStepF` / `spLoopF`: `VSing.spStep` / `spLoop` also recording, per block, the loop's operations AFTER the block;
  **`spLoopF_run`**: its value is `jcLoopOC`'s state, the same collected `JOut`s as `spLoop`, and block `j`'s final
  operations `((jcLoopOC … x (j + 1)).run G).2`;
* `outOCF`, **`vSingOCF`**: the single pass returning `((JOuts, OUT-C decode), per-block final operations, the
  operations after the last block)`;
* `jcFinOC … n segs`: the replay of the run through block `n - 1` returning its operations (the twin of `RepOC.jcRepOC`
  with the loop to `n` and the loop's operations in place of `tailOC`);
* **`vSingOCF_fst`** (the first component IS `vSingOC`'s value), **`vSingOCF_fin`** (block `k < nb`'s final operations
  are `jcFinOC … (k + 1)`'s value), **`vSingOCF_last`** (the operations after the last block are `jcFinOC … nb`'s
  value);
* at J: **`vOCJsF`** (`FinJ.vOCJs`'s twin), `vOCJsF_fst`, `vOCJsF_fin`, `vOCJsF_last`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over one block whose computation emits one squeeze, the twin records the
operations after it (`fxFinLoop`); failure fixture `fxFin_ne`: with a refusing frame decoder the recorded operations
are the ones before the block (no squeeze), so the record is the block's, not a constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre tailOC spLoop spLoop_run outOC vSingOC inPre_map)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ blkOCJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs)

/-! ## 1. The twin single pass -/

section Def

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **One block of the twin pass**: `VSing.spStep`, also recording the loop's operations after the block. -/
def spStepF (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (j : ℕ) (x : (Tr × List Op) × List JOut × List (List Op)) :
    OC (QB L) Dig ((Tr × List Op) × List JOut × List (List Op)) :=
  match segs[j + 1]? with
  | none => .ret (x.1, x.2.1 ++ [o0], x.2.2 ++ [x.1.2])
  | some raw => (posC x.1.1).bind fun p => (decFC j raw b p).bind fun od =>
    match od with
    | none => .ret (x.1, x.2.1 ++ [o0], x.2.2 ++ [x.1.2])
    | some d => (blkOC j d.1 x.1.1).bind fun z =>
        .ret ((z.2, x.1.2 ++ z.1), x.2.1 ++ [((x.1.2 ++ jStageOps j (bdig0 j), d.1.2), d.1.1)],
          x.2.2 ++ [x.1.2 ++ z.1])

/-- **The twin pass over the first `n` blocks.** -/
def spLoopF (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x : Tr × List Op) : ℕ → OC (QB L) Dig ((Tr × List Op) × List JOut × List (List Op))
  | 0 => .ret (x, [], [])
  | j + 1 => (spLoopF decFC posC b blkOC bdig0 o0 segs x j).bind (spStepF decFC posC b blkOC bdig0 o0 segs j)

/-- **The OUT-C decode of the twin pass**: `VSing.outOC`'s value, the per-block final operations, the operations after
the last block. -/
def outOCF (posC : Tr → OC (QB L) Dig Dig) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (b : Dig)
    (segs : List Bytes) (nb : ℕ) (y : (Tr × List Op) × List JOut × List (List Op)) :
    OC (QB L) Dig ((List JOut × Option Oo) × List (List Op) × List Op) :=
  (outOC posC decOutC b segs nb (y.1, y.2.1)).bind fun r => .ret (r, y.2.2, y.1.2)

/-- **THE TWIN SINGLE PASS**: `VSing.vSingOC`'s value with every block's final operations and the operations after the
last block. -/
def vSingOCF (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    OC (QB L) Dig ((List JOut × Option Oo) × List (List Op) × List Op) :=
  inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs ((List.replicate nb o0, none), List.replicate nb [], [])
    fun t0 x => (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs x nb).bind (outOCF posC decOutC (st0 t0) segs nb)

/-- **The run's operations through block `n - 1`** (`RepOC.jcRepOC`'s twin: the loop to `n`, then its operations). -/
def jcFinOC (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (n : ℕ) (segs : List Bytes) :
    OC (QB L) Dig (List Op) :=
  inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs [] fun t0 x =>
    (jcLoopOC decFC posC (st0 t0) blkOC segs x n).bind fun y => .ret y.2

end Def

/-! ## 2. Values -/

section Val

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The twin pass's value**: `jcLoopOC`'s state, `VSing.spLoop`'s collected `JOut`s, and block `j`'s final
operations `((jcLoopOC … x (j + 1)).run G).2`, for every `j < n`. -/
theorem spLoopF_run (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G
      = ((jcLoopOC decFC posC b blkOC segs x n).run G,
          (List.range n).map (fun j =>
            (tailOC decFC posC b bdig0 o0 segs j ((jcLoopOC decFC posC b blkOC segs x j).run G)).run G),
          (List.range n).map (fun j => ((jcLoopOC decFC posC b blkOC segs x (j + 1)).run G).2))
  | 0 => rfl
  | n + 1 => by
    rw [spLoopF, OC.run_bind, spLoopF_run G decFC posC b blkOC bdig0 o0 segs x n]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [jcLoopOC, OC.run_bind]
    unfold spStepF tailOC
    rcases segs[n + 1]? with _ | raw
    · rfl
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC ((jcLoopOC decFC posC b blkOC segs x n).run G).1).run G)).run G with _ | d
      · rfl
      · dsimp only
        rw [OC.run_bind, OC.run_bind]
        rfl

/-- **The first component is `VSing.vSingOC`'s value.** -/
theorem vSingOCF_fst (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).1
      = (vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G := by
  refine inPre_map G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ _ _ Prod.fst rfl ?_
  intro t0 x
  rw [OC.run_bind, OC.run_bind, spLoopF_run, spLoop_run]
  unfold outOCF
  rw [OC.run_bind]
  rfl

/-- **Block `k`'s final operations** (`k < nb`) are `jcFinOC … (k + 1)`'s value: the run's operations through block
`k`. -/
theorem vSingOCF_fin (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (k : ℕ) (hk : k < nb) :
    ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.1.getD
        k []
      = (jcFinOC domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC (k + 1) segs).run G := by
  refine inPre_map G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ _ _ (fun r : (List JOut × Option Oo) × List (List Op) × List Op => r.2.1.getD k [])
    (by simp [List.getD_eq_getElem?_getD, hk]) ?_
  intro t0 x
  rw [OC.run_bind, OC.run_bind, spLoopF_run]
  unfold outOCF
  rw [OC.run_bind]
  dsimp only [OC.run]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- **The operations after the last block** are `jcFinOC … nb`'s value (what OUT-C's windows read). -/
theorem vSingOCF_last (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.2
      = (jcFinOC domain key hdr inOps inLen stmtD0 st0 posC decInC decFC blkOC nb segs).run G := by
  refine inPre_map G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ _ _ (fun r : (List JOut × Option Oo) × List (List Op) × List Op => r.2.2) rfl ?_
  intro t0 x
  rw [OC.run_bind, OC.run_bind, spLoopF_run]
  unfold outOCF
  rw [OC.run_bind]
  rfl

end Val

/-! ## 3. At J -/

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`FinJ.vOCJs`'s twin**: J's single pass also returning every block's final operations and the operations after
the last block. -/
noncomputable def vOCJsF (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart)
    (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    OC (QB L) Dig ((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op) :=
  vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
    (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) (blkOCJ J V.blockDigest nB d0 tags cfg F) o0 blocks
    (decOutOC V) segs

/-- The twin's first component is `FinJ.vOCJs`'s value. -/
theorem vOCJsF_fst (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).1
      = (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G :=
  vSingOCF_fst G domain key hdr _ _ _ _ _ _ _ _ _ o0 blocks _ segs

/-- Block `k`'s final operations at J (`k < 26`). -/
theorem vOCJsF_fin (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (k : ℕ) (hk : k < blocks) :
    ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).2.1.getD k []
      = (jcFinOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC (decInJ Vi p V)
          (fun j r b q => decFrameOC V j r b q) (blkOCJ J V.blockDigest nB d0 tags cfg F) (k + 1) segs).run G :=
  vSingOCF_fin G domain key hdr _ _ _ _ _ _ _ _ _ o0 blocks _ segs k hk

/-- The operations after J's last block. -/
theorem vOCJsF_last (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).2.2
      = (jcFinOC domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state posOC (decInJ Vi p V)
          (fun j r b q => decFrameOC V j r b q) (blkOCJ J V.blockDigest nB d0 tags cfg F) blocks segs).run G :=
  vSingOCF_last G domain key hdr _ _ _ _ _ _ _ _ _ o0 blocks _ segs

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's twin pass over one block: a free position tag, the frame decoder `dec`, a block computation that
emits one squeeze. -/
def fxFinLoop (dec : ℕ → List UInt8 → Dig → Dig → OC (QB 64) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (x : Tr × List Op) : OC (QB 64) Dig ((Tr × List Op) × List JOut × List (List Op)) :=
  spLoopF dec (fun _ => .ret zeroDig) zeroDig (fun _ _ t => .ret ([Op.squeeze], t)) (fun _ => zeroDig)
    (([], none), ncCore) [[], []] x 1

/-- **The twin records the operations after the block** (with the block's squeeze). -/
theorem fxFinLoop_run (G : QB 64 → Dig) (x : Tr × List Op) :
    ((fxFinLoop (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G).2.2 = [x.2 ++ [Op.squeeze]] := by
  simp [fxFinLoop, spLoopF, spStepF, OC.run_bind, OC.run]

/-- **Failure fixture**: with a refusing frame decoder the recorded operations are the ones before the block. -/
theorem fxFin_ne (G : QB 64 → Dig) (x : Tr × List Op) :
    ((fxFinLoop (fun _ _ _ _ => .ret none) x).run G).2.2 = [x.2] := by
  simp [fxFinLoop, spLoopF, spStepF, OC.run_bind, OC.run]

/-- The component's non-vacuity (gate convention): the twin over one block records the operations after the block's
squeeze; with a refusing decoder it records the operations before the block, which differ. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr × List Op
  premises _ := True
  honestAccepts x := (∀ G : QB 64 → Dig,
      ((fxFinLoop (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G).2.2 = [x.2 ++ [Op.squeeze]])
    ∧ (∀ G : QB 64 → Dig, ((fxFinLoop (fun _ _ _ _ => .ret none) x).run G).2.2 = [x.2])
    ∧ [x.2 ++ [Op.squeeze]] ≠ [x.2]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(PosOC.tr0, []), trivial, fun G => fxFinLoop_run G _, fun G => fxFin_ne G _, by simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF
