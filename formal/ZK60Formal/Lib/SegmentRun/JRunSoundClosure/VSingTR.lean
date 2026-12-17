/-
FINDING 21 (a), the tower operation record, part 5: **the value of the recording pass's per-block record**.

* `recOC … j y`: block `j`'s record from the loop's state `y` (its position tag and frame decoder asked, then the
  recording block computation; `[]` when the frame is absent or refused);
* **`spLoopT_rec`**: the recording loop's records are `recOC j` at the state `(jcLoopOC … x j).run G` of the loop at
  `prj ∘ blkOCT`, for every `j < n`;
* `jcRecOC … k`: the replay of the run before block `k`, then block `k`'s record (the twin of `VSingF.jcFinOC`);
  **`vSingOCT_rec`**: block `k < nb`'s record in the pass's output is `jcRecOC … k`'s value;
* at J: **`vOCJsTG_rec`** / `vOCJsT_rec` (`au` and the decoders generic; the loop's block computation is `prj ∘ blkOCJT au`, which at `jcAuthOC` is
  `blkOCJ`, `TwTerm.prj_blkOCJT`).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the one-block fixture of `VSingT`, `recOC 0` at the loop's
start records the block's squeeze when the frame is decoded (`fxRec_dec`); failure fixture `fxRec_ref`: with a
refusing decoder it records `[]`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre inPre_map)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spLoopF spLoopF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **Block `j`'s record from the loop's state `y`.** -/
def recOC (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (segs : List Bytes)
    (j : ℕ) (y : Tr × List Op) : OC (QB L) Dig (List Op) :=
  match segs[j + 1]? with
  | none => .ret []
  | some raw => (posC y.1).bind fun p => (decFC j raw b p).bind fun od =>
    match od with
    | none => .ret []
    | some d => (blkOCT j d.1 y.1).bind fun z => .ret z.2

/-- The loop's block computation: the projection of the recording one. -/
def prjB (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr) :=
  fun j fr t => prj (blkOCT j fr t)

variable (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
  (o0 : JOut) (segs : List Bytes)

/-- The recording loop's state is the loop's. -/
theorem spLoopT_fst (x : Tr × List Op) (n : ℕ) :
    ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1
      = (spLoopF decFC posC b (prjB blkOCT) bdig0 o0 segs x n).run G := by
  rw [← spLoopT_proj decFC posC b blkOCT (prjB blkOCT) (fun _ _ _ => rfl) bdig0 o0 segs x n, OC.run_bind]
  rfl

/-- **The recording loop's records** are `recOC j` at the loop's states. -/
theorem spLoopT_rec (x : Tr × List Op) : ∀ n,
    ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).2
      = (List.range n).map fun j =>
          (recOC decFC posC b blkOCT segs j ((jcLoopOC decFC posC b (prjB blkOCT) segs x j).run G)).run G
  | 0 => rfl
  | n + 1 => by
    have h1 : ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1
        = (jcLoopOC decFC posC b (prjB blkOCT) segs x n).run G := by
      rw [spLoopT_fst, spLoopF_run]
    rw [List.range_succ, List.map_append, List.map_singleton, ← spLoopT_rec x n, spLoopT, OC.run_bind]
    generalize (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = y at h1 ⊢
    rw [← h1]
    unfold spStepT recOC
    rcases segs[n + 1]? with _ | raw
    · rfl
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC y.1.1.1).run G)).run G with _ | d
      · rfl
      · simp only [OC.run_bind]
        rfl

/-- **The replay of the run before block `k`, then block `k`'s record.** -/
def jcRecOC (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (k : ℕ) : OC (QB L) Dig (List Op) :=
  inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs [] fun t0 x =>
    (jcLoopOC decFC posC (st0 t0) (prjB blkOCT) segs x k).bind (recOC decFC posC (st0 t0) blkOCT segs k)

/-- **Block `k`'s record in the recording pass's output** is `jcRecOC … k`'s value (`k < nb`). -/
theorem vSingOCT_rec (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (nb : ℕ) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (k : ℕ) (hk : k < nb) :
    ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run G).2.getD
        k []
      = (jcRecOC decFC posC blkOCT segs domain key hdr inOps inLen stmtD0 st0 decInC k).run G := by
  refine inPre_map G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ _ _
    (fun r : ((List JOut × Option Oo) × List (List Op) × List Op) × List (List Op) => r.2.getD k [])
    (by simp [List.getD_eq_getElem?_getD, hk]) ?_
  intro t0 x
  rw [OC.run_bind, OC.run_bind]
  unfold outOCT
  rw [OC.run_bind]
  dsimp only [OC.run]
  rw [spLoopT_rec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

end Gen

section J

variable {L : ℕ} {PB FPj : Type}

/-- **Block `k`'s tower record in J's recording pass** (`k < 26`), at any authenticator and decoders. -/
theorem vOCJsTG_rec (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (k : ℕ) (hk : k < blocks) :
    ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).2.getD k []
      = (jcRecOC decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F) segs
          domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn k).run G :=
  vSingOCT_rec G _ posOC _ V.blockDigest o0 segs domain key hdr _ _ _ _ _ blocks decOut k hk

/-- At J's installed decoders. -/
theorem vOCJsT_rec (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (k : ℕ) (hk : k < blocks) :
    ((vOCJsT au domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).2.getD k []
      = (jcRecOC (fun j r b q => decFrameOC V j r b q) posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F) segs
          domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state (decInJ Vi p V) k).run G :=
  vOCJsTG_rec G au domain key hdr Vi p cx0 V (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) (decOutOC V) J nB d0 tags cfg F o0 segs k hk

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's block record at the loop's start (one block, a free position tag, a block computation recording one
squeeze). -/
def fxRec (dec : ℕ → List UInt8 → Dig → Dig → OC (QB 64) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (x : Tr × List Op) : OC (QB 64) Dig (List Op) :=
  recOC dec (fun _ => .ret zeroDig) zeroDig (fun _ _ t => .ret (([], t), [Op.squeeze])) [[], []] 0 x

theorem fxRec_dec (G : QB 64 → Dig) (x : Tr × List Op) :
    (fxRec (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G = [Op.squeeze] := by
  simp [fxRec, recOC, OC.run_bind, OC.run]

/-- **Failure fixture**: with a refusing decoder the record is `[]`. -/
theorem fxRec_ref (G : QB 64 → Dig) (x : Tr × List Op) :
    (fxRec (fun _ _ _ _ => .ret none) x).run G = [] := by
  simp [fxRec, recOC, OC.run_bind, OC.run]

/-- The component's non-vacuity (gate convention): the block record of a decoded block is the block's squeeze; with a
refusing decoder it is empty, which differs. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr × List Op
  premises x := x.2 = []
  honestAccepts x := (∀ G : QB 64 → Dig,
      (fxRec (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G = [Op.squeeze])
    ∧ (∀ G : QB 64 → Dig, (fxRec (fun _ _ _ _ => .ret none) x).run G = [])
    ∧ ([Op.squeeze] : List Op) ≠ []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(PosOC.tr0, []), rfl, fun G => fxRec_dec G _, fun G => fxRec_ref G _, by simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VSingTR
