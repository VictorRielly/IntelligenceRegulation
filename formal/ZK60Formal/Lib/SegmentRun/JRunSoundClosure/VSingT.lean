/-
FINDING 21 (a), the tower operation record, part 4: **the single pass recording every block's tower operations**.
`VSingF.vOCJsF`'s output carries, per block, the run operations, but not the block's tower transcript, whose
operations the rung windows' heads read. This file adds the pass `vOCJsT` whose output is `vOCJsF`'s output paired with
the per-block tower records (`[]` for a block that is not decoded). `VSingF.lean`, `VLogF.lean` stay as gated.

* generic: `spStepT` / `spLoopT` / `outOCT` / `vSingOCT` (the twins of `VSingF.spStepF` / `spLoopF` / `outOCF` /
  `vSingOCF` at a recording block computation `blkOCT`), with **`vSingOCT_proj`**: `(vSingOCT …).bind (ret ∘ fst) =
  vSingOCF …` whenever `prj ∘ blkOCT = blkOC` (an equation of oracle computations);
* at J: **`vOCJsTG au … decIn decF decOut …`** (block computation `TwTerm.blkOCJT au`; the authenticator and the
  three wire decoders are parameters, so the leaf rule is generic, D109), `vOCJsT au …` (J's installed decoders), and
  at J's v1 authenticator `jcAuthOC`: **`vOCJsT_proj`**, **`vOCJsT_fst`** (the first component IS
  `vOCJsF`'s value at `F.toFirstOC`), **`vOCJsT_log`** (the log IS `vOCJsF`'s, hence `FinJ.vOCJs`'s:
  `vOCJsT_log_vOCJs`), **`vOCJsT_bounded`** (`FinJ.bVJ`), and for the run prover `runPT_proj`, **`runPT_log`**,
  `runPT_run`.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over one decoded block whose computation records one squeeze
the pass records `[[squeeze]]` (`fxTLoop_rec`); failure fixture `fxT_ne`: with a refusing frame decoder it records
`[[]]`, so the record is the block's, not a constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwTerm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (ncCore)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc ocBind_ret runLog_bindRet bounded_of_bindRet
  inPre_proj vOCJsF_log vOCJsF_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (decFrameOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (decOutOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ decInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcAuthOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj ocRet_bind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT prj_blkOCJT)

/-! ## 1. The recording pass -/

section Def

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- The recording loop's state: `spLoopF`'s state and the per-block tower records. -/
abbrev StT := ((Tr × List Op) × List JOut × List (List Op)) × List (List Op)

/-- **One block of the recording pass**: `VSingF.spStepF` at `prj ∘ blkOCT`, also appending the block's record. -/
def spStepT (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
    (o0 : JOut) (segs : List Bytes) (j : ℕ) (x : StT) : OC (QB L) Dig StT :=
  match segs[j + 1]? with
  | none => .ret ((x.1.1, x.1.2.1 ++ [o0], x.1.2.2 ++ [x.1.1.2]), x.2 ++ [[]])
  | some raw => (posC x.1.1.1).bind fun p => (decFC j raw b p).bind fun od =>
    match od with
    | none => .ret ((x.1.1, x.1.2.1 ++ [o0], x.1.2.2 ++ [x.1.1.2]), x.2 ++ [[]])
    | some d => (blkOCT j d.1 x.1.1.1).bind fun z =>
        .ret (((z.1.2, x.1.1.2 ++ z.1.1), x.1.2.1 ++ [((x.1.1.2 ++ jStageOps j (bdig0 j), d.1.2), d.1.1)],
          x.1.2.2 ++ [x.1.1.2 ++ z.1.1]), x.2 ++ [z.2])

/-- **The recording pass over the first `n` blocks.** -/
def spLoopT (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
    (o0 : JOut) (segs : List Bytes) (x : Tr × List Op) : ℕ → OC (QB L) Dig StT
  | 0 => .ret ((x, [], []), [])
  | j + 1 => (spLoopT decFC posC b blkOCT bdig0 o0 segs x j).bind (spStepT decFC posC b blkOCT bdig0 o0 segs j)

/-- The OUT-C decode, the record carried. -/
def outOCT (posC : Tr → OC (QB L) Dig Dig) (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (b : Dig)
    (segs : List Bytes) (nb : ℕ) (y : StT) :
    OC (QB L) Dig (((List JOut × Option Oo) × List (List Op) × List Op) × List (List Op)) :=
  (outOCF posC decOutC b segs nb y.1).bind fun r => .ret (r, y.2)

/-- **THE RECORDING SINGLE PASS**: `vSingOCF`'s output and every block's tower record. -/
def vSingOCT (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) :
    OC (QB L) Dig (((List JOut × Option Oo) × List (List Op) × List Op) × List (List Op)) :=
  inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs
    (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
    fun t0 x => (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).bind (outOCT posC decOutC (st0 t0) segs nb)

end Def

/-! ## 2. The pass is `vSingOCF` followed by a projection -/

section Proj

variable {L : ℕ} {Bytes InSeg Oo : Type}
variable (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op))
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
  (hB : ∀ j fr t, prj (blkOCT j fr t) = blkOC j fr t) (bdig0 : ℕ → Dig) (o0 : JOut) (segs : List Bytes)

include hB in
theorem spStepT_proj (j : ℕ) (x : StT) :
    (spStepT decFC posC b blkOCT bdig0 o0 segs j x).bind (fun y => OC.ret y.1)
      = spStepF decFC posC b blkOC bdig0 o0 segs j x.1 := by
  unfold spStepT spStepF
  rcases segs[j + 1]? with _ | raw
  · rfl
  · dsimp only
    rw [ocBind_assoc]
    refine congrArg _ (funext fun p => ?_)
    rw [ocBind_assoc]
    refine congrArg _ (funext fun od => ?_)
    cases od with
    | none => rfl
    | some d =>
      dsimp only
      rw [← hB, prj]
      simp only [ocBind_assoc, ocRet_bind]

include hB in
theorem spLoopT_proj (x : Tr × List Op) :
    ∀ n, (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).bind (fun y => OC.ret y.1)
      = spLoopF decFC posC b blkOC bdig0 o0 segs x n
  | 0 => rfl
  | n + 1 => by
    show ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).bind (spStepT decFC posC b blkOCT bdig0 o0 segs n)).bind _
      = (spLoopF decFC posC b blkOC bdig0 o0 segs x n).bind (spStepF decFC posC b blkOC bdig0 o0 segs n)
    rw [← spLoopT_proj x n, ocBind_assoc, ocBind_assoc]
    exact congrArg _ (funext fun y => spStepT_proj decFC posC b blkOCT blkOC hB bdig0 o0 segs n y)

theorem outOCT_proj (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (nb : ℕ) (y : StT) :
    (outOCT posC decOutC b segs nb y).bind (fun r => OC.ret r.1) = outOCF posC decOutC b segs nb y.1 := by
  unfold outOCT
  rw [ocBind_assoc]
  exact ocBind_ret _

include hB in
/-- **THE RECORDING PASS IS `vSingOCF` FOLLOWED BY A PROJECTION** (as oracle computations). -/
theorem vSingOCT_proj (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) :
    (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).bind
        (fun r => OC.ret r.1)
      = vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs := by
  unfold vSingOCT vSingOCF
  rw [inPre_proj (posC := posC) (segs := segs)]
  refine congrArg _ (funext fun t0 => funext fun x => ?_)
  rw [ocBind_assoc, ← spLoopT_proj decFC posC (st0 t0) blkOCT blkOC hB bdig0 o0 segs x nb, ocBind_assoc]
  exact congrArg _ (funext fun y => outOCT_proj posC (st0 t0) segs decOutC nb y)

end Proj

/-! ## 3. At J -/

section J

variable {L : ℕ} {PB FPj : Type}

/-- **J's recording single pass, generic in the leaf**: the authenticator `au` and the three wire decoders (IN-C's
`decIn`, the block frames' `decF`, OUT-C's `decOut`) are parameters, so the salted leaf of J v2 (D109) instantiates the
same pass. -/
noncomputable def vOCJsTG (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag)
    (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8)) :
    OC (QB L) Dig (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      × List (List Op)) :=
  vSingOCT domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn decF
    (blkOCJT au J V.blockDigest nB d0 tags cfg F) o0 blocks decOut segs

/-- **J's recording single pass** at the authenticator `au` and J's installed (v1) decoders: `vOCJsF`'s output paired
with every block's tower record. -/
noncomputable def vOCJsT (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    OC (QB L) Dig (((List JOut × Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) × List (List Op) × List Op)
      × List (List Op)) :=
  vOCJsTG au domain key hdr Vi p cx0 V (decInJ Vi p V) (fun j r b q => decFrameOC V j r b q) (decOutOC V) J nB d0
    tags cfg F o0 segs

variable (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
  (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
  (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut)

/-- **`vOCJsT` at `jcAuthOC` is `vOCJsF` followed by a projection.** -/
theorem vOCJsT_proj (segs : List (List UInt8)) :
    (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).bind (fun r => OC.ret r.1)
      = vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0 segs :=
  vSingOCT_proj _ _ _ _ (fun j fr t => prj_blkOCJT J V.blockDigest nB d0 tags cfg F j fr t) _ _ _ _ _ _ _ _ _ _ _
    _ _

/-- **Same value**: the first component of `vOCJsT`'s value is `vOCJsF`'s value. -/
theorem vOCJsT_fst (G : QB L → Dig) (segs : List (List UInt8)) :
    ((vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).run G).1
      = (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0 segs).run G := by
  rw [← vOCJsT_proj, OC.run_bind]
  rfl

/-- **SAME LOG**: `vOCJsT`'s log is `vOCJsF`'s, at every oracle. -/
theorem vOCJsT_log (G : QB L → Dig) (segs : List (List UInt8)) :
    ((vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).runLog G).2
      = ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0 segs).runLog G).2 := by
  rw [← vOCJsT_proj, runLog_bindRet]

/-- `vOCJsT`'s log is `FinJ.vOCJs`'s. -/
theorem vOCJsT_log_vOCJs (G : QB L → Dig) (segs : List (List UInt8)) :
    ((vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).runLog G).2
      = ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0 segs).runLog G).2 := by
  rw [vOCJsT_log, vOCJsF_log]

/-- **The query bound is `bVJ`.** -/
theorem vOCJsT_bounded (segs : List (List UInt8)) :
    (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).Bounded
      (bVJ hdr p V J nB cfg F.toFirstOC) := by
  refine bounded_of_bindRet _ (fun r => r.1) _ ?_
  rw [vOCJsT_proj]
  exact vOCJsF_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0 segs

/-- **The run prover over the recording pass, projected, is the run prover over `vOCJsF`.** -/
theorem runPT_proj (Adv : OC (QB L) Dig (List (List UInt8))) :
    (runP Adv (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).bind (fun r => OC.ret r.1)
      = runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0) := by
  rw [runP, ocBind_assoc]
  exact congrArg _ (funext fun s => vOCJsT_proj domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 s)

/-- **The two run provers have the same log** at every oracle. -/
theorem runPT_log (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((runP Adv (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).runLog G).2
      = ((runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0)).runLog G).2 := by
  rw [← runPT_proj, runLog_bindRet]

/-- **The recording run prover's value extends `vOCJsF`'s run prover's.** -/
theorem runPT_run (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((runP Adv (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G).1
      = (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F.toFirstOC o0)).run G := by
  rw [← runPT_proj]
  exact (OC.run_bind G (runP Adv (vOCJsT jcAuthOC domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))
    (fun r => OC.ret r.1)).symm

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's recording pass over one block: a free position tag, the frame decoder `dec`, a block computation
that records one squeeze. -/
def fxTLoop (dec : ℕ → List UInt8 → Dig → Dig → OC (QB 64) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (x : Tr × List Op) : OC (QB 64) Dig StT :=
  spLoopT dec (fun _ => .ret zeroDig) zeroDig (fun _ _ t => .ret (([], t), [Op.squeeze])) (fun _ => zeroDig)
    (([], none), ncCore) [[], []] x 1

/-- **The pass records the decoded block's record.** -/
theorem fxTLoop_rec (G : QB 64 → Dig) (x : Tr × List Op) :
    ((fxTLoop (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G).2 = [[Op.squeeze]] := by
  simp [fxTLoop, spLoopT, spStepT, OC.run_bind, OC.run]

/-- **Failure fixture**: with a refusing frame decoder the pass records `[[]]`. -/
theorem fxT_ne (G : QB 64 → Dig) (x : Tr × List Op) :
    ((fxTLoop (fun _ _ _ _ => .ret none) x).run G).2 = [[]] := by
  simp [fxTLoop, spLoopT, spStepT, OC.run_bind, OC.run]

/-- The component's non-vacuity (gate convention): over one decoded block the pass records the block's squeeze; with a
refusing decoder it records the empty record, which differs. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr × List Op
  premises x := x.1.counter = 0
  honestAccepts x := (∀ G : QB 64 → Dig,
      ((fxTLoop (fun _ _ _ _ => .ret (some ((ncCore, some [1]), zeroDig))) x).run G).2 = [[Op.squeeze]])
    ∧ (∀ G : QB 64 → Dig, ((fxTLoop (fun _ _ _ _ => .ret none) x).run G).2 = [[]])
    ∧ ([[Op.squeeze]] : List (List Op)) ≠ [[]]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(PosOC.tr0, []), rfl, fun G => fxTLoop_rec G _, fun G => fxT_ne G _, by simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
