/-
D102 step 7, lane J7 closure (coordinator ruling on FINDING 14: the run prover over `VSingF.vOCJsF`): **the twin
single pass IS the single pass followed by a projection**, as oracle computations. Hence, at every oracle, its log is
`FinJ.vOCJs`'s log, its first component is `vOCJs`'s value, and its query bound is `FinJ.bVJ`.

* generic: `ocBind_assoc`, `ocBind_ret`, `runLog_bindRet` (a final projection adds no query), `bounded_of_bindRet`
  (a computation is bounded by any bound of its projection);
* `spStepF_proj`, `spLoopF_proj`, `outOCF_proj`, `inPre_proj`, **`vSingOCF_proj`**: `(vSingOCF …).bind (ret ∘ fst) =
  vSingOC …` (an equation of oracle computations, not only of values);
* at J: **`vOCJsF_proj`**, **`vOCJsF_log`** (`(vOCJsF … segs).runLog G).2 = (vOCJs … segs).runLog G).2`),
  **`vOCJsF_bounded`** (`Bounded (bVJ …)`), and for the run prover **`runPF_proj`** (`(runP Adv vOCJsF).bind (ret ∘
  fst) = runP Adv vOCJs`), **`runPF_log`**, **`runPF_run`** (its value's first component is `runP Adv vOCJs`'s value).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `runLog_bindRet` at a one-query computation (`fxProj_log`: the
projected log is the one query); failure fixture `fxProj_val`: the projection changes the VALUE (a pair and its first
component differ in type-level content: `(true, false).1 ≠ false`), so the equalities are about logs and the first
component only.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre spStep spLoop outOC vSingOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF vOCJsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ (vOCJs bVJ vOCJs_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.B6b.TowerExec (BlockSrc Role BlockCfg)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC)

/-! ## 1. Generic facts on oracle computations -/

section Gen

variable {I O α β γ : Type}

theorem ocBind_assoc (A : OC I O α) (k : α → OC I O β) (g : β → OC I O γ) :
    (A.bind k).bind g = A.bind (fun a => (k a).bind g) := by
  induction A with
  | ret a => rfl
  | ask i c ih => exact congrArg (OC.ask i) (funext ih)

theorem ocBind_ret (A : OC I O α) : A.bind OC.ret = A := by
  induction A with
  | ret a => rfl
  | ask i c ih => exact congrArg (OC.ask i) (funext ih)

/-- **A final projection adds no query.** -/
theorem runLog_bindRet (G : I → O) (A : OC I O α) (f : α → β) :
    ((A.bind fun a => OC.ret (f a)).runLog G).2 = (A.runLog G).2 := by
  induction A with
  | ret a => rfl
  | ask i c ih =>
    show (i, G i) :: (((c (G i)).bind fun a => OC.ret (f a)).runLog G).2 = (i, G i) :: ((c (G i)).runLog G).2
    rw [ih]

/-- **A computation is bounded by any bound of its projection.** -/
theorem bounded_of_bindRet (A : OC I O α) (f : α → β) :
    ∀ n, (A.bind fun a => OC.ret (f a)).Bounded n → A.Bounded n := by
  induction A with
  | ret a => intro _ _; trivial
  | ask i c ih =>
    intro n h
    cases n with
    | zero => exact h
    | succ n => exact fun o => ih o n (h o)

end Gen

/-! ## 2. The twin pass is the pass followed by a projection -/

section Proj

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- The projection of the twin loop's state to the loop's state. -/
def prS (x : (Tr × List Op) × List JOut × List (List Op)) : (Tr × List Op) × List JOut := (x.1, x.2.1)

variable (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
  (segs : List Bytes)

theorem spStepF_proj (j : ℕ) (x : (Tr × List Op) × List JOut × List (List Op)) :
    (spStepF decFC posC b blkOC bdig0 o0 segs j x).bind (fun y => OC.ret (prS y))
      = spStep decFC posC b blkOC bdig0 o0 segs j (prS x) := by
  unfold spStepF spStep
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
      rw [ocBind_assoc]
      rfl

theorem spLoopF_proj (x : Tr × List Op) :
    ∀ n, (spLoopF decFC posC b blkOC bdig0 o0 segs x n).bind (fun y => OC.ret (prS y))
      = spLoop decFC posC b blkOC bdig0 o0 segs x n
  | 0 => rfl
  | n + 1 => by
    show ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).bind (spStepF decFC posC b blkOC bdig0 o0 segs n)).bind _
      = (spLoop decFC posC b blkOC bdig0 o0 segs x n).bind (spStep decFC posC b blkOC bdig0 o0 segs n)
    rw [← spLoopF_proj x n, ocBind_assoc, ocBind_assoc]
    exact congrArg _ (funext fun y => spStepF_proj decFC posC b blkOC bdig0 o0 segs n y)

theorem outOCF_proj (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (nb : ℕ)
    (y : (Tr × List Op) × List JOut × List (List Op)) :
    (outOCF posC decOutC b segs nb y).bind (fun r => OC.ret r.1) = outOC posC decOutC b segs nb (prS y) := by
  unfold outOCF
  rw [ocBind_assoc]
  exact ocBind_ret _

theorem inPre_proj {β γ : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (d1 : β)
    (c1 : Tr → Tr × List Op → OC (QB L) Dig β) (g : β → γ) :
    (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c1).bind (fun r => OC.ret (g r))
      = inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs (g d1)
          (fun t0 x => (c1 t0 x).bind (fun r => OC.ret (g r))) := by
  unfold inPre
  rw [ocBind_assoc]
  refine congrArg _ (funext fun tn => ?_)
  rw [ocBind_assoc]
  refine congrArg _ (funext fun t0 => ?_)
  rcases segs[0]? with _ | raw0
  · rfl
  · dsimp only
    rw [ocBind_assoc]
    refine congrArg _ (funext fun p0 => ?_)
    rw [ocBind_assoc]
    refine congrArg _ (funext fun od => ?_)
    cases od with
    | none => rfl
    | some d =>
      dsimp only
      rw [ocBind_assoc]

/-- **THE TWIN SINGLE PASS IS THE SINGLE PASS FOLLOWED BY A PROJECTION** (as oracle computations). -/
theorem vSingOCF_proj (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) :
    (vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).bind
        (fun r => OC.ret r.1)
      = vSingOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs := by
  unfold vSingOCF vSingOC
  rw [inPre_proj]
  refine congrArg _ (funext fun t0 => funext fun x => ?_)
  rw [ocBind_assoc, ← spLoopF_proj decFC posC (st0 t0) blkOC bdig0 o0 segs x nb, ocBind_assoc]
  exact congrArg _ (funext fun y => outOCF_proj posC (st0 t0) segs decOutC nb y)

end Proj

/-! ## 3. At J -/

section J

variable {L : ℕ} {PB FPj : Type}
variable (domain : List UInt8) (key : Option Dig) (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx)
  (V : PublicInstance PB) (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
  (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOC L BlockSrc FPj) (o0 : JOut)

/-- **`vOCJsF` is `vOCJs` followed by a projection.** -/
theorem vOCJsF_proj (segs : List (List UInt8)) :
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).bind (fun r => OC.ret r.1)
      = vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs :=
  vSingOCF_proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **THE TWIN'S LOG IS `vOCJs`'s LOG**, at every oracle. -/
theorem vOCJsF_log (G : QB L → Dig) (segs : List (List UInt8)) :
    ((vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).runLog G).2
      = ((vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).runLog G).2 := by
  rw [← vOCJsF_proj, runLog_bindRet]

/-- **THE TWIN'S QUERY BOUND IS `bVJ`.** -/
theorem vOCJsF_bounded (segs : List (List UInt8)) :
    (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs).Bounded (bVJ hdr p V J nB cfg F) := by
  refine bounded_of_bindRet _ (fun r => r.1) _ ?_
  rw [vOCJsF_proj]
  exact vOCJs_bounded domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 segs

/-- **The run prover over the twin, projected, is the run prover over `vOCJs`.** -/
theorem runPF_proj (Adv : OC (QB L) Dig (List (List UInt8))) :
    (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).bind (fun r => OC.ret r.1)
      = runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0) := by
  rw [runP, ocBind_assoc]
  exact congrArg _ (funext fun s => vOCJsF_proj domain key hdr Vi p cx0 V J nB d0 tags cfg F o0 s)

/-- **The two run provers have the same log** at every oracle. -/
theorem runPF_log (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).runLog G).2
      = ((runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).runLog G).2 := by
  rw [← runPF_proj, runLog_bindRet]

/-- **The twin run prover's value extends `vOCJs`'s run prover's.** -/
theorem runPF_run (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ((runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G).1
      = (runP Adv (vOCJs domain key hdr Vi p cx0 V J nB d0 tags cfg F o0)).run G := by
  rw [← runPF_proj]
  exact (OC.run_bind G (runP Adv (vOCJsF domain key hdr Vi p cx0 V J nB d0 tags cfg F o0))
    (fun r => OC.ret r.1)).symm

end J

/-! ## Non-vacuity -/

section NonVac

/-- The fixture: one query, then the pair `(true, answer-free false)`. -/
def fxQ1 : OC Bool Bool (Bool × Bool) := .ask true fun _ => .ret (true, false)

/-- **Witness**: the projected computation's log is the one query. -/
theorem fxProj_log (G : Bool → Bool) : ((fxQ1.bind fun r => OC.ret r.1).runLog G).2 = [(true, G true)] := by
  rw [runLog_bindRet]
  rfl

/-- **Failure fixture**: the projection does not keep the value (the second component is dropped). -/
theorem fxProj_val (G : Bool → Bool) : (fxQ1.run G).2 ≠ (fxQ1.run G).1 := by
  show (false : Bool) ≠ true
  decide

/-- The component's non-vacuity (gate convention): logs agree under a projection (`fxProj_log`), values do not
(`fxProj_val`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool → Bool
  premises _ := True
  honestAccepts G := ((fxQ1.bind fun r => OC.ret r.1).runLog G).2 = [(true, G true)] ∧ (fxQ1.run G).2 ≠ (fxQ1.run G).1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => false, trivial, fxProj_log _, fxProj_val _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF
