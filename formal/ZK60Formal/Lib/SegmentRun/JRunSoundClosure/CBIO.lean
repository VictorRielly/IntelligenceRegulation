/-
D102 step 7, J7 closure (item 3 of the closure plan, ruling (b) of 07:33:00Z: re-assembly at the installed verifier
through the run prover `runP Adv vOC`): **J's census matrix and the blocks' IO semantics read from the ORACLE
REPLAY'S log** (twins of `FourCut.Pfx.jcLg4` / `jcX4` / `jr4_trace` / `jcXr_four` / `jcHcsIO4` and of
`BridgeH.Rep4.jcHcsIO4H`, with the window prover `W` (at assembly `runP Adv vOC`) a parameter in place of the
oracle-free replay `jcPreR` / `jcRep`):

* `jcLgW W` (the window prover's log, the twin of `jcLg4`), `jcXW` (J's matrix read there at J's root, the twin of
  `jcX4`: `jcXr xJ absOf (jcLgW W) E R segs`);
* `cbW_runLog`, `cbW_run`: a block prover `W.bind (fun o => ret (f o))` (the projection of block `k`'s output) has
  the window prover's log and the projected result;
* **`cbW_jr4`**: if the block prover's operations are the run's before block `k` followed by any tail, its fourth-cut
  position `|hdr| + 1` shows J's root (`FourCut.Pfx.opAbs_preOps`);
* **`cbW_xc4`**: then J's matrix read at the block prover's fourth cut and root bytes (`xc4J xJ`) is `jcXW` at `G`:
  the logs are THE SAME log (no common-prefix argument, unlike `cut4_trace`), `jcXr_hXJ` on the trace;
* **`cbHcsIOW`**: `jrun_knowledge4`'s `hcsIO` at block instances whose provers have the window prover's log
  (`hlogA`) and replay the run's operations (`hopsA`), with fourth-cut position `|hdr| + 1` (`hjpos`) and claim
  semantics `withIO4 … (xc4J xJ)` (`hcs`, by definition for `FourCut.BiJ4.jcBi4R` at `Xc4 := xc4J xJ`): on every
  accepted run (oracle-indexed first rung `fH`), every block's IO claims are `ioSem` of `jcXW` at `G`.

So the matrix `X` of `JRelD` / `CensusOK` / `JcCsIOD` at the installed assembly is `jcXW xJ absOfC (runP Adv vOC) (iE V)
(iR V Ic) segs` and `Xc4 := xc4J xJ` (the census matrix `CBOpen` uses: `jcXr … (wLog (runP Adv vOC))` is the same
function). Named premises (none carries a conclusion; value equations of the prover parameters, the closure lane's
`vOC` obligations): `hlogA`, `hopsA`; and `hjpos`, `hcs` (instance data).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `cbW_runLog` / `cbW_run` at a one-query window prover (`fxW_log`); the
root position reads the root absorb of a two-operation list and the other position reads nothing (`fxW_jr`, failure
side: the position matters).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The window prover's log and J's matrix read there -/

section Lg

variable {L : ℕ}

/-- **The window prover's log** (the twin of `jcLg4`: the oracle replay `runP Adv vOC` at assembly). -/
def jcLgW {α : Type} (W : OC (QB L) Dig α) : (QB L → Dig) → List (QB L × Dig) := fun G => (W.runLog G).2

/-- **J's census matrix read from the window prover's log at J's root** (the twin of `jcX4`). -/
def jcXW {K α : Type} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (W : OC (QB L) Dig α)
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) : (QB L → Dig) → ℕ → K :=
  jcXr xJ absOf (jcLgW W) E R segs

end Lg

/-! ## 2. A projected block prover -/

section Proj

variable {I O α γ : Type}

/-- **A projected prover has the window prover's log.** -/
theorem cbW_runLog (W : OC I O α) (f : α → γ) (G : I → O) :
    ((W.bind (fun o => OC.ret (f o))).runLog G).2 = (W.runLog G).2 := by
  rw [OC.runLog_bind]
  simp [OC.runLog]

/-- **A projected prover returns the projection of the window prover's result.** -/
theorem cbW_run (W : OC I O α) (f : α → γ) (G : I → O) :
    (W.bind (fun o => OC.ret (f o))).run G = f (W.run G) := by
  induction W with
  | ret a => rfl
  | ask i k ih => exact ih (G i)

end Proj

/-! ## 3. The fourth cut at a block prover with the window prover's log -/

section Cut

variable {K : Type} {L : ℕ}
variable {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
variable {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List (List UInt8)}

/-- **The fourth-cut position shows J's root**: a block prover whose operations are the run's before block `k`
followed by any tail reads J's root at `|hdr| + 1`. -/
theorem cbW_jr4 (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) {β γ : Type} (A : OC (QB L) Dig ((List Op × β) × γ))
    (rest : List Op) (hops : (A.run G).1.1 = Rt.preOps mS T k ++ rest) :
    jr4 (Rt.hdr.length + 1) A G = some T.root.toList := by
  unfold jr4
  rw [hops]
  exact opAbs_preOps Rt mS T k rest

/-- **J's matrix at the block prover's fourth cut is `jcXW`**: with the window prover's log and the run's operations,
the four-cut reading `xJ (cut4 …) (jr4 …)` is J's matrix read from the window prover's log at J's root. -/
theorem cbW_xc4 (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) {α β γ : Type} (W : OC (QB L) Dig α)
    (A : OC (QB L) Dig ((List Op × β) × γ)) (hlog : (A.runLog G).2 = (W.runLog G).2)
    (rest : List Op) (hops : (A.run G).1.1 = Rt.preOps mS T k ++ rest) :
    xJ (cut4 key domain hs hL (Rt.hdr.length + 1) A G) (jr4 (Rt.hdr.length + 1) A G)
      = jcXW xJ (absOfC (chainEncB key domain hs L hL)) W E R segs G := by
  unfold cut4
  rw [cbW_jr4 Rt mS T k A rest hops, hlog]
  exact (jcXr_hXJ xJ (absOfC (chainEncB key domain hs L hL)) (jcLgW W) E R I JT J tags cfg first l segs G T).symm

end Cut

/-! ## 4. `hcsIO` at block instances on the window prover -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`hcsIO` AT THE WINDOW PROVER** (the twin of `BridgeH.Rep4.jcHcsIO4H`): block instances whose provers have the
window prover's log (`hlogA`) and replay the run's operations before their block (`hopsA`), with fourth-cut position
`|hdr| + 1` and claim semantics `withIO4 … (xc4J xJ)`: on every accepted run (oracle-indexed first rung), each block's
IO claims are `ioSem` of J's matrix read from the window prover's log (`jcXW`). -/
theorem cbHcsIOW {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig} {domain : List UInt8}
    {E : (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC' FP'} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC' → FirstBlock FP'}
    {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}
    (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {α : Type} (W : OC (QB L) Dig α)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hlogA : ∀ k G, ((bi k).A.runLog G).2 = (W.runLog G).2)
    (hopsA : ∀ G (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G), ∀ k < ZK60.J.blocks,
      ∃ rest : List Op, ((bi k).A.run G).1.1 = Rt.preOps mS T k ++ rest)
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ)) :
    ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        segs G → ∀ k < ZK60.J.blocks, ∀ c,
      ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .inp c
        = ioSem U ev (jcXW xJ (absOfC (chainEncB key domain hs L hL)) W E R segs G) (2 * k + 1) c
      ∧ ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .out c
        = ioSem U ev (jcXW xJ (absOfC (chainEncB key domain hs L hL)) W E R segs G) (2 * (k + 1)) c := by
  intro G hacc k hk c
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hops⟩ := hopsA G T k hk
  refine withIO4_hcsIO U ev k (csAH4 k) (xc4J xJ) key domain hs hL (bi k) (hcs k) G _ _ _ ?_ c
  show xJ _ _ = _
  rw [hjpos k]
  exact cbW_xc4 xJ hs hL Rt mS T k W (bi k).A (hlogA k G) rest hops

end IO

/-! ## Non-vacuity -/

section NonVac

/-- **A one-query window prover and its projection**: the same log and the projected result. -/
theorem fxW_log (G : Bool → Bool) :
    (((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).bind (fun o => OC.ret (!o))).runLog G).2
        = ((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).runLog G).2
      ∧ ((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).bind (fun o => OC.ret (!o))).run G = !(G true) :=
  ⟨cbW_runLog _ _ G, cbW_run _ _ G⟩

/-- **The fourth-cut position reads the root absorb** of `[squeeze, absorb [] [7]]` at `1`; failure side: at `0` it
reads nothing (the position matters). -/
theorem fxW_jr : opAbs [Op.squeeze, Op.absorb [] [7]] 1 = some [7] ∧ opAbs [Op.squeeze, Op.absorb [] [7]] 0 = none :=
  ⟨rfl, rfl⟩

/-- The component's non-vacuity (gate convention): the projected prover's log and result at every oracle of the
one-query fixture; the root position's read and its failure side. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool → Bool
  premises _ := opAbs [Op.squeeze, Op.absorb [] [7]] 0 = none
  honestAccepts G := ((((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).bind (fun o => OC.ret (!o))).runLog G).2
        = ((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).runLog G).2
      ∧ ((OC.ask true (fun d => OC.ret d) : OC Bool Bool Bool).bind (fun o => OC.ret (!o))).run G = !(G true))
    ∧ opAbs [Op.squeeze, Op.absorb [] [7]] 1 = some [7]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => true, fxW_jr.2, fxW_log _, fxW_jr.1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO
