/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2c (part 3): **the block tower's
terminal part as an oracle computation, and `BlkRep.lean`'s premise `JcTermRep` PROVED for it; with R2b's
`jcSrcRep`, R1's per-block premise `JcBlkRep` from deterministic facts only.**

* `jcTermTowerOC`: `jTowerTerm` as an oracle computation (the wire decode and the first rung's replay are pure in
  this model; the bind, the child digest and the later chain are asked), run EQUAL to `jTowerTerm` under `liftH` on
  every input (`jcTermTowerOC_run`).
* `jcTermOC tags cfg first nB`: the terminal part `BlkRep.jcBlkOC` takes; a source-claim list longer than the cap
  `nB j` answers the incoming transcript with no query. Budget `jcTermOC_bounded`: `12 + nB j + jcChainB cfg.later`.
* **`jcTermRep`**: `JcTermRep R J tags cfg first (jcTermOC tags cfg first nB)` from the cap `JcLenRep` alone (the
  tower's operations count `|va| + |vh| + 6`, `jTowerOps_length`; the frame's tower bytes are the stage's proof,
  `BlockRun.htd`).
* **`jcBlkRep_det`**: `JcBlkRep` for `jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB)` from `M`'s
  field (`hPm`), the `pb-run-*` absorbs (`hRs`), slots of degree at least one (`hd`) and the cap (`hnB`) only.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over the cap (one A value, cap `0`) the terminal part answers the
incoming transcript with no query (`ncTerm_capped`). The fixture exercises the cap branch; `jcTermRep` quantifies
over accepted block stages (an inhabited `BlockRun` at installed J is the concrete `bi` step's).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermBase
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermRep

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase

section Tower

variable {L : ℕ} {FP : Type}

/-- **`jTowerTerm` as an oracle computation.** -/
def jcTermTowerOC (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) : OC (QB L) Dig (Option Tr) :=
  match decodeTower cfg.later (first.decode aRoot hRoot) bytes with
  | none => .ret none
  | some (fp, tail) =>
    jcOBind (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero) fun r =>
      (jcContextOC cfg.kOpen cfg.later r.2.1).bind fun cx =>
        match first.replay cx r.2.2 aRoot hRoot fp with
        | none => .ret none
        | some b2 => jcLaterChainOC tags cfg.nttLog cfg.later (first.w2Root fp) b2 tail

theorem jcTermTowerOC_run (G : QB L → Dig) (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (jcTermTowerOC tags cfg first outer aRoot hRoot va vh bytes).run G
      = jTowerTerm (liftH G) tags cfg first outer aRoot hRoot va vh bytes := by
  unfold jcTermTowerOC jTowerTerm
  cases decodeTower cfg.later (first.decode aRoot hRoot) bytes with
  | none => rfl
  | some d =>
    obtain ⟨fp, tail⟩ := d
    rw [jcOB_some, jcOBind_run, jcBindBlockOC_run]
    cases bindBlock (liftH G) cfg.kOpen outer aRoot hRoot va vh cfg.allowZero with
    | none => rfl
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      simp only [jcOB_some]
      rw [OC.run_bind, jcContextOC_run]
      cases first.replay (context (liftH G) cfg.kOpen cfg.later parent) ws aRoot hRoot fp with
      | none => rfl
      | some b2 =>
        simp only [jcOB_some]
        rw [jcLaterChainOC_run]

theorem jcTermTowerOC_bounded (tags : Role → MTag) (cfg : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (jcTermTowerOC (L := L) tags cfg first outer aRoot hRoot va vh bytes).Bounded
      ((8 + (va.length + vh.length)) + (4 + jcChainB cfg.later)) := by
  unfold jcTermTowerOC
  cases decodeTower cfg.later (first.decode aRoot hRoot) bytes with
  | none => trivial
  | some d =>
    obtain ⟨fp, tail⟩ := d
    refine jcOBind_bounded (jcBindBlockOC_bounded (L := L) _ _ _ _ _ _ _) fun r => ?_
    refine OC.Bounded.bind (jcContextOC_bounded (L := L) _ _ _) fun cx => ?_
    cases first.replay cx r.2.2 aRoot hRoot fp with
    | none => trivial
    | some b2 => exact jcLaterChainOC_bounded _ _ _ _ _ _

end Tower

section Term

variable {L : ℕ} {SrcC FP : Type}

/-- **Block `j`'s terminal part**: the tower's terminal from the transcript after `M`, the frame's tower bytes and the
source claims; more than `nB j` claim values answer the incoming transcript at once. -/
def jcTermOC (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) : OC (QB L) Dig Tr :=
  if sc.2.1.length + sc.2.2.length ≤ nB j then
    (jcTermTowerOC tags cfg (first sc.1) tM fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])).bind fun o =>
      .ret (o.getD tM)
  else .ret tM

theorem jcTermOC_bounded (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (nB : ℕ → ℕ) (j : ℕ)
    (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    (jcTermOC (L := L) tags cfg first nB j fr sc tM).Bounded (12 + nB j + jcChainB cfg.later) := by
  unfold jcTermOC
  split_ifs with hv
  · refine OC.Bounded.mono (OC.Bounded.bind (jcTermTowerOC_bounded (L := L) tags cfg (first sc.1) tM fr.1.aRoot
      fr.1.hRoot sc.2.1 sc.2.2 (fr.2.getD [])) fun o => jcRetB _) ?_
    omega
  · trivial

variable {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **THE TERMINAL PART MEETS `JcTermRep`**: with the cap `JcLenRep`, on every accepted block stage `jcTermOC`
returns the tower's terminal as `jBlkOps` reads it. -/
theorem jcTermRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    (nB : ℕ → ℕ) (hnB : JcLenRep R J tags cfg first mS nB) :
    JcTermRep R J tags cfg first (jcTermOC tags cfg first nB) := by
  intro G s b j hj tr c tr' c' Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  have hv : Bk.sc.2.1.length + Bk.sc.2.2.length ≤ nB j := by
    simp only [jBlkOps, List.length_append, jTowerOps_length] at hlen
    omega
  have hproof : Bk.fr.2 = some Bk.proof := by
    have h1 := Bk.htd
    simp only [jBlockSteps] at h1
    exact h1
  rw [jcTermOC, ite_eq_left_of_eq_true _ _ (eq_true hv), OC.run_bind, jcTermTowerOC_run, jcRet_run, hproof,
    Option.getD_some]

/-- **R1's per-block premise from deterministic facts only**: `JcBlkRep` for the constructed block computation with
the source part `jcSrcOC` and the terminal part `jcTermOC`, from `M`'s field, the `pb-run-*` absorbs, slots of degree
at least one and the cap. -/
theorem jcBlkRep_det (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mtag : ℕ → MTag) (mS : ℕ → ℕ) (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRep R J tags cfg first mS nB) (d0 : SrcC × List Fp2 × List Fp2) :
    JcBlkRep R J tags cfg first mS bdig0 (jcBlkOC J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB)) :=
  jcBlkRep_src R J tags cfg first mtag mS hPm bdig0 hRs hd nB hnB d0 (jcTermOC tags cfg first nB)
    (jcTermRep R J tags cfg first mS nB hnB)

/-- **The block computation's budget** with both parts constructed. -/
theorem jcBlkOC_det_bounded (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (d0 : SrcC × List Fp2 × List Fp2) (j : ℕ)
    (fr : Core × Option (List UInt8)) (t : Tr) :
    (jcBlkOC (L := L) J mS bdig0 nB (jcSrcOC J nB d0) (jcTermOC tags cfg first nB) j fr t).Bounded
      (2 + ((16 + jcSlotsB (J j).P 0 (nB j)) + (nB j + ((12 + nB j + jcChainB cfg.later) + (nB j + 0))))) :=
  jcBlkOC_bounded J mS bdig0 nB _ _ (fun j => 16 + jcSlotsB (J j).P 0 (nB j))
    (fun j => 12 + nB j + jcChainB cfg.later) (fun j fr t => jcSrcOC_bounded J nB d0 j fr t)
    (fun j fr sc t => jcTermOC_bounded tags cfg first nB j fr sc t) j fr t

end Term

/-! ## Non-vacuity -/

section NonVac

/-- **Over the cap** (one A value, cap `0`) the terminal part answers the incoming transcript with no query. -/
theorem ncTerm_capped (cfg : BlockCfg) (fr : Core × Option (List UInt8)) (x : Fp2) (tM : Tr) (G : QB 256 → Dig) :
    (jcTermOC (L := 256) (fun _ => MTag.legacy) cfg (fun _ : Unit => ncJP.first ()) (fun _ => 0) 0 fr ((), [x], [])
      tM).run G = tM
    ∧ (jcTermOC (L := 256) (fun _ => MTag.legacy) cfg (fun _ : Unit => ncJP.first ()) (fun _ => 0) 0 fr ((), [x], [])
      tM).Bounded 0 := by
  have h : ¬ ([x].length + ([] : List Fp2).length ≤ 0) := by simp
  unfold jcTermOC
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): over the cap the terminal part answers the incoming transcript
with no query. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BlockCfg × Fp2 × Tr
  premises _ := True
  honestAccepts x := (∀ G : QB 256 → Dig, (jcTermOC (L := 256) (fun _ => MTag.legacy) x.1 (fun _ : Unit => ncJP.first ())
      (fun _ => 0) 0 (ncCore, none) ((), [x.2.1], []) x.2.2).run G = x.2.2)
    ∧ (jcTermOC (L := 256) (fun _ => MTag.legacy) x.1 (fun _ : Unit => ncJP.first ()) (fun _ => 0) 0 (ncCore, none)
      ((), [x.2.1], []) x.2.2).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(ncJP.cfg, Fp2.zero, ⟨zeroDig, 0, none⟩), trivial, fun G => (ncTerm_capped _ _ _ _ G).1,
    (ncTerm_capped _ _ _ _ (fun _ => zeroDig)).2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermRep
