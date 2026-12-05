/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 4: **the run–block bridge
`hBr` at the oracle-indexed first rung**, and run soundness with `hBr` replaced by the block provers' headers (the twin
of `JRunBridge.jBr_of_hdr` / `jrun_knowledge_hdr`; `JRunBridge.lean` untouched).

On J's run with the block tower at `fH (liftH G)` (`jBlockTower (liftH G) tags cfg (fH (liftH G))`), every accepted
block stage is J's block verifier with the parameters `jcJpH (J k) fH G` (first rung `fH (liftH G)`): this is the
EXISTING `blockRun_jBlockVerify` applied at that oracle's parameters (it is stated for any `H`, `J` and `first`); the run's
block steps do not read the first rung (`jBlockSteps_jpH`, `rfl`). So:

* **`jBr_of_hdrH`**: `Run.JcBrH` (the bridge `jrun_knowledge_H` asks) from the block provers' headers (`HdrOK`, as in
  `jBr_of_hdr`), for a per-block family `bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)` with `(bi k).jp = J k`;
* **`jrun_knowledge_hdrH`**: `jrun_knowledge_H` on J's instance (`jSig`, `jBlockSteps`, the tower at `fH (liftH G)`)
  with `hBr` DISCHARGED by `jBr_of_hdrH`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jBlockSteps_jpH` at `BlkRep.ncJP` with the oracle-indexed rung
`Run.ncFH` (the run's block steps are the same at the two oracles `Run.ncG0`, `Run.ncG1` while the parameters' first
rungs differ, `Run.jcJpH_moves`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open scoped ENNReal

/-! ## 1. The run's block steps do not read the first rung -/

section Steps

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

theorem jBlockSteps_jpH (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (G : QB L → Dig) :
    jBlockSteps (SrcC := SrcC) (FP := FP) (Bytes := Bytes) (InSeg := InSeg) (OutSeg := OutSeg) (Blk := Blk)
        (WideClaims := WideClaims) (JointProof := JointProof) H (fun k => jcJpH (J k) fH G)
      = jBlockSteps H J := rfl

end Steps

/-! ## 2. `hBr` from the headers -/

section Br

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`hBr` at the oracle-indexed first rung, from the headers**: if every block's prover meets `HdrOK` against the
run's trace, block `k` passes J's verifier with the first rung `fH (liftH G)`, and the records it returns are the
run's. -/
theorem jBr_of_hdrH (key : Option Dig) (domain : List UInt8)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G)
        (jBlockTower (liftH G) tags cfg (fH (liftH G))) (JT G) l (segs G)) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr) :
    JcBrH key domain E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
      JT l segs bi fH := by
  intro G T k hk
  obtain ⟨h2, hb, hlen, hfit, hrun⟩ := hHdr G T k hk
  have hJt' : ∀ j, (jcJpH (J j) fH G).tags = tags ∧ (jcJpH (J j) fH G).cfg = cfg
      ∧ (jcJpH (J j) fH G).first = fH (liftH G) := fun j => ⟨(hJt j).1, (hJt j).2, rfl⟩
  have hv := blockRun_jBlockVerify (liftH G) (fun j => jcJpH (J j) fH G) tags cfg (fH (liftH G)) hJt' (R G) (segs G)
    _ k _ _ _ _ (T.blk k hk)
  have hjk : (jcAtH (bi k) fH G).jp = jcJpH (J k) fH G := by
    show jcJpH (bi k).jp fH G = jcJpH (J k) fH G
    rw [hjp k]
  refine ⟨?_, fun ios t' h => ?_⟩
  · show JBlockAcc key domain (jcAtH (bi k) fH G).jp k (bi k).hdrLen G ((bi k).A.run G)
    refine ⟨hlen, hfit, (T.blk k hk).recs, (T.st (k + 1)).1, ?_⟩
    rw [hjk, h2, hb, hrun]
    exact hv
  · rw [hjk, h2, hb, hrun, hv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

end Br

/-! ## 3. Run soundness on J's instance with `hBr` from the headers -/

section RunHdr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`jrun_knowledge_H` on J's instance, `hBr` from the headers** (twin of `jrun_knowledge_hdr`): J's block stage
(`jBlockSteps`), the block tower at the oracle-indexed first rung, one shape per block; every other hypothesis is
`jrun_knowledge_H`'s. -/
theorem jrun_knowledge_hdrH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams)
    (h24 : ∀ k, (S k).h24 = true) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G)
        (jBlockTower (liftH G) tags cfg (fH (liftH G))) (JT G) l (segs G)) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr)
    (hcsIO : JcCsIOD U key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs ev X bi)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
        JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT
        l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT
        l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (fun G => evFirst U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (fun G => evLater key domain k (jcAtH (bi k) fH G) G) ≤ εlater k)
    (hM : ∀ k < blocks, prH (fun G => evM U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εM k)
    (hSc : ∀ k < blocks, prH (fun G => evSc U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (fun G => evRel U key domain hs hL k (jcAtH (bi k) fH G) G) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (fun G => evLk U key domain hs hL fams k (jcAtH (bi k) fH G) G) ≤ εlk k)
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
      ∧ evIO U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G)))
          JT l segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G)
          ∧ JChainD key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k :=
  jrun_knowledge_H U hU key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
    (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs ev X fams hF hW h24 bi fH
    (jBr_of_hdrH key domain E R I JT J tags cfg fH hJt l segs bi hjp hHdr) hcsIO InSat OutSat εJ εIn εOut εfirst
    εlater εM εsc εrel εlk hJ hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunHdr

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- **The run's block steps are the same at two oracles** whose parameters' first rungs differ (`jcJpH_moves`). -/
theorem ncSteps_same :
    jBlockSteps (SrcC := Unit) (FP := Unit) (Bytes := Unit) (InSeg := Unit) (OutSeg := Unit) (Blk := Unit)
        (WideClaims := Unit) (JointProof := Unit) (liftH ncG0) (fun _ => jcJpH ncJP ncFH ncG0)
      = jBlockSteps (liftH ncG0) (fun _ => jcJpH ncJP ncFH ncG1) := by
  rw [jBlockSteps_jpH (L := 256) (liftH ncG0) (fun _ => ncJP) ncFH ncG0,
    jBlockSteps_jpH (L := 256) (liftH ncG0) (fun _ => ncJP) ncFH ncG1]

/-- The component's non-vacuity (gate convention): at two oracles giving different first rungs, J's run block steps
are unchanged (the first rung enters only through the tower and the block verifier). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((jcJpH ncJP ncFH ncG0).first ()).w2Root () ≠ ((jcJpH ncJP ncFH ncG1).first ()).w2Root ()
  honestAccepts _ :=
    jBlockSteps (SrcC := Unit) (FP := Unit) (Bytes := Unit) (InSeg := Unit) (OutSeg := Unit) (Blk := Unit)
        (WideClaims := Unit) (JointProof := Unit) (liftH ncG0) (fun _ => jcJpH ncJP ncFH ncG0)
      = jBlockSteps (liftH ncG0) (fun _ => jcJpH ncJP ncFH ncG1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcJpH_moves, ncSteps_same⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br
