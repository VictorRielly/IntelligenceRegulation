/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 2 (profile J, `w16b6j-dev-v1`): **the endpoint's stage
terms `hIn` / `hOut` in the closure lane's exact premise shapes**, at the H-tower (first rung `fH (liftH G)` at oracle
`G`, as `RunBrM4H.jrun_knowledge_4bNHM` at `fH := F.fH`), with `InSat` / `OutSat` fixed to IN-C's and OUT-C's real
relations at the four-cut chain (`jcsInRel` / `jcsOutRel` at `jcX4`).

`ComposeI.jcsci_inc_bound` and `ComposeO.jcsc_outc_bound` bound the larger events in which the census conjunct
`CensusOK` is replaced by its consequence on J's view, `JStageIOV` at the common log `jcLg4` (and, for IN-C, with the
input commitment's closeness `CloseIn` at `jcLg4` as a conjunct). Here those bounds are lifted to the endpoint's events:

* **`jcsst_hIn_of`**: `Pr[RunAcc ∧ CensusOK (ev := jcsEv, X := jcX4) ∧ ¬ jcsInRel … jcX4] ≤ ε` from the `ComposeI`
  form `≤ ε` and `CloseIn` at `jcLg4` for every oracle (`hcl`, ruling (c), NAMED);
* **`jcsst_hOut_of`**: `Pr[RunAcc ∧ CensusOK ∧ ¬ jcsOutRel … jcX4] ≤ ε` from the `ComposeO` form `≤ ε`.

The census conjunct gives `JStageIOV` by `JRunProf.jStageIOV_of` with `hX` DISCHARGED (`jcXr_hXJ`: J's matrix `jcX4`
is the extraction at J's root on the common log, on every trace); `CensusOK` at the H-tower is `CensusOK` at the
constant rung `fH (liftH G)` at `G` (both read the tower at `G` only).

**The plug-in** (closure lane's endpoint, `ev := jcsEv`, `I := fun G => jStageStepsS (liftH G) Vi p epRoot Vo`,
`J := jInstJ …`, `cfg := jCfgV2 kOpen nttLog`, `fH := F.fH`):
`InSat := fun G => jcsInRel Rp piB jcsPix0 tokX (jcX4 …) G`, `OutSat := fun G => jcsOutRel Rp piB jcsPix0 b (jcX4 …) G`,
`hIn := jcsst_hIn_of … (jcsci_inc_bound … hopenIn) hcl`, `hOut := jcsst_hOut_of … (jcsc_outc_bound … hopenOut)`, with
`εIn := εInOpen + slot + define-draw + LogUp` (IN-C's, at block `0`'s prover) and `εOut` OUT-C's likewise; the opening
premises `JcsOpenBndIn` / `JcsOpenBndOut` stay NAMED (ruling 04:26:30Z), `CloseIn` named (`hcl`), `EpOkP` open,
`vdChk_le` named. The two bounds are stated at the H-tower (`JcBlkRepH`, `BridgeH.Rep4`; this commit generalizes
`RunPv.jcsp_inc_doom_pv`, `jcsp_inc_bound`, `RunPvO.jcsRepO_run`, `jcspo_outc_doom_pv`, `jcspo_outc_bound`,
`ComposeO.jcsc_outc_bound`, `ComposeI.jcsci_inc_bound` from a fixed rung `first` to `fH`; the old statements are the
constant family `fH := fun _ => first`, `Rep4.jcBlkRepH_const`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the named premise `hcl` (`CloseIn`) is inhabited and can fail (RunEp's
`ncep_close_zero`, `ncep_far_one`). No new probability bound is created here (the lifts keep the bound).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.EndH

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open scoped ENNReal

section Lift

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJp" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **`hIn` AT THE ENDPOINT'S EVENT, FROM `ComposeI`'S** (the H-tower; `InSat` IN-C's relation at `jcX4`, `ev := jcsEv`):
the census gives the stages' IO half on J's view at the common log (`jStageIOV_of`, `hX` by `jcXr_hXJ`), and
`CloseIn` at the common log is the named premise `hcl` (ruling (c)). -/
theorem jcsst_hIn_of (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (epX : StgVw L → Block.ZClaim → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    {l : ℕ} (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (s : ClsStmt Hdr)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (ε : ℝ≥0∞)
    -- ruling (c): the input commitment's openings on the common log are close, at every oracle (NAMED)
    (hcl : ∀ G : QB L → Dig,
      let C := shdP_cin Hdr tag
      let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
      CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
    (h : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ (let C := shdP_cin Hdr tag
         let ops := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11)
           (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) s
         CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX ops) (exU ops))
      ∧ JStageIOV U jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
          (jcSegs Adv) Rt G
      ∧ ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJp tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
          ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ ε) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
          (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) U jcsEv
          (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
      ∧ ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJp tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) j.val) 768).1
          ((CinJp tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ ε := by
  refine le_trans (prH_mono ?_) h
  intro G hG
  obtain ⟨hacc, hcen, hnot⟩ := hG
  refine ⟨hacc, hcl G, ?_, hnot⟩
  exact jStageIOV_of U hU jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
    (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
    (jcSegs Adv) Rt (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G hcen
    (fun T => jcXr_hXJ xJ (Block.absOfC (chainEncB key domain hs L hL))
      (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R _ JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G T)

/-- **`hOut` AT THE ENDPOINT'S EVENT, FROM `ComposeO`'S** (the H-tower; `OutSat` OUT-C's relation at `jcX4`, verdict `b`,
`ev := jcsEv`): the census gives the stages' IO half on J's view at the common log (`jStageIOV_of`, `hX` by
`jcXr_hXJ`). -/
theorem jcsst_hOut_of (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (b : ℕ) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (epX : StgVw L → Block.ZClaim → K)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    {l : ℕ} (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (Adv : OC (QB L) Dig (List (List UInt8))) (ε : ℝ≥0∞)
    (h : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ JStageIOV U jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
          (jcSegs Adv) Rt G
      ∧ ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ ε) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
          (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l (jcSegs Adv) U jcsEv
          (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
      ∧ ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) ≤ ε := by
  refine le_trans (prH_mono ?_) h
  intro G hG
  obtain ⟨hacc, hcen, hnot⟩ := hG
  refine ⟨hacc, ?_, hnot⟩
  exact jStageIOV_of U hU jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
    (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
    (jcSegs Adv) Rt (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G hcen
    (fun T => jcXr_hXJ xJ (Block.absOfC (chainEncB key domain hs L hL))
      (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R _ JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G T)

end Lift

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (ncepD ncep_close_zero ncep_far_one)

/-- The component's non-vacuity (gate convention): the named premise `hcl` of `jcsst_hIn_of` (`CloseIn`) is inhabited
and can fail: zero rows are close to the zero code over `GF`, a row of ones is not (`RunEp`'s fixtures). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Finset (Fin 2)
  premises X := X = Finset.univ
  honestAccepts X := CloseIn ncepD 0 X (fun _ : Unit => (0 : Fin 2 → GF))
    ∧ ¬ CloseIn ncepD 0 X (fun _ : Unit => fun _ : Fin 2 => (1 : GF))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨Finset.univ, rfl, ncep_close_zero, ncep_far_one _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.EndH
