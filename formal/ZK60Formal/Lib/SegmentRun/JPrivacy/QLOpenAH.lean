/-
The shared query-log model of the honest prover, part 21: the endpoint stages' opening phase (`M`, `A`, `H`) on the
STORED trees.

`OwnedEndpoints.openM_A_H` at the native openers (`maskFromR`, `pcsFromR lr` of the stage's `A` and `H` tables) asks for
each opener its table's whole tree again (the root check recomputes it). Here every tree is passed in, committed once
by the stage:

* `pcsStoredOC` (`pcsFromR lr` on a stored tree: the rate check, the root read from the tree, the opening read from its
  stored paths; `pcsStoredOC_run`);
* **`openMAHOC`** (`openMAHOC_run`: EQUAL to `openM_A_H` at the native openers under `liftH`, on every input, when the
  stage's checks are the rule's: `checkOpeningExec` at the `A`/`H` geometries, `pcsAtR lr` at the `A`/`H` rows, and the
  mask check `maskFieldR lr`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a shape whose depth is below its message log refuses with no query
(`ncStored_rate`), and a stored tree whose root differs from the claimed one refuses with no query (`ncStored_root`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEpV
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlockC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab ofMO ofOZ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened openM_A_H LocalOpenings)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTree_root tableTree_path pcsProveOC pcsProveOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC maskProveOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC checkOpeningOC_run pcsAtOC pcsAtOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bind_congrE')
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pcsFromR maskRootOfR maskFromR)

/-! ## 1. A PCS opening on a stored tree -/

section Stored

variable {lr : LeafRule} {L : ℕ}

/-- **`pcsFromR lr` on a stored tree** (`QLOpen.pcsFromOC` with the tree passed in). -/
def pcsStoredOC (lv : List (Array Dig)) (g : CommitShape) (table : Table) (root : Dig) (cs : List Block.ZClaim)
    (t : Tr) : OC (QB L) Dig (Except String Block.OpeningZk) :=
  if g.depth < g.logN then .ret (.error "endpoint table root or rate differs")
  else if (readRoot lv).getD zeroDig ≠ root then .ret (.error "endpoint table root or rate differs")
  else (pcsProveOC lv ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ table (cs.map toZClaim) t).bind fun r =>
    .ret (.ok (ofOZ r.1))

theorem pcsStoredOC_run (lo : LeafOC lr L) (G : QB L → Dig) (tag : MTag) (g : CommitShape) (table : Table)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    (pcsStoredOC ((tableTreeOC lo tag g.depth table).run G) g table root cs t).run G
      = pcsFromR lr (liftH G) tag g table root cs t := by
  unfold pcsStoredOC pcsFromR
  by_cases hd : g.depth < g.logN
  · rw [if_pos hd, if_pos (Or.inl hd)]
    rfl
  · rw [if_neg hd, tableTree_root lo G tag g.depth table, Option.getD_some]
    by_cases hroot : rootOfR lr (liftH G) tag g.depth table ≠ root
    · rw [if_pos hroot, if_pos (Or.inr hroot)]
      rfl
    · rw [if_neg hroot, if_neg (by tauto), OC.run_bind, OC.run]
      have hnn : (⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ : PcsPrm).nn = 2 ^ g.depth := by
        show 2 ^ g.logN * 2 ^ (g.depth - g.logN) = 2 ^ g.depth
        rw [← pow_add]
        congr 1
        omega
      rw [pcsProveOC_run G tag g.depth table _ (fun j hj => tableTree_path lo G tag g.depth table j hj) _ hnn]
      rfl

end Stored

/-! ## 2. The opening phase -/

section Phase

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`openM_A_H` on the stored `M`, `A`, `H` trees.** -/
noncomputable def openMAHOC (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape)
    (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor) :
    OC (QB L) Dig (Except String Opened) :=
  if (st.acc.fs ++ st.acc.hostFs).length ≠ nF then .ret (.error "classifier stage functional count") else
  (maskProveOC U hbij (rootFp 9) (rootFp 12) lvM Tm ns ((st.acc.fs ++ st.acc.hostFs).map toMF) st.tr).bind fun mp =>
  ebind (maskFieldOC lo tag Sv mroot (st.acc.fs ++ st.acc.hostFs) (ofMO mp.1) st.tr) fun afterM =>
  if (outStage && !st.acc.claims.out.isEmpty) = true then
    .ret (.error "classifier stage OUT-C: output endpoint claim") else
  ebind (checkOpeningOC oA logN st.acc.claims.a afterM) fun _ =>
  ebind (pcsStoredOC lvA gA TA aroot st.acc.claims.a afterM) fun a =>
  ebind (pcsAtOC lo tag logN lr' q aroot rowsA st.acc.claims.a a afterM) fun afterA =>
  ebind (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) afterA) fun _ =>
  ebind (pcsStoredOC lvH gH TH hroot (st.acc.claims.h ++ [logup]) afterA) fun h =>
  ebind (pcsAtOC lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) h afterA) fun afterH =>
  .ret (.ok ⟨ofMO mp.1, a, h, afterM, afterA, afterH⟩)

theorem maskFromR_ok (G : QB L → Dig) (tag : MTag) (ns : ℕ) (Tm : MTable) (fs : List Block.MaskFunctional) (t : Tr) :
    maskFromR lr (liftH G) tag U hbij ns Tm (maskRootOfR lr (liftH G) tag ns Tm) fs t
      = .ok (ofMO (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.maskProveR lr (liftH G) tag U hbij (rootFp 9)
          (rootFp 12) Tm ns (fs.map toMF) t).1) :=
  QLBlock.maskFromR_self lr (liftH G) tag U hbij ns Tm fs t

/-- **The opening phase's run is `openM_A_H` at the native openers**, on every input, when the stage's opening checks
are the rule's. -/
theorem openMAHOC_run (G : QB L → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (gA gH : CommitShape) (TA : Table)
    (Th : List Fp2 → Table) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ) (draws : List Fp2) (bs : Tr) (nF : ℕ)
    (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (chk : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (hcA : ∀ cl t, chk (liftH G) .a cl t = checkOpeningExec (liftH G) oA logN cl t)
    (hcH : ∀ cl t, chk (liftH G) .h cl t = checkOpeningExec (liftH G) oH logN cl t)
    (pv : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (hpA : ∀ root cl o t, pv (liftH G) .a root cl o t = pcsAtR lr tag logN lr' q (liftH G) root rowsA cl o t)
    (hpH : ∀ root cl o t, pv (liftH G) .h root cl o t = pcsAtR lr tag logN lr' q (liftH G) root rowsH cl o t) :
    (openMAHOC lo U hbij tag Sv ns Tm ((tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run G) gA gH TA
        (Th draws) ((tableTreeOC lo tag gA.depth TA).run G) ((tableTreeOC lo tag gH.depth (Th draws)).run G) oA oH logN
        lr' q rowsA rowsH (rootOfR lr (liftH G) tag gA.depth TA) (rootOfR lr (liftH G) tag gH.depth (Th draws))
        (maskRootOfR lr (liftH G) tag ns Tm) nF outStage logup st).run G
      = openM_A_H ⟨maskFromR lr (liftH G) tag U hbij ns Tm, pcsFromR lr (liftH G) tag gA TA,
          fun ch => pcsFromR lr (liftH G) tag gH (Th ch)⟩ (chk (liftH G)) (maskFieldR lr tag Sv (liftH G))
          (pv (liftH G)) ⟨rootOfR lr (liftH G) tag gA.depth TA, maskRootOfR lr (liftH G) tag ns Tm,
            rootOfR lr (liftH G) tag gH.depth (Th draws), draws, bs⟩ nF outStage logup st := by
  unfold openMAHOC openM_A_H
  simp only [apply_ite (OC.run G), OC.run, OC.run_bind, ebind_run,
    maskProveOC_run U hbij (rootFp 9) (rootFp 12) G tag _ Tm ns _ _
      (fun j hj => tableTree_path lo G tag 12 _ j hj), maskFieldOC_run, checkOpeningOC_run, pcsAtOC_run,
    pcsStoredOC_run lo G]
  refine QLBlock.ite_congr' rfl (fun _ => rfl) fun _ => ?_
  rw [maskFromR_ok U hbij G tag ns Tm, QLBlock.hbE]
  refine bind_congrE' rfl fun afterM => ?_
  refine QLBlock.ite_congr' rfl (fun _ => rfl) fun _ => ?_
  refine bind_congrE' (hcA _ _).symm fun _ => ?_
  refine bind_congrE' rfl fun a => ?_
  refine bind_congrE' (hpA _ _ _ _).symm fun afterA => ?_
  refine bind_congrE' (hcH _ _).symm fun _ => ?_
  refine bind_congrE' rfl fun h => ?_
  refine bind_congrE' (hpH _ _ _ _).symm fun afterH => ?_
  rfl

end Phase

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Failure fixture**: a shape whose depth is below its message log refuses with no query. -/
theorem ncStored_rate (lv : List (Array Dig)) (table : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    pcsStoredOC (L := 64) lv ⟨1, 0, 1⟩ table root cs t = .ret (.error "endpoint table root or rate differs") := by
  unfold pcsStoredOC
  simp

/-- **Failure fixture**: an empty stored tree (root read as zero) against a nonzero root refuses with no query. -/
theorem ncStored_root (table : Table) (cs : List Block.ZClaim) (t : Tr) (root : Dig) (hr : root ≠ zeroDig) :
    pcsStoredOC (L := 64) [] ⟨0, 0, 1⟩ table root cs t = .ret (.error "endpoint table root or rate differs") := by
  unfold pcsStoredOC
  have h1 : ¬ ((⟨0, 0, 1⟩ : CommitShape).depth < (⟨0, 0, 1⟩ : CommitShape).logN) := by decide
  have h2 : (readRoot ([] : List (Array Dig))).getD zeroDig ≠ root := fun h => hr (by rw [← h]; rfl)
  rw [if_neg h1, if_pos h2]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises root := root ≠ zeroDig
  honestAccepts root := (∀ (table : Table) (cs : List Block.ZClaim) (t : Tr),
      pcsStoredOC (L := 64) [] ⟨0, 0, 1⟩ table root cs t = .ret (.error "endpoint table root or rate differs"))
    ∧ ∀ (table : Table) (cs : List Block.ZClaim) (t : Tr),
      pcsStoredOC (L := 64) [] ⟨1, 0, 1⟩ table root cs t = .ret (.error "endpoint table root or rate differs")

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hne : (List.Vector.replicate 32 1 : Dig) ≠ zeroDig := fun h =>
    absurd (congrArg (fun d : Dig => d.toList.head?) h) (by decide)
  exact ⟨_, hne, fun table cs t => ncStored_root table cs t _ hne, fun table cs t => ncStored_rate [] table _ cs t⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH
