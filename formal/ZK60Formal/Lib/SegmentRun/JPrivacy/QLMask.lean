/-
The shared query-log model of the honest prover, part 6: the endpoint mask opener with its table tree computed once.

`LeafRuleProver.maskFromR lr` recomputes the mask table's root (`maskRootOfR`, depth `12`), compares it with the
committed root, then opens (`maskProveR`): `θ` (one squeeze), `q'`'s absorb, the `2S + 2` row coefficients, the
proximity absorb, the `256` indices below `4096`, and every opened column with its path (`pathOfR`). Here the tree is
computed once per call (`QLOpen.tableTreeOC`) and every path is read from it:

* `maskProveOC lv` (`maskProveOC_run`: `maskProveR lr` when `lv` holds the honest paths; the indices are below
  `mDom = 2^12`, `mIdx_lt`); budget `1 + (1 + ((2S + 2) + (1 + (256 + 0))))`;
* **`maskFromOC`** (`maskFromOC_run`: its value is `maskFromR lr` under `liftH`, on every input; `maskFromOC_bounded`:
  the `2^12` leaves and parents, then the opener).

`maskProveOC` is irreducible: with `mQ`, `mDom` literal the unifier could evaluate its index squeezes (the same reason
`HonestOpen.mIdx` is).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the mask opener asks its `θ` squeeze (NOT bounded by `0`,
`ncMask_not_bounded0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpen

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLMask

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab mCol mTheta mQw mT1 mRs mPw mT2 mIdx polyWords qPoly pPoly ofMO)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcChVecOC jcChVecOC_run
  jcChVecOC_bounded jcAbOC jcAbOC_run jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcChIdxOC_run jcChIdxOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (rootOfR pathOfR maskProveR bMaskR maskRootOfR maskFromR)

section Mask

variable {L : ℕ} {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (ω512 ω4096 : Fp)

/-- **`maskProveR lr` with the paths read from stored levels `lv`.** -/
@[irreducible] noncomputable def maskProveOC (lv : List (Array Dig)) (M : MTable) (S : ℕ) (fs : List MaskFunctional)
    (t : Tr) : OC (QB L) Dig (MaskOpening × Tr) :=
  (jcSqOC t).bind fun r0 =>
    (jcAbOC r0.2 maskQLabel ((polyWords U hbij (qPoly U (algebraMap GF K ω512.toGF) M S fs
        ((challengeFp2Of r0.1).toK U))).flatMap Fp2.toBytes)).bind fun t1 =>
      (jcChVecOC t1 (2 * S + 2)).bind fun rv =>
        (jcAbOC rv.2 maskProxLabel ((polyWords U hbij (pPoly U M S rv.1)).flatMap Fp2.toBytes)).bind fun t2 =>
          (jcChIdxOC t2 mQ mDom).bind fun io =>
            .ret (⟨polyWords U hbij (qPoly U (algebraMap GF K ω512.toGF) M S fs ((challengeFp2Of r0.1).toK U)),
              polyWords U hbij (pPoly U M S rv.1),
              (io.getD ([], t2)).1.map fun j => (j, mCol S (cosetPt ω4096) M j, M.salts j, readPath zeroDig lv j)⟩,
              (io.getD ([], t2)).2)

/-- The mask opener's indices are below `mDom = 2^12`. -/
theorem mIdx_lt (H : HIn → Dig) (M : MTable) (S : ℕ) (fs : List MaskFunctional) (t : Tr) :
    ∀ j ∈ (mIdx H U hbij ω512 M S fs t).1, j < 2 ^ 12 := by
  intro j hj
  unfold mIdx Tr.challengeIndices at hj
  rw [show mDom = 2 ^ 12 from rfl] at hj
  split_ifs at hj
  · exact TowerTotal.idxLoop_lt H 12 mQ _ mQ [] (fun i hi => by simp at hi) j hj
  · simp at hj

theorem maskProveOC_run {lr : LeafRule} (G : QB L → Dig) (tag : MTag) (lv : List (Array Dig)) (M : MTable)
    (S : ℕ) (fs : List MaskFunctional) (t : Tr)
    (hlv : ∀ j < 2 ^ 12, readPath zeroDig lv j = pathOfR lr (liftH G) tag 12 (mTab S (cosetPt ω4096) M) j) :
    (maskProveOC U hbij ω512 ω4096 lv M S fs t).run G = maskProveR lr (liftH G) tag U hbij ω512 ω4096 M S fs t := by
  have hcols := mIdx_lt U hbij ω512 (liftH G) M S fs t
  have hL : (maskProveOC U hbij ω512 ω4096 lv M S fs t).run G =
      (⟨mQw (liftH G) U hbij ω512 M S fs t, mPw (liftH G) U hbij ω512 M S fs t,
        (mIdx (liftH G) U hbij ω512 M S fs t).1.map fun j =>
          (j, mCol S (cosetPt ω4096) M j, M.salts j, readPath zeroDig lv j)⟩,
        (mIdx (liftH G) U hbij ω512 M S fs t).2) := by
    unfold maskProveOC mIdx
    simp only [OC.run_bind, jcSqOC_run, jcAbOC_run, jcChVecOC_run, jcChIdxOC_run, OC.run]
    rfl
  rw [hL]
  unfold maskProveR
  refine Prod.ext ?_ rfl
  refine congrArg (MaskOpening.mk _ _) ?_
  exact List.map_congr_left fun j hj => by rw [hlv j (hcols j hj)]

theorem maskProveOC_bounded (lv : List (Array Dig)) (M : MTable) (S : ℕ) (fs : List MaskFunctional) (t : Tr) :
    (maskProveOC (L := L) U hbij ω512 ω4096 lv M S fs t).Bounded (1 + (1 + ((2 * S + 2) + (1 + (mQ + 0))))) := by
  unfold maskProveOC
  exact OC.Bounded.bind (jcSqOC_bounded t) fun r0 => OC.Bounded.bind (jcAbOC_bounded _ _ _) fun t1 =>
    OC.Bounded.bind (jcChVecOC_bounded t1 (2 * S + 2)) fun rv => OC.Bounded.bind (jcAbOC_bounded _ _ _) fun t2 =>
      OC.Bounded.bind (jcChIdxOC_bounded t2 mQ mDom) fun io => ret_bounded (I := QB L) (O := Dig) _ 0

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **`maskFromR lr` by queries**: the mask table's tree once, the root check against it, the opening read from it. -/
noncomputable def maskFromOC (tag : MTag) (slots : ℕ) (table : MTable) (root : Dig) (fs : List Block.MaskFunctional)
    (t : Tr) : OC (QB L) Dig (Except String Block.MaskOpening) :=
  (tableTreeOC lo tag 12 (mTab slots (cosetPt (rootFp 12)) table)).bind fun lv =>
    if (readRoot lv).getD zeroDig ≠ root then .ret (.error "mask table root differs")
    else (maskProveOC U hbij (rootFp 9) (rootFp 12) lv table slots (fs.map toMF) t).bind fun r =>
      .ret (.ok (ofMO r.1))

theorem maskFromOC_run (G : QB L → Dig) (tag : MTag) (slots : ℕ) (table : MTable) (root : Dig)
    (fs : List Block.MaskFunctional) (t : Tr) :
    (maskFromOC U hbij lo tag slots table root fs t).run G = maskFromR lr (liftH G) tag U hbij slots table root fs t := by
  unfold maskFromOC maskFromR maskRootOfR
  rw [OC.run_bind, tableTree_root lo G tag 12 _, Option.getD_some]
  by_cases hroot : rootOfR lr (liftH G) tag 12 (mTab slots (cosetPt (rootFp 12)) table) ≠ root
  · rw [if_pos hroot, if_pos hroot]
    rfl
  · rw [if_neg hroot, if_neg hroot, OC.run_bind, OC.run,
      maskProveOC_run U hbij (rootFp 9) (rootFp 12) G tag _ table slots _ t
        (fun j hj => tableTree_path lo G tag 12 _ j hj)]
    rfl

theorem maskFromOC_bounded (tag : MTag) (slots : ℕ) (table : MTable) (root : Dig) (fs : List Block.MaskFunctional)
    (t : Tr) : (maskFromOC U hbij lo tag slots table root fs t).Bounded
      ((2 ^ 12 * lo.bd + 2 ^ 12) + ((1 + (1 + ((2 * slots + 2) + (1 + (mQ + 0))))) + 0)) := by
  unfold maskFromOC
  refine OC.Bounded.bind (tableTreeOC_bounded lo tag 12 _) fun lv => ?_
  split_ifs
  · trivial
  · exact OC.Bounded.bind (maskProveOC_bounded U hbij (rootFp 9) (rootFp 12) lv table slots _ t) fun r =>
      ret_bounded (I := QB L) (O := Dig) _ 0

end Mask

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: the mask opener asks its `θ` squeeze (`32 + 7 + 8 = 47 ≤ 64` bytes): not bounded by `0`. -/
theorem ncMask_not_bounded0 {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (lv : List (Array Dig)) (M : MTable) (S : ℕ)
    (fs : List MaskFunctional) (t : Tr) :
    ¬ (maskProveOC (L := 64) U hbij Fp.zero Fp.zero lv M S fs t).Bounded 0 := by
  have h1 : (squeezeMsg t.state t.counter).length ≤ 64 := by
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  unfold maskProveOC
  simp [jcSqOC, h1, OC.bind, OC.Bounded]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = ⟨zeroDig, 0, none⟩
  honestAccepts t := ¬ (maskProveOC (L := 64) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij Fp.zero
    Fp.zero [] ⟨fun _ => 0, fun _ => zeroDig⟩ 0 [] t).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨zeroDig, 0, none⟩, rfl, ncMask_not_bounded0 _ _ _ _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLMask
