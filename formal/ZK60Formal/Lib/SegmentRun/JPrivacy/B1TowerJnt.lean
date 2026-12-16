/-
Route (b1), D110: fixed-schedule `PProg` model (`jointTowerFixedProg`), exact `_run` agreement with
`produceJointTowerR lrV2`, and explicit-schedule `SliceSpecJ` proof for the OUT-C joint boundary tower.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerBlk

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.B6b.TowerExec
open ZK60.J (blocks sites)
open ZK60.ProtocolClassify (ClsHdrW abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum makeRounds proveMaskedFold)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins initialWeights encodeSuffix
  encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 replayR verifyBaseR laterChainR
  jointVerifyR jointVerifyXR srcColsR firstJointR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsR commitRowsWithR commitSourceR afterSwitchR
  proveLaterR proveBaseLineR proveSuffixR produceJointTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail (laterOk_of_replayR baseOk_of_verifyBaseR)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (TailOk decodeJoint_encode)
open ZK60.Lib.SegmentRun.JHonest.TowerWireR (laterOk_of_firstJointR)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

section JointTower

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ### Joint Tower (`jointTowerFixedProg` in OUT-C) -/

/-- Absorb ops of one `SiteJ` inside `bindJoint`. -/
def siteAbsOps (o : ℕ) (c : SiteJ) : List (List UInt8 × List UInt8) :=
  [(ascii "joint-classifier-final-site", le64 (UInt64.ofNat o)),
   (ascii "joint-classifier-final-value", [c.value].flatMap Fp2.toBytes),
   (ascii "joint-classifier-final-part-count", le64 (UInt64.ofNat c.terms.length))] ++
  c.terms.flatMap fun m =>
    [(ascii "joint-classifier-term-row", le64 (UInt64.ofNat m.row)),
     (ascii "joint-classifier-term-column", le64 (UInt64.ofNat m.column)),
     (ascii "joint-classifier-term-log", le64 (UInt64.ofNat m.log)),
     (ascii "joint-classifier-term-coefficient", [m.coef].flatMap Fp2.toBytes),
     (ascii "joint-classifier-term-is-evaluation", le64 (if m.point.isSome then 1 else 0)),
     (ascii "joint-classifier-term-point", (m.point.getD []).flatMap Fp2.toBytes)]

private theorem leBytes_lenJ (k n : ℕ) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

private theorem le64_lenJ (u : UInt64) : (le64 u).length = 8 := by
  simp [le64, leBytes_lenJ]

theorem siteAbsOps_length (o : ℕ) (c : SiteJ) : (siteAbsOps o c).length = 3 + 6 * c.terms.length := by
  unfold siteAbsOps; rw [List.length_append, List.length_flatMap]
  have hsum : (c.terms.map fun m => ([(ascii "joint-classifier-term-row", le64 (UInt64.ofNat m.row)),
      (ascii "joint-classifier-term-column", le64 (UInt64.ofNat m.column)),
      (ascii "joint-classifier-term-log", le64 (UInt64.ofNat m.log)),
      (ascii "joint-classifier-term-coefficient", [m.coef].flatMap Fp2.toBytes),
      (ascii "joint-classifier-term-is-evaluation", le64 (if m.point.isSome then 1 else 0)),
      (ascii "joint-classifier-term-point", (m.point.getD []).flatMap Fp2.toBytes)] : List _).length).sum =
      6 * c.terms.length := by
    induction c.terms with
    | nil => rfl
    | cons _ r ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]; omega
  rw [hsum]; simp only [List.length_cons, List.length_nil]

theorem siteAbsOps_lab64 (o : ℕ) (c : SiteJ) : ∀ p ∈ siteAbsOps o c, p.1.length ≤ 64 := by
  intro p hp
  simp only [siteAbsOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with (rfl | rfl | rfl) | ⟨m, _, hm⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem siteAbsOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (o : ℕ) (c : SiteJ)
    (hpt : ∀ m ∈ c.terms, (m.point.getD []).length ≤ 64) :
    ∀ p ∈ siteAbsOps o c, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [siteAbsOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with (rfl | rfl | rfl) | ⟨m, hmIn, hm⟩
  · have : (ascii "joint-classifier-final-site").length = 27 := by decide +kernel
    have : (le64 (UInt64.ofNat o)).length = 8 := le64_lenJ _
    dsimp only; omega
  · have : (ascii "joint-classifier-final-value").length = 28 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · have : (ascii "joint-classifier-final-part-count").length = 33 := by decide +kernel
    have : (le64 (UInt64.ofNat c.terms.length)).length = 8 := le64_lenJ _
    dsimp only; omega
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · have : (ascii "joint-classifier-term-row").length = 25 := by decide +kernel
      have : (le64 (UInt64.ofNat m.row)).length = 8 := le64_lenJ _
      dsimp only; omega
    · have : (ascii "joint-classifier-term-column").length = 28 := by decide +kernel
      have : (le64 (UInt64.ofNat m.column)).length = 8 := le64_lenJ _
      dsimp only; omega
    · have : (ascii "joint-classifier-term-log").length = 25 := by decide +kernel
      have : (le64 (UInt64.ofNat m.log)).length = 8 := le64_lenJ _
      dsimp only; omega
    · have : (ascii "joint-classifier-term-coefficient").length = 33 := by decide +kernel
      dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
    · have : (ascii "joint-classifier-term-is-evaluation").length = 35 := by decide +kernel
      have : (le64 (if m.point.isSome then 1 else 0)).length = 8 := le64_lenJ _
      dsimp only; omega
    · have : (ascii "joint-classifier-term-point").length = 27 := by decide +kernel
      have := hpt m hmIn; dsimp only; rw [fp2_flatMap_toBytes_length]; omega

theorem siteAbsOps_foldl_eq (H : HIn → Dig) (t : Tr) (o : ℕ) (c : SiteJ) :
    (siteAbsOps o c).foldl (fun t x => t.absorb H x.1 x.2) t = absorbSite H t o c := by
  unfold siteAbsOps absorbSite
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only [Tr.absorbU64, Tr.absorbFp2]
  generalize ((t.absorb H (ascii "joint-classifier-final-site") (le64 (UInt64.ofNat o))).absorb H
    (ascii "joint-classifier-final-value") ([c.value].flatMap Fp2.toBytes)).absorb H
    (ascii "joint-classifier-final-part-count") (le64 (UInt64.ofNat c.terms.length)) = t0
  induction c.terms generalizing t0 with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    exact ih _

/-- All outer `.stage` absorbs of `bindJoint` (`2 + 54 * 21 = 1136` when every site has 3 terms). -/
def bindJointOuterOps (root : Dig) (cl : List SiteJ) : List (List UInt8 × List UInt8) :=
  [(ascii "joint-classifier-final-source-root", root.toList),
   (ascii "joint-classifier-final-site-count", le64 (UInt64.ofNat cl.length))] ++
  cl.zipIdx.flatMap fun (c, o) => siteAbsOps o c

def jointOuterAbsLen : ℕ := 1136

private theorem mem_fst_of_mem_zipIdx {α : Type} :
    ∀ (l : List α) (k : ℕ) (p : α × ℕ), p ∈ l.zipIdx k → p.1 ∈ l
  | [], _, _, h => by cases h
  | a :: rest, k, p, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_fst_of_mem_zipIdx rest (k + 1) p hr)

theorem bindJointOuterOps_length (root : Dig) (cl : List SiteJ)
    (hlen : cl.length = sites) (ht : ∀ c ∈ cl, c.terms.length = 3) :
    (bindJointOuterOps root cl).length = jointOuterAbsLen := by
  unfold bindJointOuterOps jointOuterAbsLen
  rw [List.length_append, List.length_flatMap]
  have hsum : ∀ (l : List (SiteJ × ℕ)), (∀ p ∈ l, p.1.terms.length = 3) →
      (l.map fun p => (siteAbsOps p.2 p.1).length).sum = 21 * l.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hall
      rw [List.map_cons, List.sum_cons, siteAbsOps_length, hall p List.mem_cons_self, List.length_cons,
        ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
      omega
  have hall : ∀ p ∈ cl.zipIdx, p.1.terms.length = 3 := fun p hp =>
    ht p.1 (mem_fst_of_mem_zipIdx cl 0 p hp)
  rw [hsum _ hall, List.length_zipIdx, hlen]
  simp only [List.length_cons, List.length_nil]
  decide

theorem bindJointOuterOps_lab64 (root : Dig) (cl : List SiteJ) :
    ∀ p ∈ bindJointOuterOps root cl, p.1.length ≤ 64 := by
  intro p hp
  simp only [bindJointOuterOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with (rfl | rfl) | ⟨⟨c, o⟩, _, hmem⟩
  · dsimp only; decide +kernel
  · dsimp only; decide +kernel
  · exact siteAbsOps_lab64 o c p hmem

theorem bindJointOuterOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (root : Dig) (cl : List SiteJ)
    (hpt : ∀ c ∈ cl, ∀ m ∈ c.terms, (m.point.getD []).length ≤ 64) :
    ∀ p ∈ bindJointOuterOps root cl, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [bindJointOuterOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with (rfl | rfl) | ⟨⟨c, o⟩, hmemZ, hmem⟩
  · have : (ascii "joint-classifier-final-source-root").length = 34 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "joint-classifier-final-site-count").length = 33 := by decide +kernel
    have : (le64 (UInt64.ofNat cl.length)).length = 8 := le64_lenJ _
    dsimp only; omega
  · exact siteAbsOps_fit hL20 o c (hpt c (mem_fst_of_mem_zipIdx cl 0 (c, o) hmemZ)) p hmem

/-- The 9 `.pt` absorbs on `.jointOpen` (7 from `bindJoint` child after `q6, q7` + 2 from `firstJoint` start). -/
def jointChildHeadOps (outerState : Dig) (outerCounter : UInt64) (root : Dig) (J : JointGeo)
    (tgt maskSum : Fp2) : List (List UInt8 × List UInt8) :=
  [(ascii "joint-classifier-outer-anchor", outerState.toList),
   (ascii "joint-classifier-outer-draw-count", le64 outerCounter),
   (ascii "joint-classifier-bound-source", root.toList),
   (ascii "joint-classifier-source-shape", J.src.bytes),
   (ascii "joint-classifier-w2-shape", J.later.w2.bytes),
   (ascii "joint-classifier-w3-shape", J.later.w3.bytes),
   (ascii "joint-classifier-w4-shape", J.later.w4.bytes),
   (ascii "joint-classifier-fold-target", [tgt].flatMap Fp2.toBytes),
   (ascii "joint-classifier-fold-mask-sum", [maskSum].flatMap Fp2.toBytes)]

theorem jointChildHeadOps_lab64 (outerState : Dig) (outerCounter : UInt64) (root : Dig) (J : JointGeo)
    (tgt maskSum : Fp2) : ∀ p ∈ jointChildHeadOps outerState outerCounter root J tgt maskSum, p.1.length ≤ 64 := by
  intro p hp
  simp only [jointChildHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem jointChildHeadOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (outerState : Dig) (outerCounter : UInt64)
    (root : Dig) (J : JointGeo) (tgt maskSum : Fp2) :
    ∀ p ∈ jointChildHeadOps outerState outerCounter root J tgt maskSum, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [jointChildHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : (ascii "joint-classifier-outer-anchor").length = 29 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "joint-classifier-outer-draw-count").length = 33 := by decide +kernel
    have : (le64 outerCounter).length = 8 := le64_lenJ _
    dsimp only; omega
  · have : (ascii "joint-classifier-bound-source").length = 29 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "joint-classifier-source-shape").length = 29 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "joint-classifier-w2-shape").length = 25 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "joint-classifier-w3-shape").length = 25 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "joint-classifier-w4-shape").length = 25 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "joint-classifier-fold-target").length = 28 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · have : (ascii "joint-classifier-fold-mask-sum").length = 30 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem jointChildHeadOps_foldl_eq (H : HIn → Dig) (kJoint kStage outerState : Dig) (outerCounter : UInt64)
    (root : Dig) (J : JointGeo) (tgt maskSum : Fp2) :
    (jointChildHeadOps outerState outerCounter root J tgt maskSum).foldl (fun t x => t.absorb H x.1 x.2)
      ⟨H ⟨some kJoint, absorbMsg (H ⟨some kJoint, startMsg (ascii jointOpening)⟩)
        (ascii "joint-classifier-outer-key") kStage.toList⟩, 0, some kJoint⟩ =
      ((((((((Tr.absorbU64 H (Tr.absorb H (Tr.absorb H (Tr.newTagged H (ascii jointOpening) kJoint)
        (ascii "joint-classifier-outer-key") kStage.toList)
        (ascii "joint-classifier-outer-anchor") outerState.toList)
        (ascii "joint-classifier-outer-draw-count") outerCounter).absorb H
        (ascii "joint-classifier-bound-source") root.toList).absorb H
        (ascii "joint-classifier-source-shape") J.src.bytes).absorb H
        (ascii "joint-classifier-w2-shape") J.later.w2.bytes).absorb H
        (ascii "joint-classifier-w3-shape") J.later.w3.bytes).absorb H
        (ascii "joint-classifier-w4-shape") J.later.w4.bytes).absorbFp2 H
        (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
        (ascii "joint-classifier-fold-mask-sum") [maskSum]) := rfl

/-- The `1 + 2 * gens.length` absorb ops of `jointT3`. -/
def jointT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List (List UInt8 × List UInt8) :=
  (ascii "joint-classifier-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
    gens.flatMap fun g =>
      [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
       (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem jointT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jointT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  unfold jointT3Ops; rw [List.length_cons, List.length_flatMap]
  have hsum : (gens.map fun g => ([(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
      (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)] : List _).length).sum =
      2 * gens.length := by
    induction gens with
    | nil => rfl
    | cons _ r ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]; omega
  omega

theorem jointT3Ops_lab64 (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ jointT3Ops ptarget gens, p.1.length ≤ 64 := by
  intro p hp
  simp only [jointT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · dsimp only; decide +kernel
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> (dsimp only; decide +kernel)

theorem jointT3Ops_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ jointT3Ops ptarget gens, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [jointT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · have : (ascii "joint-classifier-scalar-target").length = 30 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have : (ascii "joint-classifier-sampled-source-index").length = 37 := by decide +kernel
      have : (le64 (UInt64.ofNat g.1)).length = 8 := le64_lenJ _
      dsimp only; omega
    · have : (ascii "joint-classifier-authenticated-source-and-u").length = 43 := by decide +kernel
      dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem jointT3Ops_foldl_eq (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jointT3Ops ptarget gens).foldl (fun t x => t.absorb H x.1 x.2) t = jointT3 H t ptarget gens := by
  unfold jointT3Ops jointT3; rw [List.foldl_cons]; dsimp only [Tr.absorbFp2]
  generalize t.absorb H (ascii "joint-classifier-scalar-target") ([ptarget].flatMap Fp2.toBytes) = t0
  induction gens generalizing t0 with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]; exact ih _

def jointTowerIdxDrawLen (checks : ℕ) : ℕ :=
  1 + (checks + 3) / 4 + (1 + 2 * checks) + (2 + 2 * checks)

def jointTowerFirstTrLen : ℕ :=
  (jointOuterAbsLen + sites) + 9 + 1 + 2 * shield3bOutJointGeo.src.rowVars +
    jointTowerIdxDrawLen shield3bOutJointGeo.src.checks

def jointTowerTrLen : ℕ := jointTowerFirstTrLen + suffixTrLen shield3bOutJointGeo.later + 2

def jointTowerLeafLen : ℕ :=
  2 ^ jTreeDepth (.inr .jointW2) + suffixLeafLen (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)

def jointTowerNodeLen : ℕ :=
  (2 ^ jTreeDepth (.inr .jointW2) - 1) + suffixNodeLen (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)

def jointTowerW2Off : ℕ :=
  (jointOuterAbsLen + sites) + 9 + 1 + 2 * shield3bOutJointGeo.src.rowVars

def jointTowerFirstIdxOff : ℕ := jointTowerW2Off + treePtLen (.inr .jointW2) + 1

def jointTowerSuffixOff : ℕ := jointTowerFirstTrLen + treePtLen (.inr .jointW2)

def jointTowerLen : ℕ :=
  jointTowerSuffixOff + suffixLen shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) + 2

/-! ### Modular sub-programs for `jointTowerFixedProg` (zero `let` bindings before `.andThen`) -/

/-- Pure batch/weight/mask preprocessing after `bindJoint` in OUT-C. -/
private def jntPrepTuple (g : JointGeo) (source : Committed) (claims : List SiteJ) (ws : List Fp2) :
    (Fp2 × List WTerm) × List Fp2 × List Fp2 × Fp2 :=
  let cb := (claimBatch g.src.rowVars g.src.width true [(0, claims.map fun c => (c.terms, c.value))] ws).getD (Fp2.zero, [])
  let coeff := (initialWeights g.src cb.2).getD []
  let uTake := source.source.u.take g.src.maskWords
  let sum := maskCubeSum g.src.rowVars uTake
  (cb, coeff, uTake, sum)

/-- Pure `w2` batch builder from `draws` output in OUT-C. -/
private def jntMakeB2 (g : JointGeo) (terms : List WTerm) (pt : List Fp2) (eps : Fp2)
    (rDr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) : Batch :=
  let w0 := (generatorWeights 21 g.src g.src.maskWords g.later.w2 rDr.2.2.1).getD []
  let scale := rDr.1.mul eps
  let amt : List WTerm := terms.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, (scale.mul m.2.2.2.2).mul (eqW pt m.1))
  let w1 := addTerms (w0.take g.src.width) amt ++ w0.drop g.src.width
  let w2v := w1.take (g.src.width + g.src.pads) ++ addPrefix (w1.drop (g.src.width + g.src.pads)) (maskTargetAdd pt rDr.1)
  ⟨g.later.w2.rows, g.later.w2.width, w2v, rDr.2.1, rDr.2.2.2, true⟩

/-- Stage 1 of `jointTowerFixedProg`: outer `bindJoint` absorbs (`jointOuterAbsLen`) + `sites` draws on `.stage`. -/
def jointTowerBindProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (srcRoot : Dig) (claims : List SiteJ) (outer : Tr) :
    PProg (QB Lq) Dig (List Fp2 × Tr) :=
  (trAbsOpsFixedProg Lq hL20 .stage outer
      (padAbsOps jointOuterAbsLen (bindJointOuterOps srcRoot claims))
      (padAbsOps_lab64 (bindJointOuterOps_lab64 srcRoot claims))).andThen fun tBind0 =>
  trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key sites tBind0

/-- Stage 2 of `jointTowerFixedProg`: `q6, q7` `.dep`s + 9 `.jointOpen` head absorbs + `eps` draw (`10` `.pt`s). -/
def jointTowerPrepProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo) (srcRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) : PProg (QB Lq) Dig (Fp2 × Tr) :=
  .dep (some jJointOpeningTranscript, ⟨startMsg (ascii jointOpening), q6_le hL20⟩) fun d6 =>
  .dep (some jJointOpeningTranscript, ⟨absorbMsg d6 (ascii "joint-classifier-outer-key") jV2StageTranscript.toList, q7_le hL20 d6⟩) fun d7 =>
  (trAbsOpsFixedProg Lq hL20 .jointOpen ⟨d7, 0, some jJointOpeningTranscript⟩
      (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum)
      (jointChildHeadOps_lab64 trial.state trial.counter srcRoot g tgt sum)).andThen fun tHead =>
  trChallengeFp2Keyed Lq (by omega) JTrTag.jointOpen.key tHead

/-- Stage 3 of `jointTowerFixedProg`: `foldRounds` + `w2` tree commit (parametric over opaque `tid`). -/
def jointTowerFoldW2Prog (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff uTake : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) :
    PProg (QB Lq) Dig ((List (Fp2 × Fp2) × RoundState) × SourceRows × OracleData) :=
  (foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars uTake eps g.src.rowVars
      ⟨[], sum.add (eps.mul tgt), trEps, padded g.src coeff, padded g.src source.source.data,
        source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩).andThen fun rFold =>
  (commitTowerTreeFixedProg Lq hL20 cs tid g.later.w2 g.later.w2.maskWords
      ((switchPack g.src g.later.w2 rFold.2 source.source.u coins.firstSwitch).getD ⟨[], [], []⟩)
      coins.firstSwitch.salts).andThen fun odW2 =>
  .ret (rFold, (switchPack g.src g.later.w2 rFold.2 source.source.u coins.firstSwitch).getD ⟨[], [], []⟩, odW2)

/-- Stage 4 of `jointTowerFixedProg`: `bind-w2` + `chIdx` + `jointT3` + `draws` on `.jointOpen`. -/
def jointTowerIdxDrawProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo)
    (source : Committed) (stFold : RoundState) (odW2 : OracleData) :
    PProg (QB Lq) Dig (List Opened × (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) :=
  (trAbsorbKeyed Lq hL20 JTrTag.jointOpen.key stFold.tr
      (ascii "joint-classifier-w2-root-before-source-columns") (by decide +kernel) odW2.root.toList).andThen fun tW2 =>
  (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain tW2).andThen fun rIdx =>
  let cols := (openAt source rIdx.1).getD []
  let gens := ((List.zip rIdx.1 cols).mapM fun x =>
    (srcCol ((List.range g.src.rows).map (eqW stFold.point)) g.src.rows x.2.col.words).map fun fu =>
      (x.1, fu.1, fu.2)).getD []
  (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2 (padAbsOps (1 + 2 * g.src.checks) (jointT3Ops stFold.sum gens))
      (padAbsOps_lab64 (jointT3Ops_lab64 stFold.sum gens))).andThen fun t3 =>
  (drawsFixedProg Lq hL20 .jointOpen g.src.checks t3 (ascii "joint-classifier-w2-bat-weights") (by decide +kernel)
      stFold.sum gens).andThen fun rDr =>
  .ret (cols, rDr)

/-- Stage 5 of `jointTowerFixedProg`: `suffixFixedProg` + `.stage` `absorbTerminal` (parametric over opaque tree IDs). -/
def jointTowerEndProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (g : JointGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : LaterP) (trial : Tr) : PProg (QB Lq) Dig (List UInt8 × Tr) :=
  (suffixFixedProg Lq hL20 cs .jointOpen 21 g.later tidW3 tidW4 tidMask w2 b2 coins).andThen fun rSuf =>
  (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps rSuf.2) (absorbTermOps_lab64 rSuf.2)).andThen fun endTr =>
  .ret (encodeJointTower firstP rSuf.1, endTr)

/-- Generic-tree-ID fixed-schedule `produceJointTowerR lrV2` (keeps `tid2..tidM` opaque inside `SliceSpecJ`). -/
def jointTowerFixedProgGen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : TowerCoins) : PProg (QB Lq) Dig (List UInt8 × Tr) :=
  (jointTowerBindProg Lq hL20 source.oracle.root claims outer).andThen fun rWs =>
  (jointTowerPrepProg Lq hL20 shield3bOutJointGeo source.oracle.root rWs.2
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).1.1
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).2.2.2).andThen fun rEps =>
  (jointTowerFoldW2Prog Lq hL20 cs tid2 shield3bOutJointGeo source
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).2.1
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).2.2.1
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).1.1
      (jntPrepTuple shield3bOutJointGeo source claims rWs.1).2.2.2
      rEps.1 rEps.2 coins).andThen fun rFW =>
  (jointTowerIdxDrawProg Lq hL20 shield3bOutJointGeo source rFW.1.2 rFW.2.2).andThen fun rID =>
  jointTowerEndProg Lq hL20 cs tid3 tid4 tidM shield3bOutJointGeo ⟨rFW.2.1, rFW.2.2⟩
    (jntMakeB2 shield3bOutJointGeo (jntPrepTuple shield3bOutJointGeo source claims rWs.1).1.2 rFW.1.2.point rEps.1 rID.2)
    coins ⟨rFW.2.2.root, ⟨(jntPrepTuple shield3bOutJointGeo source claims rWs.1).2.2.2, rFW.1.1⟩, rID.1⟩ rWs.2

/-- Fixed-schedule `produceJointTowerR lrV2` in OUT-C at `shield3bOutJointGeo` and `jJointOpeningTranscript`. -/
def jointTowerFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) :
    PProg (QB Lq) Dig (List UInt8 × Tr) :=
  jointTowerFixedProgGen Lq hL20 cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    source claims outer coins

/-! ### Exact `_run` proof (`jointTowerFixedProg_run`) -/

private theorem srcColsR_eq_pure {lr : LeafRule} (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (h : srcColsR lr H tags s root point pos cols = some gens) :
    ((List.zip pos cols).mapM fun x =>
      (srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)) =
        some gens := by
  unfold srcColsR at h
  generalize List.zip pos cols = pairs at h ⊢
  induction pairs generalizing gens with
  | nil => simpa using h
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨_, _, _, _, fu, hfu, rfl⟩ := hy
    exact ⟨(x.1, fu.1, fu.2), by rw [hfu]; rfl, ys, ih ys hys, rfl⟩

private theorem bindJoint_sites_foldlM (H : HIn → Dig) :
    ∀ (l : List (SiteJ × ℕ)) (t t' : Tr),
      l.foldlM (fun t (c, o) => do
        guard (c.layoutOk = true ∧ c.kind = some o)
        guard (canon c.value = true)
        pure (absorbSite H t o c)) t = some t' →
      (l.flatMap fun (c, o) => siteAbsOps o c).foldl (fun t x => t.absorb H x.1 x.2) t = t'
  | [], t, t', h => by simp only [List.foldlM_nil, pure, Option.some.injEq] at h; exact h
  | (c, o) :: rest, t, t', h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨t1, ⟨_, _, _, _, rfl⟩, hrest⟩ := h
    simp only [List.flatMap_cons, List.foldl_append, siteAbsOps_foldl_eq]
    exact bindJoint_sites_foldlM H rest _ t' hrest

private theorem foldl_absorb_keyJ (H : HIn → Dig) (ops : List (List UInt8 × List UInt8)) (t : Tr) :
    (ops.foldl (fun t x => t.absorb H x.1 x.2) t).key = t.key := by
  induction ops generalizing t with
  | nil => rfl
  | cons _ rest ih => exact ih _

private theorem sqDs_lenJ (H : HIn → Dig) : ∀ (n : ℕ) (t : Tr), (sqDs H t n).length = n
  | 0, _ => rfl
  | m + 1, t => by
    change ((t.squeeze H).1 :: sqDs H (t.squeeze H).2 m).length = m + 1
    rw [List.length_cons, sqDs_lenJ H m]

private theorem foldRounds_keyJ (H : HIn → Dig) :
    ∀ (ws : List (Fp2 × Fp2)) (pt : List Fp2) (s0 : Fp2) (t : Tr) (cf : List Fp2)
      (pt' : List Fp2) (s' : Fp2) (t' : Tr) (cf' : List Fp2),
      foldRounds H ws pt s0 t cf = some (pt', s', t', cf') → t'.key = t.key
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2.1 ▸ rfl
  | w :: rest, pt, s0, t, cf, pt', s', t', cf', h => by
    unfold foldRounds at h
    cases hadv : advance H w s0 t with
    | none => rw [hadv] at h; cases h
    | some r =>
      rw [hadv] at h
      have ht1 : r.2.2.key = t.key := by
        unfold advance at hadv
        split at hadv
        · dsimp only at hadv
          split at hadv
          · have heq := Prod.mk.inj (Option.some.inj hadv)
            have heq2 := Prod.mk.inj heq.2
            rw [← heq2.2]; rfl
          · cases hadv
        · cases hadv
      exact (foldRounds_keyJ H rest _ _ _ _ _ _ _ _ h).trans ht1

private theorem drawField_keyJ (H : HIn → Dig) (t : Tr) (az : Bool) (x : Fp2) (t' : Tr)
    (h : drawField H t az = some (x, t')) : t'.key = t.key := by
  unfold drawField at h; dsimp only at h
  split at h
  · cases h
  · exact (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl

private theorem drawStep_foldl_keyJ (H : HIn → Dig) (az : Bool) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr)
      (tg' : Fp2) (ps' : List (ℕ × Fp2 × Fp2)) (t' : Tr),
      gs.foldl (drawStep H az) (some (tg, ps, t)) = some (tg', ps', t') → t'.key = t.key
  | [], _, _, _, _, _, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ rfl
  | g :: rest, tg, ps, t, tg', ps', t', h => by
    simp only [List.foldl_cons, drawStep] at h
    cases h1 : drawField H t az with
    | none => rw [h1] at h; exact (by
        have hnone : ∀ (l : List (ℕ × Fp2 × Fp2)), l.foldl (drawStep H az) none = none := fun l => by
          induction l with | nil => rfl | cons _ r ih => exact ih
        rw [hnone] at h; cases h)
    | some r1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : drawField H r1.2 az with
      | none => rw [h2] at h; exact (by
          have hnone : ∀ (l : List (ℕ × Fp2 × Fp2)), l.foldl (drawStep H az) none = none := fun l => by
            induction l with | nil => rfl | cons _ r ih => exact ih
          rw [hnone] at h; cases h)
      | some r2 =>
        rw [h2] at h; dsimp only at h
        exact (drawStep_foldl_keyJ H az rest _ _ _ _ _ _ h).trans
          ((drawField_keyJ H r1.2 az r2.1 r2.2 h2).trans (drawField_keyJ H t az r1.1 r1.2 h1))

private theorem draws_keyJ (H : HIn → Dig) (t : Tr) (lab : List UInt8) (tgt : Fp2)
    (gs : List (ℕ × Fp2 × Fp2)) (az : Bool) (sc dtgt : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws H t lab tgt gs az = some (sc, dtgt, ps, t')) : t'.key = t.key := by
  unfold draws at h
  cases h1 : drawField H (t.absorb H lab (ascii "scalar,ordered-source-and-u")) az with
  | none => rw [h1] at h; cases h
  | some r1 =>
    rw [h1] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨tg', ps', tb⟩, h2, heq⟩ := h
    have htbEq : tb = t' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
    subst htbEq
    exact (drawStep_foldl_keyJ H az gs _ _ r1.2 tg' ps' tb h2).trans
      (drawField_keyJ H (t.absorb H lab (ascii "scalar,ordered-source-and-u")) az r1.1 r1.2 h1)

private theorem isPow2_two_powJ (n : ℕ) : isPow2 (2 ^ n) = true := by
  unfold isPow2
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  simp

private theorem proveMaskedFold_unpackJ (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (fp : FoldP) (stOut : RoundState)
    (h : proveMaskedFold H s coeff data pads u start = some (fp, stOut)) :
    ∃ eps tgt0 trEps words,
      start (maskCubeSum s.rowVars u) = some (eps, tgt0, trEps) ∧
      makeRounds H s.rowVars u eps s.rowVars
        ⟨[], tgt0, trEps, padded s coeff, padded s data,
          pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩ = some (words, stOut) ∧
      fp = ⟨maskCubeSum s.rowVars u, words⟩ := by
  unfold proveMaskedFold at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ⟨eps, tgt0, trEps⟩, hst, ⟨words, written⟩, hmr, fold', hrf, _, _, hfpEq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfpEq)
  have hfoldEq : written = fold' := Option.some.inj
    ((replayFold_of_makeRounds H s.rowVars u eps s.rowVars _ written words hmr).symm.trans hrf)
  subst hfoldEq
  exact ⟨eps, tgt0, trEps, words, hst, hmr, rfl⟩

private theorem idxLoop_keyJ (H : HIn → Dig) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), (idxLoop H bound fuel t rem acc).2.key = t.key
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    unfold idxLoop
    split_ifs
    · rfl
    · rfl
    · exact idxLoop_keyJ H bound fuel (t.squeeze H).2 _ _

private theorem chIdx_keyJ (H : HIn → Dig) (n bound : ℕ) (t : Tr) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n bound = some (pos, t')) : t'.key = t.key := by
  unfold Tr.challengeIndices at h
  split at h
  · have ht := (Prod.mk.inj (Option.some.inj h)).2
    rw [← ht]
    exact idxLoop_keyJ H bound _ t _ _
  · cases h

private theorem challengeFp2_keyJ (H : HIn → Dig) (t : Tr) : (t.challengeFp2 H).2.key = t.key := rfl

private theorem jointTowerBindProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (srcRoot : Dig) (claims : List SiteJ)
    (outer : Tr) (G : QB Lq → Dig) (tSites : Tr) (ws : List Fp2) (trial : Tr)
    (htKey : outer.key = some jV2StageTranscript)
    (hclLen : claims.length = sites) (hcl3 : ∀ c ∈ claims, c.terms.length = 3)
    (hpt : ∀ c ∈ claims, ∀ m ∈ c.terms, (m.point.getD []).length ≤ 64)
    (hSitesEq : (bindJointOuterOps srcRoot claims).foldl (fun t x => t.absorb (liftH G) x.1 x.2) outer = tSites)
    (hvecEq : tSites.challengeFp2Vec (liftH G) sites = (ws, trial)) :
    (jointTowerBindProg Lq hL20 srcRoot claims outer).run G = (ws, trial) := by
  have hpadOut : padAbsOps jointOuterAbsLen (bindJointOuterOps srcRoot claims) = bindJointOuterOps srcRoot claims :=
    padAbsOps_eq (bindJointOuterOps_length srcRoot claims hclLen hcl3)
  have htSitesKey : tSites.key = some jV2StageTranscript := by
    rw [← hSitesEq, foldl_absorb_keyJ]; exact htKey
  unfold jointTowerBindProg
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G outer _ _ htKey
      (by rw [hpadOut]; exact bindJointOuterOps_fit hL20 srcRoot claims hpt),
    hpadOut, hSitesEq]
  exact (trChallengeFp2VecKeyed_run Lq (by omega) JTrTag.stage.key G sites tSites htSitesKey).trans hvecEq

private theorem jointTowerPrepProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo) (srcRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) (G : QB Lq → Dig) (child : Tr) (eps : Fp2) (trEps : Tr)
    (hchild0 : child = (((((Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) (Tr.absorb (liftH G)
        (Tr.newTagged (liftH G) (ascii jointOpening) jJointOpeningTranscript)
        (ascii "joint-classifier-outer-key") jV2StageTranscript.toList)
        (ascii "joint-classifier-outer-anchor") trial.state.toList)
        (ascii "joint-classifier-outer-draw-count") trial.counter).absorb (liftH G)
        (ascii "joint-classifier-bound-source") srcRoot.toList).absorb (liftH G)
        (ascii "joint-classifier-source-shape") g.src.bytes).absorb (liftH G)
        (ascii "joint-classifier-w2-shape") g.later.w2.bytes).absorb (liftH G)
        (ascii "joint-classifier-w3-shape") g.later.w3.bytes).absorb (liftH G)
        (ascii "joint-classifier-w4-shape") g.later.w4.bytes)
    (hdrawEps' : ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
        (ascii "joint-classifier-fold-mask-sum") [sum]).challengeFp2 (liftH G) = (eps, trEps)) :
    (jointTowerPrepProg Lq hL20 g srcRoot trial tgt sum).run G = (eps, trEps) := by
  have hq6 : G (some jJointOpeningTranscript, ⟨startMsg (ascii jointOpening), q6_le hL20⟩) =
      liftH G ⟨some jJointOpeningTranscript, startMsg (ascii jointOpening)⟩ :=
    (liftH_eq G _ _ (q6_le hL20)).symm
  have hq7 : G (some jJointOpeningTranscript, ⟨absorbMsg (liftH G ⟨some jJointOpeningTranscript,
      startMsg (ascii jointOpening)⟩) (ascii "joint-classifier-outer-key")
      jV2StageTranscript.toList, q7_le hL20 _⟩) =
      liftH G ⟨some jJointOpeningTranscript, absorbMsg (liftH G ⟨some jJointOpeningTranscript,
        startMsg (ascii jointOpening)⟩) (ascii "joint-classifier-outer-key") jV2StageTranscript.toList⟩ :=
    (liftH_eq G _ _ (q7_le hL20 _)).symm
  have hchildFoldKey : ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
      (ascii "joint-classifier-fold-mask-sum") [sum]).key = JTrTag.jointOpen.key := by
    change child.key = JTrTag.jointOpen.key; rw [hchild0]; rfl
  unfold jointTowerPrepProg
  dsimp only [PProg.run]
  rw [hq6, hq7, PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .jointOpen G _ _ _ rfl
      (jointChildHeadOps_fit hL20 _ _ _ g _ _),
    jointChildHeadOps_foldl_eq, ← hchild0]
  exact (trChallengeFp2Keyed_run Lq (by omega) JTrTag.jointOpen.key _ hchildFoldKey G).trans hdrawEps'

private theorem jointTowerFoldW2Prog_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff uTake : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) (G : QB Lq → Dig)
    (words : List (Fp2 × Fp2)) (stFold : RoundState) (w2Src : SourceRows) (odW2 : OracleData)
    (htrEpsKey : trEps.key = JTrTag.jointOpen.key)
    (hmr : makeRounds (liftH G) g.src.rowVars uTake eps g.src.rowVars
      ⟨[], sum.add (eps.mul tgt), trEps, padded g.src coeff, padded g.src source.source.data,
        source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩ =
      some (words, stFold))
    (hsw : switchPack g.src g.later.w2 stFold source.source.u coins.firstSwitch = some w2Src)
    (hD2 : g.later.w2.codeLog = jTreeDepth tid) (hW2fit : 8 * g.later.w2.lanes ≤ Lq - 32)
    (hs2 : ∀ j : Fin (2 ^ jTreeDepth tid), coins.firstSwitch.salts j.val = jLeafSalt cs ⟨tid, j⟩)
    (hcomW2' : commitRowsWithR lrV2 (liftH G) jV2TowerTags g.later.w2 g.later.w2.maskWords w2Src
      coins.firstSwitch.salts = some odW2) :
    (jointTowerFoldW2Prog Lq hL20 cs tid g source coeff uTake tgt sum eps trEps coins).run G =
      ((words, stFold), w2Src, odW2) := by
  unfold jointTowerFoldW2Prog
  rw [PProg.run_andThen, foldRoundsFixedProg_run Lq hL20 .jointOpen g.src.rowVars uTake eps G g.src.rowVars
    _ words stFold htrEpsKey hmr]
  dsimp only
  simp only [hsw, Option.getD]
  rw [PProg.run_andThen, commitTowerTreeFixedProg_run Lq hL20 cs tid g.later.w2 hD2 hW2fit
    g.later.w2.maskWords w2Src coins.firstSwitch.salts hs2 G odW2 hcomW2']
  rfl

private theorem jointTowerIdxDrawProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo)
    (source : Committed) (stFold : RoundState) (odW2 : OracleData) (G : QB Lq → Dig)
    (pos : List ℕ) (tCh : Tr) (cols : List Opened) (gens1 : List (ℕ × Fp2 × Fp2))
    (sc1 dtgt1 : Fp2) (pairs1 : List (ℕ × Fp2 × Fp2)) (tDr1 : Tr)
    (hwrKey : stFold.tr.key = JTrTag.jointOpen.key) (hpowSrc : isPow2 g.src.domain = true)
    (hch : (stFold.tr.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") odW2.root.toList).challengeIndices
      (liftH G) g.src.checks g.src.domain = some (pos, tCh))
    (hopen : openAt source pos = some cols) (hcolsLen : cols.length = pos.length)
    (hsc1 : srcColsR lrV2 (liftH G) jV2TowerTags g.src source.oracle.root stFold.point pos cols = some gens1)
    (hdr1 : draws (liftH G) (jointT3 (liftH G) tCh stFold.sum gens1) (ascii "joint-classifier-w2-bat-weights")
      stFold.sum gens1 true = some (sc1, dtgt1, pairs1, tDr1)) :
    (jointTowerIdxDrawProg Lq hL20 g source stFold odW2).run G = (cols, (sc1, dtgt1, pairs1, tDr1)) := by
  have hbindW2Fit : 48 + (ascii "joint-classifier-w2-root-before-source-columns").length + odW2.root.toList.length ≤ Lq := by
    have : (ascii "joint-classifier-w2-root-before-source-columns").length = 46 := by decide +kernel
    rw [List.Vector.toList_length]; omega
  have hbindW2Key : (stFold.tr.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") odW2.root.toList).key =
      JTrTag.jointOpen.key := hwrKey
  have hchRun : (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain
      (stFold.tr.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") odW2.root.toList)).run G =
      (pos, tCh) := Option.some.inj ((chIdxFixedProg_run Lq (by omega) .jointOpen g.src.checks g.src.domain _ hbindW2Key
    hpowSrc G).trans hch)
  have hgensPure := srcColsR_eq_pure (liftH G) jV2TowerTags g.src source.oracle.root stFold.point pos cols gens1 hsc1
  have hposLenEq : pos.length = g.src.checks := by
    have hcr := congrArg Prod.fst hchRun
    unfold chIdxFixedProg at hcr
    rw [PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) JTrTag.jointOpen.key G _ _ hbindW2Key] at hcr
    dsimp only [PProg.run] at hcr
    rw [← hcr]
    exact decodeChIdx_length g.src.domain g.src.checks _ (sqDs_lenJ (liftH G) _ _)
  have hgensLen : gens1.length = g.src.checks := by
    have hml := mapM_length_eq _ (List.zip pos cols) gens1 hgensPure
    rw [List.length_zip, hcolsLen, min_self, hposLenEq] at hml
    exact hml
  have hpad : padAbsOps (1 + 2 * g.src.checks) (jointT3Ops stFold.sum gens1) = jointT3Ops stFold.sum gens1 :=
    padAbsOps_eq (by rw [jointT3Ops_length, hgensLen])
  have htChKey : tCh.key = JTrTag.jointOpen.key :=
    (chIdx_keyJ (liftH G) g.src.checks g.src.domain _ pos tCh hch).trans hbindW2Key
  have ht3Key : (jointT3 (liftH G) tCh stFold.sum gens1).key = JTrTag.jointOpen.key := by
    rw [← jointT3Ops_foldl_eq, foldl_absorb_keyJ]; exact htChKey
  have hdrRun : (drawsFixedProg Lq hL20 .jointOpen g.src.checks (jointT3 (liftH G) tCh stFold.sum gens1)
      (ascii "joint-classifier-w2-bat-weights") (by decide +kernel) stFold.sum gens1).run G = (sc1, dtgt1, pairs1, tDr1) :=
    Option.some.inj ((drawsFixedProg_run Lq hL20 .jointOpen g.src.checks _ _ _ stFold.sum gens1 ht3Key hgensLen G).trans hdr1)
  unfold jointTowerIdxDrawProg
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 JTrTag.jointOpen.key stFold.tr hwrKey _ _ _ hbindW2Fit G,
    PProg.run_andThen, hchRun]
  dsimp only
  simp only [hopen, Option.getD]
  simp only [hgensPure]
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .jointOpen G tCh _ _ htChKey
      (by rw [hpad]; exact jointT3Ops_fit hL20 stFold.sum gens1),
    hpad, jointT3Ops_foldl_eq (liftH G) tCh stFold.sum gens1,
    PProg.run_andThen, hdrRun]
  rfl

private theorem jointTowerEndProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (hD3 : shield3bOutJointGeo.later.w3.codeLog = jTreeDepth tidW3)
    (hD4 : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tidW4)
    (hDM : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tidMask)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (firstP : LaterP) (trial : Tr)
    (G : QB Lq → Dig) (tail : LaterTail) (endSuf : Tr)
    (hb2Key : b2.tr.key = JTrTag.jointOpen.key) (hb2AZ : b2.allowZero = true)
    (hs3 : ∀ j : Fin (2 ^ jTreeDepth tidW3), coins.secondSwitch.salts j.val = jLeafSalt cs ⟨tidW3, j⟩)
    (hs4 : ∀ j : Fin (2 ^ jTreeDepth tidW4), coins.thirdSwitch.salts j.val = jLeafSalt cs ⟨tidW4, j⟩)
    (hsM : ∀ j : Fin (2 ^ jTreeDepth tidMask), coins.base.salts j.val = jLeafSalt cs ⟨tidMask, j⟩)
    (hsuf : proveSuffixR lrV2 (liftH G) jV2TowerTags 21 shield3bOutJointGeo.later w2 b2 coins = some (tail, endSuf))
    (htrialKey : trial.key = JTrTag.stage.key) :
    (jointTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask shield3bOutJointGeo w2 b2 coins firstP trial).run G =
      (encodeJointTower firstP tail, absorbTerminal (liftH G) trial endSuf) := by
  have hSufRun := suffixFixedProg_run Lq hL20 cs .jointOpen 21 shield3bOutJointGeo.later tidW3 tidW4 tidMask
    hD3 (by have : 8 * shield3bOutJointGeo.later.w3.lanes ≤ 1024 := (by decide +kernel); omega) (isPow2_two_powJ 18)
    hD4 (by have : 8 * shield3bOutJointGeo.later.w4.lanes ≤ 1024 := (by decide +kernel); omega) (isPow2_two_powJ 14)
    hDM (by have : 8 * (shield3bOutJointGeo.later.w4.withRole .baseMask).lanes ≤ 1024 := (by decide +kernel); omega)
    (isPow2_two_powJ 15) (by decide +kernel) (by decide +kernel)
    w2 b2 coins hb2Key hb2AZ hs3 hs4 hsM G tail endSuf hsuf
  unfold jointTowerEndProg
  rw [PProg.run_andThen, hSufRun]
  dsimp only
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G trial _ _ htrialKey (absorbTermOps_fit hL20 endSuf),
    absorbTermOps_foldl_eq]
  rfl

private theorem of_guard_someJ {P : Prop} [Decidable P] {u : Unit} (h : guard P = some u) : P := by
  by_contra hn; simp [guard, hn] at h

theorem jointTowerFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (htKey : outer.key = some jV2StageTranscript)
    (hcl3 : ∀ c ∈ claims, c.terms.length = 3)
    (hpt : ∀ c ∈ claims, ∀ m ∈ c.terms, (m.point.getD []).length ≤ 64)
    (hs2 : ∀ j : Fin (2 ^ 18), coins.firstSwitch.salts j.val = jLeafSalt cs ⟨.inr .jointW2, j⟩)
    (hs3 : ∀ j : Fin (2 ^ 14), coins.secondSwitch.salts j.val = jLeafSalt cs ⟨.inr .jointW3, j⟩)
    (hs4 : ∀ j : Fin (2 ^ 15), coins.thirdSwitch.salts j.val = jLeafSalt cs ⟨.inr .jointW4, j⟩)
    (hsM : ∀ j : Fin (2 ^ 15), coins.base.salts j.val = jLeafSalt cs ⟨.inr .jointBaseMask, j⟩)
    (G : QB Lq → Dig) (bytes : List UInt8) (endTr : Tr)
    (hok : produceJointTowerR lrV2 (liftH G) jV2TowerTags (attachmentCfg jJointOpeningTranscript 21)
      source claims outer coins = some (bytes, endTr)) :
    (jointTowerFixedProg Lq hL20 cs source claims outer coins).run G = (bytes, endTr) := by
  let g := shield3bOutJointGeo
  unfold produceJointTowerR at hok
  simp only [attachmentCfg, Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, hgd0, ⟨trial, child, ws⟩, hbj, ⟨tgt, terms⟩, hcb, coeff, hiw,
    ⟨foldP, stFold⟩, hpmf, w2, haSw, ⟨pos, tCh⟩, hch, cols, hopen,
    b2, hfj, ⟨tail, endSuf⟩, hsuf, endTr', hjv, hres⟩ := hok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  have hshSrc : source.oracle.shape = g.src := (of_guard_someJ hgd0).1
  -- Unpack `bindJoint`
  have hbj' := hbj
  unfold bindJoint at hbj
  simp only [htKey, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbj
  obtain ⟨outerKey, hokKey, _, hlenS, tSites, hfoldM, ⟨ws', trial'⟩, hdrawWs, hbjRes⟩ := hbj
  have hokKey' : outerKey = jV2StageTranscript := (Option.some.inj hokKey).symm
  subst hokKey'
  have hclLen : claims.length = sites := of_guard_someJ hlenS
  have hSitesEq : (bindJointOuterOps source.oracle.root claims).foldl (fun t x => t.absorb (liftH G) x.1 x.2) outer = tSites := by
    unfold bindJointOuterOps
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    exact bindJoint_sites_foldlM (liftH G) claims.zipIdx _ tSites hfoldM
  rw [drawFields_true_eq, hclLen] at hdrawWs
  have hdw := Option.some.inj hdrawWs
  have hbjR := Prod.mk.inj (Option.some.inj hbjRes)
  have hbjR2 := Prod.mk.inj hbjR.2
  have htr0 : trial = (tSites.challengeFp2Vec (liftH G) sites).2 := hbjR.1.symm.trans (congrArg Prod.snd hdw).symm
  have hws0 : ws = (tSites.challengeFp2Vec (liftH G) sites).1 := hbjR2.2.symm.trans (congrArg Prod.fst hdw).symm
  have hchild0 : child = (((((Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) (Tr.absorb (liftH G)
      (Tr.newTagged (liftH G) (ascii jointOpening) jJointOpeningTranscript)
      (ascii "joint-classifier-outer-key") jV2StageTranscript.toList)
      (ascii "joint-classifier-outer-anchor") trial.state.toList)
      (ascii "joint-classifier-outer-draw-count") trial.counter).absorb (liftH G)
      (ascii "joint-classifier-bound-source") source.oracle.root.toList).absorb (liftH G)
      (ascii "joint-classifier-source-shape") g.src.bytes).absorb (liftH G)
      (ascii "joint-classifier-w2-shape") g.later.w2.bytes).absorb (liftH G)
      (ascii "joint-classifier-w3-shape") g.later.w3.bytes).absorb (liftH G)
      (ascii "joint-classifier-w4-shape") g.later.w4.bytes := by
    rw [← hbjR2.1, hbjR.1]
  -- Unpack `proveMaskedFold` symbolically so `padded g.src` NEVER unfolds in kernel `whnf`!
  obtain ⟨eps, tgt0, trEps, words, hst, hmr, rfl⟩ := proveMaskedFold_unpackJ (liftH G) g.src coeff
    source.source.data source.source.pads (source.source.u.take g.src.maskWords) _ foldP stFold hpmf
  simp only [Option.bind_eq_some_iff] at hst
  obtain ⟨⟨eps', trEps'⟩, hdrawEps, hstEq⟩ := hst
  have hstEq1 := Prod.mk.inj (Option.some.inj hstEq)
  have hstEq2 := Prod.mk.inj hstEq1.2
  have heps' : eps' = eps := hstEq1.1
  have htgt' : tgt0 = (maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)).add (eps'.mul tgt) := hstEq2.1.symm
  have htr' : trEps' = trEps := hstEq2.2
  subst eps'; subst tgt0; subst trEps'
  have hdrawEps' : ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
      (ascii "joint-classifier-fold-mask-sum") [maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)]).challengeFp2 (liftH G) =
      (eps, trEps) := by
    unfold drawField at hdrawEps
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrawEps
    exact hdrawEps
  -- Unpack `afterSwitchR`
  unfold afterSwitchR commitSourceR commitRowsR at haSw
  simp only [hshSrc, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at haSw
  obtain ⟨w2Src, hsw, odW2, hcomW2', rfl⟩ := haSw
  -- Unpack `firstJointR`
  have hfj' := hfj
  unfold firstJointR at hfj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfj
  obtain ⟨_, _, ⟨tgt1, ts1⟩, hcb1, _, _, _, _, ⟨eps1, t1⟩, hde1,
    ⟨pt1, ptgt1, tFold1, _⟩, hfr1, ⟨pos1, tIdx1⟩, hch1, _, hposLen, gens1, hsc1, hfbw⟩ := hfj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hcb1.symm.trans hcb))
  have hde1' : (eps1, t1) = (eps, trEps) := by
    unfold drawField at hde1
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hde1
    exact hde1.symm.trans hdrawEps'
  obtain ⟨he1, ht1⟩ := Prod.mk.inj hde1'
  subst eps1; subst t1
  have hfr1' : (pt1, ptgt1, tFold1) = (stFold.point, stFold.sum, stFold.tr) := by
    have hmr1 := makeRounds_replayFold (liftH G) g.src.rowVars (source.source.u.take g.src.maskWords) eps g.src.rowVars
      _ stFold words hmr
    have hcfIndep : ∀ (ws : List (Fp2 × Fp2)) (pt : List Fp2) (s0 : Fp2) (t : Tr) (c1 c2 : List Fp2)
        (ptA ptB : List Fp2) (sA sB : Fp2) (tA tB : Tr) (cA cB : List Fp2),
        foldRounds (liftH G) ws pt s0 t c1 = some (ptA, sA, tA, cA) →
        foldRounds (liftH G) ws pt s0 t c2 = some (ptB, sB, tB, cB) →
        ptA = ptB ∧ sA = sB ∧ tA = tB := by
      intro ws; induction ws with
      | nil =>
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
        simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h1 h2
        exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.1.symm.trans h2.2.2.1⟩
      | cons w rest ih =>
        intro pt s0 t c1 c2 ptA ptB sA sB tA tB cA cB h1 h2
        unfold foldRounds at h1 h2
        cases ha : advance (liftH G) w s0 t with
        | none => rw [ha] at h1; cases h1
        | some r =>
          rw [ha] at h1 h2
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
    have ⟨hp', hs', ht'⟩ := hcfIndep words [] _ trEps [] (padded g.src coeff) _ _ _ _ _ _ _ _ hfr1 hmr1
    rw [hp', hs', ht']
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hfr1'
  obtain ⟨hpos1, ht1'⟩ := Prod.mk.inj (Option.some.inj (hch1.symm.trans hch))
  subst pos1; subst tIdx1
  unfold firstBatchW at hfbw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfbw
  obtain ⟨⟨sc1, dtgt1, pairs1, tDr1⟩, hdr1, w1, hgw1, hb2Eq⟩ := hfbw
  -- Extract `laterChainR` and `TailOk` from `proveSuffixR`
  have hSufChain : laterChainR lrV2 (liftH G) jV2TowerTags 21 g.later odW2.root b2 tail = some endSuf ∧
      TailOk g.later tail := by
    unfold proveSuffixR at hsuf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsuf
    obtain ⟨⟨p2, w3, b3⟩, hp2, ⟨p3, w4, b4⟩, hp3, ⟨pb, eb⟩, hpb, heq⟩ := hsuf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    have hr2 : replayR lrV2 (liftH G) jV2TowerTags 21 ⟨g.later.w2, g.later.w3⟩ odW2.root b2 p2 = some b3 ∧
        w3.oracle.root = p2.nextRoot := by
      unfold proveLaterR at hp2; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, b3', hr, heq2⟩ := hp2
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq2); exact ⟨hr, rfl⟩
    have hr3 : replayR lrV2 (liftH G) jV2TowerTags 21 ⟨g.later.w3, g.later.w4⟩ p2.nextRoot b3 p3 = some b4 ∧
        w4.oracle.root = p3.nextRoot := by
      unfold proveLaterR at hp3; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp3
      obtain ⟨_, _, _, _, _, _, _, _, _, _, b4', hr, heq3⟩ := hp3
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq3); rw [← hr2.2]; exact ⟨hr, rfl⟩
    have hvb : verifyBaseR lrV2 (liftH G) jV2TowerTags g.later.w4 p3.nextRoot b4 pb = some eb := by
      unfold proveBaseLineR at hpb; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hpb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, et, hv, heqb⟩ := hpb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heqb); rw [← hr3.2]; exact hv
    refine ⟨by unfold laterChainR; simp only [Option.bind_eq_bind, hr2.1, hr3.1, hvb, Option.bind_some],
      laterOk_of_replayR lrV2 (liftH G) jV2TowerTags 21 _ _ _ _ _ hr2.1,
      laterOk_of_replayR lrV2 (liftH G) jV2TowerTags 21 _ _ _ _ _ hr3.1,
      baseOk_of_verifyBaseR lrV2 (liftH G) jV2TowerTags _ _ _ _ _ hvb⟩
  -- `decodeJoint_encode` gives `endTr' = absorbTerminal (liftH G) trial endSuf`!
  have hFirstOk := laterOk_of_firstJointR lrV2 (liftH G) jV2TowerTags (attachmentCfg jJointOpeningTranscript 21)
    claims child ws source.oracle.root _ b2 hfj'
  have hdecJ := decodeJoint_encode g (by decide +kernel) ⟨odW2.root, ⟨maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords), words⟩, cols⟩
    tail hFirstOk hSufChain.2
  have hendV : endTr' = absorbTerminal (liftH G) trial endSuf := by
    unfold jointVerifyXR jointVerifyR at hjv
    dsimp only [attachmentCfg] at hjv
    simp only [Option.bind_eq_bind] at hjv
    rw [show decodeJoint g (encodeJointTower ⟨odW2.root, ⟨maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords), words⟩, cols⟩ tail) =
        some (⟨odW2.root, ⟨maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords), words⟩, cols⟩, tail) from hdecJ] at hjv
    simp only [Option.bind_some] at hjv
    rw [hbj'] at hjv
    simp only [Option.bind_some] at hjv
    rw [hfj'] at hjv
    simp only [Option.bind_some] at hjv
    rw [hSufChain.1] at hjv
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hjv
    exact hjv.symm
  subst hendV
  -- Combine the 5 modular stages in 5 crisp `rw` steps!
  have htSitesKey : tSites.key = some jV2StageTranscript := by
    rw [← hSitesEq, foldl_absorb_keyJ]; exact htKey
  have hvecEq : tSites.challengeFp2Vec (liftH G) sites = (ws, trial) :=
    Prod.ext hws0.symm htr0.symm
  have hchildFoldKey : ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt1]).absorbFp2 (liftH G)
      (ascii "joint-classifier-fold-mask-sum") [maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)]).key =
      JTrTag.jointOpen.key := by
    change child.key = JTrTag.jointOpen.key; rw [hchild0]; rfl
  have htrEpsKey : trEps.key = JTrTag.jointOpen.key := by
    have h := congrArg Prod.snd hdrawEps'; dsimp only at h
    rw [← h, challengeFp2_keyJ]; exact hchildFoldKey
  have hwrKey : stFold.tr.key = JTrTag.jointOpen.key := by
    have hmr1 := makeRounds_replayFold (liftH G) g.src.rowVars _ eps g.src.rowVars _ stFold words hmr
    exact (foldRounds_keyJ (liftH G) words _ _ trEps _ _ _ stFold.tr _ hmr1).trans htrEpsKey
  have hcolsLen : cols.length = pos.length := (of_guard_someJ hposLen).symm
  have hbindW2Key : (stFold.tr.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") odW2.root.toList).key =
      JTrTag.jointOpen.key := hwrKey
  have htChKey : tCh.key = JTrTag.jointOpen.key :=
    (chIdx_keyJ (liftH G) g.src.checks g.src.domain _ pos tCh hch).trans hbindW2Key
  have ht3Key : (jointT3 (liftH G) tCh stFold.sum gens1).key = JTrTag.jointOpen.key := by
    rw [← jointT3Ops_foldl_eq, foldl_absorb_keyJ]; exact htChKey
  have hb2Eq' := Option.some.inj hb2Eq
  have hb2Key : b2.tr.key = JTrTag.jointOpen.key ∧ b2.allowZero = true := by
    rw [← hb2Eq']
    exact ⟨(draws_keyJ (liftH G) _ _ _ _ _ _ _ _ _ hdr1).trans ht3Key, rfl⟩
  have htrialKey : trial.key = JTrTag.stage.key := by
    rw [htr0]
    have hchKey : ∀ (m : ℕ) (t : Tr), (t.challengeFp2Vec (liftH G) m).2.key = t.key := by
      intro m; induction m with | zero => intro _; rfl | succ m ih => intro t; exact ih _
    exact (hchKey _ _).trans htSitesKey
  dsimp only at hopen
  have hprep : jntPrepTuple g source claims ws =
      ((tgt1, ts1), coeff, source.source.u.take g.src.maskWords,
        maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)) := by
    unfold jntPrepTuple; dsimp only
    rw [hcb]; dsimp only [Option.getD]
    rw [hiw]
  unfold jointTowerFixedProg jointTowerFixedProgGen
  rw [PProg.run_andThen, jointTowerBindProg_run Lq hL20 source.oracle.root claims outer G tSites ws trial
    htKey hclLen hcl3 hpt hSitesEq hvecEq]
  dsimp only
  rw [show jntPrepTuple shield3bOutJointGeo source claims ws =
      ((tgt1, ts1), coeff, source.source.u.take g.src.maskWords,
        maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)) from hprep]
  dsimp only
  rw [PProg.run_andThen, jointTowerPrepProg_run Lq hL20 g source.oracle.root trial tgt1
    (maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords)) G child eps trEps hchild0 hdrawEps']
  dsimp only
  rw [PProg.run_andThen, jointTowerFoldW2Prog_run Lq hL20 cs (.inr .jointW2) g source coeff
    (source.source.u.take g.src.maskWords) tgt1 (maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords))
    eps trEps coins G words stFold w2Src odW2 htrEpsKey hmr hsw rfl
    (by have : 8 * g.later.w2.lanes ≤ 1024 := (by decide +kernel); omega) hs2 hcomW2']
  dsimp only
  rw [PProg.run_andThen, jointTowerIdxDrawProg_run Lq hL20 g source stFold odW2 G pos tCh cols gens1
    sc1 dtgt1 pairs1 tDr1 hwrKey (isPow2_two_powJ 20) hch hopen hcolsLen hsc1 hdr1]
  dsimp only [jntMakeB2]
  simp only [hgw1, Option.getD]
  rw [hb2Eq']
  exact jointTowerEndProg_run Lq hL20 cs (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    rfl rfl rfl ⟨w2Src, odW2⟩ b2 coins
    ⟨odW2.root, ⟨maskCubeSum g.src.rowVars (source.source.u.take g.src.maskWords), words⟩, cols⟩ trial
    G tail endSuf hb2Key.1 hb2Key.2 hs3 hs4 hsM hsuf htrialKey

/-! ### Explicit Schedules & Modular `SliceSpecJ` Proofs (`jointTowerSliceSpecJ`) -/

def jointTowerBindSchedJ (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + jointOuterAbsLen
  spliceSchedJ b1 (absVecSchedJ .stage base tipStage)
    (rawPtSpecToJ .stage jV2StageTag.node ∘ squeezeVecSched b1 (b1 - 1))

def jointTowerPrepSchedJ (base : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 9
  spliceSchedJ b1
    (fun j => if j = base then .absorbLast .jointOpen (base - 1) else .absorb .jointOpen (j - 1))
    (rawPtSpecToJ .jointOpen jV2StageTag.node ∘ spliceSched (b1 + 1) (fun _ => .squeeze (b1 - 1)) (fun _ => .absorb 0))

def jointTowerFoldW2SchedJ (tid : JTreeId) (rowVars base : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 2 * rowVars
  spliceSchedJ b1 (foldSchedJ .jointOpen base (base - 1))
    (spliceSchedJ (b1 + treePtLen tid) (jMerkleSched tid (jV2TowerTags .w2).node b1) (fun _ => .absorb .stage 0))

def jointTowerIdxDrawSchedJ (checks base tipJoint : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 1
  let b2 := b1 + (checks + 3) / 4
  let b3 := b2 + (1 + 2 * checks)
  spliceSchedJ b1 (fun _ => .absorb .jointOpen tipJoint) <|
  spliceSchedJ b2 (spliceSchedJ b2 (rawPtSpecToJ .jointOpen jV2StageTag.node ∘ squeezeVecSched b1 base) (fun _ => .absorb .stage 0)) <|
  spliceSchedJ b3 (absVecSchedJ .jointOpen b2 (b2 - 1)) <|
  drawsSchedJ .jointOpen b3 (b3 - 1)

def jointTowerEndSchedJ (tidW3 tidW4 tidMask : JTreeId) (base tipJoint tipStage : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + suffixLen shield3bOutJointGeo.later tidW3 tidW4 tidMask
  spliceSchedJ b1 (suffixSchedJ .jointOpen shield3bOutJointGeo.later tidW3 tidW4 tidMask base tipJoint)
    (absVecSchedJ .stage b1 tipStage)

/-- Generic-tree-ID schedule of `jointTowerFixedProgGen`. -/
def jointTowerSchedGen (tid2 tid3 tid4 tidM : JTreeId) (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  let g := shield3bOutJointGeo
  let b1 := base + (jointOuterAbsLen + sites)
  let b2 := b1 + 10
  let b3 := b2 + (2 * g.src.rowVars + treePtLen tid2)
  let b4 := b3 + jointTowerIdxDrawLen g.src.checks
  spliceSchedJ b1 (jointTowerBindSchedJ base tipStage) <|
  spliceSchedJ b2 (jointTowerPrepSchedJ b1) <|
  spliceSchedJ b3 (jointTowerFoldW2SchedJ tid2 g.src.rowVars b2) <|
  spliceSchedJ b4 (jointTowerIdxDrawSchedJ g.src.checks b3 (b2 + 2 * g.src.rowVars - 1)) <|
  jointTowerEndSchedJ tid3 tid4 tidM b4 (b4 - 1) (b1 - 1)

/-- Explicit schedule of `jointTowerFixedProg`. -/
def jointTowerSchedJ (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  jointTowerSchedGen (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask) base tipStage

private theorem keepFactJ {α : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (P : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched
      (fun H v => P H v ∧ pre H v) (fun H v a => P H v ∧ post H v a) :=
  h.congr rfl le_rfl le_rfl le_rfl rfl (fun _ ht => ht) (fun _ _ hp => hp.2) (fun _ _ _ hp hr => ⟨hp.1, hr⟩)

private theorem jointTowerBindSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (srcRoot : Dig) (claims : List SiteJ) (outer : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    SliceSpecJ Lq depS cs (jointTowerBindProg Lq hL20 srcRoot claims outer)
      base (jointOuterAbsLen + sites) (jointOuterAbsLen + sites) 0 0
      st (trStateUpd st .stage (trChainTip base (jointOuterAbsLen + sites) (by decide)))
      (fun _ => False) (jointTowerBindSchedJ base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v r => r.2.state = v (base + (jointOuterAbsLen + sites) - 1)) := by
  let b1 := base + jointOuterAbsLen
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base jointOuterAbsLen (by decide))
  let stEnd : JTrTag → TrChainState (base + (jointOuterAbsLen + sites)) :=
    trStateUpd st .stage (trChainTip base (jointOuterAbsLen + sites) (by decide))
  let outOps := padAbsOps jointOuterAbsLen (bindJointOuterOps srcRoot claims)
  have houtLen : outOps.length = jointOuterAbsLen := padAbsOps_length _ _
  have h10 := trAbsOpsSpecJ hL20 depS cs .stage outOps
    (padAbsOps_lab64 (bindJointOuterOps_lab64 srcRoot claims)) outer base st htip
  have h1 : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 .stage outer outOps (padAbsOps_lab64 (bindJointOuterOps_lab64 srcRoot claims)))
      base jointOuterAbsLen jointOuterAbsLen 0 0 st st1 (fun _ => False) (absVecSchedJ .stage base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip) (fun _ v t => t.state = v (b1 - 1)) :=
    h10.congr houtLen (by rw [houtLen]) le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .stage
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, trChainTip, houtLen, jointOuterAbsLen]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t _ ht => by
        have htr : (trChainAfterVec base (st .stage) outOps.length).trTip = b1 - 1 := by
          simp only [trChainAfterVec, houtLen, jointOuterAbsLen, dite_eq_right (by decide : (1136 : ℕ) ≠ 0), trChainTip, b1]
        rw [htr] at ht; exact ht.1)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = b1 - 1 := by
    dsimp only [st1, b1]; rw [trStateUpd_self]; rfl
  unfold jointTowerBindProg jointTowerBindSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h1 (fun tBind0 => ?_)
    (fun _ hf => False.elim hf) (show jointOuterAbsLen + sites = jointOuterAbsLen + sites by rfl)
    (show jointOuterAbsLen + sites ≤ jointOuterAbsLen + sites by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have h20 := trChallengeFp2VecSliceSpecJ (by omega) depS cs .stage sites tBind0 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h20
  exact h20.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        have hne : sites ≠ 0 := by decide
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip, b1]
        omega
      · dsimp only [stEnd, trStateCast]
        apply TrChainState.ext <;> simp only [st1, TrChainState.cast, trStateUpd_ne _ htk])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ r _ hr => by simp only [trChainAfterVec, trChainTip, sites, b1] at hr ⊢; exact hr.2)

private theorem jointTowerPrepSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (g : JointGeo) (srcRoot : Dig) (trial : Tr) (tgt sum : Fp2)
    (base : ℕ) (h1 : 1 ≤ base) (st : JTrTag → TrChainState base) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs (jointTowerPrepProg Lq hL20 g srcRoot trial tgt sum)
      base 10 10 0 0 st (trStateUpd st .jointOpen (trChainTip base 10 (by decide)))
      (fun _ => False) (jointTowerPrepSchedJ base)
      (fun _ v => trial.state = v (base - 1))
      (fun _ v r => r.2.state = v (base + 9)) := by
  intro depS
  let b1 := base + 9
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .jointOpen (trChainTip base 9 (by decide))
  let stEnd : JTrTag → TrChainState (base + 10) := trStateUpd st .jointOpen (trChainTip base 10 (by decide))
  unfold jointTowerPrepProg jointTowerPrepSchedJ
  refine sliceSpecJ_dep2
    (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])))
    (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])))
    fun d6 d7 => ?_
  have hge0 : (st .jointOpen).hasTip = true → (st .jointOpen).trTip ≤ base - 1 := fun hh => by
    have := (st .jointOpen).htip_lt hh; omega
  have h3 := trAbsOpsFromLastSpecJ hL20 depS cs .jointOpen ⟨d7, 0, some jJointOpeningTranscript⟩
    (ascii "joint-classifier-outer-anchor") trial.state.toList
    (jointChildHeadOps trial.state trial.counter srcRoot g tgt sum).tail
    (jointChildHeadOps_lab64 trial.state trial.counter srcRoot g tgt sum) base (base - 1) (by omega)
    st hge0 (fun _ v => trial.state = v (base - 1)) (fun _ v hs => by
      have hfit : 48 + (ascii "joint-classifier-outer-anchor").length + trial.state.toList.length ≤ Lq := by
        have : (ascii "joint-classifier-outer-anchor").length = 29 := by decide +kernel
        rw [List.Vector.toList_length]; omega
      have hfb := fitBytes_eq Lq (ascii "joint-classifier-outer-anchor") trial.state.toList hfit
      have hq : ((JTrTag.jointOpen.key, ⟨absorbMsg d7 (ascii "joint-classifier-outer-anchor") (fitBytes Lq _ trial.state.toList),
          fitBytes_fit Lq hL20 d7 _ trial.state.toList (by decide +kernel)⟩) : QB Lq) =
        (JTrTag.jointOpen.key, ⟨absorbMsg d7 (ascii "joint-classifier-outer-anchor") trial.state.toList,
          by rw [absorbMsg_length_eq]; exact hfit⟩) := Prod.ext rfl (Subtype.ext (by dsimp only; rw [hfb]))
      rw [hq, qLastDig_absorb_dig, hs])
  refine SliceSpecJ.seq (stOut₂ := trStateCast rfl stEnd)
    h3 (fun tHead => ?_) (fun _ hf => False.elim hf)
    (show 9 + 1 = 10 by rfl) (show 9 + 1 ≤ 10 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .jointOpen).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .jointOpen).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .jointOpen).trTip = base + 8 := by dsimp only [st1]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h40 := trChallengeFp2SliceSpecJ (by omega) depS cs .jointOpen tHead b1 st1 htip1 hnoPos1
  rw [htip1_val] at h40
  exact h40.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .jointOpen
      · subst htk; dsimp only [stEnd, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, b1]
      · dsimp only [stEnd, trStateCast]
        apply TrChainState.ext <;> simp only [st1, TrChainState.cast, trStateUpd_ne _ htk])
    (fun _ h => h) (fun _ _ hp => by simpa [b1, jointChildHeadOps] using hp.2.1)
    (fun _ _ r _ hr => by simpa [b1] using hr.2.2)

private theorem jointTowerFoldW2SpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (hw2r : g.later.w2.role = .w2) (hpos : 0 < g.src.rowVars)
    (source : Committed) (coeff uTake : List Fp2) (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .jointOpen).hasTip = true) (htipVal : (st .jointOpen).trTip = base - 1) :
    let len := 2 * g.src.rowVars + treePtLen tid
    let stEnd : JTrTag → TrChainState (base + len) :=
      trStateCast (by omega) (trStateKeep (treePtLen tid)
        (trStateUpd st .jointOpen (trChainTip base (2 * g.src.rowVars) (by omega))))
    SliceSpecJ Lq depS cs (jointTowerFoldW2Prog Lq hL20 cs tid g source coeff uTake tgt sum eps trEps coins)
      base len (2 * g.src.rowVars) (2 ^ jTreeDepth tid) (2 ^ jTreeDepth tid - 1)
      st stEnd (fun t => t = tid)
      (jointTowerFoldW2SchedJ tid g.src.rowVars base)
      (fun _ v => trEps.state = v (base - 1))
      (fun _ v res => res.1.2.tr.state = v (base + 2 * g.src.rowVars - 1)) := by
  intro len stEnd
  let b1 := base + 2 * g.src.rowVars
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .jointOpen (trChainTip base (2 * g.src.rowVars) (by omega))
  let init : RoundState := ⟨[], sum.add (eps.mul tgt), trEps, padded g.src coeff, padded g.src source.source.data,
    source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩
  have h50 := foldRoundsSpecJ hL20 depS cs .jointOpen g.src.rowVars uTake eps g.src.rowVars init base st htip
  rw [htipVal] at h50
  have h5 : SliceSpecJ Lq depS cs
      (foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars uTake eps g.src.rowVars init)
      base (2 * g.src.rowVars) (2 * g.src.rowVars) 0 0 st st1 (fun _ => False)
      (foldSchedJ .jointOpen base (base - 1))
      (fun _ v => trEps.state = v (base - 1)) (fun _ v res => res.2.tr.state = v (b1 - 1)) :=
    h50.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .jointOpen
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          have hne : 2 * g.src.rowVars ≠ 0 := by omega
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ res _ hres => by
        have hne : 2 * g.src.rowVars ≠ 0 := by omega
        simp only [trChainAfterVec, dite_eq_right hne, trChainTip] at hres; exact hres)
  unfold jointTowerFoldW2Prog jointTowerFoldW2SchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h5 (fun rFold => ?_)
    (fun _ hf => False.elim hf) rfl
    (show 2 * g.src.rowVars + 0 ≤ 2 * g.src.rowVars by omega)
    (show 0 + 2 ^ jTreeDepth tid ≤ 2 ^ jTreeDepth tid by omega)
    (show 0 + (2 ^ jTreeDepth tid - 1) ≤ 2 ^ jTreeDepth tid - 1 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  let w2Src : SourceRows := (switchPack g.src g.later.w2 rFold.2 source.source.u coins.firstSwitch).getD ⟨[], [], []⟩
  have h60 := commitTowerTreeSliceSpecJ hL20 depS cs tid g.later.w2 g.later.w2.maskWords w2Src
    coins.firstSwitch.salts b1 st1 (fun _ v => rFold.2.tr.state = v (b1 - 1))
  rw [hw2r] at h60
  have h6 : SliceSpecJ Lq depS cs
      (commitTowerTreeFixedProg Lq hL20 cs tid g.later.w2 g.later.w2.maskWords w2Src coins.firstSwitch.salts)
      b1 (treePtLen tid) 0 (2 ^ jTreeDepth tid) (2 ^ jTreeDepth tid - 1)
      st1 (trStateKeep (treePtLen tid) st1) (fun t => t = tid)
      (spliceSchedJ (b1 + treePtLen tid)
        (jMerkleSched tid (jV2TowerTags .w2).node b1) (fun _ => .absorb .stage 0))
      (fun _ v => rFold.2.tr.state = v (b1 - 1)) (fun _ v _ => rFold.2.tr.state = v (b1 - 1)) :=
    h60.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by dsimp only [trStateCast, trStateKeep]; apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ ht => ht) (fun _ _ hp => hp) (fun _ _ _ hp _ => hp)
  refine sliceSpecJ_congrSched (SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len; omega) stEnd) h6 (fun odW2 =>
    retSliceSpecJ (rFold, w2Src, odW2) (b1 + treePtLen tid)
      (trStateKeep (treePtLen tid) st1)
      (fun _ v => rFold.2.tr.state = v (b1 - 1)) (fun _ v res => res.1.2.tr.state = v (b1 - 1))
      (fun _ _ hr => hr) (fun _ => .absorb .stage 0))
    (fun _ _ hf => False.elim hf)
    (show treePtLen tid + 0 = treePtLen tid by omega)
    (show 0 + 0 ≤ 0 by omega)
    (show 2 ^ jTreeDepth tid + 0 ≤ 2 ^ jTreeDepth tid by omega)
    (show (2 ^ jTreeDepth tid - 1) + 0 ≤ 2 ^ jTreeDepth tid - 1 by omega)
    (fun tk' => by
      dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast, st1]
      exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact h; exact False.elim h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by
      unfold spliceSchedJ; rw [ite_eq_left (by omega), ite_eq_left (by omega)])

private theorem jointTowerIdxDrawSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (g : JointGeo) (hchk : 0 < g.src.checks) (source : Committed) (stFold : RoundState) (odW2 : OracleData)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .jointOpen).hasTip = true) :
    let len := jointTowerIdxDrawLen g.src.checks
    SliceSpecJ Lq depS cs (jointTowerIdxDrawProg Lq hL20 g source stFold odW2)
      base len len 0 0 st
      (trStateUpd st .jointOpen (trChainTip base len (by unfold len jointTowerIdxDrawLen; omega)))
      (fun _ => False) (jointTowerIdxDrawSchedJ g.src.checks base (st .jointOpen).trTip)
      (fun _ v => stFold.tr.state = v (st .jointOpen).trTip)
      (fun _ v r => r.2.2.2.2.state = v (base + len - 1)) := by
  intro len
  let b1 := base + 1
  let b2 := b1 + (g.src.checks + 3) / 4
  let b3 := b2 + (1 + 2 * g.src.checks)
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .jointOpen (trChainTip base 1 Nat.zero_lt_one)
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .jointOpen (trChainTip b1 ((g.src.checks + 3) / 4) (by omega))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .jointOpen (trChainTip b2 (1 + 2 * g.src.checks) (by omega))
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .jointOpen (trChainTip base len (by unfold len jointTowerIdxDrawLen; omega))
  have h7 := trAbsorbSliceSpecJ hL20 depS cs .jointOpen stFold.tr
    (ascii "joint-classifier-w2-root-before-source-columns") (by decide +kernel) odW2.root.toList base st htip
  unfold jointTowerIdxDrawProg jointTowerIdxDrawSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len jointTowerIdxDrawLen; omega) stEnd) h7 (fun tW2 => ?_)
    (fun _ hf => False.elim hf)
    (show 1 + ((g.src.checks + 3) / 4 + (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks)) = len by unfold len jointTowerIdxDrawLen; omega)
    (show 1 + ((g.src.checks + 3) / 4 + (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks)) ≤ len by unfold len jointTowerIdxDrawLen; omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .jointOpen).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .jointOpen).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .jointOpen).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h80 := chIdxFixedSliceSpecJ (by omega) depS cs .jointOpen g.src.checks g.src.domain tW2 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h80
  have h8 : SliceSpecJ Lq depS cs (chIdxFixedProg Lq (by omega) .jointOpen g.src.checks g.src.domain tW2)
      b1 ((g.src.checks + 3) / 4) ((g.src.checks + 3) / 4) 0 0 st1 st2 (fun _ => False)
      (spliceSchedJ b2 (rawPtSpecToJ .jointOpen jV2StageTag.node ∘ squeezeVecSched b1 base) (fun _ => .absorb .stage 0))
      (fun _ v => tW2.state = v base) (fun _ v r => r.2.state = v (b2 - 1)) :=
    h80.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .jointOpen
        · subst htk; dsimp only [st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          have hne : (g.src.checks + 3) / 4 ≠ 0 := by omega
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip]
        · dsimp only [st2, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ r _ hr => by
        have hne : (g.src.checks + 3) / 4 ≠ 0 := by omega
        simp only [trChainAfterVec, dite_eq_right hne, trChainTip] at hr; exact hr.2)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len jointTowerIdxDrawLen; omega) stEnd) h8 (fun rIdx => ?_)
    (fun _ hf => False.elim hf)
    (show (g.src.checks + 3) / 4 + ((1 + 2 * g.src.checks) + (2 + 2 * g.src.checks)) =
      (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) by omega)
    (show (g.src.checks + 3) / 4 + ((1 + 2 * g.src.checks) + (2 + 2 * g.src.checks)) ≤
      (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .jointOpen).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .jointOpen).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  let cols := (openAt source rIdx.1).getD []
  let gens := ((List.zip rIdx.1 cols).mapM fun x =>
    (srcCol ((List.range g.src.rows).map (eqW stFold.point)) g.src.rows x.2.col.words).map fun fu =>
      (x.1, fu.1, fu.2)).getD []
  let t3Ops := padAbsOps (1 + 2 * g.src.checks) (jointT3Ops stFold.sum gens)
  have ht3Len : t3Ops.length = 1 + 2 * g.src.checks := padAbsOps_length _ _
  have h90 := trAbsOpsSpecJ hL20 depS cs .jointOpen t3Ops (padAbsOps_lab64 (jointT3Ops_lab64 stFold.sum gens))
    rIdx.2 b2 st2 htip2
  rw [htip2_val] at h90
  have h9 : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 .jointOpen rIdx.2 t3Ops (padAbsOps_lab64 (jointT3Ops_lab64 stFold.sum gens)))
      b2 (1 + 2 * g.src.checks) (1 + 2 * g.src.checks) 0 0 st2 st3 (fun _ => False)
      (absVecSchedJ .jointOpen b2 (b2 - 1))
      (fun _ v => rIdx.2.state = v (b2 - 1)) (fun _ v t3 => t3.state = v (b3 - 1)) :=
    h90.congr ht3Len (by rw [ht3Len]) le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .jointOpen
        · subst htk; dsimp only [st3, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, trChainTip]
          · simp [ht3Len]
          · simp [ht3Len]
          · simp [ht3Len]
        · dsimp only [st3, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t3 _ ht3 => by
        have hne : t3Ops.length ≠ 0 := by rw [ht3Len]; omega
        simp only [trChainAfterVec, dite_eq_right hne, ht3Len, trChainTip] at ht3; exact ht3.1)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len jointTowerIdxDrawLen; omega) stEnd) h9 (fun t3 => ?_)
    (fun _ hf => False.elim hf)
    (show (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) = (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) by rfl)
    (show (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) ≤ (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega) (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .jointOpen).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .jointOpen).trTip = b3 - 1 := by dsimp only [st3]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h100 := drawsSpecJ hL20 depS cs .jointOpen g.src.checks t3 (ascii "joint-classifier-w2-bat-weights") (by decide +kernel)
    stFold.sum gens b3 st3 htip3
  rw [htip3_val] at h100
  refine sliceSpecJ_congrSched (h100.seq (fun rDr =>
    retSliceSpecJ (cols, rDr) (b3 + (2 + 2 * g.src.checks))
      (trStateUpd st3 .jointOpen (trChainTip b3 (2 + 2 * g.src.checks) (by omega)))
      (fun _ v => rDr.2.2.2.state = v (b3 + 1 + 2 * g.src.checks))
      (fun _ v res => res.2.2.2.2.state = v (base + len - 1))
      (fun _ v hr => by
        rw [show base + len - 1 = b3 + 1 + 2 * g.src.checks by unfold len jointTowerIdxDrawLen; omega]
        exact hr))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .jointOpen
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩; simp only [trChainTip, len, jointTowerIdxDrawLen, b3, b2, b1]; omega
      · simp only [stEnd, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

private theorem jointTowerEndSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (h34 : tidW3 ≠ tidW4) (h3M : tidW3 ≠ tidMask) (h4M : tidW4 ≠ tidMask)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : LaterP) (trial : Tr) (base : ℕ) (st : JTrTag → TrChainState base)
    (htipJ : (st .jointOpen).hasTip = true) (htipS : (st .stage).hasTip = true) :
    let sLen := suffixLen shield3bOutJointGeo.later tidW3 tidW4 tidMask
    let len := sLen + 2
    let stEnd : JTrTag → TrChainState (base + len) := fun tk =>
      match tk with
      | .stage => trChainTip base len (by omega)
      | .blkOpen => ⟨(st .blkOpen).hasTip, (st .blkOpen).trTip,
          fun hh => by have := (st .blkOpen).htip_lt hh; omega, (st .blkOpen).afterPosTag, (st .blkOpen).hpos⟩
      | .jointOpen =>
        let s := trChainTip base sLen (by unfold sLen suffixLen laterRungLen laterRungTrLen; omega)
        ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; omega, s.afterPosTag, s.hpos⟩
    SliceSpecJ Lq depS cs (jointTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask shield3bOutJointGeo w2 b2 coins firstP trial)
      base len (suffixTrLen shield3bOutJointGeo.later + 2)
      (suffixLeafLen tidW3 tidW4 tidMask)
      (suffixNodeLen tidW3 tidW4 tidMask)
      st stEnd
      (fun t => t = tidW3 ∨ t = tidW4 ∨ t = tidMask)
      (jointTowerEndSchedJ tidW3 tidW4 tidMask base (st .jointOpen).trTip (st .stage).trTip)
      (fun _ v => trial.state = v (st .stage).trTip ∧ b2.tr.state = v (st .jointOpen).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) := by
  intro sLen len stEnd
  let b1 := base + sLen
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .jointOpen (trChainTip base sLen (by unfold sLen suffixLen laterRungLen laterRungTrLen; omega))
  have h110 := suffixSliceSpecJ hL20 depS cs .jointOpen 21 shield3bOutJointGeo.later
    tidW3 tidW4 tidMask w2 b2 coins h34 h3M h4M base st htipJ
  have h11 := keepFactJ (fun _ v => trial.state = v (st .stage).trTip) h110
  unfold jointTowerEndProg jointTowerEndSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h11 (fun rSuf => ?_)
    (fun _ _ hf => False.elim hf) rfl le_rfl
    (show suffixLeafLen tidW3 tidW4 tidMask + 0 ≤ suffixLeafLen tidW3 tidW4 tidMask by omega)
    (show suffixNodeLen tidW3 tidW4 tidMask + 0 ≤ suffixNodeLen tidW3 tidW4 tidMask by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have hne : JTrTag.stage ≠ JTrTag.jointOpen := by decide
  have htip1S : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_ne _ hne]; exact htipS
  have htip1S_val : (st1 .stage).trTip = (st .stage).trTip := by dsimp only [st1]; rw [trStateUpd_ne _ hne]
  have h12 := trAbsOpsSpecJ hL20 depS cs .stage (absorbTermOps rSuf.2) (absorbTermOps_lab64 rSuf.2)
    trial b1 st1 htip1S
  rw [htip1S_val] at h12
  refine sliceSpecJ_congrSched (h12.seq (fun endTr =>
    retSliceSpecJ (encodeJointTower firstP rSuf.1, endTr)
      (b1 + 2) (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) 2))
      (fun _ v => endTr.state = v (trChainAfterVec b1 (st1 .stage) 2).trTip ∧ endTr.counter = trial.counter ∧
        (absorbTermOps rSuf.2 ≠ [] → endTr.key = JTrTag.stage.key))
      (fun _ v res => res.2.state = v (base + len - 1))
      (fun _ _ hr => by
        have ht : (trChainAfterVec b1 (st1 .stage) 2).trTip = base + len - 1 := by
          rw [trChainAfterVec, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]; simp only [trChainTip, b1, len]; omega
        rw [ht] at hr; exact hr.1))
    (fun _ hf => False.elim hf) (by rfl) (by simp only [absorbTermOps, List.length_cons, List.length_nil]; omega) le_rfl le_rfl
    (fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self]
        refine ⟨by simp [trChainAfterVec, trChainTip], ?_, by simp [trChainAfterVec, trChainTip]⟩
        rw [trChainAfterVec, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]; simp only [trChainTip, b1, len]; omega
      | blkOpen =>
        have hne1 : JTrTag.blkOpen ≠ JTrTag.stage := by decide
        have hne2 : JTrTag.blkOpen ≠ JTrTag.jointOpen := by decide
        simp only [stEnd, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ hne1, trStateUpd_ne _ hne2]
        exact ⟨trivial, trivial, trivial⟩
      | jointOpen =>
        dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_ne _ (by decide)]
        dsimp only [st1]; rw [trStateUpd_self]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp.1) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by
      unfold spliceSchedJ
      rw [ite_eq_left (by simp only [absorbTermOps, List.length_cons, List.length_nil]; omega)])

private theorem jointTowerSliceSpecJ_gen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid2 tid3 tid4 tidM : JTreeId)
    (h23 : tid2 ≠ tid3) (h24 : tid2 ≠ tid4) (h2M : tid2 ≠ tidM)
    (h34 : tid3 ≠ tid4) (h3M : tid3 ≠ tidM) (h4M : tid4 ≠ tidM)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let sufOff := jointTowerFirstTrLen + treePtLen tid2
    let len := sufOff + suffixLen shield3bOutJointGeo.later tid3 tid4 tidM + 2
    let stEnd : JTrTag → TrChainState (base + len) :=
      fun tk =>
        match tk with
        | .stage => trChainTip base len (by unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen; omega)
        | .blkOpen => ⟨(st .blkOpen).hasTip, (st .blkOpen).trTip,
            fun hh => by have := (st .blkOpen).htip_lt hh; omega, (st .blkOpen).afterPosTag, (st .blkOpen).hpos⟩
        | .jointOpen => trChainTip base (sufOff + suffixLen shield3bOutJointGeo.later tid3 tid4 tidM)
            (by unfold sufOff jointTowerFirstTrLen jointOuterAbsLen; omega)
            |> fun s => ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; unfold len; omega, s.afterPosTag, s.hpos⟩
    SliceSpecJ Lq depS cs (jointTowerFixedProgGen Lq hL20 cs tid2 tid3 tid4 tidM source claims outer coins)
      base len jointTowerTrLen
      (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM)
      ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM)
      st stEnd
      (fun t => t = tid2 ∨ t = tid3 ∨ t = tid4 ∨ t = tidM)
      (jointTowerSchedGen tid2 tid3 tid4 tidM base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) := by
  intro depS sufOff len stEnd
  let g := shield3bOutJointGeo
  let l5 := suffixLen g.later tid3 tid4 tidM + 2
  let l4 := jointTowerIdxDrawLen g.src.checks + l5
  let l3 := (2 * g.src.rowVars + treePtLen tid2) + l4
  let l2 := 10 + l3
  let b1 := base + (jointOuterAbsLen + sites)
  let b2 := b1 + 10
  let b3 := b2 + (2 * g.src.rowVars + treePtLen tid2)
  let b4 := b3 + jointTowerIdxDrawLen g.src.checks
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base (jointOuterAbsLen + sites) (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .jointOpen (trChainTip b1 10 (by decide))
  let st3 : JTrTag → TrChainState b3 :=
    trStateCast (by omega) (trStateKeep (treePtLen tid2)
      (trStateUpd st2 .jointOpen (trChainTip b2 (2 * g.src.rowVars) (by decide +kernel))))
  let st4 : JTrTag → TrChainState b4 :=
    trStateUpd st3 .jointOpen (trChainTip b3 (jointTowerIdxDrawLen g.src.checks) (by unfold jointTowerIdxDrawLen; omega))
  unfold jointTowerFixedProgGen jointTowerSchedGen
  -- Stage 1: bindJoint
  have hS1 := jointTowerBindSpecJ hL20 depS cs source.oracle.root claims outer base st htip
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen l2 l3 l4 l5 jointTowerIdxDrawLen; dsimp only [g]; omega) stEnd)
    hS1 (fun rWs => ?_) (fun _ hf => False.elim hf)
    (show (jointOuterAbsLen + sites) + l2 = len by
      unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen l2 l3 l4 l5 jointTowerIdxDrawLen; dsimp only [g]; omega)
    (show (jointOuterAbsLen + sites) + (10 + 2 * g.src.rowVars + jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2)) ≤ jointTowerTrLen by
      unfold jointTowerTrLen jointTowerFirstTrLen jointOuterAbsLen jointTowerIdxDrawLen; dsimp only [g]; omega)
    (show 0 + (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM) ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM) ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  -- Stage 2: prep (`q6, q7` + child head + `eps`)
  have hS20 := jointTowerPrepSpecJ hL20 domain shape hdom hsh cs g source.oracle.root rWs.2
    (jntPrepTuple g source claims rWs.1).1.1 (jntPrepTuple g source claims rWs.1).2.2.2 b1
    (by unfold b1 jointOuterAbsLen; omega) st1
  have hS2 := keepFactJ (fun _ v => rWs.2.state = v (b1 - 1)) hS20
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen l3 l4 l5 jointTowerIdxDrawLen; dsimp only [g]; omega) stEnd)
    hS2 (fun rEps => ?_) (fun _ hf => False.elim hf)
    (show 10 + l3 = l2 by rfl)
    (show 10 + (2 * g.src.rowVars + jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2)) ≤
      10 + 2 * g.src.rowVars + jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2) by omega)
    (show 0 + (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM) ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM) ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  -- Stage 3: fold + W2 tree
  have htip2 : (st2 .jointOpen).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .jointOpen).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have hS30 := jointTowerFoldW2SpecJ hL20 depS cs tid2 g rfl (by decide +kernel) source
    (jntPrepTuple g source claims rWs.1).2.1 (jntPrepTuple g source claims rWs.1).2.2.1
    (jntPrepTuple g source claims rWs.1).1.1 (jntPrepTuple g source claims rWs.1).2.2.2
    rEps.1 rEps.2 coins b2 st2 htip2 htip2_val
  have hS3 := keepFactJ (fun _ v => rWs.2.state = v (b1 - 1)) hS30
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen l4 l5 jointTowerIdxDrawLen; dsimp only [g]; omega) stEnd)
    (trees₂ := fun t => t = tid3 ∨ t = tid4 ∨ t = tidM)
    hS3 (fun rFW => ?_)
    (fun t h1 h2 => by rcases h2 with h | h | h <;> rw [h1] at h; exact h23 h; exact h24 h; exact h2M h)
    (show (2 * g.src.rowVars + treePtLen tid2) + l4 = l3 by rfl)
    (show 2 * g.src.rowVars + (jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2)) ≤
      2 * g.src.rowVars + jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2) by omega)
    (show 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun t h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))
    (fun _ _ hp => ⟨hp.1, by rw [show b2 - 1 = b1 + 9 by omega]; exact hp.2⟩) (fun _ _ _ _ hr => hr)
  -- Stage 4: bindW2 + chIdx + jointT3 + draws
  have htip3 : (st3 .jointOpen).hasTip = true := by
    simp only [st3, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self]; rfl
  have htip3_val : (st3 .jointOpen).trTip = b2 + 2 * g.src.rowVars - 1 := by
    simp only [st3, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self, trChainTip]
  have hS40 := jointTowerIdxDrawSpecJ hL20 depS cs g (by decide +kernel) source rFW.1.2 rFW.2.2 b3 st3 htip3
  rw [htip3_val] at hS40
  have hS4 := keepFactJ (fun _ v => rWs.2.state = v (b1 - 1)) hS40
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff jointTowerFirstTrLen jointOuterAbsLen l5 jointTowerIdxDrawLen; dsimp only [g]; omega) stEnd)
    hS4 (fun rID => ?_) (fun _ hf => False.elim hf)
    (show jointTowerIdxDrawLen g.src.checks + l5 = l4 by rfl)
    (show jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2) ≤
      jointTowerIdxDrawLen g.src.checks + (suffixTrLen g.later + 2) by omega)
    (show 0 + suffixLeafLen tid3 tid4 tidM ≤ suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + suffixNodeLen tid3 tid4 tidM ≤ suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  -- Stage 5: suffix + absorbTerminal
  have htip4J : (st4 .jointOpen).hasTip = true := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have htip4J_val : (st4 .jointOpen).trTip = b4 - 1 := by dsimp only [st4]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have hneSJ : JTrTag.stage ≠ JTrTag.jointOpen := by decide
  have htip4S : (st4 .stage).hasTip = true := by
    simp only [st4, st3, st2, st1, trStateCast, trStateKeep, trStateUpd_ne _ hneSJ, trStateUpd_self]; rfl
  have htip4S_val : (st4 .stage).trTip = b1 - 1 := by
    simp only [st4, st3, st2, st1, trStateCast, trStateKeep, trStateUpd_ne _ hneSJ, TrChainState.cast]
    simp only [trStateUpd_self, trChainTip]; omega
  have hS50 := jointTowerEndSpecJ hL20 depS cs tid3 tid4 tidM h34 h3M h4M
    ⟨rFW.2.1, rFW.2.2⟩ (jntMakeB2 g (jntPrepTuple g source claims rWs.1).1.2 rFW.1.2.point rEps.1 rID.2) coins
    ⟨rFW.2.2.root, ⟨(jntPrepTuple g source claims rWs.1).2.2.2, rFW.1.1⟩, rID.1⟩ rWs.2 b4 st4 htip4J htip4S
  rw [htip4J_val, htip4S_val] at hS50
  exact hS50.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, trStateCast]; apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        unfold b4 b3 b2 b1 len sufOff jointTowerFirstTrLen jointOuterAbsLen jointTowerIdxDrawLen
        dsimp only [g]; omega
      | blkOpen =>
        have hne1 : JTrTag.blkOpen ≠ JTrTag.stage := by decide
        have hne2 : JTrTag.blkOpen ≠ JTrTag.jointOpen := by decide
        apply TrChainState.ext <;>
          simp only [stEnd, st4, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast,
            trStateUpd_ne _ hne1, trStateUpd_ne _ hne2]
      | jointOpen =>
        dsimp only [stEnd, trStateCast]; apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        unfold b4 b3 b2 b1 sufOff jointTowerFirstTrLen jointOuterAbsLen jointTowerIdxDrawLen
        dsimp only [g]; omega)
    (fun _ h => h)
    (fun _ _ hp => hp)
    (fun _ v _ _ hr => by
      rw [show base + len - 1 = b4 + (suffixLen g.later tid3 tid4 tidM + 2) - 1 by
        unfold b4 b3 b2 b1 len sufOff jointTowerFirstTrLen jointOuterAbsLen jointTowerIdxDrawLen
        dsimp only [g]; omega]
      exact hr)

theorem jointTowerSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : TowerCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let len := jointTowerLen
    let stEnd : JTrTag → TrChainState (base + len) :=
      fun tk =>
        match tk with
        | .stage => trChainTip base len (by unfold len jointTowerLen jointTowerSuffixOff jointTowerFirstTrLen jointOuterAbsLen; omega)
        | .blkOpen => ⟨(st .blkOpen).hasTip, (st .blkOpen).trTip,
            fun hh => by have := (st .blkOpen).htip_lt hh; omega, (st .blkOpen).afterPosTag, (st .blkOpen).hpos⟩
        | .jointOpen => trChainTip base (jointTowerSuffixOff + suffixLen shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask))
            (by unfold jointTowerSuffixOff jointTowerFirstTrLen jointOuterAbsLen; omega)
            |> fun s => ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; unfold len jointTowerLen; omega, s.afterPosTag, s.hpos⟩
    SliceSpecJ Lq depS cs (jointTowerFixedProg Lq hL20 cs source claims outer coins)
      base len jointTowerTrLen jointTowerLeafLen jointTowerNodeLen st stEnd
      (fun t => t = .inr .jointW2 ∨ t = .inr .jointW3 ∨ t = .inr .jointW4 ∨ t = .inr .jointBaseMask)
      (jointTowerSchedJ base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) :=
  jointTowerSliceSpecJ_gen hL20 domain shape hdom hsh cs
    (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    source claims outer coins base st htip

end JointTower

/-! ## 2. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVac

theorem b1TowerJnt_fixture :
    jointOuterAbsLen = 1136 ∧ jointTowerTrLen ≠ blkTowerTrLen := by
  refine ⟨rfl, ?_⟩; decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = jointOuterAbsLen
  honestAccepts n := n = 1136 ∧ jointTowerTrLen ≠ blkTowerTrLen

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨jointOuterAbsLen, rfl, b1TowerJnt_fixture.1, b1TowerJnt_fixture.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt
