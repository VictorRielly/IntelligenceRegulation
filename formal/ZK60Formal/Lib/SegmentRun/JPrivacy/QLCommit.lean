/-
The shared query-log model of the honest prover, part 4: the B6b tower commitments.

`LeafRuleProver.commitRowsWithR lr` encodes the physical rows, hashes every committed column ONCE into its leaf (the
rule's leaf, one query at v2) and stores every tree level (`ProverCommit.treeLevels`); later openings read the stored
levels (`ProverCommit.opening`, no query). Here each tower commitment is an oracle computation at any leaf rule given as
a `QLTree.LeafOC`:

* **`commitRowsWithOC`** (`commitRowsWithOC_run`: its value is `commitRowsWithR lr` under `liftH`;
  `commitRowsWithOC_bounded`: `domain · bd + domain`, the leaves and the parents of every level);
* `commitRowsOC`, `commitSourceOC`, `commitJointSourceOC`, `jointCommitOC` (the joint source commitment the producer
  makes before the first cursor, `TowerBackend.jointCommit`), `commitAOC`, `commitHOC` (a block's A and H sources),
  each with `_run` and `_bounded` (one tower tree each).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a commitment whose guard refuses asks nothing (`ncCommit_refused`), and
the budget formula is not vacuous: at `domain = 4`, `bd = 1` it is `8` (`ncCommitBd`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLCommit

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec (Role JointCfg Shp)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData sourceRowsOkWith physicalRows encodeCoeffRow)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver
open private vget wantMask treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. One tower tree -/

section Rows

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The tree of encoded rows `enc` under `tag` with `salts`: every column leaf once, then the stored levels. -/
def treeOC (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    OC (QB L) Dig (List (Array Dig)) :=
  (ocMap (fun i => colLeafOC lo tag (enc.map fun row => vget row i) (salts i)) (List.range s.domain)).bind fun ls =>
    treeLevelsOC (merkleEnc tag).nodeQ (salts 0) s.codeLog ls.toArray

theorem treeOC_run (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    (treeOC lo tag s enc salts).run G =
      treeLevels (fun a b => liftH G ((merkleEnc tag).nodeQ a b)) (salts 0) s.codeLog
        ((List.range s.domain).map fun i => colLeafR lr (liftH G) tag (enc.map fun row => vget row i) (salts i)).toArray := by
  simp only [treeOC, OC.run_bind, ocMap_run, colLeafOC_run, treeLevelsOC_run]

theorem treeOC_bounded (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) :
    (treeOC lo tag s enc salts).Bounded (s.domain * lo.bd + s.domain) := by
  unfold treeOC
  have h0 := ocMap_bounded (fun i => colLeafOC lo tag (enc.map fun row => vget row i) (salts i)) lo.bd
    (List.range s.domain) (fun i _ => colLeafOC_bounded lo tag _ _)
  rw [List.length_range] at h0
  exact bounded_bind_dep h0 (ocMap_allRet_length _ _) fun ls hls => by
    have h := treeLevelsOC_bounded (L := L) (merkleEnc tag).nodeQ (salts 0) s.codeLog ls.toArray
    rwa [List.size_toArray, hls, List.length_range] at h

/-- **`commitRowsWithR lr` by queries**: the two guards (no query), the tree of the encoded rows, the root read from
it. -/
def commitRowsWithOC (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) :
    OC (QB L) Dig (Option OracleData) :=
  if (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true) then
    if ((physicalRows s uWords source).length = s.lanes ∧ (physicalRows s uWords source).all
        (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true) then
      (treeOC lo (tags s.role) s ((physicalRows s uWords source).map fun r => encodeCoeffRow s r.1 r.2) salts).bind
        fun tree => .ret ((tree.getLast?.bind fun xs => xs[0]?).bind fun root =>
          some ⟨s, root, (physicalRows s uWords source).map (fun r => encodeCoeffRow s r.1 r.2), salts, tree⟩)
    else .ret none
  else .ret none

theorem commitRowsWithOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows)
    (salts : ℕ → Dig) :
    (commitRowsWithOC lo tags s uWords source salts).run G = commitRowsWithR lr (liftH G) tags s uWords source salts := by
  unfold commitRowsWithOC commitRowsWithR
  by_cases h1 : (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true)
  · by_cases h2 : ((physicalRows s uWords source).length = s.lanes ∧ (physicalRows s uWords source).all
        (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true)
    · rw [if_pos h1, if_pos h2, OC.run_bind, treeOC_run]
      simp only [OC.run, guard, if_pos h1, if_pos h2]
      rfl
    · rw [if_pos h1, if_neg h2]
      simp only [OC.run, guard, if_pos h1, if_neg h2]
      rfl
  · rw [if_neg h1]
    simp only [OC.run, guard, if_neg h1]
    rfl

theorem commitRowsWithOC_bounded (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows)
    (salts : ℕ → Dig) : (commitRowsWithOC lo tags s uWords source salts).Bounded (s.domain * lo.bd + s.domain) := by
  unfold commitRowsWithOC
  split_ifs
  · exact (OC.Bounded.bind (treeOC_bounded lo _ s _ salts) fun tree =>
      ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)
  · trivial
  · trivial

/-- `commitRowsR lr` (`uWords := maskWords`). -/
def commitRowsOC (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    OC (QB L) Dig (Option OracleData) :=
  commitRowsWithOC lo tags s s.maskWords source salts

theorem commitRowsOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    (commitRowsOC lo tags s source salts).run G = commitRowsR lr (liftH G) tags s source salts :=
  commitRowsWithOC_run lo G tags s s.maskWords source salts

theorem commitRowsOC_bounded (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    (commitRowsOC lo tags s source salts).Bounded (s.domain * lo.bd + s.domain) :=
  commitRowsWithOC_bounded lo tags s s.maskWords source salts

end Rows

/-! ## 2. The tower sources -/

section Sources

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- `commitSourceR lr`. -/
def commitSourceOC (tags : Role → MTag) (g : Shp) (rows : SourceRows) (salts : ℕ → Dig) :
    OC (QB L) Dig (Option Committed) :=
  (commitRowsOC lo tags g rows salts).bind fun o => .ret (o.map fun o => ⟨rows, o⟩)

theorem commitSourceOC_run (G : QB L → Dig) (tags : Role → MTag) (g : Shp) (rows : SourceRows) (salts : ℕ → Dig) :
    (commitSourceOC lo tags g rows salts).run G = commitSourceR lr (liftH G) tags g rows salts := by
  simp only [commitSourceOC, OC.run_bind, commitRowsOC_run, OC.run]
  rfl

theorem commitSourceOC_bounded (tags : Role → MTag) (g : Shp) (rows : SourceRows) (salts : ℕ → Dig) :
    (commitSourceOC lo tags g rows salts).Bounded (g.domain * lo.bd + g.domain) :=
  (OC.Bounded.bind (commitRowsOC_bounded lo tags g rows salts) fun o =>
    ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)

/-- `commitJointSourceR lr`. -/
def commitJointSourceOC (tags : Role → MTag) (C : JointCfg) (pads : List Fp) (u : List Fp2) (salts : ℕ → Dig)
    (words : List Fp) : OC (QB L) Dig (Option Committed) :=
  commitSourceOC lo tags C.geo.src ⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ salts

theorem commitJointSourceOC_run (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) (words : List Fp) :
    (commitJointSourceOC lo tags C pads u salts words).run G = commitJointSourceR lr (liftH G) tags C pads u salts words :=
  commitSourceOC_run lo G tags _ _ salts

theorem commitJointSourceOC_bounded (tags : Role → MTag) (C : JointCfg) (pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) (words : List Fp) :
    (commitJointSourceOC lo tags C pads u salts words).Bounded (C.geo.src.domain * lo.bd + C.geo.src.domain) :=
  commitSourceOC_bounded lo tags _ _ salts

/-- **The joint source commitment** (`jointCommitR lr`): the producer's first tower commitment. -/
def jointCommitOC (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : TowerBackend.JointSample)
    (filled : List Fp) : OC (QB L) Dig (Option Committed) :=
  commitJointSourceOC lo tags (InstalledProducer.attachmentCfg key nttLog) coin.sourcePads coin.sourceU coin.sourceSalt
    filled

theorem jointCommitOC_run (G : QB L → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (coin : TowerBackend.JointSample) (filled : List Fp) :
    (jointCommitOC lo tags key nttLog coin filled).run G = jointCommitR lr (liftH G) tags key nttLog coin filled :=
  commitJointSourceOC_run lo G tags _ _ _ _ filled

theorem jointCommitOC_bounded (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : TowerBackend.JointSample)
    (filled : List Fp) :
    (jointCommitOC lo tags key nttLog coin filled).Bounded
      ((InstalledProducer.attachmentCfg key nttLog).geo.src.domain * lo.bd +
        (InstalledProducer.attachmentCfg key nttLog).geo.src.domain) :=
  commitJointSourceOC_bounded lo tags _ _ _ _ filled

open ZK60.B6b.TowerExec (FirstGeo) in
/-- A block's A source (`commitAR lr`). -/
def commitAOC (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (salts : ℕ → Dig) :
    OC (QB L) Dig (Option Committed) :=
  commitSourceOC lo tags G.a ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ salts

open ZK60.B6b.TowerExec (FirstGeo) in
theorem commitAOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp)
    (salts : ℕ → Dig) : (commitAOC lo tags G data pads salts).run Gr = commitAR lr (liftH Gr) tags G data pads salts :=
  commitSourceOC_run lo Gr tags _ _ salts

open ZK60.B6b.TowerExec (FirstGeo) in
theorem commitAOC_bounded (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (salts : ℕ → Dig) :
    (commitAOC lo tags G data pads salts).Bounded (G.a.domain * lo.bd + G.a.domain) :=
  commitSourceOC_bounded lo tags _ _ salts

open ZK60.B6b.TowerExec (FirstGeo) in
/-- A block's H source (`commitHR lr`, the paired first fold's U words). -/
def commitHOC (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (u : List Fp2) (salts : ℕ → Dig) :
    OC (QB L) Dig (Option Committed) :=
  (commitRowsWithOC lo tags G.h G.uWords ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ salts).bind fun o =>
    .ret (o.map fun o => ⟨⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩, o⟩)

open ZK60.B6b.TowerExec (FirstGeo) in
theorem commitHOC_run (Gr : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) : (commitHOC lo tags G data pads u salts).run Gr = commitHR lr (liftH Gr) tags G data pads u salts := by
  simp only [commitHOC, OC.run_bind, commitRowsWithOC_run, OC.run]
  rfl

open ZK60.B6b.TowerExec (FirstGeo) in
theorem commitHOC_bounded (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) : (commitHOC lo tags G data pads u salts).Bounded (G.h.domain * lo.bd + G.h.domain) :=
  (OC.Bounded.bind (commitRowsWithOC_bounded lo tags G.h G.uWords _ salts) fun o =>
    ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)

end Sources

/-! ## 3. Non-vacuity -/

section NonVac

/-- The commitment budget at `domain = 4`, `bd = 1`: four leaves and at most four parents. -/
theorem ncCommitBd : 4 * 1 + 4 = 8 := rfl

/-- **Refusal fixture**: when the source-row guard refuses, the commitment asks nothing and returns `none`. -/
theorem ncCommit_refused {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (source : SourceRows) (salts : ℕ → Dig) (h : sourceRowsOkWith s uWords source = false) :
    commitRowsWithOC lo tags s uWords source salts = .ret none := by
  unfold commitRowsWithOC
  simp [h]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := 4 * 1 + 4 = 8 ∧ ∀ (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows)
    (salts : ℕ → Dig), sourceRowsOkWith s uWords source = false →
      commitRowsWithOC (lrV2OC (L := 64)) tags s uWords source salts = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, ncCommitBd, fun tags s uWords source salts h => ncCommit_refused _ tags s uWords source salts h⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLCommit
