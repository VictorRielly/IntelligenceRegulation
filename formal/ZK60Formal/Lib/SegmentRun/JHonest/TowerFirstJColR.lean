/-
Tower completeness at any Merkle leaf rule, part 7: `TowerFirstJCol` with the leaf generic.

The honest J source columns open, authenticate under the same leaf rule, and pass `srcColsR lr`
(`joint_colsR`).

Each statement and proof here is its `TowerFirstJCol` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerFirstJCol` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJCol
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLaterR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFirstJColR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol hiding nonVacuitySpec nonVacuity

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SrcFacts SwitchCoinsOk mapM_cons_some)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTower (firstW)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 2. The honest J columns -/

section Cols

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **One honest J column**: it opens, authenticates, and `srcCol` reads the row-weighted rows' codewords and U's
codeword at the position. -/
theorem joint_colR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .joint)
    (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (hc : commitRowsWithR lr H tags s s.maskWords src salts = some o)
    (F : SrcFacts s src) (hb : ∀ x ∈ src.data ++ src.pads, x.c1 = Fp.zero) (hmw : s.maskWords ≤ s.width)
    (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ) (hq : q < s.domain) :
    ∃ col fs uv, opening o q = some col ∧ authenticateR lr H tags s o.root q col = true ∧
      srcCol ((List.range s.rows).map (eqW point)) s.rows col.words = some (fs, uv) ∧
      fs.toK U = ∑ r ∈ range s.rows, eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
        codeK U s q (rowOf src.data s.width r) (rowOf src.pads s.pads r) ∧
      uv.toK U = codeK U s q (uMsg s s.maskWords src.u) (src.u.drop s.maskWords) := by
  obtain ⟨col, ho, ha, hw⟩ := honest_openingR (lr := lr) H tags s s.maskWords src salts o q hc hq
  have hdc : ∀ x ∈ src.data, x.Canon := fun x hx => F.can x (by simp [hx])
  have hpc : ∀ x ∈ src.pads, x.Canon := fun x hx => F.can x (by simp [hx])
  have huc : ∀ x ∈ src.u, x.Canon := fun x hx => F.can x (by simp [hx])
  have hd1 : ∀ x ∈ src.data, x.c1 = Fp.zero := fun x hx => hb x (List.mem_append_left _ hx)
  have hp1 : ∀ x ∈ src.pads, x.c1 = Fp.zero := fun x hx => hb x (List.mem_append_right _ hx)
  have hw' : col.words = (List.range s.rows).map
      (fun r => encAt s q (laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r))) ++
      [encAt s q ((uMsg s s.maskWords src.u).map Fp2.c0, (src.u.drop s.maskWords).map Fp2.c0),
        encAt s q ((uMsg s s.maskWords src.u).map Fp2.c1, (src.u.drop s.maskWords).map Fp2.c1)] := by
    rw [hw, physicalRows_baseU s (Or.inl hrole), List.map_append, List.map_map]
    rfl
  obtain ⟨fs, hsc, hfs⟩ := srcCol_rows U (eqW point)
    (fun r => encAt s q (laneBase (rowOf src.data s.width r) (rowOf src.pads s.pads r))) s.rows
    (encAt s q ((uMsg s s.maskWords src.u).map Fp2.c0, (src.u.drop s.maskWords).map Fp2.c0))
    (encAt s q ((uMsg s s.maskWords src.u).map Fp2.c1, (src.u.drop s.maskWords).map Fp2.c1))
  refine ⟨col, fs, _, ho, ha, by rw [hw']; exact hsc, ?_, ?_⟩
  · rw [hfs]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    rw [eqW_eqP U hU point hp r]
    congr 1
    exact laneBase_toK U s _ _ (rowOf_canon _ hdc _ _) (rowOf_canon _ hpc _ _)
      (fun x hx => hd1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (fun x hx => hp1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (rowOf_length _ _ _ _ F.dl hr') (rowOf_length _ _ _ _ F.pl hr') F.padsW (by have := F.dom; omega) F.cl q hq
  · have hml : (uMsg s s.maskWords src.u).length = s.width := by
      unfold uMsg
      rw [List.length_append, List.length_take, List.length_replicate, F.ul]
      omega
    have hmc : ∀ x ∈ uMsg s s.maskWords src.u, x.Canon := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact huc x (List.mem_of_mem_take h)
      · rw [List.mem_replicate] at h
        rw [h.2]
        exact Fp2.canon_zero
    exact lanePair_toK U s _ _ hmc (fun x hx => huc x (List.mem_of_mem_drop hx)) hml
      (by rw [List.length_drop, F.ul]; omega) F.padsW (by have := F.dom; omega) F.cl q hq

include hU in
/-- **The honest J columns at the drawn positions**: `openAt` returns them, and `srcColsR` passes them with the
readings of `joint_colR`. -/
theorem joint_colsR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .joint)
    (data : Committed)
    (salts : ℕ → Dig) (hc : commitRowsWithR lr H tags s s.maskWords data.source salts = some data.oracle)
    (F : SrcFacts s data.source) (hb : ∀ x ∈ data.source.data ++ data.source.pads, x.c1 = Fp.zero)
    (hmw : s.maskWords ≤ s.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < s.domain) →
      ∃ cols gens, openAt data pos = some cols ∧ cols.length = pos.length ∧
        srcColsR lr H tags s data.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range s.rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U s g.1 (rowOf data.source.data s.width r) (rowOf data.source.pads s.pads r) ∧
          g.2.2.toK U = codeK U s g.1 (uMsg s s.maskWords data.source.u) (data.source.u.drop s.maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨col, fs, uv, ho, ha, hsc, hfs, huv⟩ :=
      joint_colR (lr := lr) U hU H tags s hrole data.source salts data.oracle hc F hb hmw point hp q (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
      joint_colsR (lr := lr) H tags s hrole data salts hc F hb hmw point hp pos (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, col⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · unfold openAt at hoa ⊢
      simp [List.mapM_cons, ho, hoa]
    · unfold srcColsR at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [ha, hsc]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end Cols

/-! ## Non-vacuity: this module adds no new premise;
its premises are those of `TowerFirstJCol`, whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerFirstJColR
