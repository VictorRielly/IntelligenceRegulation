/-
Tower completeness at any Merkle leaf rule, part 11: `TowerBlockCol` with the leaf generic.

The honest A and H columns open, authenticate under the same leaf rule, and `oldColsR lr` reads the union rows'
codewords and U's (`block_colsR`).

Each statement and proof here is its `TowerBlockCol` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerBlockCol` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockCol
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJColR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockColR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerBlockCol hiding nonVacuitySpec nonVacuity

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLater (mapM_cons_some)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 3. Codewords read only the code log, the width and the pads -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-! ## 4. The honest old columns -/

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **One honest old column**: A's and H's columns open at the position, both authenticateR lr, and `oldColsR`' reading
`srcCol` (over the union's rows, on A's words then H's) returns the row-weighted union rows' codewords and U's
codeword, on the union shape. -/
theorem block_colR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (AG : AHGeoOk G)
    (a h : SourceRows) (sa sh : ℕ → Dig) (oa oh : OracleData)
    (hca : commitRowsWithR lr H tags G.a G.a.maskWords a sa = some oa)
    (hch : commitRowsWithR lr H tags G.h G.uWords h sh = some oh)
    (FA : BaseSrc G.a a) (FH : BaseSrc G.h h) (hul : h.u.length = G.uWords + G.h.pads) (hmw : G.uWords ≤ G.a.width)
    (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ) (hq : q < G.a.domain) :
    ∃ ca ch fs uv, opening oa q = some ca ∧ opening oh q = some ch ∧
      authenticateR lr H tags G.a oa.root q ca = true ∧ authenticateR lr H tags G.h oh.root q ch = true ∧
      srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows) (ca.words ++ ch.words) =
        some (fs, uv) ∧
      fs.toK U = ∑ r ∈ range (unionShape G).rows,
        eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
          codeK U (unionShape G) q (rowOf (a.data ++ h.data) (unionShape G).width r)
            (rowOf (a.pads ++ h.pads) (unionShape G).pads r) ∧
      uv.toK U = codeK U (unionShape G) q (uMsg (unionShape G) (unionShape G).maskWords h.u)
        (h.u.drop (unionShape G).maskWords) := by
  have hqh : q < G.h.domain := by
    show q < 2 ^ G.h.codeLog
    rw [← AG.codeLog]
    exact hq
  obtain ⟨ca, hoa, haa, hwa⟩ := honest_openingR (lr := lr) H tags G.a G.a.maskWords a sa oa q hca hq
  obtain ⟨ch, hoh, hah, hwh⟩ := honest_openingR (lr := lr) H tags G.h G.uWords h sh oh q hch hqh
  have hadc : ∀ x ∈ a.data, x.Canon := fun x hx => FA.can x (by simp [hx])
  have hapc : ∀ x ∈ a.pads, x.Canon := fun x hx => FA.can x (by simp [hx])
  have hhdc : ∀ x ∈ h.data, x.Canon := fun x hx => FH.can x (by simp [hx])
  have hhpc : ∀ x ∈ h.pads, x.Canon := fun x hx => FH.can x (by simp [hx])
  have hhuc : ∀ x ∈ h.u, x.Canon := fun x hx => FH.can x (by simp [hx])
  have had1 : ∀ x ∈ a.data, x.c1 = Fp.zero := fun x hx => FA.b x (List.mem_append_left _ hx)
  have hap1 : ∀ x ∈ a.pads, x.c1 = Fp.zero := fun x hx => FA.b x (List.mem_append_right _ hx)
  have hhd1 : ∀ x ∈ h.data, x.c1 = Fp.zero := fun x hx => FH.b x (List.mem_append_left _ hx)
  have hhp1 : ∀ x ∈ h.pads, x.c1 = Fp.zero := fun x hx => FH.b x (List.mem_append_right _ hx)
  set fa : ℕ → Fp := fun r => encAt G.a q (laneBase (rowOf a.data G.a.width r) (rowOf a.pads G.a.pads r)) with hfa
  set fh : ℕ → Fp := fun r => encAt G.h q (laneBase (rowOf h.data G.h.width r) (rowOf h.pads G.h.pads r)) with hfh
  set u0 := encAt G.h q ((uMsg G.h G.uWords h.u).map Fp2.c0, (h.u.drop G.uWords).map Fp2.c0) with hu0
  set u1 := encAt G.h q ((uMsg G.h G.uWords h.u).map Fp2.c1, (h.u.drop G.uWords).map Fp2.c1) with hu1
  have hwa' : ca.words = (List.range G.a.rows).map fa := by
    rw [hwa, physicalRows_a G.a AG.ra, List.map_map]
    rfl
  have hwh' : ch.words = (List.range G.h.rows).map fh ++ [u0, u1] := by
    rw [hwh, physicalRows_baseU G.h (Or.inr AG.rh), List.map_append, List.map_map]
    rfl
  have hcat : ca.words ++ ch.words =
      (List.range (G.a.rows + G.h.rows)).map (fun r => if r < G.a.rows then fa r else fh (r - G.a.rows)) ++
        [u0, u1] := by
    rw [hwa', hwh', ← List.append_assoc, range_map_append]
  obtain ⟨fs, hsc, hfs⟩ := srcCol_rows U (eqW point)
    (fun r => if r < G.a.rows then fa r else fh (r - G.a.rows)) (G.a.rows + G.h.rows) u0 u1
  refine ⟨ca, ch, fs, ⟨u0, u1⟩, hoa, hoh, haa, hah, by rw [hcat]; exact hsc, ?_, ?_⟩
  · rw [hfs]
    show _ = ∑ r ∈ range (G.a.rows + G.h.rows), _
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    rw [eqW_eqP U hU point hp r]
    congr 1
    by_cases hra : r < G.a.rows
    · rw [if_pos hra]
      have hlen : (r + 1) * G.a.width ≤ a.data.length := by rw [FA.dl]; exact Nat.mul_le_mul_right _ hra
      have hlenP : (r + 1) * G.a.pads ≤ a.pads.length := by rw [FA.pl]; exact Nat.mul_le_mul_right _ hra
      show ptK (K := K) (encAt G.a q (laneBase (rowOf a.data G.a.width r) (rowOf a.pads G.a.pads r))) =
        codeK U (unionShape G) q (rowOf (a.data ++ h.data) G.a.width r) (rowOf (a.pads ++ h.pads) G.a.pads r)
      rw [rowOf_append_left _ _ _ _ hlen, rowOf_append_left _ _ _ _ hlenP]
      exact laneBase_toK U G.a _ _ (rowOf_canon _ hadc _ _) (rowOf_canon _ hapc _ _)
        (fun x hx => had1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (fun x hx => hap1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (rowOf_length _ _ _ _ FA.dl hra) (rowOf_length _ _ _ _ FA.pl hra) FA.padsW (by have := FA.dom; omega) FA.cl q hq
    · rw [if_neg hra]
      have hra' : G.a.rows ≤ r := Nat.le_of_not_lt hra
      have hrh : r - G.a.rows < G.h.rows := by omega
      show ptK (K := K) (encAt G.h q (laneBase (rowOf h.data G.h.width (r - G.a.rows))
          (rowOf h.pads G.h.pads (r - G.a.rows)))) =
        codeK U (unionShape G) q (rowOf (a.data ++ h.data) G.a.width r) (rowOf (a.pads ++ h.pads) G.a.pads r)
      rw [rowOf_append_right _ _ _ _ _ FA.dl hra', rowOf_append_right _ _ _ _ _ FA.pl hra', AG.width, AG.pads,
        codeK_congr U (unionShape G) G.h AG.codeLog AG.width AG.pads]
      exact laneBase_toK U G.h _ _ (rowOf_canon _ hhdc _ _) (rowOf_canon _ hhpc _ _)
        (fun x hx => hhd1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (fun x hx => hhp1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
        (rowOf_length _ _ _ _ FH.dl hrh) (rowOf_length _ _ _ _ FH.pl hrh) FH.padsW (by have := FH.dom; omega) FH.cl q hqh
  · have hml : (uMsg G.h G.uWords h.u).length = G.h.width := by
      unfold uMsg
      rw [List.length_append, List.length_take, List.length_replicate, hul]
      rw [← AG.width]
      omega
    have hmc : ∀ x ∈ uMsg G.h G.uWords h.u, x.Canon := by
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hhuc x (List.mem_of_mem_take hx')
      · rw [List.mem_replicate] at hx'
        rw [hx'.2]
        exact Fp2.canon_zero
    have key := lanePair_toK U G.h (uMsg G.h G.uWords h.u) (h.u.drop G.uWords) hmc
      (fun x hx => hhuc x (List.mem_of_mem_drop hx)) hml
      (by rw [List.length_drop, hul]; omega) FH.padsW (by have := FH.dom; omega) FH.cl q hqh
    have hmwU : (unionShape G).maskWords = G.uWords := rfl
    rw [hmwU, uMsg_congr (unionShape G) G.h AG.width, codeK_congr U (unionShape G) G.h AG.codeLog AG.width AG.pads]
    exact key

include hU in
/-- **The honest old columns at the drawn positions**: the prover's openings return them, and `oldColsR` passes them
with the readings of `block_colR`. -/
theorem block_colsR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (AG : AHGeoOk G)
    (ca ch : Committed)
    (sa sh : ℕ → Dig)
    (hca : commitRowsWithR lr H tags G.a G.a.maskWords ca.source sa = some ca.oracle)
    (hch : commitRowsWithR lr H tags G.h G.uWords ch.source sh = some ch.oracle)
    (FA : BaseSrc G.a ca.source) (FH : BaseSrc G.h ch.source) (hul : ch.source.u.length = G.uWords + G.h.pads)
    (hmw : G.uWords ≤ G.a.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < G.a.domain) →
      ∃ cols gens, pos.mapM (openAH ca ch) = some cols ∧ cols.length = pos.length ∧
        oldColsR lr H tags G ca.oracle.root ch.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range (unionShape G).rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U (unionShape G) g.1 (rowOf (ca.source.data ++ ch.source.data) (unionShape G).width r)
                (rowOf (ca.source.pads ++ ch.source.pads) (unionShape G).pads r) ∧
          g.2.2.toK U = codeK U (unionShape G) g.1 (uMsg (unionShape G) (unionShape G).maskWords ch.source.u)
            (ch.source.u.drop (unionShape G).maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨a', h', fs, uv, hoa, hoh, haa, hah, hsc, hfs, huv⟩ :=
      block_colR (lr := lr) U hU H tags G AG ca.source ch.source sa sh ca.oracle ch.oracle hca hch FA FH hul hmw point hp q
        (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa', hcl, hlc, hfst, hrd⟩ :=
      block_colsR (lr := lr) H tags G AG ca ch sa sh hca hch FA FH hul hmw point hp pos
        (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, a', h'⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · exact mapM_cons_some _ _ _ _ _ (by simp [openAH, hoa, hoh]) hoa'
    · unfold oldColsR at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [haa, hah, hsc]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end K

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerBlockCol`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerBlockCol.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerBlockCol.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerBlockColR
