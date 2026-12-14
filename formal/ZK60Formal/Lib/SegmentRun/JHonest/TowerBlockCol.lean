/-
Honest completeness of the B6b tower, part 13: the block's old columns on the A ++ H union.

The block's first rung folds the logical union `A ++ H` (`ProverBlockTower.unionShape`: A's shape with `A.rows + H.rows`
rows) but opens the two physical oracles A and H at the same positions. The verifier's `oldCols` authenticates both
columns and reads A's words followed by H's words (H's last two lanes are U) with `srcCol` over the union's rows.

* `rowOf_append_left`, `rowOf_append_right`: the union's row `r` is A's row `r` below `A.rows`, H's row `r − A.rows`
  after;
* `BaseSrc`, `baseSrc_of`: the facts of an honest base-field source (A or H) the readings use;
* `codeK_congr`: a row's codeword reads only the code log, the width and the pads;
* `block_col`, **`block_cols`**: the honest A and H columns at the drawn positions open (the prover's `openAH`),
  authenticate, and `oldCols` reads the row-weighted union rows' codewords and U's codeword, in the form
  `TowerLaterK.later_next_K` takes on the union shape.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJCol
import ZK60Formal.Lib.SegmentRun.JHonest.ProverBlockTower

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockCol

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLater (mapM_cons_some)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. The union's rows -/

/-- Below the first part's rows, the union's row is the first part's. -/
theorem rowOf_append_left (x y : List Fp2) (w r : ℕ) (h : (r + 1) * w ≤ x.length) :
    rowOf (x ++ y) w r = rowOf x w r := by
  unfold rowOf
  have h1 : r * w ≤ x.length := le_trans (Nat.mul_le_mul_right w (Nat.le_succ r)) h
  rw [List.drop_append_of_le_length h1, List.take_append_of_le_length]
  rw [List.length_drop]
  rw [Nat.succ_mul] at h
  omega

/-- After the first part's `a` rows, the union's row `r` is the second part's row `r − a`. -/
theorem rowOf_append_right (x y : List Fp2) (w a r : ℕ) (hx : x.length = a * w) (hr : a ≤ r) :
    rowOf (x ++ y) w r = rowOf y w (r - a) := by
  unfold rowOf
  have h1 : x.length ≤ r * w := by rw [hx]; exact Nat.mul_le_mul_right w hr
  rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append, hx, ← Nat.sub_mul]

/-- Two ranges mapped and appended are one range mapped with a case split. -/
theorem range_map_append {β : Type} (fa fh : ℕ → β) (a b : ℕ) :
    (List.range a).map fa ++ (List.range b).map fh =
      (List.range (a + b)).map (fun r => if r < a then fa r else fh (r - a)) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun r hr => ?_
    rw [if_pos (List.mem_range.mp hr)]
  · refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-! ## 2. An honest base-field source (A or H) -/

/-- The facts of an honest base-field source that the column readings use. -/
structure BaseSrc (s : Shp) (src : SourceRows) : Prop where
  dl : src.data.length = s.rows * s.width
  pl : src.pads.length = s.rows * s.pads
  can : ∀ x ∈ src.data ++ src.pads ++ src.u, x.Canon
  b : ∀ x ∈ src.data ++ src.pads, x.c1 = Fp.zero
  padsW : s.pads ≤ s.width
  dom : s.width + s.pads + 2 ≤ s.domain
  cl : s.codeLog ≤ 32
  w2 : s.width ≥ 2
  ck : s.checks > 0
  ckP : s.checks ≤ s.pads
  rows : s.rows > 0

/-- An honest A source (role `a`): the base facts, and no U. -/
theorem baseSrc_a (s : Shp) (hrole : s.role = .a) (uw : ℕ) (src : SourceRows)
    (h : sourceRowsOkWith s uw src = true) : BaseSrc s src ∧ src.u = [] := by
  have hm : wantMask s = false := by simp [wantMask, hrole]
  have he : extRows s = false := by simp [extRows, hrole]
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hm, he,
    Bool.false_or, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, -⟩, hc⟩, hb⟩ := h
  refine ⟨⟨h8, h9, fun x hx => (canon_iff x).mp (hc x hx), hb, h5, h7, h6, h1, h3, h4, h2⟩, ?_⟩
  simpa using h10

/-- An honest H source (role `h`) committed with `uw` U words: the base facts, and U's length. -/
theorem baseSrc_h (s : Shp) (hrole : s.role = .h) (uw : ℕ) (src : SourceRows)
    (h : sourceRowsOkWith s uw src = true) : BaseSrc s src ∧ src.u.length = uw + s.pads := by
  have hm : wantMask s = true := by simp [wantMask, hrole]
  have he : extRows s = false := by simp [extRows, hrole]
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hm, he, if_true,
    Bool.false_or, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, -⟩, hc⟩, hb⟩ := h
  exact ⟨⟨h8, h9, fun x hx => (canon_iff x).mp (hc x hx), hb, h5, h7, h6, h1, h3, h4, h2⟩, h10⟩

/-! ## 3. Codewords read only the code log, the width and the pads -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K)

theorem codeK_congr (s s' : Shp) (h1 : s.codeLog = s'.codeLog) (h2 : s.width = s'.width) (h3 : s.pads = s'.pads)
    (q : ℕ) (m p : List Fp2) : codeK U s q m p = codeK U s' q m p := by
  unfold codeK pointK
  rw [h1, h2, h3]

theorem uMsg_congr (s s' : Shp) (h : s.width = s'.width) (uw : ℕ) (u : List Fp2) : uMsg s uw u = uMsg s' uw u := by
  unfold uMsg
  rw [h]

/-! ## 4. The honest old columns -/

/-- The prover's opening of one old position (`produceBlockTower`'s columns). -/
abbrev openAH (a h : Committed) : ℕ → Option OldCol := fun position => do
  let ac ← ProverCommit.opening a.oracle position
  let hc ← ProverCommit.opening h.oracle position
  some (⟨position, ac, hc⟩ : OldCol)

/-- The public geometry of the block's two sources: roles, and the per-column shapes A and H share. -/
structure AHGeoOk (G : FirstGeo) : Prop where
  ra : G.a.role = .a
  rh : G.h.role = .h
  width : G.a.width = G.h.width
  pads : G.a.pads = G.h.pads
  checks : G.a.checks = G.h.checks
  codeLog : G.a.codeLog = G.h.codeLog

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **One honest old column**: A's and H's columns open at the position, both authenticate, and `oldCols`' reading
`srcCol` (over the union's rows, on A's words then H's) returns the row-weighted union rows' codewords and U's
codeword, on the union shape. -/
theorem block_col (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (AG : AHGeoOk G)
    (a h : SourceRows) (sa sh : ℕ → Dig) (oa oh : OracleData)
    (hca : commitRowsWith H tags G.a G.a.maskWords a sa = some oa)
    (hch : commitRowsWith H tags G.h G.uWords h sh = some oh)
    (FA : BaseSrc G.a a) (FH : BaseSrc G.h h) (hul : h.u.length = G.uWords + G.h.pads) (hmw : G.uWords ≤ G.a.width)
    (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ) (hq : q < G.a.domain) :
    ∃ ca ch fs uv, opening oa q = some ca ∧ opening oh q = some ch ∧
      authenticate H tags G.a oa.root q ca = true ∧ authenticate H tags G.h oh.root q ch = true ∧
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
  obtain ⟨ca, hoa, haa, hwa⟩ := honest_opening H tags G.a G.a.maskWords a sa oa q hca hq
  obtain ⟨ch, hoh, hah, hwh⟩ := honest_opening H tags G.h G.uWords h sh oh q hch hqh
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
/-- **The honest old columns at the drawn positions**: the prover's openings return them, and `oldCols` passes them
with the readings of `block_col`. -/
theorem block_cols (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (AG : AHGeoOk G) (ca ch : Committed)
    (sa sh : ℕ → Dig)
    (hca : commitRowsWith H tags G.a G.a.maskWords ca.source sa = some ca.oracle)
    (hch : commitRowsWith H tags G.h G.uWords ch.source sh = some ch.oracle)
    (FA : BaseSrc G.a ca.source) (FH : BaseSrc G.h ch.source) (hul : ch.source.u.length = G.uWords + G.h.pads)
    (hmw : G.uWords ≤ G.a.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < G.a.domain) →
      ∃ cols gens, pos.mapM (openAH ca ch) = some cols ∧ cols.length = pos.length ∧
        oldCols H tags G ca.oracle.root ch.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range (unionShape G).rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U (unionShape G) g.1 (rowOf (ca.source.data ++ ch.source.data) (unionShape G).width r)
                (rowOf (ca.source.pads ++ ch.source.pads) (unionShape G).pads r) ∧
          g.2.2.toK U = codeK U (unionShape G) g.1 (uMsg (unionShape G) (unionShape G).maskWords ch.source.u)
            (ch.source.u.drop (unionShape G).maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨a', h', fs, uv, hoa, hoh, haa, hah, hsc, hfs, huv⟩ :=
      block_col U hU H tags G AG ca.source ch.source sa sh ca.oracle ch.oracle hca hch FA FH hul hmw point hp q
        (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa', hcl, hlc, hfst, hrd⟩ :=
      block_cols H tags G AG ca ch sa sh hca hch FA FH hul hmw point hp pos
        (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, a', h'⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · exact mapM_cons_some _ _ _ _ _ (by simp [openAH, hoa, hoh]) hoa'
    · unfold oldCols at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [haa, hah, hsc]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end K

/-! ## 5. Non-vacuity: the union's rows at a two-by-two toy -/

theorem rowOf_append_fixture :
    rowOf ([Fp2.one, Fp2.zero] ++ [Fp2.zero, Fp2.one]) 2 1 = [Fp2.zero, Fp2.one] ∧
      rowOf ([Fp2.one, Fp2.zero] ++ [Fp2.zero, Fp2.one]) 2 0 = [Fp2.one, Fp2.zero] := by
  constructor <;> rfl

/-- Non-vacuity: the union of a one-row A table and a one-row H table (width two); row `1` is H's row and row `0` is
A's; failure control: row `1` is not A's row. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp2 × List Fp2
  premises p := p = ([Fp2.one, Fp2.zero], [Fp2.zero, Fp2.one])
  honestAccepts p := (rowOf (p.1 ++ p.2) 2 1 = p.2 ∧ rowOf (p.1 ++ p.2) 2 0 = p.1) ∧ rowOf (p.1 ++ p.2) 2 1 ≠ p.1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, rowOf_append_fixture, ?_⟩
  show rowOf ([Fp2.one, Fp2.zero] ++ [Fp2.zero, Fp2.one]) 2 1 ≠ [Fp2.one, Fp2.zero]
  rw [rowOf_append_fixture.1]
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.TowerBlockCol
