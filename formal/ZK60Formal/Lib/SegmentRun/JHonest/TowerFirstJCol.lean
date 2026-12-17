/-
Honest completeness of the B6b tower, part 9: the pieces of J's first rung (`firstJoint`) that read the committed
source and hand on the switch.

* `jsrcFacts_of`: an honest J source (role `joint`) has `TowerLater.SrcFacts` and base-field data and pads;
* `joint_col`, **`joint_cols`**: the honest J columns at the drawn positions open, authenticate, and `srcCol` reads the
  row-weighted rows' codewords and U's codeword (`srcCol_rows`, `laneBase_toK`, `lanePair_toK`);
* `FirstSwitchOk`, `first_switch_rowsOk`: the public geometry of the next rung and the first switch's rows;
* `firstBatchW_some`: the first rung's BAT returns the `firstW` batch on its draws and generator weights.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstK
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLater

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SrcFacts SwitchCoinsOk mapM_cons_some)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTower (firstW)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. An honest J source -/

/-- An honest J source has the later sources' facts and base-field data and pads. -/
theorem jsrcFacts_of (s : Shp) (hrole : s.role = .joint) (src : SourceRows)
    (h : sourceRowsOkWith s s.maskWords src = true) :
    SrcFacts s src ∧ ∀ x ∈ src.data ++ src.pads, x.c1 = Fp.zero := by
  have hm : wantMask s = true := by simp [wantMask, hrole]
  have he : extRows s = false := by simp [extRows, hrole]
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hm, if_true, he,
    Bool.false_or, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10⟩, -⟩, hc⟩, hb⟩ := h
  exact ⟨⟨h8, h9, h10, fun x hx => (canon_iff x).mp (hc x hx), h5, h7, h6, h1, h3, h4⟩, hb⟩

/-! ## 2. The honest J columns -/

section Cols

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **One honest J column**: it opens, authenticates, and `srcCol` reads the row-weighted rows' codewords and U's
codeword at the position. -/
theorem joint_col (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .joint) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (hc : commitRowsWith H tags s s.maskWords src salts = some o)
    (F : SrcFacts s src) (hb : ∀ x ∈ src.data ++ src.pads, x.c1 = Fp.zero) (hmw : s.maskWords ≤ s.width)
    (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ) (hq : q < s.domain) :
    ∃ col fs uv, opening o q = some col ∧ authenticate H tags s o.root q col = true ∧
      srcCol ((List.range s.rows).map (eqW point)) s.rows col.words = some (fs, uv) ∧
      fs.toK U = ∑ r ∈ range s.rows, eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
        codeK U s q (rowOf src.data s.width r) (rowOf src.pads s.pads r) ∧
      uv.toK U = codeK U s q (uMsg s s.maskWords src.u) (src.u.drop s.maskWords) := by
  obtain ⟨col, ho, ha, hw⟩ := honest_opening H tags s s.maskWords src salts o q hc hq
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
/-- **The honest J columns at the drawn positions**: `openAt` returns them, and `srcCols` passes them with the
readings of `joint_col`. -/
theorem joint_cols (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .joint) (data : Committed)
    (salts : ℕ → Dig) (hc : commitRowsWith H tags s s.maskWords data.source salts = some data.oracle)
    (F : SrcFacts s data.source) (hb : ∀ x ∈ data.source.data ++ data.source.pads, x.c1 = Fp.zero)
    (hmw : s.maskWords ≤ s.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < s.domain) →
      ∃ cols gens, openAt data pos = some cols ∧ cols.length = pos.length ∧
        srcCols H tags s data.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range s.rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U s g.1 (rowOf data.source.data s.width r) (rowOf data.source.pads s.pads r) ∧
          g.2.2.toK U = codeK U s g.1 (uMsg s s.maskWords data.source.u) (data.source.u.drop s.maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨col, fs, uv, ho, ha, hsc, hfs, huv⟩ :=
      joint_col U hU H tags s hrole data.source salts data.oracle hc F hb hmw point hp q (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
      joint_cols H tags s hrole data salts hc F hb hmw point hp pos (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, col⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · unfold openAt at hoa ⊢
      simp [List.mapM_cons, ho, hoa]
    · unfold srcCols at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [ha, hsc]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end Cols

/-! ## 3. The first switch -/

/-- **The public geometry of a first rung's switch** from source shape `src` into W2 (`switchPack`, `replay` of the
next rung): closed numbers at J's shapes. -/
structure FirstSwitchOk (src nxt : Shp) : Prop where
  nxtRole : nxt.role = .w2
  carryLe : src.width + src.pads + (src.maskWords + src.pads) ≤ nxt.rows * nxt.width
  carryGt : (nxt.rows - 1) * nxt.width < src.width + src.pads + (src.maskWords + src.pads)
  nxtShape : nxt.width ≥ 2 ∧ nxt.rows > 0 ∧ nxt.checks > 0 ∧ nxt.checks ≤ nxt.pads ∧
    nxt.pads ≤ nxt.width ∧ nxt.codeLog ≤ 32 ∧ nxt.width + nxt.pads + 2 ≤ nxt.domain
  nxtPow : isPow2 nxt.width = true
  nxtMask : nxt.maskWords ≤ nxt.width

/-- The first switch's rows pass `sourceRowsOk` on any canonical carry of the right length. -/
theorem first_switch_rowsOk (src nxt : Shp) (G : FirstSwitchOk src nxt) (coins : SwitchCoins)
    (C : SwitchCoinsOk ⟨src, nxt⟩ coins) (carry : List Fp2)
    (hcl : carry.length = src.width + src.pads + (src.maskWords + src.pads)) (hcc : ∀ x ∈ carry, x.Canon) :
    sourceRowsOk nxt ⟨carry ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ = true := by
  have hu : coins.freshU.length = if wantMask nxt then nxt.maskWords + nxt.pads else 0 := by
    have h := C.freshU
    simp only [G.nxtRole] at h
    simp [wantMask, G.nxtRole, h]
  have he : extRows nxt = true := by simp [extRows, G.nxtRole]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := G.nxtShape
  unfold sourceRowsOk sourceRowsOkWith
  simp only [Bool.and_eq_true, decide_eq_true_eq, he, Bool.true_or, and_true, List.all_eq_true]
  refine ⟨⟨⟨g1, g2, g3, g4, g5, g6, g7, ?_, C.pads, hu⟩, G.nxtPow⟩, fun x hx => (canon_iff x).mpr ?_⟩
  · rw [List.length_append, hcl]
    exact C.unused
  · have h2 : x ∈ carry ∨ x ∈ coins.unusedWords ++ coins.freshPads ++ coins.freshU := by
      simp only [List.mem_append] at hx ⊢
      tauto
    rcases h2 with h | h
    · exact hcc x h
    · exact C.canon x h

/-! ## 4. The first rung's BAT -/

/-- `firstBatchW` returns the `firstW` batch on its draws and generator weights. -/
theorem firstBatchW_some (H : HIn → Dig) (nttLog : ℕ) (src : Shp) (mw : ℕ) (nxt : Shp) (t : Tr) (label : List UInt8)
    (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (w : List Fp2)
    (hd : draws H t label ptarget gens z = some (sc, tg, ps, t5))
    (hw : generatorWeights nttLog src mw nxt ps = some w) :
    firstBatchW H nttLog src mw nxt t label eps ptarget point ts gens z =
      some ⟨nxt.rows, nxt.width, firstW src w ts sc eps point, tg, t5, z⟩ := by
  unfold firstBatchW
  rw [hd]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hw]
  rfl

/-! ## 5. Non-vacuity: the first switch's geometry at J's joint shapes -/

theorem firstSwitchOk_joint (key : Dig) :
    FirstSwitchOk (InstalledProducer.attachmentCfg key 21).geo.src (InstalledProducer.attachmentCfg key 21).geo.later.w2 := by
  show FirstSwitchOk OutWire.shield3bOutJointGeo.src OutWire.shield3bOutJointGeo.later.w2
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity: the first switch's geometry at J's joint shapes (zero key); failure control: the source shape is
not a valid next rung (its role is not `.w2`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises key := key = List.Vector.replicate 32 0
  honestAccepts key :=
    FirstSwitchOk (InstalledProducer.attachmentCfg key 21).geo.src (InstalledProducer.attachmentCfg key 21).geo.later.w2 ∧
    ¬ FirstSwitchOk (InstalledProducer.attachmentCfg key 21).geo.src (InstalledProducer.attachmentCfg key 21).geo.src

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, firstSwitchOk_joint _, fun h => absurd h.nxtRole ?_⟩
  show ¬ OutWire.shield3bOutJointGeo.src.role = .w2
  decide

end ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol
