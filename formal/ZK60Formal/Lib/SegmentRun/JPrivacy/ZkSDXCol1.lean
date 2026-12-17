/-
ORIGINAL tower columns from native field readings.

`zkdxCol` is a data-only column restorer: from the K-readings of a native source (data matrix
`D`, pad matrix `P`, U words `U`, U pads `UP`), the position's point, the original salts and the
stored path of the public fixed-answer tree, it builds the opened column in the ORIGINAL physical
lane order (`ProverCommit.physicalRows`): every data row contributes the real part of its
canonical word, plus the imaginary part for roles w2 / w3 / w4 / baseMask; roles h / joint / w2 /
w3 then append the two U lanes. The restorer calls no native encoder and states no column
equality.

`zkdxCol_open` is the generic original commit-opening theorem: ANY original
`commitTowerTreeFixedProg` result whose source passes the original `sourceRowsOkWith` opens at
every domain position to the restorer at its own source readings, and has the exact original
shape, root, tree and salts. `zkdxCols_openAt` / `zkdxCols_pairOpen` lift it to the ordered
position lists of the original opening loops (duplicates included).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBase1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol1

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.HonestShield ZK60.HonestClassify ZK60.ZKHonest
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData physicalRows sourceRowsOkWith
  encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase (towerBaseStoredPath)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead)
open private vget rowSlice lanes wantMask extRows read_canon encoded_canon
  from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. The restorer -/

/-- Roles whose data rows carry both extension lanes (`ProverCommit.extRows`). -/
def zkdxExt : Role → Bool
  | .w2 | .w3 | .w4 | .baseMask => true
  | _ => false

/-- Roles that append the two U lanes (`ProverCommit.wantMask`). -/
def zkdxWantU : Role → Bool
  | .h | .joint | .w2 | .w3 => true
  | _ => false

theorem zkdxExt_eq (s : Shp) : extRows s = zkdxExt s.role := by
  rcases s with ⟨r, _, _, _, _, _⟩
  cases r <;> rfl

theorem zkdxWantU_eq (s : Shp) : wantMask s = zkdxWantU s.role := by
  rcases s with ⟨r, _, _, _, _, _⟩
  cases r <;> rfl

/-- The physical words of one value: its canonical real part, and the imaginary part when `ext`. -/
noncomputable def zkdxLane (ext : Bool) (x : shdP_K) : List Fp :=
  if ext then [(ofK shdP_U shdP_hbij x).c0, (ofK shdP_U shdP_hbij x).c1]
  else [(ofK shdP_U shdP_hbij x).c0]

/-- The column words at point `z`: data row `r` has value `rungEval (D r) (P r) z`; U has value
`rungEval (uWord U) UP z`; original physical lane order. -/
noncomputable def zkdxColWords (s : Shp) (uWords : ℕ) (D : Fin s.rows → Fin s.width → shdP_K)
    (P : Fin s.rows → Fin s.pads → shdP_K) (U : Fin uWords → shdP_K) (UP : Fin s.pads → shdP_K)
    (z : shdP_K) : List Fp :=
  (List.finRange s.rows).flatMap (fun r => zkdxLane (zkdxExt s.role) (ZK60.B6b.rungEval (D r) (P r) z)) ++
    (if zkdxWantU s.role then
      zkdxLane true (ZK60.B6b.rungEval (fun j : Fin s.width => ZK60.B6b.uWord U j.val) UP z)
    else [])

/-- **The column restorer**: words at the position's point, the original salt, the stored path. -/
noncomputable def zkdxCol (s : Shp) (uWords : ℕ) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (position : ℕ) (D : Fin s.rows → Fin s.width → shdP_K) (P : Fin s.rows → Fin s.pads → shdP_K)
    (U : Fin uWords → shdP_K) (UP : Fin s.pads → shdP_K) : Col :=
  ⟨zkdxColWords s uWords D P U UP (TowerColumn.pointK (K := shdP_K) s.codeLog position), salts position,
    towerBaseStoredPath s.codeLog tree position⟩

/-- All ordered sampled positions (duplicates included), each with its restored column. -/
noncomputable def zkdxCols {q : ℕ} (s : Shp) (uWords : ℕ) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (pos : Fin q → ℕ) (D : Fin s.rows → Fin s.width → shdP_K) (P : Fin s.rows → Fin s.pads → shdP_K)
    (U : Fin uWords → shdP_K) (UP : Fin s.pads → shdP_K) : List Opened :=
  List.ofFn fun t => ⟨pos t, zkdxCol s uWords tree salts (pos t) D P U UP⟩

/-! ## 2. Lane words -/

/-- The two encoded lanes of a canonical `Fp2` row at a domain position are the physical words of
the row's codeword value. -/
theorem zkdxCol_lane (s : Shp) (m p : List Fp2) (hm : ∀ x ∈ m, x.Canon) (hp : ∀ x ∈ p, x.Canon)
    (hml : m.length = s.width) (hpl : p.length = s.pads) (hPW : s.pads ≤ s.width)
    (hD : s.width + s.pads ≤ s.domain) (hcl : s.codeLog ≤ 32) (pos : ℕ) (hpos : pos < s.domain)
    (x : shdP_K) (hx : TowerColumn.codeK shdP_U s pos m p = x) (ext : Bool) :
    (lanes ext m p).map (fun r => vget (encodeCoeffRow s r.1 r.2) pos) = zkdxLane ext x := by
  have he := TowerColumn.lanePair_toK shdP_U s m p hm hp hml hpl hPW hD hcl pos hpos
  have hc : (⟨vget (encodeCoeffRow s (m.map Fp2.c0) (p.map Fp2.c0)) pos,
      vget (encodeCoeffRow s (m.map Fp2.c1) (p.map Fp2.c1)) pos⟩ : Fp2).Canon :=
    ⟨read_canon _ (encoded_canon _ _ _) pos, read_canon _ (encoded_canon _ _ _) pos⟩
  have hex : (⟨vget (encodeCoeffRow s (m.map Fp2.c0) (p.map Fp2.c0)) pos,
      vget (encodeCoeffRow s (m.map Fp2.c1) (p.map Fp2.c1)) pos⟩ : Fp2) = ofK shdP_U shdP_hbij x := by
    rw [← hx, ← he]
    exact (ZK60.Lib.SegmentRun.JTowerSound.LaterExec.ofK_toK shdP_U shdP_hU shdP_hbij _ hc).symm
  have h0 := congrArg Fp2.c0 hex
  have h1 := congrArg Fp2.c1 hex
  cases ext
  · simp only [lanes, zkdxLane, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    exact congrArg (fun a => [a]) h0
  · simp only [lanes, zkdxLane, ↓reduceIte, List.map_cons, List.map_nil]
    rw [← h0, ← h1]

/-- A row's codeword value is `rungEval` of any K-reading of its message and pads. -/
theorem zkdxCol_codeK (s : Shp) (pos : ℕ) (m p : List Fp2) (D : Fin s.width → shdP_K)
    (P : Fin s.pads → shdP_K) (hD : ∀ i : Fin s.width, (m.getD i.val Fp2.zero).toK shdP_U = D i)
    (hP : ∀ i : Fin s.pads, (p.getD i.val Fp2.zero).toK shdP_U = P i) :
    TowerColumn.codeK shdP_U s pos m p =
      ZK60.B6b.rungEval D P (TowerColumn.pointK (K := shdP_K) s.codeLog pos) := by
  unfold TowerColumn.codeK ZK60.Lib.SegmentRun.JTowerSound.LaterWeights.encCo ZK60.B6b.rungEval
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    TowerColumn.pointK (K := shdP_K) s.codeLog pos ^ i * (m.getD i Fp2.zero).toK shdP_U) s.width,
    ← Fin.sum_univ_eq_sum_range (fun i =>
    TowerColumn.pointK (K := shdP_K) s.codeLog pos ^ i * (p.getD i Fp2.zero).toK shdP_U) s.pads]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [hD i]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hP i]
    ring

/-- A source row slice read in K is the row of the row-major matrix reader. -/
theorem zkdxCol_row (v : List Fp2) (rows width : ℕ) (r : Fin rows) (i : Fin width) :
    ((rowSlice v width r.val).getD i.val Fp2.zero).toK shdP_U = towerRowsMatrix rows width v r i := by
  unfold rowSlice towerRowsMatrix
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt,
    List.getElem?_drop]

/-- The zero-extended U message read in K is `uWord` of the U reading. -/
theorem zkdxCol_uMsg (u : List Fp2) (uWords width : ℕ) (hl : uWords ≤ u.length) (i : Fin width) :
    ((u.take uWords ++ List.replicate (width - uWords) Fp2.zero).getD i.val Fp2.zero).toK shdP_U =
      ZK60.B6b.uWord (zkdxRead (n := uWords) (u.take uWords)) i.val := by
  have htl : (u.take uWords).length = uWords := by rw [List.length_take]; omega
  unfold ZK60.B6b.uWord zkdxRead
  by_cases h : i.val < uWords
  · rw [dif_pos h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [htl]; exact h)]
  · rw [dif_neg h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [htl]; omega),
      List.getElem?_replicate]
    split <;> exact toK_zero shdP_U

/-! ## 3. The opened words of an original commitment -/

/-- The encoded lanes of a source passing the original `sourceRowsOkWith`, read at a domain
position, are EXACTLY the restorer words at the source's own readings. -/
theorem zkdxCol_words (s : Shp) (uWords : ℕ) (src : SourceRows)
    (hok : sourceRowsOkWith s uWords src = true) (hu : zkdxWantU s.role = true → uWords ≤ s.width)
    (pos : ℕ) (hpos : pos < s.domain) :
    (physicalRows s uWords src).map (fun r => vget (encodeCoeffRow s r.1 r.2) pos) =
      zkdxColWords s uWords (towerRowsMatrix s.rows s.width src.data) (towerRowsMatrix s.rows s.pads src.pads)
        (zkdxRead (n := uWords) (src.u.take uWords)) (zkdxRead (n := s.pads) (src.u.drop uWords))
        (TowerColumn.pointK (K := shdP_K) s.codeLog pos) := by
  have hw : wantMask s = zkdxWantU s.role := zkdxWantU_eq s
  have he : extRows s = zkdxExt s.role := zkdxExt_eq s
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨-, -, -, -, h5, h6, h7, h8, h9, h10⟩, -⟩, hc⟩, -⟩ := hok
  have hcan : ∀ x ∈ src.data ++ src.pads ++ src.u, x.Canon := fun x hx => (canon_iff x).mp (hc x hx)
  have hdc : ∀ x ∈ src.data, x.Canon := fun x hx => hcan x (by simp [hx])
  have hpc : ∀ x ∈ src.pads, x.Canon := fun x hx => hcan x (by simp [hx])
  have huc : ∀ x ∈ src.u, x.Canon := fun x hx => hcan x (by simp [hx])
  have hdom : s.width + s.pads ≤ s.domain := by omega
  have hdata : ((List.range s.rows).flatMap fun r =>
      lanes (extRows s) (rowSlice src.data s.width r) (rowSlice src.pads s.pads r)).map
        (fun r => vget (encodeCoeffRow s r.1 r.2) pos) =
      (List.finRange s.rows).flatMap (fun r => zkdxLane (zkdxExt s.role)
        (ZK60.B6b.rungEval (towerRowsMatrix s.rows s.width src.data r)
          (towerRowsMatrix s.rows s.pads src.pads r) (TowerColumn.pointK (K := shdP_K) s.codeLog pos))) := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
    congr 1
    funext r
    rw [he]
    exact zkdxCol_lane s _ _ (TowerColumn.rowOf_canon _ hdc _ _) (TowerColumn.rowOf_canon _ hpc _ _)
      (TowerColumn.rowOf_length _ _ _ _ h8 r.isLt) (TowerColumn.rowOf_length _ _ _ _ h9 r.isLt) h5 hdom h6
      pos hpos _ (zkdxCol_codeK s pos _ _ _ _ (zkdxCol_row src.data s.rows s.width r)
        (zkdxCol_row src.pads s.rows s.pads r)) _
  unfold physicalRows zkdxColWords
  dsimp only
  rw [hw]
  cases hwU : zkdxWantU s.role
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact hdata
  · simp only [↓reduceIte, List.map_append]
    rw [hdata]
    congr 1
    have hul : src.u.length = uWords + s.pads := by rw [h10, hw, hwU]; rfl
    have huw := hu hwU
    refine zkdxCol_lane s _ _ ?_ (fun x hx => huc x (List.mem_of_mem_drop hx)) ?_
      (by rw [List.length_drop, hul]; omega) h5 hdom h6 pos hpos _
      (zkdxCol_codeK s pos _ _ _ _ (zkdxCol_uMsg src.u uWords s.width (by omega)) (fun _ => rfl)) true
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact huc x (List.mem_of_mem_take h)
      · rw [(List.mem_replicate.mp h).2]
        exact canon_zero
    · rw [List.length_append, List.length_take, List.length_replicate, hul]
      omega

/-! ## 4. The generic original commit-opening theorem -/

section Open

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Exact emitted metadata of ANY original fixed-answer tower commitment: the original shape, the
root and stored levels of the public tree `levelsOfV v (jTreeDepth tid) base`, the original salts. -/
theorem zkdxCol_meta {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId)
    (s : Shp) (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig) (H : QB L → Dig) (v : ℕ → Dig)
    (base : ℕ) :
    ((commitTowerTreeFixedProg L hL cs tid s uWords src salts).res H v base).shape = s ∧
      ((commitTowerTreeFixedProg L hL cs tid s uWords src salts).res H v base).root =
        (levelsOfV v (jTreeDepth tid) base).getRoot ∧
      ((commitTowerTreeFixedProg L hL cs tid s uWords src salts).res H v base).tree =
        merkleLevelsToArrays (levelsOfV v (jTreeDepth tid) base) ∧
      ((commitTowerTreeFixedProg L hL cs tid s uWords src salts).res H v base).salts = salts := by
  rw [B1PackRes.commitTowerTreeFixedProg_res]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Generic original commit opening.** ANY original `commitTowerTreeFixedProg` at depth
`s.codeLog = jTreeDepth tid`, whose source passes the original `sourceRowsOkWith s uWords` (with
`uWords ≤ s.width` for roles with U), opens at EVERY domain position to the restorer at the
source's own readings, the original salts and the stored path of the public tree. -/
theorem zkdxCol_open {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId)
    (s : Shp) (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig) (H : QB L → Dig) (v : ℕ → Dig)
    (base : ℕ) (hd : s.codeLog = jTreeDepth tid) (hok : sourceRowsOkWith s uWords src = true)
    (hu : zkdxWantU s.role = true → uWords ≤ s.width) (position : ℕ) (hp : position < s.domain) :
    ProverCommit.opening ((commitTowerTreeFixedProg L hL cs tid s uWords src salts).res H v base) position =
      some (zkdxCol s uWords (merkleLevelsToArrays (levelsOfV v (jTreeDepth tid) base)) salts position
        (towerRowsMatrix s.rows s.width src.data) (towerRowsMatrix s.rows s.pads src.pads)
        (zkdxRead (n := uWords) (src.u.take uWords)) (zkdxRead (n := s.pads) (src.u.drop uWords))) := by
  rw [B1PackRes.commitTowerTreeFixedProg_res, ← hd]
  obtain ⟨path, -, hop⟩ := B1PackRes.proverCommit_opening_levelsOfV s (levelsOfV v s.codeLog base).getRoot
    ((physicalRows s uWords src).map fun r => encodeCoeffRow s r.1 r.2) salts v base position hp
  have hpath := (SolB1DTowerBase.towerBase_open_fields _ position _ hop).2
  dsimp only at hpath
  rw [hop, hpath]
  unfold zkdxCol
  congr 2
  rw [List.map_map]
  exact zkdxCol_words s uWords src hok hu position hp

end Open

/-! ## 5. Ordered position lists -/

/-- The original single-oracle opening loop keeps every ordered position, duplicates included. -/
theorem zkdxCols_openAt (data : Committed) (f : ℕ → Col) :
    ∀ pos : List ℕ, (∀ p ∈ pos, ProverCommit.opening data.oracle p = some (f p)) →
      openAt data pos = some (pos.map fun p => ⟨p, f p⟩)
  | [], _ => rfl
  | p :: ps, h => by
    have hr := zkdxCols_openAt data f ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold openAt at hr ⊢
    rw [List.mapM_cons, h p List.mem_cons_self, hr]
    rfl

/-- The original paired (A, H) opening loop keeps every ordered position, duplicates included. -/
theorem zkdxCols_pairOpen {α : Type} (mk : ℕ → Col → Col → α) (oa oh : OracleData) (fa fh : ℕ → Col) :
    ∀ pos : List ℕ, (∀ p ∈ pos, ProverCommit.opening oa p = some (fa p)) →
      (∀ p ∈ pos, ProverCommit.opening oh p = some (fh p)) →
      (pos.mapM fun p => do
        let ac ← ProverCommit.opening oa p
        let hc ← ProverCommit.opening oh p
        some (mk p ac hc)) = some (pos.map fun p => mk p (fa p) (fh p))
  | [], _, _ => rfl
  | p :: ps, ha, hh => by
    have hr := zkdxCols_pairOpen mk oa oh fa fh ps (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (fun q hq => hh q (List.mem_cons_of_mem _ hq))
    rw [List.mapM_cons, ha p List.mem_cons_self, hh p List.mem_cons_self, hr]
    rfl

/-- A `List.ofFn` position list, mapped to its opened columns, is the `List.ofFn` wrapper. -/
theorem zkdxCols_ofFn {q : ℕ} (s : Shp) (uWords : ℕ) (tree : List (Array Dig)) (salts : ℕ → Dig)
    (pos : Fin q → ℕ) (D : Fin s.rows → Fin s.width → shdP_K) (P : Fin s.rows → Fin s.pads → shdP_K)
    (U : Fin uWords → shdP_K) (UP : Fin s.pads → shdP_K) :
    (List.ofFn pos).map (fun p => (⟨p, zkdxCol s uWords tree salts p D P U UP⟩ : Opened)) =
      zkdxCols s uWords tree salts pos D P U UP := by
  unfold zkdxCols
  rw [List.map_ofFn]
  rfl

/-! ## Non-vacuity -/

/-- A concrete one-row A-role shape (two message words, one pad, domain 8). -/
def zkdxNVShp : Shp := ⟨.a, 1, 2, 1, 1, 3⟩

/-- A concrete base-field source on it. -/
def zkdxNVRows : SourceRows :=
  ⟨[Fp2.fromBase (Fp.new 3), Fp2.fromBase (Fp.new 5)], [Fp2.fromBase (Fp.new 7)], []⟩

theorem zkdxNV_ok : sourceRowsOkWith zkdxNVShp zkdxNVShp.maskWords zkdxNVRows = true := by
  decide +kernel

/-- Fixture: the original commitment's encoded lanes at position 3 of a REAL passing source equal
the restorer words at that source's readings (premise: the original source check). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := SourceRows
  premises src := sourceRowsOkWith zkdxNVShp zkdxNVShp.maskWords src = true
  honestAccepts src := (physicalRows zkdxNVShp zkdxNVShp.maskWords src).map (TowerColumn.encAt zkdxNVShp 3) =
    zkdxColWords zkdxNVShp zkdxNVShp.maskWords (towerRowsMatrix 1 2 src.data) (towerRowsMatrix 1 1 src.pads)
      (zkdxRead (n := zkdxNVShp.maskWords) (src.u.take zkdxNVShp.maskWords))
      (zkdxRead (n := 1) (src.u.drop zkdxNVShp.maskWords)) (TowerColumn.pointK (K := shdP_K) 3 3)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zkdxNVRows, zkdxNV_ok,
    zkdxCol_words zkdxNVShp zkdxNVShp.maskWords zkdxNVRows zkdxNV_ok (fun h => absurd h (by decide)) 3
      (by decide)⟩

/-- Failure control: a source missing its pad row fails the original check, and position 8 is
outside the fixture's domain, so neither premise of the generic theorem holds there. -/
theorem nonVacuity_discriminates :
    sourceRowsOkWith zkdxNVShp zkdxNVShp.maskWords { zkdxNVRows with pads := [] } = false ∧
      ¬ (8 < zkdxNVShp.domain) := by
  constructor
  · decide +kernel
  · decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol1
