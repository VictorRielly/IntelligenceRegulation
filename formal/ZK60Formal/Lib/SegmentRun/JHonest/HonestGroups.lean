/-
The installed endpoint openers' outputs are retained groups (`InEncodeTotal.GroupRetained`).

Route (b), the opener half of the writer-success facts: what `OpeningBackends.pcsFrom` (the honest table opener
`HonestOpen.bOpen` behind its root guard) and `OpeningBackends.maskFrom` (the honest `M` opener `HonestOpen.bMask`)
emit is a consistent tree's native columns (`HonestTreeBridge.honestTree`) at the opener's count of in-range
positions. With `InEncodeTotal.encodeInstalledJIn_total` this leaves, for the IN-C writer, only its own shape check.

1. `bOpen_columns`, `bMask_columns`: the honest openers' columns are `honestCol` at the sampled positions
   (`HonestOpen.pcsProve_eq`, `HonestOpen.maskProve_eq`: `checks` / `256` positions below `2^depth` / `4096`).
2. `groupRetained_pcsFrom`, `groupRetained_maskFrom`: a successful opener call is a `GroupRetained` group of any stage
   geometry whose group `i` has the opener's count, row count and depth and a native bound below `2^32`. Premises:
   DATA on the witness table (columns canonical and of the group's row count; for `M` this holds for every table,
   `mCol_canon`, `mCol_length`) and public geometry equalities.
3. Non-vacuity: a one-column-deep honest table opened by `pcsFrom` at its own root is a retained group of a one-group
   geometry; failure fixture: `pcsFrom` at a wrong root refuses (`OpenerLaws.pcsFrom_wrongRoot`'s fixture style).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeTotal
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.HonestGroups

open ZK60.Exec ZK60.Exec.StageV
open ZK60.HonestOpen (Table MTable mTab mCol bOpen bMask pathOf ofOCol ofOZ ofMO pcsProve maskProve)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge (honestTree honestCol)
open ZK60.Lib.SegmentRun.JHonest.InEncodeTotal (GroupRetained)
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

variable (H : HIn → Dig) (tag : MTag)

/-! ## 1. The honest openers' columns -/

/-- The honest table opening's columns are `honestCol` at `nQ` positions below `2^depth`. -/
theorem bOpen_columns (prm : PcsPrm) (depth : ℕ) (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ) (T : Table)
    (cs : List Block.ZClaim) (t : Tr) :
    ∃ idx : List ℕ, idx.length = prm.nQ ∧ (∀ x ∈ idx, x < 2 ^ depth) ∧
      (bOpen H tag prm depth T cs t).1.columns = idx.map (honestCol H tag depth T) := by
  obtain ⟨idx, t3, -, hl, hlt, hop⟩ := ZK60.HonestOpen.pcsProve_eq H tag prm depth hnn hnQ T (cs.map toZClaim) t
  refine ⟨idx, hl, fun x hx => hnn ▸ hlt x hx, ?_⟩
  show (ofOZ (pcsProve H tag prm depth T (cs.map toZClaim) t).1).columns = _
  rw [hop]
  simp only [ofOZ, List.map_map]
  rfl

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- The honest `M` opening's columns are `honestCol` of the mask table at `256` positions below `2^12`. -/
theorem bMask_columns (M : MTable) (S : ℕ) (fs : List Block.MaskFunctional) (t : Tr) :
    ∃ idx : List ℕ, idx.length = mQ ∧ (∀ x ∈ idx, x < 2 ^ 12) ∧
      (bMask H tag U hbij M S fs t).1.columns = idx.map (honestCol H tag 12 (mTab S (cosetPt (rootFp 12)) M)) := by
  obtain ⟨idx, t3, -, hl, hlt, hop⟩ := ZK60.HonestOpen.maskProve_eq H tag U hbij (rootFp 9) (rootFp 12)
    M S (fs.map toMF) t
  refine ⟨idx, hl, fun x hx => lt_of_lt_of_eq (hlt x hx) (by decide), ?_⟩
  rw [ZK60.HonestOpen.bMask_fst, hop]
  simp only [ofMO, List.map_map]
  rfl

/-- **A successful `maskFrom` is a retained group** of any geometry whose group `i` reads `256` columns of `2S + 4`
words at depth `12`, with a native bound below `2^32`. -/
theorem groupRetained_maskFrom (G : StageGeom) (i : ℕ) (d : InWire.Group) (lim : ℕ) (S : ℕ) (M : MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) (m : Block.MaskOpening)
    (hgi : InWire.groupAt G i = some d) (hb : InWire.groupBound d = .ok lim) (hb32 : lim < 2 ^ 32)
    (hcount : d.columns.count = mQ) (hrows : d.columns.rows = 2 * S + 4) (hdepth : d.columns.depth = 12)
    (h : OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m) :
    GroupRetained H tag G i m.columns := by
  obtain ⟨-, rfl⟩ := OpenerLaws.maskFrom_ok H tag U hbij S M root fs t m h
  obtain ⟨idx, hl, hlt, hcols⟩ := bMask_columns H tag U hbij M S fs t
  refine ⟨d, lim, honestTree H tag (mTab S (cosetPt (rootFp 12)) M) d.columns
      (fun j => ZK60.HonestOpen.mCol_canon S _ M j) (fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm),
    idx, hgi, hb, hb32, by rw [hl, hcount], ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestCol H tag 12 _) idx = List.map (honestCol H tag d.columns.depth _) idx
    rw [hdepth]

end Mask

/-- **A successful `pcsFrom` is a retained group** of any geometry whose group `i` reads the commit shape's count of
columns at its depth, with the table's columns canonical and of the group's row count, and a native bound below
`2^32`. -/
theorem groupRetained_pcsFrom (G : StageGeom) (i : ℕ) (d : InWire.Group) (lim : ℕ)
    (g : OpeningBackends.CommitShape) (T : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = d.columns.rows)
    (hgi : InWire.groupAt G i = some d) (hb : InWire.groupBound d = .ok lim) (hb32 : lim < 2 ^ 32)
    (hcount : d.columns.count = g.checks) (hdepth : d.columns.depth = g.depth)
    (h : OpeningBackends.pcsFrom H tag g T root cs t = .ok o) :
    GroupRetained H tag G i o.columns := by
  obtain ⟨hle, -, rfl⟩ := OpenerLaws.pcsFrom_ok H tag g T root cs t o h
  have hnn := OpenerLaws.shapePrm_nn g hle
  have hpos := (jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth lim hb).1
  have hQ : 0 < (OpenerLaws.shapePrm g).nQ := by
    show 0 < g.checks
    omega
  obtain ⟨idx, hl, hlt, hcols⟩ := bOpen_columns H tag (OpenerLaws.shapePrm g) g.depth hnn hQ T cs t
  refine ⟨d, lim, honestTree H tag T d.columns hcan hrows, idx, hgi, hb, hb32, ?_, ?_, ?_⟩
  · rw [hl, hcount]
    rfl
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestCol H tag g.depth T) idx = List.map (honestCol H tag d.columns.depth T) idx
    rw [hdepth]

/-! ## 2. Non-vacuity and failure fixture -/

private def fxDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fxH (q : HIn) : Dig :=
  fxDig ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 + (q.key.map (fun d => d.toList.headD 0)).getD 0)

/-- A two-leaf table with one canonical word per column. -/
private def fxTable : Table := ⟨[[Fp.new 1]], fun j => [Fp.new (UInt64.ofNat (j + 1))], fun j => fxDig (UInt8.ofNat j)⟩

/-- One column at depth `1`, rate `2` (`logN = 0`). -/
private def fxShape : OpeningBackends.CommitShape := ⟨0, 1, 1⟩

/-- A geometry whose `A` group (`i = 1`) reads one one-word column at depth `1`. -/
private def fxStage : StageGeom :=
  ⟨[], ⟨[], [], 0, 0, 0, 0, 0, ⟨1, 0, 2, 1⟩, 0, 1, 0, 1, 0⟩, false, [], 0, 0⟩

private theorem fxTable_canon : ∀ j, ∀ x ∈ fxTable.cols j, x.Canon := by
  intro j x hx
  simp only [fxTable, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

/-- Failure fixture: `pcsFrom` at a root that is not the table's refuses. -/
theorem fx_wrongRoot_refuses :
    OpeningBackends.pcsFrom fxH .legacy fxShape fxTable (fxDig 99) [] (Tr.new fxH []) =
      .error "endpoint table root or rate differs" := by
  decide +kernel

/-- Non-vacuity: the honest two-leaf table opened by `pcsFrom` at its own root is a retained `A` group. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises root := ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable = root ∧
    InWire.groupBound ⟨0, ⟨1, 1, 1⟩⟩ = .ok 80
  honestAccepts root := ∃ o, OpeningBackends.pcsFrom fxH .legacy fxShape fxTable root [] (Tr.new fxH []) = .ok o ∧
    GroupRetained fxH .legacy fxStage 1 o.columns

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hb : InWire.groupBound ⟨0, ⟨1, 1, 1⟩⟩ = .ok 80 := by decide
  refine ⟨ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable, ⟨rfl, hb⟩, ?_⟩
  have hok : OpeningBackends.pcsFrom fxH .legacy fxShape fxTable (ZK60.HonestOpen.rootOf fxH .legacy 1 fxTable) []
      (Tr.new fxH []) = .ok (bOpen fxH .legacy (OpenerLaws.shapePrm fxShape) 1 fxTable [] (Tr.new fxH [])).1 := by
    unfold OpeningBackends.pcsFrom
    rw [ite_eq_right (by simp [fxShape])]
    rfl
  exact ⟨_, hok, groupRetained_pcsFrom fxH .legacy fxStage 1 ⟨0, ⟨1, 1, 1⟩⟩ 80 fxShape fxTable _ [] _ _
    fxTable_canon (fun _ => rfl) rfl hb (by norm_num) rfl rfl hok⟩

end ZK60.Lib.SegmentRun.JHonest.HonestGroups
