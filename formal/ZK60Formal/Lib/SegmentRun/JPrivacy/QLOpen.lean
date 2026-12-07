/-
The shared query-log model of the honest prover, part 5: the endpoint PCS opener with its table tree computed once.

`LeafRuleProver.pcsFromR lr` recomputes the table's root (`rootOfR`), compares it with the committed root, then opens
(`pcsProveR`): the row combinations (`zkRhosAux`), the vector absorbs, the column indices, and for every index the
column with its path (`pathOfR`, which recomputes sibling subtrees). Here the table's tree is computed ONCE per call
(`tableTreeOC`), the root check reads its root and every path is read from it:

* `tableTreeOC` (`tableTree_root`: the stored root is `rootOfR lr`; `tableTree_path`: the stored path of `j < 2^depth` is
  `pathOfR lr`; budget `2^depth · bd + 2^depth`);
* `rhosOC` (`zkRhosAux`), `absorbVecsOC` (`absorbVecs`), with `_run` and `_bounded`;
* `pcsProveOC lv` (`pcsProveR lr` when `lv` holds the honest paths and `nn = 2^depth`: the sampled indices are below
  `nn`, `pIdx_lt`); **`pcsFromOC`** (`pcsFromOC_run`: its value is `pcsFromR lr` under `liftH`, on every input;
  `pcsFromOC_bounded`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a shape whose depth is below its message log refuses with no query
(`ncPcsFrom_refused`), and the row-combination budget is not vacuous (`rhosBd 2 [] = 2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPrim
import ZK60Formal.Lib.SegmentRun.JHonest.TowerTotal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLOpen

open ZK60 ZK60.Exec
open ZK60.HonestOpen (Table pGroups pRhos pAll pVecs pProx pT2 pIdx combVec ofOZ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcChVecOC_run jcChVecOC_bounded jcAbOC jcAbOC_run
  jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcChIdxOC_run jcChIdxOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (leafAtR rootOfR pathOfR pcsProveR bOpenR pcsFromR)
open private treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. A table's tree, once -/

section Table

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The tree of a table: column `j`'s leaf for `j < 2^depth`, then the stored levels. -/
def tableTreeOC (tag : MTag) (depth : ℕ) (T : Table) : OC (QB L) Dig (List (Array Dig)) :=
  (ocMap (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (List.range (2 ^ depth))).bind fun ls =>
    treeLevelsOC (merkleEnc tag).nodeQ zeroDig depth ls.toArray

theorem tableTreeOC_run (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) :
    (tableTreeOC lo tag depth T).run G = treeLevels (fun a b => liftH G ((merkleEnc tag).nodeQ a b)) zeroDig depth
      ((List.range (2 ^ depth)).map (leafAtR lr (liftH G) tag T)).toArray := by
  simp only [tableTreeOC, OC.run_bind, ocMap_run, colLeafOC_run, treeLevelsOC_run]
  rfl

theorem tableTreeOC_bounded (tag : MTag) (depth : ℕ) (T : Table) :
    (tableTreeOC lo tag depth T).Bounded (2 ^ depth * lo.bd + 2 ^ depth) := by
  unfold tableTreeOC
  have h0 := ocMap_bounded (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) lo.bd (List.range (2 ^ depth))
    (fun j _ => colLeafOC_bounded lo tag _ _)
  rw [List.length_range] at h0
  exact bounded_bind_dep h0 (ocMap_allRet_length _ _) fun ls hls => by
    have h := treeLevelsOC_bounded (L := L) (merkleEnc tag).nodeQ zeroDig depth ls.toArray
    rwa [List.size_toArray, hls, List.length_range] at h

theorem tableLeaves_spec (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) :
    ((List.range (2 ^ depth)).map (leafAtR lr (liftH G) tag T)).toArray.size = 2 ^ depth ∧
      ∀ i < 2 ^ depth, ((List.range (2 ^ depth)).map (leafAtR lr (liftH G) tag T)).toArray[i]? =
        some (leafAtR lr (liftH G) tag T i) :=
  ⟨by simp, fun i hi => by simp [List.getElem?_range hi]⟩

/-- **The stored root is `rootOfR lr`.** -/
theorem tableTree_root (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) :
    readRoot ((tableTreeOC lo tag depth T).run G) = some (rootOfR lr (liftH G) tag depth T) := by
  rw [tableTreeOC_run]
  exact readRoot_treeLevels (merkleEnc tag) (liftH G) zeroDig depth _ _ (tableLeaves_spec G tag depth T).1
    (tableLeaves_spec G tag depth T).2

/-- **The stored path of `j < 2^depth` is `pathOfR lr`.** -/
theorem tableTree_path (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (j : ℕ) (hj : j < 2 ^ depth) :
    readPath zeroDig ((tableTreeOC lo tag depth T).run G) j = pathOfR lr (liftH G) tag depth T j := by
  rw [tableTreeOC_run]
  exact readPath_treeLevels (merkleEnc tag) (liftH G) zeroDig depth _ _ j (tableLeaves_spec G tag depth T).1
    (tableLeaves_spec G tag depth T).2 hj

end Table

/-! ## 2. The opener's transcript -/

section Transcript

variable {L : ℕ}

/-- `zkRhosAux` by queries: one challenge vector per group, then the proximity weights. -/
def rhosOC (rows : ℕ) : List (List Fp2 × List (List Fp2 × Fp2)) → Tr →
    OC (QB L) Dig (List (List Fp2) × List Fp2 × Tr)
  | [], t => (jcChVecOC t rows).bind fun r => .ret ([r.1], [], r.2)
  | g :: gs, t => (jcChVecOC t g.2.length).bind fun l =>
      (rhosOC rows gs l.2).bind fun rest =>
        .ret ((groupComb rows g.2 l.1).1 :: rest.1, (groupComb rows g.2 l.1).2 :: rest.2.1, rest.2.2)

theorem rhosOC_run (G : QB L → Dig) (rows : ℕ) : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr),
    (rhosOC rows gs t).run G = zkRhosAux (liftH G) rows gs t
  | [], t => by
    simp only [rhosOC, OC.run_bind, jcChVecOC_run, OC.run]
    rfl
  | g :: gs, t => by
    simp only [rhosOC, OC.run_bind, jcChVecOC_run, rhosOC_run G rows gs, OC.run]
    rfl

/-- The row combinations' budget: the proximity weights and one challenge per group member. -/
def rhosBd (rows : ℕ) (gs : List (List Fp2 × List (List Fp2 × Fp2))) : ℕ := rows + (gs.map fun g => g.2.length).sum

theorem rhosOC_bounded (rows : ℕ) : ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr),
    (rhosOC (L := L) rows gs t).Bounded (rhosBd rows gs)
  | [], t => (OC.Bounded.bind (jcChVecOC_bounded t rows) fun r =>
      ret_bounded (I := QB L) (O := Dig) (([r.1], [], r.2) : List (List Fp2) × List Fp2 × Tr) 0).mono
        (by simp [rhosBd])
  | g :: gs, t => (OC.Bounded.bind (jcChVecOC_bounded t g.2.length) fun l =>
      OC.Bounded.bind (rhosOC_bounded rows gs l.2) fun rest =>
        ret_bounded (I := QB L) (O := Dig) (((groupComb rows g.2 l.1).1 :: rest.1,
          (groupComb rows g.2 l.1).2 :: rest.2.1, rest.2.2) : List (List Fp2) × List Fp2 × Tr) 0).mono
        (by simp only [rhosBd, List.map_cons, List.sum_cons]; omega)

/-- `absorbVecs` by queries (one absorb per vector). -/
def absorbVecsOC (vs : List (List Fp2)) (t : Tr) : OC (QB L) Dig Tr :=
  ocFoldl (fun t v => jcAbOC t pcsVecLabel (v.flatMap Fp2.toBytes)) t vs

theorem absorbVecsOC_run (G : QB L → Dig) (vs : List (List Fp2)) (t : Tr) :
    (absorbVecsOC vs t).run G = absorbVecs (liftH G) vs t := by
  simp only [absorbVecsOC, ocFoldl_run, jcAbOC_run]
  rfl

theorem absorbVecsOC_bounded (vs : List (List Fp2)) (t : Tr) : (absorbVecsOC (L := L) vs t).Bounded (vs.length * 1) :=
  ocFoldl_bounded _ 1 (fun t v => jcAbOC_bounded t _ _) t vs

end Transcript

/-! ## 3. The opener -/

section Opener

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`pcsProveR lr` with the paths read from stored levels `lv`.** -/
def pcsProveOC (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List ZClaim) (t : Tr) :
    OC (QB L) Dig (OpeningZk × Tr) :=
  (rhosOC T.rows.length (pGroups prm T claims) t).bind fun rh =>
    (absorbVecsOC ((rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).take (pGroups prm T claims).length)
        rh.2.2).bind fun t1 =>
      (jcAbOC t1 pcsProxLabel (((rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).getD
          (pGroups prm T claims).length []).flatMap Fp2.toBytes)).bind fun t2 =>
        (jcChIdxOC t2 prm.nQ prm.nn).bind fun io =>
          .ret (⟨(rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).take (pGroups prm T claims).length,
            (rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).getD (pGroups prm T claims).length [],
            (io.getD ([], t2)).1.map fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j)⟩, (io.getD ([], t2)).2)

/-- The sampled indices are below `nn` when `nn = 2^depth`. -/
theorem pIdx_lt (H : HIn → Dig) (prm : PcsPrm) (T : Table) (claims : List ZClaim) (t : Tr) (depth : ℕ)
    (hnn : prm.nn = 2 ^ depth) : ∀ j ∈ (pIdx H prm T claims t).1, j < 2 ^ depth := by
  intro j hj
  unfold pIdx Tr.challengeIndices at hj
  rw [hnn] at hj
  split_ifs at hj
  · exact TowerTotal.idxLoop_lt H depth prm.nQ _ prm.nQ [] (fun i hi => by simp at hi) j hj
  · simp at hj

theorem pcsProveOC_run (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (lv : List (Array Dig))
    (hlv : ∀ j < 2 ^ depth, readPath zeroDig lv j = pathOfR lr (liftH G) tag depth T j)
    (prm : PcsPrm) (hnn : prm.nn = 2 ^ depth) (claims : List ZClaim) (t : Tr) :
    (pcsProveOC lv prm T claims t).run G = pcsProveR lr (liftH G) tag prm depth T claims t := by
  simp only [pcsProveOC, OC.run_bind, rhosOC_run, absorbVecsOC_run, jcAbOC_run, jcChIdxOC_run, OC.run]
  have hcols := pIdx_lt (liftH G) prm T claims t depth hnn
  unfold pcsProveR
  refine Prod.ext ?_ rfl
  show OpeningZk.mk _ _ _ = OpeningZk.mk _ _ _
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [hlv j (hcols j hj)]

theorem pcsProveOC_bounded (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List ZClaim) (t : Tr) :
    (pcsProveOC (L := L) lv prm T claims t).Bounded
      (rhosBd T.rows.length (pGroups prm T claims) + ((pGroups prm T claims).length * 1 + (1 + (prm.nQ + 0)))) := by
  unfold pcsProveOC
  refine OC.Bounded.bind (rhosOC_bounded _ _ t) fun rh => ?_
  refine OC.Bounded.mono (OC.Bounded.bind (absorbVecsOC_bounded _ _) fun t1 =>
    OC.Bounded.bind (jcAbOC_bounded t1 _ _) fun t2 =>
      OC.Bounded.bind (jcChIdxOC_bounded t2 prm.nQ prm.nn) fun io =>
        ret_bounded (I := QB L) (O := Dig) _ 0) ?_
  have : ((rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).take (pGroups prm T claims).length).length
      ≤ (pGroups prm T claims).length := List.length_take_le _ _
  omega

/-- **`pcsFromR lr` by queries**: the rate check, the table's tree once, the root check against it, the opening read
from it. -/
def pcsFromOC (tag : MTag) (g : CommitShape) (table : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr) :
    OC (QB L) Dig (Except String Block.OpeningZk) :=
  if g.depth < g.logN then .ret (.error "endpoint table root or rate differs")
  else (tableTreeOC lo tag g.depth table).bind fun lv =>
    if (readRoot lv).getD zeroDig ≠ root then .ret (.error "endpoint table root or rate differs")
    else (pcsProveOC lv ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ table (cs.map toZClaim) t).bind fun r =>
      .ret (.ok (ofOZ r.1))

theorem pcsFromOC_run (G : QB L → Dig) (tag : MTag) (g : CommitShape) (table : Table) (root : Dig)
    (cs : List Block.ZClaim) (t : Tr) :
    (pcsFromOC lo tag g table root cs t).run G = pcsFromR lr (liftH G) tag g table root cs t := by
  unfold pcsFromOC pcsFromR
  by_cases hd : g.depth < g.logN
  · rw [if_pos hd, if_pos (Or.inl hd)]
    rfl
  · rw [if_neg hd, OC.run_bind]
    have hr := tableTree_root lo G tag g.depth table
    rw [hr, Option.getD_some]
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

theorem pcsFromOC_bounded (tag : MTag) (g : CommitShape) (table : Table) (root : Dig) (cs : List Block.ZClaim)
    (t : Tr) (b : ℕ)
    (hb : ∀ lv, (pcsProveOC (L := L) lv ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ table
      (cs.map toZClaim) t).Bounded b) :
    (pcsFromOC lo tag g table root cs t).Bounded ((2 ^ g.depth * lo.bd + 2 ^ g.depth) + (b + 0)) := by
  unfold pcsFromOC
  split_ifs
  · trivial
  · refine OC.Bounded.bind (tableTreeOC_bounded lo tag g.depth table) fun lv => ?_
    split_ifs
    · trivial
    · exact OC.Bounded.bind (hb lv) fun r => ret_bounded (I := QB L) (O := Dig) _ 0

end Opener

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Refusal fixture**: a shape whose depth is below its message log refuses with no query. -/
theorem ncPcsFrom_refused {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (tag : MTag) (table : Table) (root : Dig)
    (cs : List Block.ZClaim) (t : Tr) :
    pcsFromOC lo tag ⟨1, 0, 1⟩ table root cs t = .ret (.error "endpoint table root or rate differs") := by
  unfold pcsFromOC
  simp

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Table × Dig
  premises p := p = (⟨[], fun _ => [], fun _ => zeroDig⟩, zeroDig)
  honestAccepts p := rhosBd 2 [] = 2 ∧ ∀ (cs : List Block.ZClaim) (t : Tr),
    pcsFromOC (lrV2OC (L := 64)) ⟨none, none, none⟩ ⟨1, 0, 1⟩ p.1 p.2 cs t =
      .ret (.error "endpoint table root or rate differs")

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨[], fun _ => [], fun _ => zeroDig⟩, zeroDig), rfl, rfl,
    fun cs t => ncPcsFrom_refused _ _ _ _ cs t⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLOpen
