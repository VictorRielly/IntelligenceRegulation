/-
The shared query-log model of the honest prover, part 24: the input plane's stored levels (the token tree committed
ONCE).

The statement's prefix commits the salted input plane (`QLStart.planeRootOC`) and reads its root. IN-C opens the
same tree again as its token endpoint table (`tokenFromR`: the table `shdP_epTable`, whose columns and salts ARE the
plane's). Here the plane's levels are kept, so IN-C opens them without a second commitment:

* `planeTreeOC` (the plane's leaves and stored levels by queries) with **`planeRootOC_eq`**: `planeRootOC` is
  `planeTreeOC` followed by the root read, query for query (so the prefix's log is unchanged);
  `planeTreeOC_root` (its root is `honestRootS`), `planeTreeOC_bounded`;
* **`planeTree_tokTable`**: at the deployed input plane (`shdP_cin`), the stored levels ARE the token table's tree
  under the D109 leaf rule (`QLOpen.tableTreeOC lrV2OC` at depth `11` on `shdP_epTable`): the leaf queries coincide
  (one salted query on the same salt and column bytes), and the node queries are the same encoding. This discharges
  the IN-C stage's premise `hTok`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the first plane leaf asks its query (`ncLeaf_asks`), and a plane leaf
past the `2^11` columns answers the zero digest with no query (`ncLeaf_past`, the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStart
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpen
import ZK60Formal.HonestShieldCore

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTokTree

open ZK60 ZK60.Exec ZK60.Sound
open ZK60.HonestOpen (Table)
open ZK60.ProtocolClassify (shdP_cin shdP_hr EpxSalt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLStart (planeLeafOC planeLeafOC_bounded planeRootOC planeRootOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (honestRootS)

/-! ## 1. Bind associativity -/

theorem oc_bind_assoc {I O α β γ : Type} (A : OC I O α) (f : α → OC I O β) (g : β → OC I O γ) :
    (A.bind f).bind g = A.bind fun a => (f a).bind g := by
  induction A with
  | ret a => rfl
  | ask i k ih => simp only [OC.bind, ih]

/-! ## 2. The plane's stored levels -/

section Plane

variable {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L)

/-- **The salted plane's leaves and stored levels by queries** (`planeRootOC` before its root read). -/
noncomputable def planeTreeOC (v : V') (r : Salt) : OC (QB L) Dig (List (Array Dig)) :=
  (ocMap (planeLeafOC C L h64 hrS v r) (List.range (2 ^ C.depth))).bind fun ls =>
    treeLevelsOC (L := L) (merkleEnc C.tag).nodeQ zeroDig C.depth ls.toArray

/-- **`planeRootOC` is `planeTreeOC` then the root read**, query for query. -/
theorem planeRootOC_eq (v : V') (r : Salt) :
    planeRootOC C L h64 hrS v r = (planeTreeOC C L h64 hrS v r).bind fun lv => .ret ((readRoot lv).getD zeroDig) := by
  unfold planeRootOC planeTreeOC
  rw [oc_bind_assoc]

theorem planeTreeOC_root (hr : 8 * C.R ≤ L) (G : QB L → Dig) (v : V') (r : Salt) :
    (readRoot ((planeTreeOC C L h64 hrS v r).run G)).getD zeroDig = honestRootS C L h64 hr hrS G v r := by
  rw [← planeRootOC_run C L h64 hrS hr G v r, planeRootOC_eq, OC.run_bind]
  rfl

theorem planeTreeOC_bounded (v : V') (r : Salt) :
    (planeTreeOC C L h64 hrS v r).Bounded (2 ^ C.depth + 2 ^ C.depth) := by
  unfold planeTreeOC
  have h0 : (ocMap (planeLeafOC C L h64 hrS v r) (List.range (2 ^ C.depth))).Bounded (2 ^ C.depth) := by
    have := ocMap_bounded _ 1 (List.range (2 ^ C.depth)) (fun i _ => planeLeafOC_bounded C L h64 hrS v r i)
    rwa [List.length_range, Nat.mul_one] at this
  refine bounded_bind_dep h0 (ocMap_allRet_length _ _) fun ls hls => ?_
  have h := treeLevelsOC_bounded (L := L) (merkleEnc C.tag).nodeQ zeroDig C.depth ls.toArray
  rwa [List.size_toArray, hls, List.length_range] at h

end Plane

/-! ## 3. At the deployed input plane, the stored levels are the token table's tree -/

section Tok

open ZK60.HonestShield (shdP_epTable)

variable {Hdr : Type} (L : ℕ) (h64 : 64 ≤ L) (tag : MTag)
  (hrS : 32 + 8 * (shdP_cin Hdr tag).R ≤ L)

/-- **The plane's leaf `i` is the token table's leaf `i` under the D109 rule**, as a run. -/
theorem planeLeaf_tok (G : QB L → Dig) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) (i : ℕ) (hi : i < 2 ^ 11) :
    (planeLeafOC (shdP_cin Hdr tag) L h64 hrS x r i).run G
      = (colLeafOC (lrV2OC (L := L)) tag ((shdP_epTable (Hdr := Hdr) tag x r).cols i)
          ((shdP_epTable (Hdr := Hdr) tag x r).salts i)).run G := by
  rw [colLeafOC_run]
  unfold planeLeafOC
  rw [dite_eq_left (show i < (shdP_cin Hdr tag).N from hi)]
  have hl : ((r.salts ⟨i, hi⟩).toList ++ colBytes ((shdP_cin Hdr tag).column x r ⟨i, hi⟩).1).length ≤ L := by
    rw [ZK60.Exec.saltColBytes_length, ((shdP_cin Hdr tag).column x r ⟨i, hi⟩).2]
    exact hrS
  have hc : (shdP_epTable (Hdr := Hdr) tag x r).cols i = ((shdP_cin Hdr tag).column x r ⟨i, hi⟩).1 := by
    simp only [shdP_epTable, dite_eq_left hi]
  have hs : (shdP_epTable (Hdr := Hdr) tag x r).salts i = r.salts ⟨i, hi⟩ := by
    simp only [shdP_epTable, dite_eq_left hi]
  rw [hc, hs]
  show OC.run G _ = liftH G ⟨tag.leaf, (r.salts ⟨i, hi⟩).toList ++ colBytes ((shdP_cin Hdr tag).column x r ⟨i, hi⟩).1⟩
  rw [liftH_eq G tag.leaf _ hl]
  rfl

theorem shdP_cin_tag (tag : MTag) : (shdP_cin Hdr tag).tag = tag := rfl

/-- **At the deployed input plane, the stored levels ARE the token table's tree** under the D109 leaf rule (the
IN-C stage's premise `hTok`). -/
theorem planeTree_tokTable (G : QB L → Dig) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    (planeTreeOC (shdP_cin Hdr tag) L h64 hrS x r).run G
      = (tableTreeOC (lrV2OC (L := L)) tag 11 (shdP_epTable (Hdr := Hdr) tag x r)).run G := by
  unfold planeTreeOC tableTreeOC
  rw [QLStart.shdP_cin_depth, shdP_cin_tag, OC.run_bind, OC.run_bind, ocMap_run, ocMap_run]
  have hm : (List.range (2 ^ 11)).map (fun i => (planeLeafOC (shdP_cin Hdr tag) L h64 hrS x r i).run G)
      = (List.range (2 ^ 11)).map (fun j => (colLeafOC (lrV2OC (L := L)) tag ((shdP_epTable (Hdr := Hdr) tag x r).cols j)
          ((shdP_epTable (Hdr := Hdr) tag x r).salts j)).run G) :=
    List.map_congr_left fun i hi => planeLeaf_tok L h64 tag hrS G x r i (List.mem_range.mp hi)
  rw [hm]

end Tok

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: a plane leaf past the `2^11` columns answers the zero digest with no query. -/
theorem ncLeaf_past (tag : MTag) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    planeLeafOC (shdP_cin Unit tag) (2 ^ 20) (DeployedV2.le64_of_le20S (le_refl _))
      (DeployedV2.shdP_hrS tag (le_refl _)) x r (2 ^ 11) = .ret zeroDig := by
  unfold planeLeafOC
  exact dite_eq_right (show ¬ 2 ^ 11 < (shdP_cin Unit tag).N from Nat.lt_irrefl _)

/-- **Fixture**: the first plane leaf asks its query (not bounded by `0`). -/
theorem ncLeaf_asks (tag : MTag) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6) :
    ¬ (planeLeafOC (shdP_cin Unit tag) (2 ^ 20) (DeployedV2.le64_of_le20S (le_refl _))
      (DeployedV2.shdP_hrS tag (le_refl _)) x r 0).Bounded 0 := by
  unfold planeLeafOC
  rw [dite_eq_left (show 0 < (shdP_cin Unit tag).N from Nat.two_pow_pos 11)]
  exact fun h => h

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i := ∀ (tag : MTag) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6),
    ¬ (planeLeafOC (shdP_cin Unit tag) (2 ^ 20) (DeployedV2.le64_of_le20S (le_refl _))
      (DeployedV2.shdP_hrS tag (le_refl _)) x r i).Bounded 0
    ∧ planeLeafOC (shdP_cin Unit tag) (2 ^ 20) (DeployedV2.le64_of_le20S (le_refl _))
      (DeployedV2.shdP_hrS tag (le_refl _)) x r (i + 2 ^ 11) = .ret zeroDig

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun tag x r => ⟨ncLeaf_asks tag x r, ncLeaf_past tag x r⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTokTree
