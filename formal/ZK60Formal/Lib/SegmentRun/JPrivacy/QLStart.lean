/-
The shared query-log model of the honest prover, part 3: the statement's input root and the run's start transcript.

The deployed v2 prover `DeployedV2.jDeployedShieldProtocolS` first commits the token input (`honestRootS`: the D109
single-query salted leaves under the unchanged node encoding), forms the statement `⟨hdr, rIn, verdict⟩`, and keys the
run transcript with it (`clsStart`: the fresh keyed transcript and the eight header absorbs, `clsHdrOf`). Here:

* `treeRoot_congr`: two Merkle encodings whose node hashes agree have the same honest root (the bounded encoding
  `merkleEncB` under `G` and the hash-input encoding `merkleEnc` under `liftH G`).
* `planeLeafOC`, **`planeRootOC`**: the salted plane root by queries, the tree committed once
  (`QLTree.treeLevelsOC`); `planeRootOC_run` (its value is `honestRootS`), `planeRootOC_bounded` (`2 · 2^depth`).
* **`clsStartOC`**: the start transcript by queries (`Replay.jcNewOC`, then `JRunHdr.jOpsOC` over the eight header
  absorbs); `clsStartOC_run` (its value is `clsStart` under `liftH`), `clsStartOC_bounded` (`9`).
* **`jStartOC`**: the prover's prefix at S, the statement and the start transcript J8 calls `dT0S`
  (`jStartOC_run`, `jStartOC_bounded`). Its log is the input commitment's queries, then the start query, then the eight
  header absorbs (`jStartOC_queries`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the start transcript at `L = 2^20` with the empty domain runs to
`clsStart`, is bounded by `9`, and asks its start query (NOT bounded by `0`, `ncStart_not_bounded0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLStart

open ZK60 ZK60.Exec ZK60.Sound
open ZK60.ProtocolClassify (ClsStmt ClsHdrW clsStart clsHdrOf clsHdrOps shdP_cin shdP_hr)
open ZK60.J.Run (jOpsOC jOpsOC_run jOpsOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (honestRootS planeLeavesS le64_of_le20S shdP_hrS JDeployedConfigS)

/-! ## 1. Encodings with the same node hashes -/

/-- **Two encodings with the same node hashes have the same honest root.** -/
theorem treeRoot_congr {Q1 Q2 S1 S2 C1 C2 : Type} (M1 : MerkleEnc Q1 Dig S1 C1) (M2 : MerkleEnc Q2 Dig S2 C2)
    (H1 : Q1 → Dig) (H2 : Q2 → Dig) (h : ∀ a b, H1 (M1.nodeQ a b) = H2 (M2.nodeQ a b)) :
    ∀ (n : ℕ) (v : ℕ → Dig), Complete.treeRoot M1 H1 n v = Complete.treeRoot M2 H2 n v
  | 0, _ => rfl
  | n + 1, v => by
    simp only [Complete.treeRoot, h]
    exact treeRoot_congr M1 M2 H1 H2 h n _

/-! ## 2. The salted plane root -/

section Plane

variable {V' St' Salt : Type} (C : PlaneCommit V' St' Salt) (L : ℕ) (h64 : 64 ≤ L) (hrS : 32 + 8 * C.R ≤ L)

/-- Leaf `i` of the salted plane: its one leaf query for a column, the zero digest past the `N` columns. -/
noncomputable def planeLeafOC (v : V') (r : Salt) (i : ℕ) : OC (QB L) Dig Dig :=
  if hi : i < C.N then
    .ask ((saltedMerkleEncB C.tag L C.R h64 hrS).leafQ (C.salt r ⟨i, hi⟩) (C.column v r ⟨i, hi⟩)) .ret
  else .ret zeroDig

theorem planeLeafOC_run (G : QB L → Dig) (v : V') (r : Salt) (i : ℕ) :
    (planeLeafOC C L h64 hrS v r i).run G = planeLeavesS C L h64 hrS G v r i := by
  unfold planeLeafOC planeLeavesS
  split_ifs <;> rfl

theorem planeLeafOC_bounded (v : V') (r : Salt) (i : ℕ) : (planeLeafOC C L h64 hrS v r i).Bounded 1 := by
  unfold planeLeafOC
  split_ifs
  · exact fun _ => trivial
  · trivial

/-- **The salted plane root by queries**: every leaf once, then the stored levels, then the root read from them.
Irreducible: its unfolding evaluates `2^depth` leaves, so it is opened only through its equation (`unfold`). -/
@[irreducible] noncomputable def planeRootOC (v : V') (r : Salt) : OC (QB L) Dig Dig :=
  (ocMap (planeLeafOC C L h64 hrS v r) (List.range (2 ^ C.depth))).bind fun ls =>
    (treeLevelsOC (L := L) (merkleEnc C.tag).nodeQ zeroDig C.depth ls.toArray).bind fun lv =>
      .ret ((readRoot lv).getD zeroDig)

theorem planeRootOC_run (hr : 8 * C.R ≤ L) (G : QB L → Dig) (v : V') (r : Salt) :
    (planeRootOC C L h64 hrS v r).run G = honestRootS C L h64 hr hrS G v r := by
  simp only [planeRootOC, OC.run_bind, ocMap_run, treeLevelsOC_run, OC.run]
  have hfun : (fun i => (planeLeafOC C L h64 hrS v r i).run G) = planeLeavesS C L h64 hrS G v r :=
    funext fun i => planeLeafOC_run C L h64 hrS G v r i
  rw [hfun]
  have hroot := readRoot_treeLevels (merkleEnc C.tag) (liftH G) zeroDig C.depth
    ((List.range (2 ^ C.depth)).map (planeLeavesS C L h64 hrS G v r)).toArray (planeLeavesS C L h64 hrS G v r)
    (by simp) (fun i hi => by simp [List.getElem?_range hi])
  rw [hroot, Option.getD_some]
  unfold honestRootS
  exact treeRoot_congr (merkleEnc C.tag) (merkleEncB C.tag L C.R h64 hr) (liftH G) G
    (fun a b => liftH_eq G C.tag.node (a.toList ++ b.toList) (by rw [digPair_length]; exact h64)) C.depth _

theorem planeRootOC_bounded (v : V') (r : Salt) :
    (planeRootOC C L h64 hrS v r).Bounded (2 ^ C.depth + 2 ^ C.depth) := by
  unfold planeRootOC
  have h0 : (ocMap (planeLeafOC C L h64 hrS v r) (List.range (2 ^ C.depth))).Bounded (2 ^ C.depth) := by
    have := ocMap_bounded _ 1 (List.range (2 ^ C.depth)) (fun i _ => planeLeafOC_bounded C L h64 hrS v r i)
    rwa [List.length_range, Nat.mul_one] at this
  refine bounded_bind_dep h0 (ocMap_allRet_length _ _) fun ls hls => ?_
  · have h := OC.Bounded.bind (treeLevelsOC_bounded (L := L) (merkleEnc C.tag).nodeQ zeroDig C.depth ls.toArray)
      fun lv => ret_bounded (I := QB L) (O := Dig) ((readRoot lv).getD zeroDig) 0
    rw [List.size_toArray, hls, List.length_range] at h
    exact h.mono (by omega)

/-- The plane budget at a named depth `d` (for a concrete commitment, `d` is its depth literal). -/
theorem planeRootOC_bounded_at (v : V') (r : Salt) (d : ℕ) (hd : C.depth = d) :
    (planeRootOC C L h64 hrS v r).Bounded (2 ^ d + 2 ^ d) := by
  subst hd
  exact planeRootOC_bounded C L h64 hrS v r

end Plane

/-! ## 3. The start transcript -/

section Start

variable {L : ℕ}

/-- **The start transcript by queries**: the fresh keyed transcript, then the eight header absorbs. -/
def clsStartOC {Hdr : Type} (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) :
    OC (QB L) Dig Tr :=
  (jcNewOC domain key).bind fun t => jOpsOC t (clsHdrOf hw s)

theorem clsStartOC_run {Hdr : Type} (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (G : QB L → Dig) : (clsStartOC domain key hw s).run G = clsStart domain key hw (liftH G) s := by
  simp only [clsStartOC, OC.run_bind, jcNewOC_run, jOpsOC_run]
  rfl

theorem clsStartOC_bounded {Hdr : Type} (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) : (clsStartOC (L := L) domain key hw s).Bounded (1 + 8) :=
  OC.Bounded.bind (jcNewOC_bounded domain key) fun t => jOpsOC_bounded t _ 8 (le_of_eq rfl)

end Start

/-! ## 4. The prover's prefix at S -/

section Prefix

open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The statement S's prover forms at verdict `v`: the header, the salted input root, the verdict. -/
noncomputable def jStmtS (tok : shieldS0.Tok → ℕ) (v : ℕ) (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ClsStmt Hdr :=
  ⟨cfg.hdr, honestRootS (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hr cfg.P₀.stageTag hL20)
    (shdP_hrS cfg.P₀.stageTag hL20) G tok (jTeCoinsToEpx cs.1.1.1.1), v⟩

/-- **The prover's prefix at S**: the input commitment, then the start transcript at the statement. -/
noncomputable def jStartOC (tok : shieldS0.Tok → ℕ) (v : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    OC (QB Lq) Dig (ClsStmt Hdr × Tr) :=
  (planeRootOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20) tok
      (jTeCoinsToEpx cs.1.1.1.1)).bind fun rIn =>
    (clsStartOC cfg.domain cfg.key cfg.hw (⟨cfg.hdr, rIn, v⟩ : ClsStmt Hdr)).bind fun t =>
      .ret ((⟨cfg.hdr, rIn, v⟩ : ClsStmt Hdr), t)

theorem jStartOC_run (tok : shieldS0.Tok → ℕ) (v : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig) :
    (jStartOC Lq hL20 cfg tok v cs).run G =
      (jStmtS Lq hL20 cfg tok v G cs, clsStart cfg.domain cfg.key cfg.hw (liftH G) (jStmtS Lq hL20 cfg tok v G cs)) := by
  simp only [jStartOC, OC.run_bind, clsStartOC_run, OC.run]
  rw [planeRootOC_run _ Lq _ _ (shdP_hr cfg.P₀.stageTag hL20)]
  rfl

/-- The input plane has depth `11` (`N = 2^11` columns, `BindingEP`). -/
theorem shdP_cin_depth (tag : MTag) : (shdP_cin Hdr tag).depth = 11 := rfl

/-- **The prefix's budget**: the plane's `2^11` leaves and at most `2^11` node queries, the start query and the eight
header absorbs. -/
theorem jStartOC_bounded (tok : shieldS0.Tok → ℕ) (v : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (jStartOC Lq hL20 cfg tok v cs).Bounded ((2 ^ 11 + 2 ^ 11) + ((1 + 8) + 0)) := by
  unfold jStartOC
  exact OC.Bounded.bind (t := 2 ^ 11 + 2 ^ 11) (q := (1 + 8) + 0)
    (planeRootOC_bounded_at (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
      tok (jTeCoinsToEpx cs.1.1.1.1) 11 (shdP_cin_depth cfg.P₀.stageTag))
    fun rIn => OC.Bounded.bind (t := 1 + 8) (q := 0) (clsStartOC_bounded cfg.domain cfg.key cfg.hw
      (⟨cfg.hdr, rIn, v⟩ : ClsStmt Hdr)) fun t => ret_bounded (I := QB Lq) (O := Dig) ((⟨cfg.hdr, rIn, v⟩ : ClsStmt Hdr), t) 0

/-- **The prefix's log**: the input commitment's queries, then the start transcript's (the start query and the eight
header absorbs). -/
theorem jStartOC_queries (tok : shieldS0.Tok → ℕ) (v : ℕ) (cs : JFullSaltedCoins rJ tJ rB tB) (G : QB Lq → Dig) :
    OC.queries G (jStartOC Lq hL20 cfg tok v cs) =
      OC.queries G (planeRootOC (shdP_cin Hdr cfg.P₀.stageTag) Lq (le64_of_le20S hL20) (shdP_hrS cfg.P₀.stageTag hL20)
        tok (jTeCoinsToEpx cs.1.1.1.1)) ++
      OC.queries G (clsStartOC cfg.domain cfg.key cfg.hw (jStmtS Lq hL20 cfg tok v G cs)) := by
  rw [jStartOC, OC.queries_bind, OC.queries_bind, planeRootOC_run _ Lq _ _ (shdP_hr cfg.P₀.stageTag hL20)]
  rw [queries_ret, List.append_nil]
  rfl

end Prefix

/-! ## 5. Non-vacuity -/

section NonVac

/-- A header with empty variable words. -/
def ncHdrW : ClsHdrW := ⟨[], zeroDig, zeroDig, [], zeroDig, zeroDig, []⟩

/-- **Failure fixture**: the start transcript asks its start query (it is not query-free). -/
theorem ncStart_not_bounded0 :
    ¬ (clsStartOC (L := 2 ^ 20) [] none (fun _ : Unit => ncHdrW) ⟨(), zeroDig, 0⟩).Bounded 0 := by
  simp [clsStartOC, jcNewOC, startMsg, startTag, OC.bind, OC.Bounded]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := s = ⟨(), zeroDig, 0⟩
  honestAccepts s := (∀ G : QB (2 ^ 20) → Dig, (clsStartOC [] none (fun _ : Unit => ncHdrW) s).run G =
      clsStart [] none (fun _ : Unit => ncHdrW) (liftH G) s)
    ∧ (clsStartOC (L := 2 ^ 20) [] none (fun _ : Unit => ncHdrW) s).Bounded (1 + 8)
    ∧ ¬ (clsStartOC (L := 2 ^ 20) [] none (fun _ : Unit => ncHdrW) s).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, rfl, fun G => clsStartOC_run _ _ _ _ G, clsStartOC_bounded _ _ _ _, ncStart_not_bounded0⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLStart
