/-
Profile J v2 (D109), the reduction lane, census port at the salted leaf, the first rung, part 1: **the authenticator
contract**, the four public facts of a column authenticator `au : TwRung.AuOC L` that the joint opening's first-rung
cover reads (`FirstJointJCov` reads them of `jcAuthOC` only).

* `OqF`, `oqV1`, `oqS`: the Merkle queries of one opened column under an encoding (v1's `merkleEncV`, S's salted
  `CenXSJ.encS`), empty when the column does not fit the encoding;
* **`AuContract au lr oq`**: (1) `run_eq`, the run of `au` is the leaf rule's `authenticateR lr`; (2) `bounded`, at
  most `2 + codeLog` queries; (3) `noSq`, no query of `au` has a squeeze message's length `47` (so a leaf query is never
  a squeeze); (4) `openQs_mem`, an accepted column's Merkle queries `oq` are in `au`'s log. Each field is a property
  of the authenticator alone; none is a conclusion of the cover.
* `auLeaf_run`, `auLeaf_bounded`, `auLeaf_noSq`: the first three facts for the authenticator of any leaf computation
  (`TwRung.auLeaf`), from the leaf's own run equation, budget and message lengths;
* **`auContract_S`**: the contract at S, `auLeaf lrV2OC.oc` (one salted leaf query), rule `lrV2`, queries `oqS`;
* **`auContract_v1`**: the contract at the v1 authenticator `jcAuthOC`, rule `lrV1`, queries `oqV1` (cross-check);
* `sqCount_au`: under the contract, `au`'s log has no chain squeeze (`FirstJointJCov.sqCount`).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): both contracts hold (concrete instances); failure control:
the authenticator that accepts everything without a query (`auTrue`) violates the contract (`fx_auTrue_not`: an
empty column at a two-lane shape is refused).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwRung
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenXSJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcHOC jcFoldPathOC jcFoldPathOC_run jcFoldPathOC_bounded jcAuthOC
  jcAuthOC_run jcAuthOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf lfV1 auLeaf_v1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 authenticateR verifyColumnR colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC lrV1OC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (sqCount sqCount_append sqCount_nil isSqQ_of_msg_len_ne
  jcFoldPathOC_climbQs_mem R_J Ks_J)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF)

/-! ## 1. The contract -/

section Contract

variable {L : ℕ}

/-- **The Merkle queries of one opened column** (tags, oracle, shape, position, column). -/
abbrev OqF (L : ℕ) := (Role → MTag) → (QB L → Dig) → Shp → ℕ → Col → List (QB L)

/-- v1's queries: the column digest, the leaf, the climb (`merkleEncV`), when the column's bytes fit. -/
def oqV1 (h64 : 64 ≤ L) : OqF L := fun tags G s pos c =>
  if hc : 8 * c.words.length ≤ L then
    (merkleEncV (tags s.role) L h64).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩
  else []

/-- S's queries: the salted leaf and the climb (`CenXSJ.encS`), when the shape fits and the column has its lanes. -/
def oqS (h64 : 64 ≤ L) : OqF L := fun tags G s pos c =>
  if h : 32 + 8 * s.lanes ≤ L ∧ c.words.length = s.lanes then
    (encS tags L h64 s.role s.lanes h.1).openQs G pos ⟨⟨c.words, h.2⟩, c.salt, c.path⟩
  else []

/-- **THE AUTHENTICATOR CONTRACT**: four public facts of a column authenticator `au` at leaf rule `lr` and Merkle
queries `oq`. -/
structure AuContract (au : AuOC L) (lr : LeafRule) (oq : OqF L) : Prop where
  /-- The run of `au` is the rule's column check. -/
  run_eq : ∀ (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col),
    (au tags s root pos c).run G = authenticateR lr (liftH G) tags s root pos c
  /-- At most `2 + codeLog` queries. -/
  bounded : ∀ (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col),
    (au tags s root pos c).Bounded (2 + s.codeLog)
  /-- No query of `au` has a squeeze message's length. -/
  noSq : ∀ (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col),
    ∀ e ∈ ((au tags s root pos c).runLog G).2, e.1.2.1.length ≠ 47
  /-- An accepted column's Merkle queries are in `au`'s log. -/
  openQs_mem : ∀ (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col),
    authenticateR lr (liftH G) tags s root pos c = true →
    ∀ v ∈ oq tags G s pos c, v ∈ ((au tags s root pos c).runLog G).2.map Prod.fst

end Contract

/-! ## 2. The authenticator of a leaf computation -/

section Leaf

variable {L : ℕ}

/-- Every query of the path fold is a node query (`64` bytes). -/
theorem jcFoldPathOC_msg64 (G : QB L → Dig) (tag : MTag) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      ∀ e ∈ ((jcFoldPathOC (L := L) tag cur idx path).runLog G).2, e.1.2.1.length = 64
  | [], _, _, e, he => by
    rw [jcFoldPathOC.eq_1] at he
    simp [OC.runLog] at he
  | sib :: rest, cur, idx, e, he => by
    rw [jcFoldPathOC.eq_2, OC.runLog_bind, List.mem_append] at he
    rcases he with he | he
    · unfold jcHOC at he
      split_ifs at he with h1 h2
      · simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp [digPair_length]
      · simp [OC.runLog] at he
      · simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp [digPair_length]
      · simp [OC.runLog] at he
    · exact jcFoldPathOC_msg64 G tag rest _ (idx >>> 1) e he

/-- **The run of a leaf rule's authenticator is the rule's column check.** -/
theorem auLeaf_run {lr : LeafRule} (lo : LeafOC lr L) (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig)
    (pos : ℕ) (c : Col) : (auLeaf lo.oc tags s root pos c).run G = authenticateR lr (liftH G) tags s root pos c := by
  unfold auLeaf authenticateR verifyColumnR verifyPath colLeafR
  rw [apply_ite (OC.run G), apply_ite (OC.run G)]
  simp only [OC.run_bind, lo.run_eq, jcFoldPathOC_run, OC.run]
  cases (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) <;>
    cases (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) <;> rfl

/-- **A leaf rule's authenticator asks at most `bd + codeLog`.** -/
theorem auLeaf_bounded {lr : LeafRule} (lo : LeafOC lr L) (hbd : lo.bd ≤ 2) (tags : Role → MTag) (s : Shp)
    (root : Dig) (pos : ℕ) (c : Col) : (auLeaf lo.oc tags s root pos c).Bounded (2 + s.codeLog) := by
  unfold auLeaf
  split_ifs with h1 h2
  · have hp : c.path.length = s.codeLog := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1
    refine OC.Bounded.mono (q := lo.bd + (c.path.length + 0)) ?_ (by omega)
    exact OC.Bounded.bind (lo.bounded _ _ _) fun lfd =>
      OC.Bounded.bind (jcFoldPathOC_bounded (L := L) (tags s.role) lfd pos c.path) fun _ => trivial
  · trivial
  · trivial

/-- **No query of a leaf rule's authenticator has length `47`**, when the leaf's own queries on a column's bytes
have none. -/
theorem auLeaf_noSq (lf : MTag → Dig → List UInt8 → OC (QB L) Dig Dig)
    (hlf : ∀ (G : QB L → Dig) (tag : MTag) (sa : Dig) (w : List Fp),
      ∀ e ∈ ((lf tag sa (colBytes w)).runLog G).2, e.1.2.1.length ≠ 47)
    (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    ∀ e ∈ ((auLeaf lf tags s root pos c).runLog G).2, e.1.2.1.length ≠ 47 := by
  intro e he
  unfold auLeaf at he
  split_ifs at he with h1 h2
  · rw [OC.runLog_bind, List.mem_append, OC.runLog_bind, List.mem_append] at he
    rcases he with he | he | he
    · exact hlf G _ _ _ e he
    · rw [jcFoldPathOC_msg64 G _ _ _ _ e he]; decide
    · simp [OC.runLog] at he
  · simp [OC.runLog] at he
  · simp [OC.runLog] at he

end Leaf

/-! ## 3. The contract at S (`auLeaf lrV2OC.oc`, rule `lrV2`) -/

section S

variable {L : ℕ}

/-- The salted encoding's climb queries are v1's (the node queries agree). -/
theorem climbQs_encS_eq (tag : MTag) (nw : ℕ) (h64 : 64 ≤ L) (hr : 32 + 8 * nw ≤ L) (G : QB L → Dig) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      (saltedMerkleEncB tag L nw h64 hr).climbQs G idx cur path = (merkleEncV tag L h64).climbQs G idx cur path
  | [], _, _ => rfl
  | sib :: rest, cur, idx => by
    have hst : (saltedMerkleEncB tag L nw h64 hr).stepQ idx cur sib = (merkleEncV tag L h64).stepQ idx cur sib := by
      unfold SaltedMerkleEnc.stepQ MerkleEnc.stepQ
      split_ifs <;> rfl
    rw [SaltedMerkleEnc.climbQs, MerkleEnc.climbQs, hst, climbQs_encS_eq tag nw h64 hr G rest]

/-- The salted leaf's query never has length `47`. -/
theorem lrV2OC_noSq (G : QB L → Dig) (tag : MTag) (sa : Dig) (w : List Fp) :
    ∀ e ∈ (((lrV2OC (L := L)).oc tag sa (colBytes w)).runLog G).2, e.1.2.1.length ≠ 47 := by
  intro e he
  change e ∈ ((liftHashOC (L := L)
    ⟨tag.leaf, sa.toList ++ colBytes w⟩).runLog G).2 at he
  unfold liftHashOC at he
  split_ifs at he with h
  · simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp only [HIn.msg, List.length_append, List.Vector.toList_length, colBytes_length]
    omega
  · simp [OC.runLog] at he

/-- **The contract at S**: the salted leaf's authenticator, rule `lrV2`, the salted encoding's queries. -/
theorem auContract_S (h64 : 64 ≤ L) : AuContract (auLeaf (lrV2OC (L := L)).oc) lrV2 (oqS h64) where
  run_eq := auLeaf_run lrV2OC
  bounded := auLeaf_bounded lrV2OC (Nat.le_succ 1)
  noSq := auLeaf_noSq _ lrV2OC_noSq
  openQs_mem := by
    intro G tags s root pos c hauth v hv
    unfold oqS at hv
    split_ifs at hv with hfit
    swap
    · simp at hv
    have h1 : (decide (pos < s.domain) && decide (c.words.length = s.lanes) &&
        decide (c.path.length = s.codeLog) && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true := by
      unfold authenticateR at hauth
      simp only [Bool.and_eq_true] at hauth ⊢
      exact hauth.1
    have h2 : (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) = true := by
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1.2, h1.1.1.2⟩
    have hlf_fit : (⟨(tags s.role).leaf, c.salt.toList ++ colBytes c.words⟩ : HIn).msg.length ≤ L := by
      simp only [HIn.msg, List.length_append, List.Vector.toList_length, colBytes_length, hfit.2]
      exact hfit.1
    unfold auLeaf
    simp only [h1, h2, ↓reduceIte, OC.runLog_bind, List.map_append, List.mem_append]
    change v ∈ (saltedMerkleEncB (tags s.role) L s.lanes h64 hfit.1).openQs G pos
      ⟨⟨c.words, hfit.2⟩, c.salt, c.path⟩ at hv
    unfold SaltedMerkleEnc.openQs at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · left
      change _ ∈ ((liftHashOC (L := L)
        ⟨(tags s.role).leaf, c.salt.toList ++ colBytes c.words⟩).runLog G).2.map Prod.fst
      unfold liftHashOC
      simp only [hlf_fit, ↓reduceDIte, OC.runLog, List.map_cons, List.mem_cons]
      left; rfl
    · right; left
      have hrun : ((lrV2OC (L := L)).oc (tags s.role) c.salt (colBytes c.words)).run G =
          (saltedMerkleEncB (tags s.role) L s.lanes h64 hfit.1).leafDigest G c.salt ⟨c.words, hfit.2⟩ := by
        change OC.run G (liftHashOC (L := L) ⟨(tags s.role).leaf, c.salt.toList ++ colBytes c.words⟩) = _
        unfold liftHashOC SaltedMerkleEnc.leafDigest
        simp only [hlf_fit, ↓reduceDIte, OC.run]
        rfl
      rw [hrun]
      rw [climbQs_encS_eq] at hv
      exact jcFoldPathOC_climbQs_mem (tags s.role) G h64 c.path _ pos v hv

end S

/-! ## 4. The contract at v1 (`jcAuthOC`, rule `lrV1`): the cross-check -/

section V1

variable {L : ℕ}

/-- v1's leaf by queries is the v1 leaf rule's computation. -/
theorem lfV1_eq : (lrV1OC (L := L)).oc = lfV1 := rfl

/-- v1's leaf queries (the column digest, `8·n` bytes, and the leaf, `64`) never have length `47`. -/
theorem lfV1_noSq (G : QB L → Dig) (tag : MTag) (sa : Dig) (w : List Fp) :
    ∀ e ∈ ((lfV1 (L := L) tag sa (colBytes w)).runLog G).2, e.1.2.1.length ≠ 47 := by
  intro e he
  unfold lfV1 at he
  rw [OC.runLog_bind, List.mem_append] at he
  rcases he with he | he
  · unfold jcHOC at he
    split_ifs at he with h
    · simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      simp only [HIn.msg, colBytes_length]
      omega
    · simp [OC.runLog] at he
  · have hleaf : ∀ cd : Dig, ∀ e ∈ ((jcHOC (L := L) ⟨tag.leaf, cd.toList ++ sa.toList⟩).runLog G).2,
        e.1.2.1.length ≠ 47 := by
      intro cd e he
      unfold jcHOC at he
      split_ifs at he with h
      · simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        simp [digPair_length]
      · simp [OC.runLog] at he
    exact hleaf _ e he

/-- `FirstJointJCov.jcAuthOC_openQs_mem` at any shape. -/
theorem jcAuthOC_openQs_memA (tags : Role → MTag) (G : QB L → Dig) (h64 : 64 ≤ L) (s : Shp)
    (root : Dig) (pos : ℕ) (col : Col) (hauth : authenticate (liftH G) tags s root pos col = true)
    (hc : 8 * col.words.length ≤ L)
    (v : QB L) (hv : v ∈ (merkleEncV (tags s.role) L h64).openQs G pos ⟨⟨col.words, hc⟩, col.salt, col.path⟩) :
    v ∈ ((jcAuthOC (L := L) tags s root pos col).runLog G).2.map Prod.fst := by
  have h1 : (decide (pos < s.domain) && decide (col.words.length = s.lanes) &&
      decide (col.path.length = s.codeLog) && col.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true := by
    unfold authenticate verifyColumn at hauth
    simp only [Bool.and_eq_true] at hauth ⊢
    exact hauth.1
  have h2 : (decide (col.path.length = s.codeLog) && decide (col.words.length = s.lanes)) = true := by
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1.2, h1.1.1.2⟩
  unfold jcAuthOC
  simp only [h1, h2, ↓reduceIte, OC.runLog_bind, List.map_append, List.mem_append]
  unfold MerkleEnc.openQs at hv
  simp only [List.mem_cons] at hv
  have hcol_fit : (⟨(tags s.role).col, colBytes col.words⟩ : HIn).msg.length ≤ L := by
    simp only [colBytes_length]; exact hc
  have hcd_run : OC.run G (jcHOC (L := L) ⟨(tags s.role).col, colBytes col.words⟩) =
      G ((merkleEncV (tags s.role) L h64).colQ ⟨col.words, hc⟩) := by
    unfold jcHOC; simp only [hcol_fit, ↓reduceDIte, OC.run]; rfl
  have hlf_fit : (⟨(tags s.role).leaf, (G ((merkleEncV (tags s.role) L h64).colQ ⟨col.words, hc⟩)).toList ++
      col.salt.toList⟩ : HIn).msg.length ≤ L := by
    simp only [digPair_length]; exact h64
  have hlf_run : OC.run G (jcHOC (L := L) ⟨(tags s.role).leaf,
      (G ((merkleEncV (tags s.role) L h64).colQ ⟨col.words, hc⟩)).toList ++ col.salt.toList⟩) =
      (merkleEncV (tags s.role) L h64).leafDigest G ⟨col.words, hc⟩ col.salt := by
    unfold jcHOC MerkleEnc.leafDigest; simp only [hlf_fit, ↓reduceDIte, OC.run]; rfl
  rcases hv with rfl | rfl | hv_climb
  · left
    unfold jcHOC; simp only [hcol_fit, ↓reduceDIte, OC.runLog, List.map_cons, List.mem_cons]
    left; rfl
  · right; left
    rw [hcd_run]
    unfold jcHOC; simp only [hlf_fit, ↓reduceDIte, OC.runLog, List.map_cons, List.mem_cons]
    left; rfl
  · right; right
    rw [hcd_run, hlf_run]
    exact Or.inl (jcFoldPathOC_climbQs_mem (tags s.role) G h64 col.path _ pos v hv_climb)

/-- **The contract at v1** (cross-check): `jcAuthOC`, rule `lrV1`, v1's queries. -/
theorem auContract_v1 (h64 : 64 ≤ L) : AuContract (jcAuthOC (L := L)) lrV1 (oqV1 h64) where
  run_eq G tags s root pos c := by
    rw [← auLeaf_v1, ← lfV1_eq]
    exact auLeaf_run lrV1OC G tags s root pos c
  bounded := jcAuthOC_bounded
  noSq := by
    rw [← auLeaf_v1]
    exact auLeaf_noSq _ lfV1_noSq
  openQs_mem := by
    intro G tags s root pos c hauth v hv
    unfold oqV1 at hv
    split_ifs at hv with hc
    · rw [ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq.authenticateR_eqV1] at hauth
      exact jcAuthOC_openQs_memA tags G h64 s root pos c hauth hc v hv
    · simp at hv

end V1

/-! ## 5. No chain squeeze in an authenticator's log -/

section Sq

variable {L : ℕ}

/-- **Under the contract, `au`'s log has no chain squeeze** (`FirstJointJCov.sqCount_jcAuthOC`'s twin). -/
theorem sqCount_au {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    sqCount C ((au tags s root pos c).runLog G).2 = 0 := by
  have h : ∀ P : List (QB L × Dig), (∀ e ∈ P, e.1.2.1.length ≠ 47) → sqCount C P = 0 := by
    intro P
    induction P with
    | nil => intro _; rfl
    | cons e P ih =>
      intro hP
      rw [show e :: P = [e] ++ P from rfl, sqCount_append, ih fun x hx => hP x (List.mem_cons_of_mem _ hx)]
      have he := isSqQ_of_msg_len_ne C e.1 hC (hP e List.mem_cons_self)
      simp [sqCount, he]
  exact h _ (ac.noSq G tags s root pos c)

end Sq

/-! ## Non-vacuity -/

section NonVac

/-- The authenticator that accepts every column without a query. -/
def auTrue {L : ℕ} : AuOC L := fun _ _ _ _ _ => .ret true

/-- A joint shape with no rows (two lanes). -/
def fxShp0 : Shp := ⟨.joint, 0, 0, 0, 0, 0⟩

/-- **Failure control**: `auTrue` violates the contract at S (an empty column at a two-lane shape is refused). -/
theorem fx_auTrue_not (h64 : 64 ≤ 64) : ¬ AuContract (auTrue (L := 64)) lrV2 (oqS h64) := by
  intro ac
  have h := ac.run_eq (fun _ => zeroDig) (fun _ => MTag.legacy) fxShp0 zeroDig 0 ⟨[], zeroDig, []⟩
  simp [auTrue, OC.run, authenticateR, fxShp0, Shp.lanes] at h

/-- The component's non-vacuity: the contract holds at S and at v1 (`L = 64`); failure control `fx_auTrue_not`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (64 : ℕ) ≤ 64
  honestAccepts _ := AuContract (auLeaf (lrV2OC (L := 64)).oc) lrV2 (oqS le_rfl)
    ∧ AuContract (jcAuthOC (L := 64)) lrV1 (oqV1 le_rfl)
    ∧ ¬ AuContract (auTrue (L := 64)) lrV2 (oqS le_rfl)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), le_rfl, auContract_S le_rfl, auContract_v1 le_rfl, fx_auTrue_not le_rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ
