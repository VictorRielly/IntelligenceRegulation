/-
The shared query-log model of the honest prover, part 13: the block and joint tower producers at any leaf rule.

At any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin under `liftH` on EVERY input and a budget fixed by
the shapes and the claim counts:

* `blockStartOC`, `jointStartOC` (the first rungs' prefix binds handed to `QLFold.proveMaskedFoldOC`);
* **`produceBlockTowerOC`** (`produceBlockTowerR lr`; budget `blockPB bd G C claims`);
* **`produceJointTowerOC`** (`produceJointTowerR lr`; budget `jointPB bd C claims`).

**The A and H trees are inputs** (`a h : Committed`, each carrying its stored tree levels), exactly as in the spine:
the producer reads its old-column openings from the stored trees (`ProverCommit.opening`, no query) and never
recommits A or H. The block stage model (next part) commits each block's A and H trees ONCE and hands the stored trees
to this producer; that is the condition the `qp` budget needs (record §11.2). The joint source tree is likewise an
input. The trees the producers do commit are their own W2 rung (`commitSourceOC`) and, inside the suffix, W3, W4 and
the base mask.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a block tower whose A tree's shape differs from the geometry is refused
with no query (`ncBlockTower_refuses`), and a joint tower with no claim site likewise (`ncJointTower_refuses`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTowerP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTowerB

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins initialWeights encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (commitSourceOC commitSourceOC_run commitSourceOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (proveMaskedFoldOC proveMaskedFoldOC_run proveMaskedFoldOC_bounded bind_congrO)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (afterSwitchOC afterSwitchOC_run afterSwitchOC_bounded proveSuffixOC
  proveSuffixOC_run proveSuffixOC_bounded suffixPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstBlockReplayOC firstBlockReplayOC_run firstBlockReplayOC_bounded
  firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJOC bindJOC_run bindJOC_bounded bindJB jfHeadOps jfHead_ops
  firstJointOC firstJointOC_run firstJointOC_bounded firstJB jointVerifyXOC jointVerifyXOC_run jointVerifyXOC_bounded
  jointVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstEncodeOC_run firstEncodeOC_bounded firstWB
  towerVerifyOC towerVerifyOC_run towerVerifyOC_bounded towerVB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 firstBlockR firstBlockReplayR firstJointR
  jointVerifyXR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitSourceR afterSwitchR proveSuffixR firstEncodeR firstDecodeR
  produceBlockTowerR produceJointTowerR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC jcAbOC_run jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0OC jcFirstT0OC_run jcFirstT0OC_bounded
  jcFirstStartOps jcFirstStart_ops)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. The first rungs' prefix binds -/

section Start

variable {L : ℕ}

/-- A pure `Option` step costs nothing. -/
theorem obind_ret_bounded {α β : Type} {x : Option α} {k : α → OC (QB L) Dig (Option β)} {b : ℕ}
    (hk : ∀ a, (k a).Bounded b) : (obind (.ret x) k).Bounded b := by
  unfold obind
  rcases x with _ | a
  · trivial
  · exact hk a

/-- The block first rung's prefix: `firstT0`, the six start absorbs, `ε` (refused unless canonical). -/
@[irreducible] def blockStartOC (kOpen : Dig) (G : FirstGeo) (anchor ar hr : Dig) (target : Fp2) (z : Bool)
    (sum : Fp2) : OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)) :=
  (jcFirstT0OC kOpen G anchor).bind fun t0 =>
  (jOpsOC t0 (jcFirstStartOps G ar hr target sum)).bind fun t1 =>
  obind (jcDrawFieldOC t1 z) fun r =>
    .ret (if canon r.1 = true then some (r.1, sum.add (r.1.mul target), r.2) else none)

theorem blockStartOC_run (G0 : QB L → Dig) (kOpen : Dig) (G : FirstGeo) (anchor ar hr : Dig) (target : Fp2)
    (z : Bool) (sum : Fp2) :
    (blockStartOC kOpen G anchor ar hr target z sum).run G0 = (do
      let t := firstStartT (liftH G0) G (firstT0 (liftH G0) kOpen G anchor) ar hr target sum
      let (eps, t) ← drawField (liftH G0) t z
      guard (canon eps = true)
      some (eps, sum.add (eps.mul target), t) : Option (Fp2 × Fp2 × Tr)) := by
  rw [blockStartOC, OC.run_bind, jcFirstT0OC_run, OC.run_bind, jOpsOC_run, ← jcFirstStart_ops, obind_run,
    jcDrawFieldOC_run]
  dsimp only
  exact bind_congrO _ fun r => by
    obtain ⟨eps, tr⟩ := r
    by_cases h : canon eps = true
    · rw [jcOG_pos _ h]
      simp only [OC.run, h, if_true]
    · rw [jcOG_neg _ h]
      simp only [OC.run, h, if_false, Bool.false_eq_true]

theorem blockStartOC_bounded (kOpen : Dig) (G : FirstGeo) (anchor ar hr : Dig) (target : Fp2) (z : Bool) (sum : Fp2) :
    (blockStartOC (L := L) kOpen G anchor ar hr target z sum).Bounded 13 := by
  unfold blockStartOC
  refine OC.Bounded.mono (q := 6 + (6 + (1 + 0))) ?_ (by omega)
  refine OC.Bounded.bind (jcFirstT0OC_bounded (L := L) kOpen G anchor) fun t0 => ?_
  refine OC.Bounded.bind (jOpsOC_bounded (L := L) t0 _ 6 (by simp [jcFirstStartOps])) fun t1 => ?_
  exact obind_bounded (jcDrawFieldOC_bounded (L := L) t1 z) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- The joint first rung's prefix: the two head absorbs, `ε`. -/
@[irreducible] def jointStartOC (child : Tr) (target sum : Fp2) : OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)) :=
  (jOpsOC child (jfHeadOps target sum)).bind fun t =>
  obind (jcDrawFieldOC t true) fun r => .ret (some (r.1, sum.add (r.1.mul target), r.2))

theorem jointStartOC_run (G0 : QB L → Dig) (child : Tr) (target sum : Fp2) :
    (jointStartOC child target sum).run G0 = (do
      let head := (child.absorbFp2 (liftH G0) (ascii "joint-classifier-fold-target") [target]).absorbFp2 (liftH G0)
        (ascii "joint-classifier-fold-mask-sum") [sum]
      let (eps, t) ← drawField (liftH G0) head true
      some (eps, sum.add (eps.mul target), t) : Option (Fp2 × Fp2 × Tr)) := by
  rw [jointStartOC, OC.run_bind, jOpsOC_run, jfHead_ops, obind_run, jcDrawFieldOC_run]
  dsimp only
  exact bind_congrO _ fun r => by
    obtain ⟨eps, tr⟩ := r
    rfl

theorem jointStartOC_bounded (child : Tr) (target sum : Fp2) : (jointStartOC (L := L) child target sum).Bounded 3 := by
  unfold jointStartOC
  exact (OC.Bounded.bind (jOpsOC_bounded (L := L) child _ 2 (by simp [jfHeadOps])) fun t =>
    obind_bounded (jcDrawFieldOC_bounded (L := L) t true) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0).mono
    (by omega)

end Start

/-! ## 2. The block tower producer -/

section Block

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The old columns at the drawn positions, read from the stored A and H trees (no query). -/
def blockCols (a h : Committed) (ps : List ℕ) : Option (List OldCol) :=
  ps.mapM fun position => do
    let ac ← ProverCommit.opening a.oracle position
    let hc ← ProverCommit.opening h.oracle position
    some (⟨position, ac, hc⟩ : OldCol)

/-- The block tower's bytes from the first rung's encoding and the suffix. -/
def blockBytes (b : List UInt8) (tail : LaterTail) : List UInt8 :=
  towerMagic ++ leBytes 4 b.length ++ b ++ encodeSuffix tail

/-- **`produceBlockTowerR lr` by queries** (A and H trees are inputs, not recommitted). -/
@[irreducible] def produceBlockTowerOC (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) : OC (QB L) Dig (Option (List UInt8 × Tr)) :=
  if (a.oracle.shape = G.a ∧ h.oracle.shape = G.h ∧ C.later.w2 = G.w2 ∧ claims.auditOk = true) then
  if (claims.a ≠ [] ∧ claims.h ≠ []) then
  obind (.ret (unionWitness G a.source h.source)) fun source =>
  obind (jcBindBlockOC C.kOpen outer a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)
    C.allowZero) fun r =>
  (jcContextOC C.kOpen C.later r.2.1).bind fun anchor =>
  obind (.ret (claimBatch G.k G.a.width C.allowZero [(0, claims.a), (G.a.rows, claims.h)] r.2.2)) fun tt =>
  obind (.ret (initialWeights (unionShape G) tt.2)) fun coeff =>
  obind (proveMaskedFoldOC (unionShape G) coeff source.data source.pads (source.u.take G.uWords)
    (blockStartOC C.kOpen G anchor a.oracle.root h.oracle.root tt.1 C.allowZero)) fun fs =>
  obind (.ret (ProverCommit.switchPack (unionShape G) G.w2 fs.2 source.u coins.firstSwitch)) fun w2data =>
  obind (commitSourceOC lo tags G.w2 w2data coins.firstSwitch.salts) fun w2 =>
  (jcAbOC fs.2.tr (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList).bind fun t =>
  obind (jcChIdxOC t G.a.checks G.a.domain) fun pr =>
  obind (.ret (blockCols a h pr.1)) fun cols =>
  obind (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero claims anchor r.2.2 a.oracle.root h.oracle.root
    ⟨w2.oracle.root, fs.1, cols⟩) fun b2 =>
  obind (proveSuffixOC lo tags C.nttLog C.later w2 b2 coins) fun sfx =>
  obind (firstEncodeOC lo tags G a.oracle.root h.oracle.root ⟨w2.oracle.root, fs.1, cols⟩) fun b =>
  if b.length < 2 ^ 32 then
    obind (towerVerifyOC lo tags G C claims outer a.oracle.root h.oracle.root (claims.a.map Prod.snd)
      (claims.h.map Prod.snd) (blockBytes b sfx.1)) fun endTr =>
    .ret (some (blockBytes b sfx.1, endTr))
  else .ret none
  else .ret none
  else .ret none

theorem produceBlockTowerOC_run (G0 : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
    (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) :
    (produceBlockTowerOC lo tags G C a h claims outer coins).run G0
      = produceBlockTowerR lr (liftH G0) tags G C a h claims outer coins := by
  unfold produceBlockTowerOC produceBlockTowerR
  dsimp only
  by_cases g1 : a.oracle.shape = G.a ∧ h.oracle.shape = G.h ∧ C.later.w2 = G.w2 ∧ claims.auditOk = true
  swap
  · rw [if_neg g1, jcOG_neg _ g1]
    rfl
  rw [if_pos g1, jcOG_pos _ g1]
  by_cases g2 : claims.a ≠ [] ∧ claims.h ≠ []
  swap
  · rw [if_neg g2, jcOG_neg _ g2]
    rfl
  rw [if_pos g2, jcOG_pos _ g2, obind_run]
  refine bind_congrO _ fun source => ?_
  rw [obind_run, jcBindBlockOC_run]
  refine bind_congrO _ fun r => ?_
  obtain ⟨trial, parent, ws⟩ := r
  dsimp only
  rw [OC.run_bind, jcContextOC_run, obind_run]
  refine bind_congrO _ fun tt => ?_
  obtain ⟨target, terms⟩ := tt
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun coeff => ?_
  rw [obind_run, proveMaskedFoldOC_run G0 _ _ _ _ _ _ _ (blockStartOC_run G0 C.kOpen G
    (context (liftH G0) C.kOpen C.later parent) a.oracle.root h.oracle.root target C.allowZero)]
  refine bind_congrO _ fun fs => ?_
  obtain ⟨fold, st⟩ := fs
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun w2data => ?_
  rw [obind_run, commitSourceOC_run]
  refine bind_congrO _ fun w2 => ?_
  rw [OC.run_bind, jcAbOC_run, obind_run, jcChIdxOC_run]
  refine bind_congrO _ fun pr => ?_
  obtain ⟨ps, t'⟩ := pr
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun cols => ?_
  rw [obind_run, firstBlockReplayOC_run]
  refine bind_congrO _ fun b2 => ?_
  rw [obind_run, proveSuffixOC_run]
  refine bind_congrO _ fun sfx => ?_
  obtain ⟨tail, tEnd⟩ := sfx
  dsimp only
  rw [obind_run, firstEncodeOC_run]
  refine bind_congrO _ fun b => ?_
  by_cases g3 : b.length < 2 ^ 32
  swap
  · rw [if_neg g3, jcOG_neg _ g3]
    rfl
  rw [if_pos g3, jcOG_pos _ g3, obind_run, towerVerifyOC_run]
  exact bind_congrO _ fun endTr => rfl

/-- **The block tower producer's budget**: the bind, the anchor, the fold (prefix and `4·rowVars`), the W2 commitment,
one absorb, the positions, the first-rung replay, the suffix, the encoder's frontier packs, the verifier re-run. -/
def blockPB (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (claims : BlockSrc) : ℕ :=
  (8 + (claims.a.length + claims.h.length)) + (4 + ((13 + 4 * (unionShape G).rowVars)
    + ((G.w2.domain * bd + G.w2.domain) + (1 + (G.a.checks + (firstRepB bd G + (suffixPB bd C.later
    + (firstWB bd G + (towerVB bd G C (claims.a.map Prod.snd) (claims.h.map Prod.snd) + 0)))))))))

theorem produceBlockTowerOC_bounded (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) :
    (produceBlockTowerOC lo tags G C a h claims outer coins).Bounded (blockPB lo.bd G C claims) := by
  unfold produceBlockTowerOC
  split_ifs with g1 g2
  · refine obind_ret_bounded fun source => ?_
    unfold blockPB
    refine obind_bounded (OC.Bounded.mono (jcBindBlockOC_bounded (L := L) _ _ _ _ _ _ _)
      (by simp)) fun r => ?_
    refine OC.Bounded.bind (jcContextOC_bounded (L := L) _ _ _) fun anchor => ?_
    refine obind_ret_bounded fun tt => ?_
    refine obind_ret_bounded fun coeff => ?_
    refine obind_bounded (proveMaskedFoldOC_bounded _ _ _ _ _ _ 13 fun x => blockStartOC_bounded _ _ _ _ _ _ _ x)
      fun fs => ?_
    refine obind_ret_bounded fun w2data => ?_
    refine obind_bounded (commitSourceOC_bounded lo _ _ _ _) fun w2 => ?_
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t => ?_
    refine obind_bounded (jcChIdxOC_bounded (L := L) t _ _) fun pr => ?_
    refine obind_ret_bounded fun cols => ?_
    refine obind_bounded (firstBlockReplayOC_bounded lo _ _ _ _ _ _ _ _ _ _ _) fun b2 => ?_
    refine obind_bounded (proveSuffixOC_bounded lo _ _ _ _ _ _) fun sfx => ?_
    refine obind_bounded (firstEncodeOC_bounded lo _ _ _ _ _) fun b => ?_
    split_ifs
    · exact obind_bounded (towerVerifyOC_bounded lo _ _ _ _ _ _ _ _ _ _) fun _ =>
        ret_bounded (I := QB L) (O := Dig) _ 0
    · trivial
  · trivial
  · trivial

end Block

/-! ## 3. The joint tower producer -/

section Joint

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`produceJointTowerR lr` by queries** (the joint source tree is an input, not recommitted). -/
@[irreducible] def produceJointTowerOC (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : TowerCoins) : OC (QB L) Dig (Option (List UInt8 × Tr)) :=
  if (source.oracle.shape = C.geo.src ∧ C.geo.src.role = .joint ∧ claims ≠ []) then
  obind (bindJOC C.kJoint C.geo C.evalSites outer source.oracle.root claims) fun r =>
  obind (.ret (claimBatch C.geo.src.rowVars C.geo.src.width true [(0, claims.map fun c => (c.terms, c.value))] r.2.2))
    fun tt =>
  obind (.ret (initialWeights C.geo.src tt.2)) fun coeff =>
  obind (proveMaskedFoldOC C.geo.src coeff source.source.data source.source.pads
    (source.source.u.take C.geo.src.maskWords) (jointStartOC r.2.1 tt.1)) fun fs =>
  obind (afterSwitchOC lo tags source C.geo.later.w2 fs.2 coins.firstSwitch) fun w2 =>
  (jcAbOC fs.2.tr (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList).bind fun t =>
  obind (jcChIdxOC t C.geo.src.checks C.geo.src.domain) fun pr =>
  obind (.ret (openAt source pr.1)) fun columns =>
  obind (firstJointOC lo tags C claims r.2.1 r.2.2 source.oracle.root ⟨w2.oracle.root, fs.1, columns⟩) fun b2 =>
  obind (proveSuffixOC lo tags C.nttLog C.geo.later w2 b2 coins) fun sfx =>
  obind (jointVerifyXOC lo tags C outer source.oracle.root claims
    (encodeJointTower ⟨w2.oracle.root, fs.1, columns⟩ sfx.1)) fun ending =>
  .ret (some (encodeJointTower ⟨w2.oracle.root, fs.1, columns⟩ sfx.1, ending))
  else .ret none

theorem produceJointTowerOC_run (G0 : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) :
    (produceJointTowerOC lo tags C source claims outer coins).run G0
      = produceJointTowerR lr (liftH G0) tags C source claims outer coins := by
  unfold produceJointTowerOC produceJointTowerR
  dsimp only
  by_cases g1 : source.oracle.shape = C.geo.src ∧ C.geo.src.role = .joint ∧ claims ≠ []
  swap
  · rw [if_neg g1, jcOG_neg _ g1]
    rfl
  rw [if_pos g1, jcOG_pos _ g1, obind_run, bindJOC_run]
  refine bind_congrO _ fun r => ?_
  obtain ⟨trial, child, ws⟩ := r
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun tt => ?_
  obtain ⟨target, terms⟩ := tt
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun coeff => ?_
  rw [obind_run, proveMaskedFoldOC_run G0 _ _ _ _ _ _ _ (jointStartOC_run G0 child target)]
  refine bind_congrO _ fun fs => ?_
  obtain ⟨fold, st⟩ := fs
  dsimp only
  rw [obind_run, afterSwitchOC_run]
  refine bind_congrO _ fun w2 => ?_
  rw [OC.run_bind, jcAbOC_run, obind_run, jcChIdxOC_run]
  refine bind_congrO _ fun pr => ?_
  obtain ⟨ps, t'⟩ := pr
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun columns => ?_
  rw [obind_run, firstJointOC_run]
  refine bind_congrO _ fun b2 => ?_
  rw [obind_run, proveSuffixOC_run]
  refine bind_congrO _ fun sfx => ?_
  obtain ⟨tail, tEnd⟩ := sfx
  dsimp only
  rw [obind_run, jointVerifyXOC_run]
  exact bind_congrO _ fun ending => rfl

/-- **The joint tower producer's budget.** -/
def jointPB (bd : ℕ) (C : JointCfg) (claims : List SiteJ) : ℕ :=
  bindJB claims + ((3 + 4 * C.geo.src.rowVars) + ((C.geo.later.w2.domain * bd + C.geo.later.w2.domain)
    + (1 + (C.geo.src.checks + (firstJB bd C.geo.src + (suffixPB bd C.geo.later + (jointVB bd C claims + 0)))))))

theorem produceJointTowerOC_bounded (tags : Role → MTag) (C : JointCfg) (source : Committed) (claims : List SiteJ)
    (outer : Tr) (coins : TowerCoins) :
    (produceJointTowerOC lo tags C source claims outer coins).Bounded (jointPB lo.bd C claims) := by
  unfold produceJointTowerOC jointPB
  split_ifs
  · refine obind_bounded (bindJOC_bounded _ _ _ _ _ _) fun r => ?_
    refine obind_ret_bounded fun tt => ?_
    refine obind_ret_bounded fun coeff => ?_
    refine obind_bounded (proveMaskedFoldOC_bounded _ _ _ _ _ _ 3 fun x => jointStartOC_bounded _ _ x) fun fs => ?_
    refine obind_bounded (afterSwitchOC_bounded lo _ _ _ _ _) fun w2 => ?_
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t => ?_
    refine obind_bounded (jcChIdxOC_bounded (L := L) t _ _) fun pr => ?_
    refine obind_ret_bounded fun columns => ?_
    refine obind_bounded (firstJointOC_bounded lo _ _ _ _ _ _ _) fun b2 => ?_
    refine obind_bounded (proveSuffixOC_bounded lo _ _ _ _ _ _) fun sfx => ?_
    exact obind_bounded (jointVerifyXOC_bounded lo _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial

end Joint

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at v2 a block tower whose A tree's shape is not the geometry's is refused with no query. -/
theorem ncBlockTower_refuses (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (a h : Committed) (claims : BlockSrc)
    (outer : Tr) (coins : TowerCoins) (ha : a.oracle.shape ≠ G.a) :
    (produceBlockTowerOC (lrV2OC (L := 256)) tags G C a h claims outer coins).Bounded 0 := by
  unfold produceBlockTowerOC
  rw [if_neg (fun hc => ha hc.1)]
  trivial

/-- **Failure fixture**: at v2 a joint tower with no claim site is refused, with no query. -/
theorem ncJointTower_refuses (tags : Role → MTag) (C : JointCfg) (source : Committed) (outer : Tr)
    (coins : TowerCoins) (G0 : QB 256 → Dig) :
    (produceJointTowerOC (lrV2OC (L := 256)) tags C source [] outer coins).run G0 = none
      ∧ (produceJointTowerOC (lrV2OC (L := 256)) tags C source [] outer coins).Bounded 0 := by
  unfold produceJointTowerOC
  rw [if_neg (fun hc => hc.2.2 rfl)]
  exact ⟨rfl, trivial⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JointCfg
  premises C := C.evalSites = 54
  honestAccepts C := ∀ (tags : Role → MTag) (source : Committed) (outer : Tr) (coins : TowerCoins)
    (G0 : QB 256 → Dig),
    (produceJointTowerOC (lrV2OC (L := 256)) tags C source [] outer coins).run G0 = none
      ∧ (produceJointTowerOC (lrV2OC (L := 256)) tags C source [] outer coins).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨InstalledProducer.attachmentCfg zeroDig 21, rfl, fun tags source outer coins G0 =>
    ncJointTower_refuses tags _ source outer coins G0⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTowerB
