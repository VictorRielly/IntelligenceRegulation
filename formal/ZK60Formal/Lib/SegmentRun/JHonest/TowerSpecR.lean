/-
Tower completeness at any Merkle leaf rule, part 3: the acceptance conditions of the leaf-generic tower verifiers.

`B6bTowerExecSpec` and `B6bFirstExecSpec` state what the executable tower verifiers accept (`replay_eq_some_iff`,
`verifyBase_eq_some_iff`, `towerVerify_ok_iff`, `firstJoint_eq_some_iff`, `firstBlockReplay_eq_some_iff`, ...). The
privacy lane's leaf-generic twins (`LeafRuleExec.replayR lr`, `verifyBaseR lr`, ...) differ from them only in the
column check (`authenticateR lr`). This file restates those conditions for the twins, with the originals' proofs:
the column check appears in them as `authenticateR lr`, everything else is unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstExecSpec
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerSpecR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 authenticateR verifyColumnR laterColsR replayR
  verifyBaseR laterChainR towerVerifyR jointVerifyR srcColsR firstJointR jointVerifyXR oldColsR firstBlockReplayR
  firstBlockR)

open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (gP GF)

section Compose

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **The later chain accepts exactly when its three rungs accept, in order.** -/
theorem laterChain_eq_some_iffR (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) (t : Tr) :
    laterChainR lr H tags nttLog G w2Root b2 p = some t ↔
      ∃ b3 b4, replayR lr H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second = some b3 ∧
        replayR lr H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third = some b4 ∧
        verifyBaseR lr H tags G.w4 p.third.nextRoot b4 p.base = some t := by
  simp only [laterChainR, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b3, h1, b4, h2, h3⟩
    exact ⟨b3, b4, h1, h2, h3⟩
  · rintro ⟨b3, b4, h1, h2, h3⟩
    exact ⟨b3, h1, b4, h2, h3⟩

/-- **`towerVerify_ok_iffR`: the block tower's `verify_attached` (two sources, later rungs executable, first rung
abstract) accepts with new outer transcript `out` exactly when** the wire decodes (its first opening by the first
rung's decoder), the bind on the clone accepts, the first rung accepts on the native-tower-plan child digest, the later
chain accepts, and `out` is the clone after absorbing the terminal transcript. -/
theorem towerVerify_ok_iffR {FP : Type} (C : BlockCfg) (first : FirstBlock FP) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) (out : Tr) :
    towerVerifyR lr H tags C first outer aRoot hRoot va vh bytes = some out ↔
      ∃ fp tail trial parent ws b2 terminal,
        decodeTower C.later (first.decode aRoot hRoot) bytes = some (fp, tail) ∧
        bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero = some (trial, parent, ws) ∧
        first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp = some b2 ∧
        laterChainR lr H tags C.nttLog C.later (first.w2Root fp) b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal := by
  simp only [towerVerifyR, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨fp, tail, hd, trial, parent, ws, hb, b2, hf, terminal, hl, rfl⟩
    exact ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
  · rintro ⟨fp, tail, trial, parent, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
    exact ⟨fp, tail, hd, trial, parent, ws, hb, b2, hf, terminal, hl, rfl⟩

/-- **`jointVerify_ok_iffR`: J's `verify_attached` (one source, later rungs executable, first rung abstract) accepts
with new outer transcript `out` exactly when** the wire decodes (J's source rung as a `LaterWire`), the bind on the
clone accepts with its child transcript, the first rung accepts on that child, the later chain accepts from the first
rung's W2 root, and `out` is the clone after absorbing the terminal transcript. -/
theorem jointVerify_ok_iffR (C : JointCfg) (first : FirstJoint) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) (out : Tr) :
    jointVerifyR lr H tags C first outer root sites bytes = some out ↔
      ∃ fr tail trial child ws b2 terminal,
        decodeJoint C.geo bytes = some (fr, tail) ∧
        bindJoint H C.kJoint C.geo C.evalSites outer root sites = some (trial, child, ws) ∧
        first child ws root fr = some b2 ∧
        laterChainR lr H tags C.nttLog C.geo.later fr.nextRoot b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal := by
  simp only [jointVerifyR, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨fr, tail, hd, trial, child, ws, hb, b2, hf, terminal, hl, rfl⟩
    exact ⟨fr, tail, trial, child, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
  · rintro ⟨fr, tail, trial, child, ws, b2, terminal, hd, hb, hf, hl, rfl⟩
    exact ⟨fr, tail, hd, trial, child, ws, hb, b2, hf, terminal, hl, rfl⟩

end Compose

section Base

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- One opened column's authentication: at the drawn position, the data column against BASE's root, the mask column
against the independent mask root (`tower.rs:421-434`). -/
def baseColAuthR (s : Shp) (root : Dig) (p : BaseP) (q : ℕ) (c : BaseCol) : Prop :=
  q = c.pos ∧ authenticateR lr H tags s root q c.data = true ∧
    authenticateR lr H tags (s.withRole .baseMask) p.maskRoot q c.mask = true

/-- One opened column's checks, as the program makes them. -/
def baseColOkR (s : Shp) (root : Dig) (p : BaseP) (lam : Fp2) (q : ℕ) (c : BaseCol) : Prop :=
  baseColAuthR lr H tags s root p q c ∧ ∃ r, generatorAt p.msg p.pads s.codeLog q = some r ∧ (c.d.mul lam).add c.m = r

/-- **`verifyBase_eq_some_iffR`**: BASE accepts, with terminal transcript `t`, exactly when its geometry holds, the
mask target is canonical, `λ` is drawn, the responses have BASE's lengths and are canonical, the positions are drawn
(ending at `t`), there is one opened column per position, the claim check holds and every column's checks hold. -/
theorem verifyBase_eq_some_iffR (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr) :
    verifyBaseR lr H tags s root b p = some t ↔
      baseGeom s b ∧ canon p.maskTarget = true ∧
      ∃ lam t1 pos, drawField H (baseT0 H s root b p) b.allowZero = some (lam, t1) ∧
        (p.msg.length = s.width ∧ p.pads.length = s.pads) ∧ (p.msg ++ p.pads).all canon = true ∧
        (baseT1 H t1 p).challengeIndices H s.checks s.domain = some (pos, t) ∧ pos.length = p.cols.length ∧
        p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg ∧
        ∀ x ∈ List.zip pos p.cols, baseColOkR lr H tags s root p lam x.1 x.2 := by
  constructor
  · intro h
    unfold verifyBaseR at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq, exists_and_right] at h
    obtain ⟨hg, hc, lam, t1, hd, hl, hcan, pos, t2, hpos, hlen, hclaim, ⟨ys, hys⟩, rfl⟩ := h
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hclaim, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := (mapM_option_isSome _ _).mp ⟨ys, hys⟩ x hx
    simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const] at hy
    obtain ⟨hq, ha, hm, r, hr, he, -⟩ := hy
    exact ⟨⟨hq, ha, hm⟩, r, hr, he⟩
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hclaim, hcols⟩
    unfold verifyBaseR
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq, exists_and_right]
    refine ⟨hg, hc, lam, t1, hd, hl, hcan, pos, t, hpos, hlen, hclaim, ?_, rfl⟩
    apply (mapM_option_isSome _ _).mpr
    intro x hx
    obtain ⟨⟨hq, ha, hm⟩, r, hr, he⟩ := hcols x hx
    refine ⟨(), ?_⟩
    simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const]
    exact ⟨hq, ha, hm, r, hr, he, trivial⟩

end Base

section Auth

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

theorem authenticate_canonR (s : Shp) (root : Dig) (q : ℕ) (c : Col) (h : authenticateR lr H tags s root q c = true)
    (i : ℕ) : (c.words.getD i Fp.zero).Canon := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true] at h
  exact getD_canon c.words i h.1.2

end Auth

section Later

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **`replay_eq_some_iffR`: a later rung accepts, with outgoing batch `b'`, exactly when** its fold has `k` rounds,
the incoming batch has the source's shape, the U sum is canonical, `ε` is drawn (zero refused unless /2), the
incoming weights fill the source's cells, every round passes `advance`, the positions are drawn after the next root,
there is one opened column per position, every column is at its position, authenticates against the source root and
gives its targets, the batching draws pass, `generator_weights` fits; `b'` is then the computed batch. -/
theorem replay_eq_some_iffR (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) :
    replayR lr H tags nttLog T root b p = some b' ↔
      p.fold.rounds.length = T.src.rowVars ∧ (b.width = T.src.width ∧ b.rows = T.src.rows) ∧
      canon p.fold.maskSum = true ∧
      ∃ eps t1, drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1) ∧
        b.weights.length = T.src.rows * T.src.width ∧
        ∃ point ptarget t2 coeff,
          foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t1 (padded T.src b.weights)
            = some (point, ptarget, t2, coeff) ∧
          ∃ pos t3, (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
              H T.src.checks T.src.domain = some (pos, t3) ∧ pos.length = p.cols.length ∧
            ∃ gens, laterColsR lr H tags T root point pos p.cols = some gens ∧
              ∃ sc dtarget pairs t4,
                draws H (laterT3 H t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens b.allowZero
                  = some (sc, dtarget, pairs, t4) ∧
                ∃ w, generatorWeights nttLog T.src T.src.maskWords T.nxt pairs = some w ∧
                  b' = ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w coeff point sc eps, dtarget, t4, b.allowZero⟩ := by
  constructor
  · intro h
    unfold replayR at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩ := h
    exact ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩
  · rintro ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩
    unfold replayR
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
      Option.pure_def, Option.some.injEq]
    exact ⟨h1, h2, h3, eps, t1, hd, h4, point, ptarget, t2, coeff, hf, pos, t3, hp, h5, gens, hg, sc, dtarget, pairs,
      t4, hdr, w, hw, rfl⟩

/-- **The opened columns of a later rung pass exactly when** each is at its drawn position and authenticates against
the source root (its targets then exist: `genTarget` reads the authenticated column's pairs). -/
theorem laterCols_isSome_iffR (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    (∃ gens, laterColsR lr H tags T root point pos cols = some gens) ↔
      ∀ x ∈ List.zip pos cols, x.1 = x.2.pos ∧ authenticateR lr H tags T.src root x.1 x.2.col = true ∧
        ∃ fu, genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col = some fu := by
  unfold laterColsR
  rw [mapM_option_isSome]
  refine forall₂_congr fun x _ => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def]
  constructor
  · rintro ⟨y, hq, ha, fu, hf, -⟩
    exact ⟨hq, ha, fu, hf⟩
  · rintro ⟨hq, ha, fu, hf⟩
    exact ⟨_, hq, ha, fu, hf, rfl⟩

end Later

section Accept

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **J's first rung accepts, with W2 batch `b2`, exactly when** the sites are present, their batch forms with the
bind's draws, the fold has `k` rounds and a canonical U sum, `ε` is drawn after the target and the U sum, every round
passes `advance`, the positions are drawn after the W2 root, there is one column per position, each is at its
position, authenticates against J's root and reads as a source column, and the BAT forms; `b2` is that batch. -/
theorem firstJoint_eq_some_iffR (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (b2 : Batch) :
    firstJointR lr H tags C sites child ws root fr = some b2 ↔
      sites ≠ [] ∧
      ∃ tgt ts, claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws
          = some (tgt, ts) ∧
        fr.fold.rounds.length = C.geo.src.rowVars ∧ canon fr.fold.maskSum = true ∧
        ∃ eps t1, drawField H ((child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
            (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1) ∧
          ∃ point ptarget t2 c', foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c') ∧
            ∃ pos t3, Tr.challengeIndices H
                (t2.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
                C.geo.src.checks C.geo.src.domain = some (pos, t3) ∧
              pos.length = fr.cols.length ∧
              ∃ gens, srcColsR lr H tags C.geo.src root point pos fr.cols = some gens ∧
                firstBatchW H C.nttLog C.geo.src C.geo.src.maskWords C.geo.later.w2 (jointT3 H t3 ptarget gens)
                  (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2 := by
  unfold firstJointR
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists]

/-- **The columns of J's first rung pass exactly when** each is at its drawn position, authenticates against J's
root, and reads as a source column (exactly `rows + 2` words). -/
theorem srcCols_isSome_iffR (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    (∃ gens, srcColsR lr H tags s root point pos cols = some gens) ↔
      ∀ x ∈ List.zip pos cols, x.1 = x.2.pos ∧ authenticateR lr H tags s root x.1 x.2.col = true ∧
        x.2.col.words.length = s.rows + 2 := by
  unfold srcColsR
  rw [mapM_option_isSome]
  refine forall₂_congr fun x _ => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def]
  constructor
  · rintro ⟨y, hq, ha, fu, hf, -⟩
    refine ⟨hq, ha, ?_⟩
    unfold srcCol at hf
    split_ifs at hf with hl
    exact hl
  · rintro ⟨hq, ha, hl⟩
    exact ⟨_, hq, ha, _, by unfold srcCol; split_ifs with h0 <;> first | rfl | exact absurd hl h0, rfl⟩

/-- **The block's first rung accepts, with W2 batch `b2`, exactly when** both claim lists are present and audited,
their batch forms with the bind's draws (A's at row 0, H's after A's), the fold has `k` rounds, the pad budget holds,
the U sum is canonical, `ε` is canonical and nonzero unless /2, every round passes `advance`, the positions are drawn
after the W2 root, there is one old column per position, each is at its position with A's and H's columns
authenticated, and the BAT forms on A's shape with `2k + 1` U words; `b2` is that batch. -/
theorem firstBlockReplay_eq_some_iffR (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc)
    (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) (b2 : Batch) :
    firstBlockReplayR lr H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = some b2 ↔
      (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) ∧
      ∃ tgt ts, claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts) ∧
        p.fold.rounds.length = G.k ∧ (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) ∧
        canon p.fold.maskSum = true ∧
        ∃ eps t1, (firstStartT H G (firstT0 H kOpen G parent) aRoot hRoot tgt p.fold.maskSum).challengeFp2 H
            = (eps, t1) ∧ (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false)) ∧
          ∃ point ptarget t2 c', foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c') ∧
            ∃ pos t3, (t2.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H
                G.a.checks G.a.domain = some (pos, t3) ∧ pos.length = p.cols.length ∧
              ∃ gens, oldColsR lr H tags G aRoot hRoot point pos p.cols = some gens ∧
                firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t3 ptarget gens) (ascii "b6b-w2-bat-weights") eps
                  ptarget point ts gens allowZero = some b2 := by
  unfold firstBlockReplayR
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.some.injEq]

/-- **J's whole tower verifier with the executable first rung**, unfolded: the wire decodes, the bind accepts, the
first rung (`firstJointR`) accepts, the later chain accepts, and the outer transcript is the clone after the terminal
absorb. Nothing in it is abstract. -/
theorem jointVerifyX_ok_iffR (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ) (bytes : List UInt8)
    (out : Tr) :
    jointVerifyXR lr H tags C outer root sites bytes = some out ↔
      ∃ fr tail trial child ws b2 terminal,
        decodeJoint C.geo bytes = some (fr, tail) ∧
        bindJoint H C.kJoint C.geo C.evalSites outer root sites = some (trial, child, ws) ∧
        firstJointR lr H tags C sites child ws root fr = some b2 ∧
        laterChainR lr H tags C.nttLog C.geo.later fr.nextRoot b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal :=
  jointVerify_ok_iffR lr H tags C _ outer root sites bytes out

end Accept

/-! ## Non-vacuity: at `lrV1` the column check is the v1 one, so every condition above restates its original -/

theorem authenticateR_v1 (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    authenticateR lrV1 H tags s root pos c = authenticate H tags s root pos c := rfl

/-- Non-vacuity: the rule `lrV1`, at which the column check is the v1 one; failure control: the v2 rule is a
different leaf rule (on a length-counting oracle its empty-column leaf differs). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := LeafRule
  premises lr := lr = lrV1
  honestAccepts lr := (∀ (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col),
      authenticateR lr H tags s root pos c = authenticate H tags s root pos c) ∧
    lr.leaf (fun q => List.Vector.replicate 32 (UInt8.ofNat q.msg.length)) MTag.legacy (List.Vector.replicate 32 0) [] ≠
      lrV2.leaf (fun q => List.Vector.replicate 32 (UInt8.ofNat q.msg.length)) MTag.legacy (List.Vector.replicate 32 0) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨_, rfl, authenticateR_v1, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.TowerSpecR
