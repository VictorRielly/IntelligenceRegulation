/-
Profile J (D108; D109), the reduction lane, census port at a leaf rule, layer 3: **the verifier unfoldings at a leaf
rule `lr`** (the `lr` twins of `B6bTowerExecSpec` / `B6bFirstExecSpec` / `WireVerify.jointTower_verifyDecoded`).

Each statement is its v1 original with the v1 verifier replaced by its `LeafRuleExec` twin (`replayR`, `verifyBaseR`,
`laterChainR`, `jointVerifyR`, `firstJointR`, `jointVerifyXR`, `srcColsR`, `laterColsR`, `authenticateR`); the proofs
are the originals' unfoldings. Every helper the originals name (`laterT0`, `laterT3`, `jointT3`, `baseT0`, `baseT1`,
`baseGeom`, `guard_some_iff`, `mapM_option_isSome`) reads no leaf and is reused.

* **`laterChainR_eq_some_iff`**, **`jointVerifyR_ok_iff`**, **`jointVerifyXR_ok_iff`**;
* **`replayR_eq_some_iff`**, **`laterColsR_isSome_iff`**;
* `baseColAuthR`, `baseColOkR`, **`verifyBaseR_eq_some_iff`**;
* **`firstJointR_eq_some_iff`**, **`srcColsR_isSome_iff`**;
* `firstJointR_labeled`, **`jointTowerR_verifyDecoded`** (the split interface `jointTowerR lr` returns the cut of
  `jointVerifyXR lr` on the decoded bytes), **`iJTL_verify`** (J's joint family at rule `lr` on bytes that decode).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at rule `lrV2` a column opened at the position equal to the
installed W2 shape's domain never authenticates (any oracle, tags, root, column); failure control: that domain is not
`0` (so position `0` is inside it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstExecSpec
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR jointVerifyR srcColsR firstJointR jointVerifyXR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (jointTowerR wireJointTowerR)

/-! ## 1. Composition -/

section Compose

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **The later chain at rule `lr` accepts exactly when its three rungs accept, in order.** -/
theorem laterChainR_eq_some_iff (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) (t : Tr) :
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

/-- **`jointVerifyR_ok_iff`**: J's `verify_attached` at rule `lr` accepts with new outer transcript `out` exactly when
the wire decodes, the bind accepts, the first rung accepts, the later chain at rule `lr` accepts, and `out` is the
clone after the terminal absorb. -/
theorem jointVerifyR_ok_iff (C : JointCfg) (first : FirstJoint) (outer : Tr) (root : Dig) (sites : List SiteJ)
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

/-! ## 2. A later rung -/

section Later

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **`replayR_eq_some_iff`**: a later rung at rule `lr` accepts, with outgoing batch `b'`, exactly when (the
conditions of `replay_eq_some_iff`, with the columns checked by `laterColsR lr`). -/
theorem replayR_eq_some_iff (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch) :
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

/-- **The opened columns of a later rung at rule `lr` pass exactly when** each is at its drawn position and
authenticates at rule `lr` against the source root (its targets then exist). -/
theorem laterColsR_isSome_iff (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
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

/-! ## 3. BASE -/

section Base

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- One opened BASE column's authentication at rule `lr` (twin of `baseColAuth`). -/
def baseColAuthR (s : Shp) (root : Dig) (p : BaseP) (q : ℕ) (c : BaseCol) : Prop :=
  q = c.pos ∧ authenticateR lr H tags s root q c.data = true ∧
    authenticateR lr H tags (s.withRole .baseMask) p.maskRoot q c.mask = true

/-- One opened BASE column's checks at rule `lr` (twin of `baseColOk`). -/
def baseColOkR (s : Shp) (root : Dig) (p : BaseP) (lam : Fp2) (q : ℕ) (c : BaseCol) : Prop :=
  baseColAuthR lr H tags s root p q c ∧ ∃ r, generatorAt p.msg p.pads s.codeLog q = some r ∧ (c.d.mul lam).add c.m = r

/-- **`verifyBaseR_eq_some_iff`**: BASE at rule `lr` accepts, with terminal transcript `t`, exactly when (the
conditions of `verifyBase_eq_some_iff`, every column checked by `baseColOkR lr`). -/
theorem verifyBaseR_eq_some_iff (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr) :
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

/-! ## 4. The first rung -/

section First

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **J's first rung at rule `lr` accepts, with W2 batch `b2`, exactly when** (the conditions of
`firstJoint_eq_some_iff`, the columns checked by `srcColsR lr`). -/
theorem firstJointR_eq_some_iff (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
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

/-- **The columns of J's first rung at rule `lr` pass exactly when** each is at its drawn position, authenticates at
rule `lr` against J's root, and reads as a source column (exactly `rows + 2` words). -/
theorem srcColsR_isSome_iff (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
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
    exact ⟨_, hq, ha, _, by unfold srcCol; split_ifs; rfl, rfl⟩

/-- **J's whole tower verifier at rule `lr`, with the executable first rung, unfolded.** -/
theorem jointVerifyXR_ok_iff (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ) (bytes : List UInt8)
    (out : Tr) :
    jointVerifyXR lr H tags C outer root sites bytes = some out ↔
      ∃ fr tail trial child ws b2 terminal,
        decodeJoint C.geo bytes = some (fr, tail) ∧
        bindJoint H C.kJoint C.geo C.evalSites outer root sites = some (trial, child, ws) ∧
        firstJointR lr H tags C sites child ws root fr = some b2 ∧
        laterChainR lr H tags C.nttLog C.geo.later fr.nextRoot b2 tail = some terminal ∧
        out = absorbTerminal H trial terminal :=
  jointVerifyR_ok_iff lr H tags C _ outer root sites bytes out

end First

/-! ## 5. The split interface at rule `lr` -/

section Split

open ZK60.Lib.SegmentRun.JHonest.WireVerify (labelSites_preserves_claims)
open private labelSites claimPairs from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- The first rung at rule `lr` reads the labelled sites as the sites (twin of `WireVerify`'s private
`firstJoint_labeled`). -/
theorem firstJointR_labeled (C : JointCfg) (xs : List SiteJ) :
    firstJointR lr H tags C (labelSites (claimPairs xs)) = firstJointR lr H tags C xs := by
  funext child ws root fr
  have hmap : (labelSites (claimPairs xs)).map (fun s => (s.terms, s.value)) = xs.map (fun s => (s.terms, s.value)) :=
    labelSites_preserves_claims (claimPairs xs)
  unfold firstJointR
  rw [hmap]
  cases xs <;> rfl

/-- **The split interface at rule `lr` returns `jointVerifyXR lr`'s cut on the decoded bytes** (twin of
`WireVerify.jointTower_verifyDecoded`). -/
theorem jointTowerR_verifyDecoded (C : JointCfg) (t : Tr) (root : Dig) (claims : List SiteJ)
    (proof : OutWire.DecodedOutAttachment) (h : decodeJoint C.geo proof.bytes = some (proof.first, proof.tail)) :
    ZK60.B6b.jointVerify (jointTowerR lr H tags C) root claims proof t =
      jointVerifyXR lr H tags C t root claims proof.bytes := by
  unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify jointVerifyXR jointVerifyR jointTowerR
  dsimp only
  rw [h]
  cases hb : bindJoint H C.kJoint C.geo C.evalSites t root claims with
  | none => simp
  | some bound =>
    obtain ⟨parent, child, weights⟩ := bound
    simp [guard, firstJointR_labeled]

end Split

section Fam

open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iJTL)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)

variable (lr : LeafRule) {L : ℕ} {PB : Type} {Vi : ZK60.Exec.StageV.IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **J's joint family at rule `lr` on bytes that decode is `jointVerifyXR lr`** at the installed attachment
configuration (the `lr` form of `LaterJointJ.joint_later_of_runTrace`'s first step). -/
theorem iJTL_verify (V : PublicInstance PB) (G : QB L → Dig) (root : Dig) (wc : List SiteJ) (bytes : List UInt8)
    (fr : LaterP) (tail : LaterTail) (t : Tr) (hdec : decodeJoint OutWire.shield3bOutJointGeo bytes = some (fr, tail)) :
    ZK60.B6b.jointVerify (iJTL (Vi := Vi) (p := p) lr V G) root wc bytes t
      = jointVerifyXR lr (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) t root wc bytes := by
  have hAtt := adaptJT_verify OutWire.shield3bOutJointGeo (wireJointTowerR lr (liftH G) V) root wc
    ⟨bytes, fr, tail⟩ t hdec
  show ZK60.B6b.jointVerify (adaptJT OutWire.shield3bOutJointGeo (wireJointTowerR lr (liftH G) V)) root wc bytes t = _
  rw [hAtt]
  exact jointTowerR_verifyDecoded lr (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) t root wc
    ⟨bytes, fr, tail⟩ hdec

end Fam

/-! ## 6. Non-vacuity -/

section NonVac

/-- The installed joint tower's W2 shape. -/
abbrev s2JS : Shp := OutWire.shield3bOutJointGeo.later.w2

/-- At rule `lrV2` a column opened at the position `s2JS.domain` never authenticates. -/
theorem authenticateR_out (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (c : Col) :
    authenticateR lrV2 H tags s2JS root s2JS.domain c = false := by
  unfold authenticateR
  simp

/-- The component's non-vacuity: at the fixture position `s2JS.domain` no column authenticates at rule `lrV2`;
failure control: the domain is not `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = s2JS.domain
  honestAccepts n := (∀ (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (c : Col),
      authenticateR lrV2 H tags s2JS root n c = false) ∧ n ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨s2JS.domain, rfl, authenticateR_out, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ
