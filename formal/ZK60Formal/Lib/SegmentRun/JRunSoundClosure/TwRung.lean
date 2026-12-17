/-
FINDING 21 (a), the tower operation record, part 2: **writer twins of the rung replays**, generic in the Merkle leaf.

Every column check of the tower replays is asked through a column authenticator `au : AuOC L`; the twins take it as a
parameter, so the same twins serve profile J (`au := jcAuthOC`, the two-query v1 leaf) and the salted leaf of J v2
(D109): `auLeaf lf` builds an authenticator from any leaf computation `lf` (the `oc` field of a `JPrivacy.QLTree.LeafOC`
has this type), and `auLeaf_v1 : auLeaf lfV1 = jcAuthOC`. The column loops (`jcOldColsOCA`, `jcLaterColsOCA`,
`jcBaseColsOCA`) touch no transcript and are recorded as `[]` (`wLift`); at `jcAuthOC` they ARE the installed loops
(`jcOldColsOCA_auth`, `jcLaterColsOCA_auth`, `jcBaseColsOCA_auth`).

* `jcReplayOCT` (`TermReplay.jcReplayOC`), `jcVerifyBaseOCT` (`TermBase.jcVerifyBaseOC`), `jcLaterChainOCT`
  (`TermBase.jcLaterChainOC`), `jcFirstReplayOCT` (`BridgeH.First.jcFirstReplayOC`): the record is every operation
  applied to the block's tower transcript, in order; **`prj_jcReplayOCT`**, **`prj_jcVerifyBaseOCT`**,
  **`prj_jcLaterChainOCT`**, **`prj_jcFirstReplayOCT`**: at `jcAuthOC` the projection IS the installed replay (an
  equation of oracle computations: same value and same log at every oracle, `TwPrim.prj_run` / `prj_log`).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the v1 authenticator built by `auLeaf` is `jcAuthOC`, and a
batch whose shape disagrees with the transition is refused by the later twin with the empty record; failure fixture:
the record of `jcSqOCT` at the same transcript is not empty (the empty record is the refusal's, not a constant).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwPrim
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermBase
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc)

/-! ## 1. The column authenticator, generic in the leaf -/

section Au

variable {L : ℕ}

/-- **A column authenticator**: the Merkle check of one opened column at a position against a root. -/
abbrev AuOC (L : ℕ) := (Role → MTag) → Shp → Dig → ℕ → Col → OC (QB L) Dig Bool

/-- **The authenticator of a leaf rule**: the installed shape checks, the leaf `lf tag salt bytes`, the path fold. -/
def auLeaf (lf : MTag → Dig → List UInt8 → OC (QB L) Dig Dig) : AuOC L := fun tags s root pos c =>
  if (decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
      && c.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true then
    if (decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)) = true then
      (lf (tags s.role) c.salt (colBytes c.words)).bind fun lfd =>
        (jcFoldPathOC (tags s.role) lfd pos c.path).bind fun r => .ret (decide (r = root))
    else .ret false
  else .ret false

/-- Profile J's (v1) leaf: the column digest, then the salted leaf. -/
def lfV1 (tag : MTag) (s : Dig) (b : List UInt8) : OC (QB L) Dig Dig :=
  (jcHOC ⟨tag.col, b⟩).bind fun cd => jcHOC ⟨tag.leaf, cd.toList ++ s.toList⟩

/-- **At the v1 leaf the authenticator is the installed one.** -/
theorem auLeaf_v1 : auLeaf (L := L) lfV1 = jcAuthOC := by
  funext tags s root pos c
  unfold auLeaf jcAuthOC lfV1
  split_ifs
  · rw [ocBind_assoc]
  · rfl
  · rfl

end Au

/-! ## 2. The column loops at an authenticator -/

section Cols

variable {L : ℕ}

/-- `jcOldColsOC` at `au`. -/
def jcOldColsOCA (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    List (ℕ × OldCol) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (au tags G.a aRoot x.1 x.2.a).bind fun okA =>
      (au tags G.h hRoot x.1 x.2.h).bind fun okH =>
        match jcOldStep G point x okA okH with
        | none => .ret none
        | some y => (jcOldColsOCA au tags G aRoot hRoot point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcOldColsOCA_auth (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), jcOldColsOCA (L := L) jcAuthOC tags G aRoot hRoot point xs
      = jcOldColsOC tags G aRoot hRoot point xs
  | [] => rfl
  | x :: xs => by
    rw [jcOldColsOCA, jcOldColsOC]
    refine congrArg _ (funext fun okA => congrArg _ (funext fun okH => ?_))
    rcases jcOldStep G point x okA okH with _ | y
    · rfl
    · dsimp only
      rw [jcOldColsOCA_auth tags G aRoot hRoot point xs]

/-- `jcLaterColsOC` at `au`. -/
def jcLaterColsOCA (au : AuOC L) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (au tags T.src root x.1 x.2.col).bind fun ok =>
      match jcColStep T point x ok with
      | none => .ret none
      | some y => (jcLaterColsOCA au tags T root point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcLaterColsOCA_auth (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), jcLaterColsOCA (L := L) jcAuthOC tags T root point xs
      = jcLaterColsOC tags T root point xs
  | [] => rfl
  | x :: xs => by
    rw [jcLaterColsOCA, jcLaterColsOC]
    refine congrArg _ (funext fun ok => ?_)
    rcases jcColStep T point x ok with _ | y
    · rfl
    · dsimp only
      rw [jcLaterColsOCA_auth tags T root point xs]

/-- `jcBaseColsOC` at `au`. -/
def jcBaseColsOCA (au : AuOC L) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : List (ℕ × BaseCol) → OC (QB L) Dig (Option (List Unit))
  | [] => .ret (some [])
  | x :: xs =>
    (au tags s root x.1 x.2.data).bind fun ok1 =>
      (au tags (s.withRole .baseMask) maskRoot x.1 x.2.mask).bind fun ok2 =>
        match jcBaseStep s lam msg pads x ok1 ok2 with
        | none => .ret none
        | some y => (jcBaseColsOCA au tags s root lam maskRoot msg pads xs).bind fun r => .ret (r.map (y :: ·))

theorem jcBaseColsOCA_auth (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ xs : List (ℕ × BaseCol),
    jcBaseColsOCA (L := L) jcAuthOC tags s root lam maskRoot msg pads xs
      = jcBaseColsOC tags s root lam maskRoot msg pads xs
  | [] => rfl
  | x :: xs => by
    rw [jcBaseColsOCA, jcBaseColsOC]
    refine congrArg _ (funext fun ok1 => congrArg _ (funext fun ok2 => ?_))
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · rfl
    · dsimp only
      rw [jcBaseColsOCA_auth tags s root lam maskRoot msg pads xs]

end Cols

/-! ## 3. The later rungs -/

section Later

variable {L : ℕ}

/-- **The twin of `jcReplayOC`** at the authenticator `au`. -/
def jcReplayOCT (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    OC (QB L) Dig (Option Batch × List Op) :=
  wOGuard (p.fold.rounds.length = T.src.rowVars) <|
  wOGuard (b.width = T.src.width ∧ b.rows = T.src.rows) <|
  wOGuard (canon p.fold.maskSum = true) <|
  wBind (wOps b.tr (jcLaterT0Ops T root b p)) fun t0 =>
  wOBind (jcDrawFieldOCT t0 b.allowZero) fun r1 =>
  wOGuard (b.weights.length = T.src.rows * T.src.width) <|
  wOBind (jcFoldRoundsOCT p.fold.rounds [] (p.fold.maskSum.add (r1.1.mul b.target)) r1.2
    (padded T.src b.weights)) fun r2 =>
  wBind (jcAbOCT r2.2.2.1 (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList) fun t3 =>
  wOBind (jcChIdxOCT t3 T.src.checks T.src.domain) fun r3 =>
  wOGuard (r3.1.length = p.cols.length) <|
  wOGuard (r3.1.length ≤ T.src.checks) <|
  wOBind (wLift (jcLaterColsOCA au tags T root r2.1 (List.zip r3.1 p.cols))) fun gens =>
  wOGuard (gens.length ≤ T.src.checks) <|
  wBind (wOps r3.2 (jcLaterT3Ops r2.2.1 gens)) fun t4 =>
  wOBind (jcDrawsOCT t4 (ascii "b6b-later-bat-weights") r2.2.1 gens b.allowZero) fun r5 =>
  wRet ((generatorWeights nttLog T.src T.src.maskWords T.nxt r5.2.2.1).map fun w =>
    ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w r2.2.2.2 r2.1 r5.1 r1.1, r5.2.1, r5.2.2.2, b.allowZero⟩)

/-- **At `jcAuthOC` the twin projects to `jcReplayOC`.** -/
theorem prj_jcReplayOCT (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    prj (jcReplayOCT (L := L) jcAuthOC tags nttLog T root b p) = jcReplayOC tags nttLog T root b p := by
  simp only [jcReplayOCT, jcReplayOC, jcLaterT0OC, jcLaterT3OC, prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps,
    prj_wLift, prj_wRet, prj_jcDrawFieldOCT, prj_jcFoldRoundsOCT, prj_jcAbOCT, prj_jcChIdxOCT, prj_jcDrawsOCT,
    jcLaterColsOCA_auth]

/-- **The twin of `jcVerifyBaseOC`** at `au`. -/
def jcVerifyBaseOCT (au : AuOC L) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    OC (QB L) Dig (Option Tr × List Op) :=
  wOGuard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width) <|
  wOGuard (canon p.maskTarget = true) <|
  wBind (wOps b.tr [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]) fun t1 =>
  wOBind (jcDrawFieldOCT t1 b.allowZero) fun r1 =>
  wOGuard (p.msg.length = s.width ∧ p.pads.length = s.pads) <|
  wOGuard ((p.msg ++ p.pads).all canon = true) <|
  wBind (wOps r1.2 [.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)]) fun t2 =>
  wOBind (jcChIdxOCT t2 s.checks s.domain) fun r3 =>
  wOGuard (r3.1.length = p.cols.length) <|
  wOGuard (p.maskTarget.add (b.target.mul r1.1) = dot b.weights p.msg) <|
  wOGuard (r3.1.length ≤ s.checks) <|
  wOBind (wLift (jcBaseColsOCA au tags s root r1.1 p.maskRoot p.msg p.pads (List.zip r3.1 p.cols))) fun _ =>
  wRet (some r3.2)

theorem prj_jcVerifyBaseOCT (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    prj (jcVerifyBaseOCT (L := L) jcAuthOC tags s root b p) = jcVerifyBaseOC tags s root b p := by
  simp only [jcVerifyBaseOCT, jcVerifyBaseOC, prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps, prj_wLift, prj_wRet,
    prj_jcDrawFieldOCT, prj_jcChIdxOCT, jcBaseColsOCA_auth]

/-- **The twin of `jcLaterChainOC`** at `au`: the two later rungs and the base, on one transcript. -/
def jcLaterChainOCT (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) : OC (QB L) Dig (Option Tr × List Op) :=
  wOBind (jcReplayOCT au tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second) fun b3 =>
    wOBind (jcReplayOCT au tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third) fun b4 =>
      jcVerifyBaseOCT au tags Gm.w4 p.third.nextRoot b4 p.base

theorem prj_jcLaterChainOCT (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) :
    prj (jcLaterChainOCT (L := L) jcAuthOC tags nttLog Gm w2Root b2 p) = jcLaterChainOC tags nttLog Gm w2Root b2 p := by
  simp only [jcLaterChainOCT, jcLaterChainOC, prj_wOBind, prj_jcReplayOCT, prj_jcVerifyBaseOCT]

end Later

/-! ## 4. The first rung -/

section First

variable {L : ℕ}

/-- **The twin of `jcFirstReplayOC`** at `au`: the record starts with the transcript start's five absorbs. -/
def jcFirstReplayOCT (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    OC (QB L) Dig (Option Batch × List Op) :=
  wOGuard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) <|
  match claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws with
  | none => wRet none
  | some (tgt, ts) =>
    wOGuard (p.fold.rounds.length = G.k) <|
    wOGuard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) <|
    wOGuard (canon p.fold.maskSum = true) <|
    wBind (jcFirstT0OCT kOpen G parent) fun t0 =>
    wBind (wOps t0 (jcFirstStartOps G aRoot hRoot tgt p.fold.maskSum)) fun t1 =>
    wBind (jcChFp2OCT t1) fun e =>
    wOGuard (canon e.1 = true ∧ (allowZero = true ∨ e.1.isZero = false)) <|
    wOBind (jcFoldRoundsOCT p.fold.rounds [] (p.fold.maskSum.add (e.1.mul tgt)) e.2 []) fun r2 =>
    wBind (jcAbOCT r2.2.2.1 (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList) fun t3 =>
    wOBind (jcChIdxOCT t3 G.a.checks G.a.domain) fun r3 =>
    wOGuard (r3.1.length = p.cols.length) <|
    wOGuard (r3.1.length ≤ G.a.checks) <|
    wOBind (wLift (jcOldColsOCA au tags G aRoot hRoot r2.1 (List.zip r3.1 p.cols))) fun gens =>
    wOGuard (gens.length ≤ G.a.checks) <|
    wBind (wOps r3.2 (jcBlockT3Ops r2.2.1 gens)) fun t4 =>
    wOBind (jcDrawsOCT t4 (ascii "b6b-w2-bat-weights") r2.2.1 gens allowZero) fun r5 =>
    wRet (jcBatTail nttLog G.a G.uWords G.w2 e.1 r2.1 ts allowZero r5)

theorem prj_jcFirstReplayOCT (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    prj (jcFirstReplayOCT (L := L) jcAuthOC tags G kOpen nttLog allowZero src parent ws aRoot hRoot p)
      = jcFirstReplayOC tags G kOpen nttLog allowZero src parent ws aRoot hRoot p := by
  unfold jcFirstReplayOCT jcFirstReplayOC
  rw [prj_wOGuard]
  congr 1
  generalize claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · rfl
  · simp only [prj_wOGuard, prj_wBind, prj_wOBind, prj_wOps, prj_wLift, prj_wRet, prj_jcFirstT0OCT,
      prj_jcChFp2OCT, prj_jcFoldRoundsOCT, prj_jcAbOCT, prj_jcChIdxOCT, prj_jcDrawsOCT, jcOldColsOCA_auth]

end First

/-! ## Non-vacuity -/

section NonVac

/-- The zero transition. -/
def ncTrans : Trans := ⟨⟨.w2, 0, 0, 0, 0, 0⟩, ⟨.w2, 0, 0, 0, 0, 0⟩⟩

/-- **A batch of the wrong width is refused with the empty record** (the later twin checks the shape first). -/
theorem ncReplayT_refuses (G : QB 256 → Dig) (b : Batch) (p : LaterP) (hw : b.width ≠ 0) :
    (jcReplayOCT (L := 256) jcAuthOC (fun _ => MTag.legacy) 0 ncTrans zeroDig b p).run G = (none, []) := by
  unfold jcReplayOCT wOGuard
  have h : ¬ (b.width = ncTrans.src.width ∧ b.rows = ncTrans.src.rows) := fun h => hw h.1
  split_ifs <;> rfl

/-- The component's non-vacuity (gate convention): the v1 authenticator built from the leaf is the installed one; a
batch of nonzero width at the zero transition is refused with the empty record, while the squeeze twin at a
concrete transcript records one operation. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Batch × LaterP
  premises x := x.1.width ≠ 0 ∧ auLeaf (L := 256) lfV1 = jcAuthOC
  honestAccepts x := (∀ G : QB 256 → Dig,
      (jcReplayOCT (L := 256) jcAuthOC (fun _ => MTag.legacy) 0 ncTrans zeroDig x.1 x.2).run G = (none, []))
    ∧ (∀ G : QB 256 → Dig, ((jcSqOCT (L := 256) x.1.tr).run G).2 ≠ [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, 1, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩, ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩), ⟨by decide, auLeaf_v1⟩,
    fun G => ncReplayT_refuses G _ _ (by decide), fun G => by rw [ncSqT_rec]; simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
