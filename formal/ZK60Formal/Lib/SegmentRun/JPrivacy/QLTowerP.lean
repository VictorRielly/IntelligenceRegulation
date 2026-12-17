/-
The shared query-log model of the honest prover, part 8: the later tower rungs' prover at any leaf rule.

Here, at any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin under `liftH` on EVERY input and a budget
fixed by the shapes:

* `laterStartOC` (a later rung's prefix bind: `laterT0`'s five absorbs and `ε`, six queries);
* `afterSwitchOC` (`afterSwitchR lr`: the switch pack, no query, then the next rung's tower commitment);
* **`proveLaterOC`** (`proveLaterR lr`: the fold, the next commitment, the positions, the columns read from the stored
  tree with no query, and the prover's re-run of `replayR lr` on its own proof, `QLAuth.replayOC`; budget `laterPB`);
* **`proveBaseLineOC`** (`proveBaseLineR lr`: the BASE mask commitment, the transcript, the columns from the stored
  trees, and the re-run of `verifyBaseR lr`; budget `basePB`);
* **`proveSuffixOC`** (`proveSuffixR lr`: W2 → W3, W3 → W4, BASE; budget `suffixPB`).

The re-run verifier asks again the transcript inputs the prover asked (the same absorbs and squeezes) and the leaves and
paths of the opened columns (already asked by the commitment); the budgets count them.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a later rung whose data is committed at a different shape is refused with
no query (`ncLater_refused`), and the BASE prover refuses a non-W4 role with no query (`ncBase_refused`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLCommit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLTowerP

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (commitSourceOC commitSourceOC_run commitSourceOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC replayOC_run replayOC_bounded replayB verifyBaseOC
  verifyBaseOC_run verifyBaseOC_bounded baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (proveMaskedFoldOC proveMaskedFoldOC_run proveMaskedFoldOC_bounded bind_congrO)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 replayR verifyBaseR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitSourceR afterSwitchR proveLaterR proveBaseLineR proveSuffixR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0OC jcLaterT0OC_run jcLaterT0OC_bounded jcOG_pos jcOG_neg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC jcAbOC_run jcAbOC_bounded)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. A later rung -/

section Later

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- A later rung's prefix bind (`proveLaterR`'s `start`): `laterT0`'s five absorbs and `ε`. -/
@[irreducible] def laterStartOC (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2) : OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)) :=
  (jcLaterT0OC T root batch ⟨root, ⟨sum, []⟩, []⟩).bind fun t =>
    obind (jcDrawFieldOC t batch.allowZero) fun r => .ret (some (r.1, sum.add (r.1.mul batch.target), r.2))

theorem laterStartOC_run (G : QB L → Dig) (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2) :
    (laterStartOC T root batch sum).run G = (do
      let t := laterT0 (liftH G) T root batch ⟨root, ⟨sum, []⟩, []⟩
      let (eps, tr) ← drawField (liftH G) t batch.allowZero
      some (eps, sum.add (eps.mul batch.target), tr) : Option (Fp2 × Fp2 × Tr)) := by
  rw [laterStartOC, OC.run_bind, jcLaterT0OC_run, obind_run, jcDrawFieldOC_run]
  dsimp only
  exact bind_congrO _ fun r => by
    obtain ⟨eps, tr⟩ := r
    rfl

theorem laterStartOC_bounded (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2) :
    (laterStartOC (L := L) T root batch sum).Bounded 6 := by
  unfold laterStartOC
  exact (OC.Bounded.bind (jcLaterT0OC_bounded (L := L) T root batch _) fun t =>
    obind_bounded (jcDrawFieldOC_bounded (L := L) t batch.allowZero) fun r =>
      ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)

/-- **`afterSwitchR lr`**: the switch pack (no query), then the next rung's commitment. -/
@[irreducible] def afterSwitchOC (tags : Role → MTag) (before : Committed) (target : Shp) (st : ProverFold.RoundState)
    (coins : ProverCommit.SwitchCoins) : OC (QB L) Dig (Option Committed) :=
  match ProverCommit.switchPack before.oracle.shape target st before.source.u coins with
  | none => .ret none
  | some next => commitSourceOC lo tags target next coins.salts

theorem afterSwitchOC_run (G : QB L → Dig) (tags : Role → MTag) (before : Committed) (target : Shp)
    (st : ProverFold.RoundState) (coins : ProverCommit.SwitchCoins) :
    (afterSwitchOC lo tags before target st coins).run G = afterSwitchR lr (liftH G) tags before target st coins := by
  unfold afterSwitchOC afterSwitchR
  cases ProverCommit.switchPack before.oracle.shape target st before.source.u coins with
  | none => rfl
  | some next => exact commitSourceOC_run lo G tags target next coins.salts

theorem afterSwitchOC_bounded (tags : Role → MTag) (before : Committed) (target : Shp) (st : ProverFold.RoundState)
    (coins : ProverCommit.SwitchCoins) :
    (afterSwitchOC lo tags before target st coins).Bounded (target.domain * lo.bd + target.domain) := by
  unfold afterSwitchOC
  split
  · trivial
  · exact commitSourceOC_bounded lo tags target _ coins.salts

/-- **`proveLaterR lr` by queries.** -/
@[irreducible] def proveLaterOC (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed) (batch : Batch)
    (coins : ProverCommit.SwitchCoins) : OC (QB L) Dig (Option (LaterP × Committed × Batch)) :=
  if (data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width) then
    obind (proveMaskedFoldOC T.src batch.weights data.source.data data.source.pads (data.source.u.take T.src.maskWords)
      (laterStartOC T data.oracle.root batch)) fun r =>
    obind (afterSwitchOC lo tags data T.nxt r.2 coins) fun next =>
    (jcAbOC r.2.tr (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList).bind fun bound =>
    obind (jcChIdxOC bound T.src.checks T.src.domain) fun r2 =>
    obind (.ret (openAt data r2.1)) fun columns =>
      obind (replayOC lo tags nttLog T data.oracle.root batch ⟨next.oracle.root, r.1, columns⟩) fun b =>
        .ret (some (⟨next.oracle.root, r.1, columns⟩, next, b))
  else .ret none

theorem proveLaterOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) :
    (proveLaterOC lo tags nttLog T data batch coins).run G = proveLaterR lr (liftH G) tags nttLog T data batch coins := by
  unfold proveLaterOC proveLaterR
  dsimp only
  by_cases g1 : data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width
  swap
  · rw [if_neg g1, jcOG_neg _ g1]
    rfl
  rw [if_pos g1, jcOG_pos _ g1, obind_run,
    proveMaskedFoldOC_run G _ _ _ _ _ _ _ (laterStartOC_run G T data.oracle.root batch)]
  refine bind_congrO _ fun r => ?_
  obtain ⟨p, fold⟩ := r
  dsimp only
  rw [obind_run, afterSwitchOC_run]
  refine bind_congrO _ fun next => ?_
  rw [OC.run_bind, jcAbOC_run, obind_run, jcChIdxOC_run]
  refine bind_congrO _ fun r2 => ?_
  obtain ⟨positions, t2⟩ := r2
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun columns => ?_
  rw [obind_run, replayOC_run]
  exact bind_congrO _ fun b => rfl

/-- **A later rung's prover budget** at leaf budget `bd`: the fold (prefix and `4·rowVars`), the next commitment,
one absorb, the positions, the re-run replay. -/
def laterPB (bd : ℕ) (T : Trans) : ℕ :=
  (6 + 4 * T.src.rowVars) + ((T.nxt.domain * bd + T.nxt.domain) + (1 + (T.src.checks + (0 + (replayB bd T + 0)))))

theorem proveLaterOC_bounded (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed) (batch : Batch)
    (coins : ProverCommit.SwitchCoins) : (proveLaterOC lo tags nttLog T data batch coins).Bounded (laterPB lo.bd T) := by
  unfold proveLaterOC laterPB
  split_ifs
  · refine obind_bounded (proveMaskedFoldOC_bounded _ _ _ _ _ _ 6 fun x => laterStartOC_bounded T _ batch x)
      fun r => ?_
    refine obind_bounded (afterSwitchOC_bounded lo tags data T.nxt r.2 coins) fun next => ?_
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun bound => ?_
    refine obind_bounded (jcChIdxOC_bounded (L := L) bound T.src.checks T.src.domain) fun r2 => ?_
    exact obind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun columns =>
      obind_bounded (replayOC_bounded lo tags nttLog T _ batch _) fun b => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial

end Later

/-! ## 2. The BASE line -/

section Base

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The BASE responses (`proveBaseLineR`'s `response`). -/
def baseResp (lam : Fp2) (x m : List Fp2) : List Fp2 := List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) x m

/-- The BASE columns read from the two stored trees (no query). -/
def baseCols (data mask : Committed) (pos : List ℕ) : Option (List BaseCol) :=
  pos.mapM fun position => do
    let d ← ProverCommit.opening data.oracle position
    let m ← ProverCommit.opening mask.oracle position
    some (⟨position, d, m⟩ : BaseCol)

/-- **`proveBaseLineR lr` by queries.** -/
@[irreducible] def proveBaseLineOC (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins) :
    OC (QB L) Dig (Option (BaseP × Tr)) :=
  if (data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
      batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads) then
    if dot batch.weights data.source.data = batch.target then
      obind (commitSourceOC lo tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts) fun mask =>
      (jOpsOC batch.tr [.absorb (ascii "b6b-base-geometry") s.bytes,
        .absorb (ascii "b6b-base-data-root") data.oracle.root.toList,
        .absorb (ascii "b6b-base-independent-mask-root") mask.oracle.root.toList,
        .absorb (ascii "b6b-base-targets")
          ([batch.target, dot batch.weights coins.message].flatMap Fp2.toBytes)]).bind fun t1 =>
      obind (jcDrawFieldOC t1 batch.allowZero) fun r1 =>
      (jOpsOC r1.2 [.absorb (ascii "b6b-base-masked-message")
          ((baseResp r1.1 data.source.data coins.message).flatMap Fp2.toBytes),
        .absorb (ascii "b6b-base-masked-pads")
          ((baseResp r1.1 data.source.pads coins.pads).flatMap Fp2.toBytes)]).bind fun t2 =>
      obind (jcChIdxOC t2 s.checks s.domain) fun r2 =>
      obind (.ret (baseCols data mask r2.1)) fun cols =>
        obind (verifyBaseOC lo tags s data.oracle.root batch ⟨mask.oracle.root, dot batch.weights coins.message,
            baseResp r1.1 data.source.data coins.message, baseResp r1.1 data.source.pads coins.pads, cols⟩) fun endTr =>
          .ret (some (⟨mask.oracle.root, dot batch.weights coins.message, baseResp r1.1 data.source.data coins.message,
            baseResp r1.1 data.source.pads coins.pads, cols⟩, endTr))
    else .ret none
  else .ret none

theorem proveBaseLineOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch)
    (coins : BaseCoins) :
    (proveBaseLineOC lo tags s data batch coins).run G = proveBaseLineR lr (liftH G) tags s data batch coins := by
  unfold proveBaseLineOC proveBaseLineR baseResp baseCols
  dsimp only
  by_cases g1 : data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
      batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads
  swap
  · rw [if_neg g1, jcOG_neg _ g1]
    rfl
  rw [if_pos g1, jcOG_pos _ g1]
  by_cases g2 : dot batch.weights data.source.data = batch.target
  swap
  · rw [if_neg g2, jcOG_neg _ g2]
    rfl
  rw [if_pos g2, jcOG_pos _ g2, obind_run, commitSourceOC_run]
  refine bind_congrO _ fun mask => ?_
  rw [OC.run_bind, jOpsOC_run, obind_run, jcDrawFieldOC_run]
  simp only [runOps, Tr.absorbFp2]
  refine bind_congrO _ fun r1 => ?_
  obtain ⟨lam, t1⟩ := r1
  dsimp only
  rw [OC.run_bind, jOpsOC_run, obind_run, jcChIdxOC_run]
  simp only [runOps]
  refine bind_congrO _ fun r2 => ?_
  obtain ⟨pos, t2⟩ := r2
  dsimp only
  rw [obind_run]
  refine bind_congrO _ fun cols => ?_
  rw [obind_run, verifyBaseOC_run]
  exact bind_congrO _ fun e => rfl

/-- **The BASE prover budget** at leaf budget `bd`: the mask commitment, four absorbs, `λ`, two absorbs, the
positions, the re-run BASE check. -/
def basePB (bd : ℕ) (s : Shp) : ℕ :=
  (s.domain * bd + s.domain) + (4 + (1 + (2 + (s.checks + (0 + (baseB bd s + 0))))))

theorem proveBaseLineOC_bounded (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins) :
    (proveBaseLineOC lo tags s data batch coins).Bounded (basePB lo.bd s) := by
  unfold proveBaseLineOC basePB
  split_ifs
  · refine obind_bounded (commitSourceOC_bounded lo tags (s.withRole .baseMask) _ coins.salts) fun mask => ?_
    refine OC.Bounded.bind (jOpsOC_bounded _ _ 4 (by simp)) fun t1 => ?_
    refine obind_bounded (jcDrawFieldOC_bounded (L := L) t1 batch.allowZero) fun r1 => ?_
    refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp)) fun t2 => ?_
    refine obind_bounded (jcChIdxOC_bounded (L := L) t2 s.checks s.domain) fun r2 => ?_
    exact obind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun cols =>
      obind_bounded (verifyBaseOC_bounded lo tags s _ batch _) fun e => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial
  · trivial

end Base

/-! ## 3. The suffix W2 → W3 → W4 → BASE -/

section Suffix

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`proveSuffixR lr` by queries.** -/
@[irreducible] def proveSuffixOC (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed) (b2 : Batch)
    (coins : TowerCoins) : OC (QB L) Dig (Option (LaterTail × Tr)) :=
  obind (proveLaterOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch) fun r2 =>
    obind (proveLaterOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.2.1 r2.2.2 coins.thirdSwitch) fun r3 =>
      obind (proveBaseLineOC lo tags Gm.w4 r3.2.1 r3.2.2 coins.base) fun r4 =>
        .ret (some (⟨r2.1, r3.1, r4.1⟩, r4.2))

theorem proveSuffixOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed)
    (b2 : Batch) (coins : TowerCoins) :
    (proveSuffixOC lo tags nttLog Gm w2 b2 coins).run G = proveSuffixR lr (liftH G) tags nttLog Gm w2 b2 coins := by
  unfold proveSuffixOC proveSuffixR
  rw [obind_run, proveLaterOC_run]
  refine bind_congrO _ fun r2 => ?_
  obtain ⟨second, w3, b3⟩ := r2
  dsimp only
  rw [obind_run, proveLaterOC_run]
  refine bind_congrO _ fun r3 => ?_
  obtain ⟨third, w4, b4⟩ := r3
  dsimp only
  rw [obind_run, proveBaseLineOC_run]
  exact bind_congrO _ fun r4 => rfl

/-- **The suffix prover budget** at leaf budget `bd`. -/
def suffixPB (bd : ℕ) (Gm : LaterGeo) : ℕ :=
  laterPB bd ⟨Gm.w2, Gm.w3⟩ + (laterPB bd ⟨Gm.w3, Gm.w4⟩ + (basePB bd Gm.w4 + 0))

theorem proveSuffixOC_bounded (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed) (b2 : Batch)
    (coins : TowerCoins) : (proveSuffixOC lo tags nttLog Gm w2 b2 coins).Bounded (suffixPB lo.bd Gm) := by
  unfold proveSuffixOC
  exact obind_bounded (proveLaterOC_bounded lo _ _ _ _ _ _) fun _ =>
    obind_bounded (proveLaterOC_bounded lo _ _ _ _ _ _) fun _ =>
      obind_bounded (proveBaseLineOC_bounded lo _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Suffix

/-! ## 4. Non-vacuity -/

section NonVac

/-- Two different shapes. -/
def ncShpA : Shp := ⟨.w2, 2, 1, 1, 1, 1⟩
def ncShpB : Shp := ⟨.w3, 2, 1, 1, 1, 1⟩

/-- **Refusal fixture**: data committed at a shape other than the transition's source is refused with no query. -/
theorem ncLater_refused (tags : Role → MTag) (data : Committed) (batch : Batch) (coins : ProverCommit.SwitchCoins)
    (h : data.oracle.shape = ncShpA) :
    proveLaterOC (lrV2OC (L := 64)) tags 0 ⟨ncShpB, ncShpB⟩ data batch coins = .ret none := by
  unfold proveLaterOC
  rw [if_neg]
  rintro ⟨h1, -⟩
  rw [h] at h1
  simp [ncShpA, ncShpB] at h1

/-- **Refusal fixture**: the BASE prover refuses a non-W4 role with no query. -/
theorem ncBase_refused (tags : Role → MTag) (data : Committed) (batch : Batch) (coins : BaseCoins) :
    proveBaseLineOC (lrV2OC (L := 64)) tags ncShpA data batch coins = .ret none := by
  unfold proveBaseLineOC
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  simp [ncShpA] at h2

/-- A tower commitment at shape `ncShpA` (empty rows, zero root). -/
def ncCommitted : Committed := ⟨⟨[], [], []⟩, ⟨ncShpA, zeroDig, [], fun _ => zeroDig, []⟩⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Committed
  premises d := d.oracle.shape = ncShpA
  honestAccepts d := (∀ (tags : Role → MTag) (batch : Batch) (coins : ProverCommit.SwitchCoins),
      proveLaterOC (lrV2OC (L := 64)) tags 0 ⟨ncShpB, ncShpB⟩ d batch coins = .ret none)
    ∧ ∀ (tags : Role → MTag) (batch : Batch) (coins : BaseCoins),
      proveBaseLineOC (lrV2OC (L := 64)) tags ncShpA d batch coins = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncCommitted, rfl, fun tags batch coins => ncLater_refused tags ncCommitted batch coins rfl,
    fun tags batch coins => ncBase_refused tags ncCommitted batch coins⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLTowerP
