/-
The shared query-log model of the honest prover, part 10: the joint tower's verifier at any leaf rule.

The joint tower prover re-runs the first joint rung (`produceJointTowerR` calls `firstJointR`) and then the whole joint
verifier (`jointVerifyXR`) on its own proof. Here, at any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin
under `liftH` on EVERY input and a budget fixed by the shapes:

* `bindJOC` (`bindJoint`, every input: lane J7's `bindJointOC` without its uniform-budget guard; budget `bindJB`);
* `srcColsOC` (`srcColsR lr`: per opened source column one `QLAuth.authOC`);
* **`firstJointOC`** (`firstJointR lr`, any joint geometry; budget `firstJB bd C.geo.src`);
* `absTermOC` (`absorbTerminal`, two absorbs);
* **`jointVerifyXOC`** (`jointVerifyXR lr`; budget `jointVB bd C sites`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a joint first rung with no claim site is refused with no query
(`ncFirstJoint_refuses`), and the v2 per-column budget is one leaf query plus the path.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirst
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLJoint

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC authOC_run authOC_bounded laterChainOC laterChainOC_run
  laterChainOC_bounded chainB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR srcColsR firstJointR jointVerifyR
  jointVerifyXR laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcBatTail jcFirstBatchW_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (siteAbsOps bindSitesOps jointChildOps jointChildTr_ops
  absorbSite_ops jointT3Ops jointT3_ops jointT3Ops_length)

/-! ## 1. The joint bind, on every input -/

section Bind

variable {L : ℕ}

/-- **`bindJoint` by queries** (every input; the site absorbs, the draws, the child transcript). -/
def bindJOC (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig) (sites : List SiteJ) :
    OC (QB L) Dig (Option (Tr × Tr × List Fp2)) :=
  match outer.key with
  | none => .ret none
  | some key =>
    jcOGuard (sites.length = evalSites) <|
    jcOGuard ((sites.zipIdx.all fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true) <|
    (jOpsOC outer (bindSitesOps sites root)).bind fun t1 =>
    (jcDrawFieldsOC t1 sites.length true).bind fun r =>
      match r with
      | none => .ret none
      | some (ws, t2) =>
        (jcNewOC (ascii jointOpening) (some kJoint)).bind fun ch0 =>
        (jOpsOC ch0 (jointChildOps kJoint key J root t2)).bind fun ch =>
          .ret (some (t2, ch, ws))

theorem siteStep_eq (H : HIn → Dig) (t : Tr) (x : SiteJ × ℕ) :
    (do
      guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
      guard (canon x.1.value = true)
      pure (absorbSite H t x.2 x.1) : Option Tr)
      = if (x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true then
          some (runOps H t (siteAbsOps x.2 x.1)) else none := by
  by_cases h1 : x.1.layoutOk = true ∧ x.1.kind = some x.2 <;> by_cases h2 : canon x.1.value = true
  · simp [guard, pure, bind, Option.bind, h1, h2, absorbSite_ops]
  · simp [guard, pure, bind, Option.bind, failure, h1, h2]
  · simp [guard, pure, bind, Option.bind, failure, h1, h2]
  · simp [guard, pure, bind, Option.bind, failure, h1, h2]

theorem sitesFold_eq (H : HIn → Dig) : ∀ (xs : List (SiteJ × ℕ)) (t : Tr),
    xs.foldlM (m := Option) (fun t x => do
      guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
      guard (canon x.1.value = true)
      pure (absorbSite H t x.2 x.1)) t
      = if xs.all (fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
        then some (runOps H t (xs.flatMap fun x => siteAbsOps x.2 x.1)) else none
  | [], _ => rfl
  | x :: xs, t => by
    rw [List.foldlM_cons, siteStep_eq H t x, List.all_cons, List.flatMap_cons]
    by_cases hc : (x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), jcOB_some, sitesFold_eq H xs]
      by_cases hall : (xs.all fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
      · simp [hc, hall, runOps_append]
      · simp [hc, hall]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      simp [hc]

theorem bindJOC_run (G : QB L → Dig) (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig)
    (sites : List SiteJ) :
    (bindJOC kJoint J evalSites outer root sites).run G = bindJoint (liftH G) kJoint J evalSites outer root sites := by
  unfold bindJOC bindJoint
  cases hk : outer.key with
  | none => rfl
  | some key =>
    dsimp only
    rw [jcOB_some]
    by_cases hlen : sites.length = evalSites
    swap
    · rw [jcOGuard_neg _ hlen, jcOG_neg _ hlen]
      rfl
    rw [jcOGuard_pos _ hlen, jcOG_pos _ hlen, sitesFold_eq]
    by_cases hgd : (sites.zipIdx.all fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
    swap
    · rw [jcOGuard_neg _ hgd, ite_eq_right_of_eq_false _ _ (eq_false hgd)]
      rfl
    rw [jcOGuard_pos _ hgd, ite_eq_left_of_eq_true _ _ (eq_true hgd), jcOB_some, OC.run_bind, jOpsOC_run, OC.run_bind, jcDrawFieldsOC_run]
    have htr : runOps (liftH G) outer (bindSitesOps sites root)
        = runOps (liftH G) ((outer.absorb (liftH G) (ascii "joint-classifier-final-source-root") root.toList).absorbU64
            (liftH G) (ascii "joint-classifier-final-site-count") (UInt64.ofNat sites.length))
            (sites.zipIdx.flatMap fun x => siteAbsOps x.2 x.1) := by
      rw [bindSitesOps, runOps_append]
      rfl
    rw [← htr]
    cases drawFields (liftH G) (runOps (liftH G) outer (bindSitesOps sites root)) sites.length true with
    | none => rfl
    | some r =>
      obtain ⟨ws, t2⟩ := r
      rw [jcOB_some, OC.run_bind, jcNewOC_run, OC.run_bind, jOpsOC_run]
      change OC.run G (OC.ret (some (t2,
        runOps (liftH G) (Tr.newTagged (liftH G) (ascii jointOpening) kJoint)
          (jointChildOps kJoint key J root t2), ws))) = _
      rw [← jointChildTr_ops]
      rfl

/-- The bind's budget: the site absorbs, one draw per site, the child's start and eight absorbs. -/
def bindJB (sites : List SiteJ) : ℕ := (2 + (sites.zipIdx.flatMap fun x => siteAbsOps x.2 x.1).length) + (sites.length + 9)

theorem bindSitesOps_length (sites : List SiteJ) (root : Dig) :
    (bindSitesOps sites root).length = 2 + (sites.zipIdx.flatMap fun x => siteAbsOps x.2 x.1).length := by
  simp only [bindSitesOps, List.length_append, List.length_cons, List.length_nil]

theorem bindJOC_bounded (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig)
    (sites : List SiteJ) : (bindJOC (L := L) kJoint J evalSites outer root sites).Bounded (bindJB sites) := by
  unfold bindJOC bindJB
  cases outer.key with
  | none => trivial
  | some key =>
    dsimp only
    refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
    refine OC.Bounded.bind (jOpsOC_bounded _ _ _ (le_of_eq (bindSitesOps_length sites root))) fun t1 => ?_
    refine OC.Bounded.mono (q := sites.length + (1 + (8 + 0)))
      (OC.Bounded.bind (jcDrawFieldsOC_bounded t1 sites.length true) fun r => ?_) (by omega)
    rcases r with _ | ⟨ws, t2⟩
    · trivial
    · exact OC.Bounded.bind (jcNewOC_bounded _ _) fun _ =>
        OC.Bounded.bind (jOpsOC_bounded _ _ 8 (by simp [jointChildOps])) fun _ => jcRetB _

end Bind

/-! ## 2. The source columns and the first joint rung -/

section First

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- One opened source column (`srcCols`' step), for any source shape. -/
def srcStep (s : Shp) (point : List Fp2) (x : ℕ × Opened) (ok : Bool) : Option (ℕ × Fp2 × Fp2) :=
  if x.1 = x.2.pos then
    if ok = true then (srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words).map
      fun fu => (x.1, fu.1, fu.2)
    else none
  else none

theorem srcStepR_eq (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2)
    (x : ℕ × Opened) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticateR lr H tags s root x.1 x.2.col = true)
      let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = srcStep s point x (authenticateR lr H tags s root x.1 x.2.col) := by
  unfold srcStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticateR lr H tags s root x.1 x.2.col = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rcases srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words with _ | fu
      · rfl
      · rfl
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- **The source column loop** (`srcColsR lr`), each column's Merkle check asked. -/
def srcColsOC (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (authOC lo tags s root x.1 x.2.col).bind fun ok =>
      match srcStep s point x ok with
      | none => .ret none
      | some y => (srcColsOC tags s root point xs).bind fun r => .ret (r.map (y :: ·))

theorem srcColsOC_run_mapM (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (srcColsOC lo tags s root point xs).run G
      = xs.mapM fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH G) tags s root x.1 x.2.col = true)
          let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
          pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, srcStepR_eq, srcColsOC, OC.run_bind, authOC_run]
    rcases srcStep s point x (authenticateR lr (liftH G) tags s root x.1 x.2.col) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, srcColsOC_run_mapM G tags s root point xs, jcRet_run]
      rcases xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticateR lr (liftH G) tags s root x.1 x.2.col = true)
          let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
          pure (x.1, fu.1, fu.2) : (ℕ × Opened) → Option (ℕ × Fp2 × Fp2)) with _ | r
      · rfl
      · rfl

theorem srcColsOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) :
    (srcColsOC lo tags s root point (List.zip pos cols)).run G = srcColsR lr (liftH G) tags s root point pos cols := by
  rw [srcColsOC_run_mapM]
  rfl

theorem srcColsOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (srcColsOC lo tags s root point xs).Bounded ((lo.bd + s.codeLog) * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (lo.bd + s.codeLog) + (lo.bd + s.codeLog) * xs.length) ?_
      (by rw [List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (authOC_bounded lo tags s root x.1 x.2.col) fun ok => ?_
    rcases srcStep s point x ok with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (srcColsOC_bounded tags s root point xs) fun _ => jcRetB _)
        (by omega)

/-- The first joint rung's two opening absorbs. -/
def jfHeadOps (tgt sum : Fp2) : List Op :=
  [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
   .absorb (ascii "joint-classifier-fold-mask-sum") ([sum].flatMap Fp2.toBytes)]

theorem jfHead_ops (H : HIn → Dig) (child : Tr) (tgt sum : Fp2) :
    runOps H child (jfHeadOps tgt sum)
      = (child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
          (ascii "joint-classifier-fold-mask-sum") [sum] := by
  simp only [jfHeadOps, runOps, Tr.absorbFp2]

/-- **`firstJointR lr` as an oracle computation**, any joint geometry. -/
def firstJointOC (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2)
    (root : Dig) (fr : LaterP) : OC (QB L) Dig (Option Batch) :=
  jcOGuard (sites ≠ []) <|
  match claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => .ret none
  | some (tgt, ts) =>
    jcOGuard (fr.fold.rounds.length = C.geo.src.rowVars) <|
    jcOGuard (canon fr.fold.maskSum = true) <|
    (jOpsOC child (jfHeadOps tgt fr.fold.maskSum)).bind fun t0 =>
    jcOBind (jcDrawFieldOC t0 true) fun r1 =>
    jcOBind (jcFoldRoundsOC fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []) fun r2 =>
    (jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).bind fun t3 =>
    jcOBind (jcChIdxOC t3 C.geo.src.checks C.geo.src.domain) fun r3 =>
    jcOGuard (r3.1.length = fr.cols.length) <|
    jcOGuard (r3.1.length ≤ C.geo.src.checks) <|
    jcOBind (srcColsOC lo tags C.geo.src root r2.1 (List.zip r3.1 fr.cols)) fun gens =>
    jcOGuard (gens.length ≤ C.geo.src.checks) <|
    (jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true) fun r5 =>
    .ret (jcBatTail C.nttLog C.geo.src C.geo.src.maskWords C.geo.later.w2 r1.1 r2.1 ts true r5)

theorem firstJointOC_run (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) :
    (firstJointOC lo tags C sites child ws root fr).run G = firstJointR lr (liftH G) tags C sites child ws root fr := by
  unfold firstJointOC firstJointR
  dsimp only
  by_cases g1 : sites ≠ []
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  cases claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => rfl
  | some c =>
    obtain ⟨tgt, ts⟩ := c
    rw [jcOB_some]
    dsimp only
    by_cases g2 : fr.fold.rounds.length = C.geo.src.rowVars
    swap
    · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
      rfl
    rw [jcOGuard_pos _ g2, jcOG_pos _ g2]
    by_cases g3 : canon fr.fold.maskSum = true
    swap
    · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
      rfl
    rw [jcOGuard_pos _ g3, jcOG_pos _ g3, OC.run_bind, jOpsOC_run, jfHead_ops, jcOBind_run, jcDrawFieldOC_run]
    cases drawField (liftH G) ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2
        (liftH G) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true with
    | none => rfl
    | some r1 =>
      obtain ⟨eps, t1⟩ := r1
      rw [jcOB_some, jcOB_some]
      dsimp only
      rw [jcOBind_run, jcFoldRoundsOC_run]
      cases foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] with
      | none => rfl
      | some r2 =>
        obtain ⟨point, ptarget, t2, coeff⟩ := r2
        rw [jcOB_some, jcOB_some]
        dsimp only
        rw [OC.run_bind, jcAbOC_run, jcOBind_run, jcChIdxOC_run]
        cases hc : (t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns")
            fr.nextRoot.toList).challengeIndices (liftH G) C.geo.src.checks C.geo.src.domain with
        | none => rfl
        | some r3 =>
          obtain ⟨pos, t3⟩ := r3
          have hpl := jcChIdx_length _ _ _ _ _ _ hc
          rw [jcOB_some, jcOB_some]
          dsimp only
          by_cases g6 : pos.length = fr.cols.length
          swap
          · rw [jcOGuard_neg _ g6, jcOG_neg _ g6]
            rfl
          rw [jcOGuard_pos _ g6, jcOG_pos _ g6, jcOGuard_pos _ hpl, jcOBind_run, srcColsOC_run]
          cases hg : srcColsR lr (liftH G) tags C.geo.src root point pos fr.cols with
          | none => rfl
          | some gens =>
            have hgl : gens.length ≤ C.geo.src.checks := by
              have h1 := jcMapM_length _ _ _ hg
              rw [List.length_zip] at h1
              omega
            rw [jcOB_some, jcOB_some]
            rw [jcOGuard_pos _ hgl, OC.run_bind, jOpsOC_run, ← jointT3_ops, jcOBind_run, jcDrawsOC_run,
              jcFirstBatchW_eq]
            cases draws (liftH G) (jointT3 (liftH G) t3 ptarget gens) (ascii "joint-classifier-w2-bat-weights")
                ptarget gens true with
            | none => rfl
            | some r5 => rfl

/-- **The first joint rung's budget**, fixed by the source shape. -/
def firstJB (bd : ℕ) (s : Shp) : ℕ :=
  2 + (1 + (2 * s.rowVars + (1 + (s.checks + ((bd + s.codeLog) * s.checks
    + ((1 + 2 * s.checks) + ((2 + 2 * s.checks) + 0)))))))

theorem firstJointOC_bounded (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) :
    (firstJointOC lo tags C sites child ws root fr).Bounded (firstJB lo.bd C.geo.src) := by
  unfold firstJointOC firstJB
  refine jcOGuard_bounded _ fun _ => ?_
  cases claimBatch C.geo.src.rowVars C.geo.src.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => trivial
  | some c =>
    obtain ⟨tgt, ts⟩ := c
    dsimp only
    refine jcOGuard_bounded _ fun g2 => jcOGuard_bounded _ fun _ => ?_
    refine OC.Bounded.bind (jOpsOC_bounded (L := L) child _ 2 (by simp [jfHeadOps])) fun t0 => ?_
    refine jcOBind_bounded (jcDrawFieldOC_bounded (L := L) t0 true) fun r1 => ?_
    refine jcOBind_bounded (q := 2 * C.geo.src.rowVars) ?_ fun r2 => ?_
    · rw [← g2]
      exact jcFoldRoundsOC_bounded _ _ _ _ _
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t3 => ?_
    refine jcOBind_bounded (jcChIdxOC_bounded (L := L) t3 C.geo.src.checks C.geo.src.domain) fun r3 => ?_
    refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun hpl => ?_
    refine jcOBind_bounded (q := (lo.bd + C.geo.src.codeLog) * C.geo.src.checks) ?_ fun gens => ?_
    · refine (srcColsOC_bounded lo tags C.geo.src root r2.1 (List.zip r3.1 fr.cols)).mono ?_
      rw [List.length_zip]
      exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)
    refine jcOGuard_bounded _ fun hgl => ?_
    refine OC.Bounded.bind (t := 1 + 2 * C.geo.src.checks) ?_ fun t4 => ?_
    · exact jOpsOC_bounded _ _ _ (by rw [jointT3Ops_length]; omega)
    refine jcOBind_bounded (q := 2 + 2 * C.geo.src.checks) ?_ fun r5 => jcRetB _
    exact (jcDrawsOC_bounded (L := L) t4 _ r2.2.1 gens true).mono (by omega)

end First

/-! ## 3. The terminal absorb and the joint verifier -/

section Verify

variable {L : ℕ}

/-- **`absorbTerminal`** by two absorbs. -/
def absTermOC (parent terminal : Tr) : OC (QB L) Dig Tr :=
  jOpsOC parent [.absorb (ascii "b6b-checked-tower-terminal") terminal.state.toList,
    .absorb (ascii "b6b-checked-tower-draws") (le64 terminal.counter)]

theorem absTermOC_run (G : QB L → Dig) (parent terminal : Tr) :
    (absTermOC parent terminal).run G = absorbTerminal (liftH G) parent terminal := by
  rw [absTermOC, jOpsOC_run]
  simp only [runOps, absorbTerminal, Tr.absorbU64]

theorem absTermOC_bounded (parent terminal : Tr) : (absTermOC (L := L) parent terminal).Bounded 2 :=
  jOpsOC_bounded _ _ 2 (by simp)

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **`jointVerifyXR lr` as an oracle computation**: the wire decode (pure), the bind, the first joint rung, the
later chain, the terminal absorb. -/
def jointVerifyXOC (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) : OC (QB L) Dig (Option Tr) :=
  match decodeJoint C.geo bytes with
  | none => .ret none
  | some (fr, tail) =>
    jcOBind (bindJOC C.kJoint C.geo C.evalSites outer root sites) fun r =>
    jcOBind (firstJointOC lo tags C sites r.2.1 r.2.2 root fr) fun b2 =>
    jcOBind (laterChainOC lo tags C.nttLog C.geo.later fr.nextRoot b2 tail) fun terminal =>
    (absTermOC r.1 terminal).bind fun t => .ret (some t)

theorem jointVerifyXOC_run (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) :
    (jointVerifyXOC lo tags C outer root sites bytes).run G
      = jointVerifyXR lr (liftH G) tags C outer root sites bytes := by
  unfold jointVerifyXOC jointVerifyXR jointVerifyR
  cases decodeJoint C.geo bytes with
  | none => rfl
  | some d =>
    obtain ⟨fr, tail⟩ := d
    rw [jcOB_some]
    dsimp only
    rw [jcOBind_run, bindJOC_run]
    cases bindJoint (liftH G) C.kJoint C.geo C.evalSites outer root sites with
    | none => rfl
    | some r =>
      obtain ⟨trial, child, ws⟩ := r
      rw [jcOB_some, jcOB_some]
      dsimp only
      rw [jcOBind_run, firstJointOC_run]
      cases firstJointR lr (liftH G) tags C sites child ws root fr with
      | none => rfl
      | some b2 =>
        rw [jcOB_some, jcOB_some, jcOBind_run, laterChainOC_run]
        cases laterChainR lr (liftH G) tags C.nttLog C.geo.later fr.nextRoot b2 tail with
        | none => rfl
        | some terminal =>
          rw [jcOB_some, jcOB_some, OC.run_bind, absTermOC_run]
          rfl

/-- **The joint verifier's budget.** -/
def jointVB (bd : ℕ) (C : JointCfg) (sites : List SiteJ) : ℕ :=
  bindJB sites + (firstJB bd C.geo.src + (chainB bd C.geo.later + (2 + 0)))

theorem jointVerifyXOC_bounded (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) : (jointVerifyXOC lo tags C outer root sites bytes).Bounded (jointVB lo.bd C sites) := by
  unfold jointVerifyXOC jointVB
  cases decodeJoint C.geo bytes with
  | none => trivial
  | some d =>
    obtain ⟨fr, tail⟩ := d
    dsimp only
    exact jcOBind_bounded (bindJOC_bounded _ _ _ _ _ _) fun r =>
      jcOBind_bounded (firstJointOC_bounded lo _ _ _ _ _ _ _) fun b2 =>
        jcOBind_bounded (laterChainOC_bounded lo _ _ _ _ _ _) fun terminal =>
          OC.Bounded.bind (absTermOC_bounded _ _) fun _ => jcRetB _

end Verify

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at v2 a first joint rung with no claim site is refused with no query. -/
theorem ncFirstJoint_refuses (tags : Role → MTag) (C : JointCfg) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (G : QB 256 → Dig) :
    (firstJointOC (lrV2OC (L := 256)) tags C [] child ws root fr).run G = none := by
  have hn : ¬ (([] : List SiteJ) ≠ []) := by simp
  unfold firstJointOC
  rw [jcOGuard_neg _ hn]
  rfl

/-- At J (the installed joint source, `rows = 28`, `checks = 275`, `codeLog = 20`) the v2 first joint rung costs at most
`7167` queries: one leaf query plus a 20-node path per opened column. -/
theorem firstJB_v2_J (key : Dig) (nttLog : ℕ) :
    firstJB (lrV2OC (L := 256)).bd (ZK60.Lib.SegmentRun.JHonest.InstalledProducer.attachmentCfg key nttLog).geo.src
      = 7167 := by
  show firstJB 1 ZK60.Lib.SegmentRun.JHonest.OutWire.shield3bOutJointGeo.src = 7167
  decide

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig × ℕ
  premises x := x.2 = 21
  honestAccepts x := (∀ (tags : Role → MTag) (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP)
      (G : QB 256 → Dig), (firstJointOC (lrV2OC (L := 256)) tags
        (ZK60.Lib.SegmentRun.JHonest.InstalledProducer.attachmentCfg x.1 x.2) [] child ws root fr).run G = none)
    ∧ firstJB (lrV2OC (L := 256)).bd
        (ZK60.Lib.SegmentRun.JHonest.InstalledProducer.attachmentCfg x.1 x.2).geo.src = 7167

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig, 21), rfl, fun tags child ws root fr G => ncFirstJoint_refuses tags _ child ws root fr G,
    firstJB_v2_J zeroDig 21⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLJoint
