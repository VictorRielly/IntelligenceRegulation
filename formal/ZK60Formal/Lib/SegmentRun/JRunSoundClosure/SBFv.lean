/-
Profile J v2 (D109), lane J7b, the later-facts provider (`SBXm.LaterFactsESG`), part 1: **the first-rung values
`LaterFirstVals` from an accepted first rung**, generic in the first-rung reader `J` (any `JFirst` whose fold count,
check count and code size are the source shape's) and in the claim-terms reader `tsOf` (one reader fact: at the
statement `xθ` it returns the first rung's claim terms).

* `foldRounds_pt_len` (the fold point grows by one coordinate per round), `mapM_fstK` (a `mapM` keeping first
  coordinates keeps them), **`srcColsR_fst`** (the accepted source columns' generators sit at the drawn positions);
* **`lfv_of_bat`** (generic): an accepted first-rung BAT (`firstBatchW`) after a challenge `ε`, a fold, and a position
  draw gives a `LaterFirstVals` record whose fields are those run values;
* **`lfv_fjR`** (the census): an accepting `firstJointR lr` at `attachmentCfg kJoint nttLog` gives a
  `LaterFirstVals J nttLog sJ sJ.maskWords tsOf s2J L b2 G` with the transcript before `ε`, the fold rounds, the W2
  root absorb, the source columns, the BAT label and the three read messages (`fpB [maskSum]`, the W2 root bytes,
  `scalar,ordered-source-and-u`) named, so the chain facts (`hrd`, `hcx`) can be stated at them.

Premises: the reader shape equalities `J.kr = sJ.rowVars`, `J.t = sJ.checks`, `J.h = sJ.codeLog` (at the census
reader `SBHrC.jfJC .. sJ .. sJ.rowVars ..` all three hold by `rfl`) and the reader fact `hR` (the reader returns the
claim terms of the run's own claim batch; it is the reader instance's obligation, discharged where the reader is
fixed). None carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `mapM_fstK` on a concrete list keeping first coordinates; failure
control: the same list's second coordinates differ from its first.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdAcc
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFv

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFirstVals)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J hfitJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjChSJ (firstJointR_decompose)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule srcColsR firstJointR)

/-! ## 1. Small run facts -/

section Small

variable (H : HIn → Dig)

/-- **The fold point grows by one coordinate per round.** -/
theorem foldRounds_pt_len : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2)
    (r : List Fp2 × Fp2 × Tr × List Fp2), TowerExec.foldRounds H ms pt tgt t c = some r → r.1.length = pt.length + ms.length
  | [], pt, tgt, t, c, r, h => by
    rw [TowerExec.foldRounds] at h
    cases h
    simp
  | m :: ms, pt, tgt, t, c, r, h => by
    rw [TowerExec.foldRounds] at h
    split at h
    · rename_i x tgt' t' _
      have := foldRounds_pt_len ms (pt ++ [x]) tgt' t' (shrink c x) r h
      rw [this]
      simp
      omega
    · cases h

/-- A `mapM` whose every output keeps its input's first coordinate keeps the list of first coordinates. -/
theorem mapM_fstK {α β γ : Type} (f : α × β → Option (α × γ)) (hf : ∀ x y, f x = some y → y.1 = x.1) :
    ∀ (l : List (α × β)) (r : List (α × γ)), l.mapM f = some r → r.map Prod.fst = l.map Prod.fst
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, rs, hrs, rfl⟩ := h
    simp only [List.map_cons, hf a b hb, mapM_fstK f hf l rs hrs]

/-- **The accepted source columns' generators sit at the drawn positions.** -/
theorem srcColsR_fst (lr : LeafRule) (tags : Role → MTag) (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ)
    (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : srcColsR lr H tags s root point pos cols = some gens) : gens.map Prod.fst = pos := by
  unfold srcColsR at h
  have h1 := mapM_fstK _ (fun x y hy => by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hy
    rfl) _ gens h
  rw [h1, List.map_fst_zip (Nat.le_of_eq hl)]

end Small

/-! ## 2. The first-rung values, generic -/

section Gen

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]

/-- **THE FIRST-RUNG VALUES FROM AN ACCEPTED BAT** (generic in `J`, the shapes and the reader): a challenge `ε` on
`T`, the fold from `x0`, the position draw on `tw`, generators at the positions and an accepted `firstBatchW` give a
`LaterFirstVals` record with exactly these values. -/
theorem lfv_of_bat (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (nttLog : ℕ) (s : Shp) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm) (s2 : Shp) {L : ℕ} (b2 : Batch) (G : QB L → Dig)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 (liftH G) = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr)
    (c' : List Fp2) (hfr : TowerExec.foldRounds (liftH G) rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices (liftH G) J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (ts : List WTerm) (hbat : firstBatchW (liftH G) nttLog s mw s2 t5 label eps ptarget point ts gens z = some b2)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K)) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8) :
    ∃ fv : LaterFirstVals J nttLog s mw tsOf s2 L b2 G,
      fv.T = T ∧ fv.rounds = rounds ∧ fv.eps = eps ∧ fv.t1 = t1 ∧ fv.x0 = x0 ∧ fv.point = point
      ∧ fv.ptarget = ptarget ∧ fv.t2 = t2 ∧ fv.tw = tw ∧ fv.pos = pos ∧ fv.t3 = t3 ∧ fv.t5 = t5
      ∧ fv.label = label ∧ fv.gens = gens ∧ fv.z = z ∧ fv.ts = ts ∧ fv.xθ = xθ ∧ fv.m0 = m0 ∧ fv.w2 = w2
      ∧ fv.mb = mb := by
  obtain ⟨sc, tg, ps, t', w0, hd, hg, hb⟩ :=
    firstBatchW_eq (liftH G) nttLog s mw s2 t5 label eps ptarget point ts gens z b2 hbat
  subst hb
  exact ⟨⟨T, rounds, hkr, eps, t1, heps, x0, point, ptarget, t2, c', hfr, tw, pos, t3, hpos, t5, label, gens, hgf,
    z, sc, tg, ps, t', hd, w0, hg, hm, xθ, ts, hts, m0, w2, mb, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The census instance: the joint first rung -/

/-- **THE CENSUS FIRST-RUNG VALUES**: an accepting `firstJointR lr` (any leaf rule, any `kJoint`, `nttLog`) gives a
`LaterFirstVals` record at every reader `J` with the source shape's fold count, check count and code size, every
claim-terms reader `tsOf` and statement `xθ` at which the reader returns the run's claim terms (`hR`). The record's
transcript before `ε` is the child after the fold-target and mask-sum absorbs, its rounds are the proof's fold rounds,
`tw` is the W2 root absorb after the fold, the generators are the accepted source columns', `t5` is `jointT3`'s, the
BAT label is the census's and the three read messages are the mask sum's bytes, the W2 root's bytes and
`scalar,ordered-source-and-u`. -/
theorem lfv_fjR (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (hkr : J.kr = sJ.rowVars) (ht : J.t = sJ.checks)
    (hh : J.h = sJ.codeLog) {L : ℕ} (G : QB L → Dig) (lr : LeafRule) (tags : Role → MTag) (kJoint : Dig)
    (nttLog : ℕ) (wc : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (b2 : Batch)
    (h : firstJointR lr (liftH G) tags (attachmentCfg kJoint nttLog) wc child ws root fr = some b2)
    (tsOf : SxF × (Qc → K) → List WTerm) (xθ : SxF × (Qc → K))
    (hR : ∀ tgt ts, claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws
      = some (tgt, ts) → tsOf xθ = ts) :
    ∃ (tgt : Fp2) (fv : LaterFirstVals J nttLog sJ sJ.maskWords tsOf s2J L b2 G),
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, fv.ts)
      ∧ fv.T = (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
          (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
      ∧ fv.rounds = fr.fold.rounds
      ∧ fv.x0 = fr.fold.maskSum.add (fv.eps.mul tgt)
      ∧ fv.tw = fv.t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
      ∧ fv.pos.length = fr.cols.length
      ∧ srcColsR lr (liftH G) tags sJ root fv.point fv.pos fr.cols = some fv.gens
      ∧ fv.t5 = jointT3 (liftH G) fv.t3 fv.ptarget fv.gens
      ∧ fv.label = ascii "joint-classifier-w2-bat-weights"
      ∧ fv.z = true
      ∧ fv.xθ = xθ
      ∧ fv.m0 = fpB [fr.fold.maskSum]
      ∧ fv.w2 = fr.nextRoot.toList
      ∧ fv.mb = ascii "scalar,ordered-source-and-u" := by
  obtain ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens, -, hcb, hrd, -, hdf, hfl, hch, hpl, hsc, hbat⟩ :=
    firstJointR_decompose lr (liftH G) tags nttLog kJoint wc child ws root fr b2 h
  set T0 := (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
    (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum] with hT0
  have heps : T0.challengeFp2 (liftH G) = (eps, t1) := by
    have e : drawField (liftH G) T0 true = some (T0.challengeFp2 (liftH G)) := rfl
    rw [e] at hdf
    exact Option.some.inj hdf
  have hpos : (t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns")
      fr.nextRoot.toList).challengeIndices (liftH G) J.t (2 ^ J.h) = some (pos, t3') := by
    rw [ht, hh]
    exact hch
  have hgf : gens.map Prod.fst = pos := srcColsR_fst (liftH G) lr tags sJ root point pos fr.cols gens hpl hsc
  have hm : sJ.width + sJ.pads + (1 + 2 * point.length) ≤ s2J.rows * s2J.width := by
    have hl := foldRounds_pt_len (liftH G) fr.fold.rounds [] _ t1 [] (point, ptarget, t2, c') hfl
    simp only [List.length_nil, Nat.zero_add] at hl
    rw [hl, hrd]
    exact hfitJ
  obtain ⟨fv, e1, e2, e3, -, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20⟩ :=
    lfv_of_bat J nttLog sJ sJ.maskWords tsOf s2J b2 G T0 fr.fold.rounds (hrd.trans hkr.symm) eps t1 heps _ point
      ptarget t2 c' hfl _ pos t3' hpos _ (ascii "joint-classifier-w2-bat-weights") gens hgf true ts hbat hm xθ
      (hR tgt ts hcb) (fpB [fr.fold.maskSum]) fr.nextRoot.toList (ascii "scalar,ordered-source-and-u")
  refine ⟨tgt, fv, by rw [e16]; exact hcb, e1, e2, by rw [e5, e3], by rw [e9, e8], by rw [e10]; exact hpl,
    by rw [e6, e10, e14]; exact hsc, by rw [e12, e11, e7, e14], e13, e15, e17, e18, e19, e20⟩

end Gen

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `mapM_fstK` on a concrete list (first coordinates kept); failure control: the same
list's second coordinates differ from its first. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ)
  premises l := l = [(1, 2), (3, 4)]
  honestAccepts l := (l.mapM (fun x : ℕ × ℕ => some (x.1, x.2 + 1))).map (·.map Prod.fst) = some (l.map Prod.fst)
    ∧ l.map Prod.fst ≠ l.map Prod.snd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[(1, 2), (3, 4)], rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFv
