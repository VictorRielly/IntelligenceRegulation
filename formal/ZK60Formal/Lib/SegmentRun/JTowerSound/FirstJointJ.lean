/-
D102 step 7, lane J7 tower soundness (bridge B8; D63, profile J `w16b6j-dev-v1`):
**joint-tower first-rung census link (`FirstJointJ`)**, aligned to the shared `W2GoodJ` midpoint predicate of
`JRunWide.jopen_bound_wide` and `LaterJointJ.hLaterJ_inst`.

What is proved:
* §1 Installed joint-tower source and W2 shapes `sJ := shield3bOutJointGeo.src` and
  `s2J := shield3bOutJointGeo.later.w2`, with every width, check, row-variable, mask-word, pad, and fit inequality
  discharged by `decide`;
* §2 **`W2GoodJ`**: the exact shared midpoint predicate at `Vw2A` (`absAny` cut on `Adv.runLog`) for `s2J` at
  `entryAt`, matching `JRunWide.jopen_bound_wide` and `LaterJointJ`;
* §3 **`joint_first_of_runTrace`**: unpacks `RunAcc ∧ W2GoodJ ∧ ¬ WideOK` at the installed verifier (`entryAt`,
  `iJT`, `WireVerify.jointTower`) via `SigAd.adaptJT_verify`, `WireVerify.jointTower_verifyDecoded`,
  `jointVerifyX_ok_iff`, and `firstJoint_eq_some_iff`, producing the decoded joint attachment `(fr, tail)`, accepting
  `bindJoint` and `firstJoint` witnesses (claims batch, fold rounds, positions, `srcCols` Merkle-authenticated at
  `V.tags .joint`, `firstBatchW`), `BatchGood ... b2 (Vw2A ... (Adv.runLog G).2 fr.nextRoot)` from `W2GoodJ`, and a
  falsified wide site `c ∈ T.wc` (`¬ SiteTrue U ev (X G) c`);
* §4 **`gYP_joint_w2A`** and **`firstJoint_w2_recv`**: `cutAt_any_lbl` on `"joint-classifier-w2-root-before-source-columns"`
  plus `batchClaim_dotK` turn `W2GoodJ`'s `BatchGood` into the exact receiver equation
  `dotK U (firstW sJ wg ts sc eps point) (gYlog ... (Adv.runLog G).2 fr.nextRoot.toList) = tg.toK U`;
* §5 **`hFirstJ_of_cover`**: lifts any window/side-event cover of the unpacked `firstJoint` bad event into the exact
  `prH (RunAcc ∧ W2GoodJ ∧ ¬ WideOK) ≤ εJf` shape consumed by `JRunWide.jopen_bound_wide` / `Stages.lean`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRecvA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.JRunWide

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA (cutAt_any_lbl)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open scoped ENNReal

/-! ## 1. Installed joint-tower source and W2 shapes -/

/-- Installed joint-tower source shape and W2 shape (`OutWire.shield3bOutJointGeo`). -/
abbrev sJ : Shp := shield3bOutJointGeo.src
abbrev s2J : Shp := shield3bOutJointGeo.later.w2

theorem hsJ_role : sJ.role = .joint := rfl
theorem hnJ : 0 < sJ.width := by decide
theorem hcJ : 0 < sJ.checks := by decide
theorem hqJ : sJ.checks ≤ idxCnt sJ.checks sJ.checks * 4 := by decide
theorem hrowsJ : sJ.rows ≤ 2 ^ sJ.rowVars := by decide
theorem hmwJ : sJ.maskWords ≤ sJ.width := by decide
theorem hu2J : 1 + 2 * sJ.rowVars ≤ sJ.maskWords + sJ.pads := by decide
theorem h64J : sJ.width < 2 ^ 64 := by decide
theorem hhJ : sJ.codeLog ≤ 64 := by decide
theorem hfitJ : sJ.width + sJ.pads + (1 + 2 * sJ.rowVars) ≤ s2J.rows * s2J.width := by decide
theorem hn2J : 0 < s2J.width := by decide

/-! ## 2. Shared midpoint predicate `W2GoodJ` and `RunTrace.hJ` unpacking -/

section Defs

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (h64 : 64 ≤ L)
variable (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
  (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
  (Adv : OC (QB L) Dig (List (List UInt8))) (e2J : ℕ)

/-- **Joint-tower W2 goodness (`W2GoodJ`)** at the `absAny` cut on `Adv.runLog`: identical midpoint predicate between
the first-rung census link (`hFirstJ`) and the later-rungs bound (`LaterJointJ.hLaterJ_inst`). -/
def W2GoodJ (G : QB L → Dig) : Prop :=
  ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
      (iBT V G) (iJT V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 : Batch),
    decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
    bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws) →
    firstJoint (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2 →
    BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) b2
      (Vw2A V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)

/-- **Unpacked first-rung bad event for J's joint tower**: an accepted `RunTrace` whose joint attachment decodes,
passes `bindJoint`, `firstJoint` (all fold/position/Merkle-auth/`firstBatchW` steps), and `laterChain`, whose W2 batch
`b2` satisfies `BatchGood` at `Vw2A`, yet at least one wide site claim in `T.wc` is false of `X G`. -/
def JointFirstBad (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig) : Prop :=
  ∃ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 : Batch) (terminal : Tr),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail)
      ∧ bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws)
      ∧ firstJoint (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2
      ∧ laterChain (liftH G) V.tags V.nttLog shield3bOutJointGeo.later fr.nextRoot b2 tail = some terminal
      ∧ T.trF = absorbTerminal (liftH G) trial terminal
      ∧ T.wc ≠ []
      ∧ (∃ tgt ts, claimBatch sJ.rowVars sJ.width true [(0, T.wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts)
          ∧ fr.fold.rounds.length = sJ.rowVars ∧ canon fr.fold.maskSum = true
          ∧ ∃ eps t1, drawField (liftH G)
              ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
                (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1)
          ∧ ∃ point ptarget t2 c', foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c')
          ∧ ∃ pos t3, Tr.challengeIndices (liftH G)
              (t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
              sJ.checks sJ.domain = some (pos, t3)
          ∧ pos.length = fr.cols.length
          ∧ ∃ gens, srcCols (liftH G) V.tags sJ T.root point pos fr.cols = some gens
          ∧ firstBatchW (liftH G) V.nttLog sJ sJ.maskWords s2J (jointT3 (liftH G) t3 ptarget gens)
              (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2)
      ∧ BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2A V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)
      ∧ ¬ WideTrue U ev (X G) T.wc

/-- **Unpacking `RunAcc ∧ W2GoodJ ∧ ¬ WideTrue`** at the installed joint tower verifier (`entryAt`, `iJT`,
`WireVerify.jointTower`). -/
theorem joint_first_of_runTrace (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (G : QB L → Dig)
    (hW2 : W2GoodJ U h64 key domain V base hw s Ic Adv e2J G)
    (hbad : ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G), WideTrue U ev (X G) T.wc) :
    JointFirstBad U h64 key domain V base hw s Ic Adv e2J ev X G := by
  push Not at hbad
  obtain ⟨T, hnw⟩ := hbad
  have hJT : ZK60.B6b.jointVerify (iJT V G) T.root T.wc T.proof T.tr2 = some T.trF := T.hJ
  have hdecEx : ∃ fr tail, decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) := by
    have h1 := hJT
    change ZK60.B6b.jointVerify (adaptJT shield3bOutJointGeo (wireJointTowerPub (liftH G) V))
      T.root T.wc T.proof T.tr2 = some T.trF at h1
    unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify adaptJT at h1
    rcases hd : decodeJoint shield3bOutJointGeo T.proof with _ | ⟨fr, tail⟩
    · simp [hd] at h1
    · exact ⟨fr, tail, rfl⟩
  obtain ⟨fr, tail, hdec⟩ := hdecEx
  have hAtt := adaptJT_verify shield3bOutJointGeo (wireJointTowerPub (liftH G) V) T.root T.wc
    ⟨T.proof, fr, tail⟩ T.tr2 hdec
  have hEq : ZK60.B6b.jointVerify (iJT V G) T.root T.wc T.proof T.tr2
      = jointVerifyX (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.tr2 T.root T.wc T.proof := by
    change ZK60.B6b.jointVerify (adaptJT shield3bOutJointGeo (wireJointTowerPub (liftH G) V))
      T.root T.wc T.proof T.tr2 = _
    rw [hAtt]
    exact WireVerify.jointTower_verifyDecoded (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog)
      T.tr2 T.root T.wc ⟨T.proof, fr, tail⟩ hdec
  rw [hEq] at hJT
  obtain ⟨fr', tail', trial, child, ws, b2, terminal, hdec', hbind, hfirst, hlater, hterm⟩ :=
    (jointVerifyX_ok_iff (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.tr2 T.root T.wc T.proof T.trF).mp hJT
  dsimp only [attachmentCfg] at hdec' hbind hlater
  rw [hdec] at hdec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl⟩ := hdec'
  have hbg := hW2 T fr tail trial child ws b2 hdec hbind hfirst
  have hfj := (firstJoint_eq_some_iff (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr b2).mp
    hfirst
  dsimp only [attachmentCfg] at hfj
  exact ⟨T, fr, tail, trial, child, ws, b2, terminal, hdec, hbind, hfirst, hlater, hterm, hfj.1, hfj.2, hbg, hnw⟩

end Defs

/-! ## 3. W2 receiver identity for `firstJoint` at `Vw2A` -/

section Recv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
variable {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L)

/-- **The W2 message reader for `firstJoint`** (cutting at `"joint-classifier-w2-root-before-source-columns"`, then
re-cutting label-free inside `Vw2A`) equals the decoded `Vw2A` table of `A.runLog G` at `r`. -/
theorem gYP_joint_w2A {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig) (e2J : ℕ) :
    ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
      (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars) (ljCol s2J.width s2J.pads hn2J)
        s2J.width (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows))
      (proverLog A ((A.runLog G).2 ++ R)) r.toList
      = fun n => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
          (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (A.runLog G).2 r)
          (rowBits s2J.rowVars (n / s2J.width)) (ljCol s2J.width s2J.pads hn2J (n % s2J.width)) := by
  rw [proverLog_runLog]
  unfold ZK60.B6b.gYlog
  rw [digOf?_toList]
  show (fun n => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
      (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows
        (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2) r)
      (rowBits s2J.rowVars (n / s2J.width)) (ljCol s2J.width s2J.pads hn2J (n % s2J.width))) = _
  have hc : Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows
      (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2) r
      = Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (A.runLog G).2 r := by
    show ZK60.Lib.SegmentRun.JTowerSound.LaterXCol.xLat tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows
        (cutAt ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.absAny r
          (cutAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) r (A.runLog G).2)) r
      = ZK60.Lib.SegmentRun.JTowerSound.LaterXCol.xLat tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows
        (cutAt ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.absAny r (A.runLog G).2) r
    rw [cutAt_any_lbl]
  rw [hc]

/-- **Receiver claim identity for `firstJoint` from `W2GoodJ`**: `BatchGood` of `b2` on `Vw2A` gives `dotK` of the
outgoing `firstW` weights against the `gYlog` W2 message equal to `tg.toK U`. -/
theorem firstJoint_w2_recv {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig)
    (e2J : ℕ) (wg : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) (tg : Fp2) (b2 : Batch)
    (hwt : b2.weights = firstW sJ wg ts sc eps point) (htg : b2.target = tg) (hwd : b2.width = s2J.width)
    (hl : b2.weights.length = b2.rows * b2.width)
    (hbg : BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) b2
      (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (A.runLog G).2 r)) :
    dotK U (firstW sJ wg ts sc eps point)
      (ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
        (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars) (ljCol s2J.width s2J.pads hn2J)
          s2J.width (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows))
        (proverLog A ((A.runLog G).2 ++ R)) r.toList) = tg.toK U := by
  rw [gYP_joint_w2A U tags h64 A G R r e2J, ← hwt, ← htg]
  have hdot := ZK60.Lib.SegmentRun.JTowerSound.LaterNext.batchClaim_dotK U b2
    (fun r' c' => decodeRows (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J
      (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (A.runLog G).2 r)
      (rowBits s2J.rowVars r') (ljCol s2J.width s2J.pads hn2J c')) hl
  rw [hwd] at hdot
  exact hdot.symm.trans hbg.2

end Recv

/-! ## 4. Probability lift to `hFirstJ` shape -/

section Bound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (h64 : 64 ≤ L)
variable (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
  (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
  (Adv : OC (QB L) Dig (List (List UInt8))) (e2J : ℕ)

/-- **Probability lift for `hFirstJ`**: any event `Ev` covering `JointFirstBad` (the unpacked `firstJoint` witness +
`W2GoodJ` + falsified wide site) with probability at most `εJf` yields the exact `hFirstJ` bound of
`JRunWide.jopen_bound_wide`. -/
theorem hFirstJ_of_cover (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (Ev : (QB L → Dig) → Prop) (εJf : ℝ≥0∞)
    (hcov : ∀ G, JointFirstBad U h64 key domain V base hw s Ic Adv e2J ev X G → Ev G)
    (hEv : prH Ev ≤ εJf) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G
      ∧ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
            (iBT V G) (iJT V G) blocks (Adv.run G), WideTrue U ev (X G) T.wc) ≤ εJf := by
  refine (MeasureTheory.measure_mono ?_).trans hEv
  rintro G ⟨-, hW2, hbad⟩
  exact hcov G (joint_first_of_runTrace U h64 key domain V base hw s Ic Adv e2J ev X G hW2 hbad)

end Bound

/-! ## 5. Fixtures and non-vacuity -/

section NonVac

/-- **Witness**: a zero-valued site with no terms satisfies `SiteTrue`. -/
theorem fxSite_true :
    SiteTrue (1 : GF) (fun _ _ _ _ => 0) (fun _ => 0) ⟨true, some 0, Fp2.zero, []⟩ := by
  simp [SiteTrue, Fp2.toK_zero]

/-- **Failure fixture**: a unit-valued site with no terms fails `SiteTrue` (`1 ≠ 0` in `GF`). -/
theorem fxSite_false :
    ¬ SiteTrue (1 : GF) (fun _ _ _ _ => 0) (fun _ => 0) ⟨true, some 0, Fp2.one, []⟩ := by
  simp [SiteTrue, Fp2.toK_one]

/-- The component's non-vacuity (gate convention): installed joint-tower shape bounds (`hfitJ`, `hu2J`), true site
(`fxSite_true`), and falsified site (`fxSite_false`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ SiteTrue (1 : GF) (fun _ _ _ _ => 0) (fun _ => 0) ⟨true, some 0, Fp2.one, []⟩
  honestAccepts _ := SiteTrue (1 : GF) (fun _ _ _ _ => 0) (fun _ => 0) ⟨true, some 0, Fp2.zero, []⟩
    ∧ sJ.width + sJ.pads + (1 + 2 * sJ.rowVars) ≤ s2J.rows * s2J.width

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxSite_false, ⟨fxSite_true, hfitJ⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ
