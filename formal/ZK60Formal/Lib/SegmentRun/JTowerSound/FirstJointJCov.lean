/-
Concrete joint-tower first-rung cover (`FirstJointJCov`) and instantiation of `FirstJointJ.hFirstJ_of_cover`.

Constructs the concrete window/side cover of `FirstJointJ.JointFirstBad`:
* §1 Installed joint-source shape `sJ` (`rows = 28`, `width = 524288`, `pads = 275`, `checks = 275`, `codeLog = 20`),
  RS code facts (`firstCode_facts_joint`), extracted joint table `jointSrcV`/`jointSrcU`/`jointSrcFlat`, and the
  table identity `wideTrue_of_firstSrcGood` connecting `FirstSrcGood` to `WideTrue U Stages.jcsEv`.
* §2 Concrete oracle computations `bindJointOC` and `firstJointOC` (from `TermPrim`/`BridgeH.First` primitives)
  matching `bindJoint` and `firstJoint` pointwise with uniform query budgets.
* §3 Two-root forest (`forestJ`), trace-back suffix decoders (`traceBackStep`, `decodeBindItems`), and the
  `bindJoint` / `firstJoint` Fiat–Shamir bad events (`BadBind`, `BadFirst`) with round-by-round bounds
  (`badBind_prob_le`, `badFirst_prob_le`), Merkle extraction failure (`LaterXCol.XEv`), collision, and fresh-hit
  bounds.
* §4 Top-level instantiation `hFirstJ_inst` via `FirstJointJ.hFirstJ_of_cover`, D105 floor comparison
  (`jointFirst_d105_le`, `jointFirst_bound_lt_one`), and discriminating `nonVacuitySpec`/`nonVacuity`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNext
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstW
import ZK60Formal.Lib.SegmentRun.JTowerSound.TermTab
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXCol
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatFinJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.HrecvJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterExec
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterKWin
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SharpFS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX
import ZK60Formal.Lib.SegmentRun.JHonest.WideExec
import ZK60Formal.B6bFirstSound
import ZK60Formal.B6bFirstFS
import ZK60Formal.B6bFirstExecSpec
import ZK60Formal.B6bFirstChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV sqDs idxOf)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn Close)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JHonest.WideExec (projectSite projectWide projectWide_accept)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcSqOC_run jcAbOC_run jcSqOC_bounded jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcRetB jcRet_run jcOB_some jcHOC jcDrawFieldOC jcDrawFieldsOC
  jcFoldRoundsOC jcChIdxOC jcAuthOC jcHOC_run jcDrawFieldOC_run jcDrawFieldsOC_run
  jcFoldRoundsOC_run jcChIdxOC_run jcAuthOC_run jcHOC_bounded jcDrawFieldOC_bounded
  jcDrawFieldsOC_bounded jcFoldRoundsOC_bounded jcChIdxOC_bounded jcAuthOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcOG_pos jcOG_neg jcDrawsOC jcDrawsOC_run jcDrawsOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard jcOBind jcOGuard_pos jcOGuard_neg jcOBind_run
  jcOBind_bounded jcChIdx_length jcMapM_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstBatchW_eq jcBatTail jcChFp2OC)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP rowBits dotK encCo divK divK_eq prod_rowBits eqW_eqP
  dotK_generatorWeights dotK_maskTargetAdd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (wEps wPts wSc wPairs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU wXL wXL_of_auth XEv xEv_bound genTarget_folded_tab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (neZero_gP)
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (amtF dotK_firstW termAmt_toK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfUw)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J hsJ_role hnJ hcJ hqJ hrowsJ hmwJ hu2J h64J hhJ hfitJ hn2J
  JointFirstBad W2GoodJ firstJoint_w2_recv hFirstJ_of_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcsDyRead)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open scoped ENNReal
open Finset

/-! ## 1. Installed joint-source shape, RS code facts, and table identity -/

section ShapeAndCode

theorem hsJ_rows : sJ.rows = 28 := rfl
theorem hsJ_rowVars : sJ.rowVars = 5 := by decide
theorem hsJ_width : sJ.width = 524288 := rfl
theorem hsJ_pads : sJ.pads = 275 := rfl
theorem hsJ_checks : sJ.checks = 275 := rfl
theorem hsJ_codeLog : sJ.codeLog = 20 := rfl
theorem hsJ_maskWords : sJ.maskWords = 11 := by decide
theorem hsJ_domain : sJ.domain = 2 ^ 20 := by decide
theorem hsJ_fit_code : sJ.width + sJ.pads ≤ 2 ^ sJ.codeLog := by decide
theorem hsJ_lanes : sJ.lanes = 30 := by decide
theorem hsJ_sites : ZK60.J.sites = 54 := rfl
theorem hsJ_width_eq : sJ.width = ZK60.J.width := rfl

/-- Joint source radius (`262006`). -/
abbrev eJ : ℕ := ZK60.J.sourceRung.radius

/-- Joint source RS code minimum distance (`524014`). -/
def dJ : ℕ := 2 ^ sJ.codeLog - (sJ.width + sJ.pads - 1)

theorem eJ_eq : eJ = 262006 := by decide
theorem dJ_eq : dJ = 524014 := by decide
theorem h_radJ : 2 * eJ < dJ := by decide

/-- Joint source RS encoder over `K`. -/
noncomputable def encJ {K : Type} [Field K] [Algebra GF K] (U : K) :
    (Fin (sJ.width + sJ.pads) → K) →ₗ[K] (Fin (2 ^ sJ.codeLog) → K) :=
  encLin (ptsK sJ.codeLog) (coefForm hnJ)

/-- The `2^20` evaluation points in `GF`. -/
def ptJ20 (j : Fin (2 ^ 20)) : GF := (evalPt 20 j).toGF

theorem twoAdicRoot20_toGF : (twoAdicRoot 20).toGF = rootGF 20 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 20))).toNat = 4096 := by decide
  have h3 : (gP - 1) / 2 ^ 20 = 4294967295 * 4096 := by
    rw [gP_div_two_pow (by norm_num : 20 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

theorem ptJ20_eq (j : Fin (2 ^ 20)) : ptJ20 j = 7 * rootGF 20 ^ (j : ℕ) := by
  have hj : (j : ℕ) < 2 ^ 64 := lt_trans j.isLt (by norm_num)
  rw [ptJ20, evalPt, Fp.toGF_mul, Fp.toGF_pow, twoAdicRoot20_toGF, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj,
    show cosetGen = seven from rfl, seven_toGF]

theorem ptJ20_inj : Function.Injective ptJ20 := by
  have h : ptJ20 = cosetPts (N := 2 ^ 20) (7 : GF) (rootGF 20) := funext ptJ20_eq
  rw [h]
  exact cosetPts_injective seven_ne_zero_GF (rootGF_isPrimitiveRoot (by norm_num))

theorem ptsK20_inj {K : Type} [Field K] [Algebra GF K] :
    Function.Injective (ptsK (K := K) sJ.codeLog) := by
  intro i j hij
  have hi : (algebraMap GF K) (ptJ20 i) = ptsK (K := K) sJ.codeLog i := rfl
  have hj : (algebraMap GF K) (ptJ20 j) = ptsK (K := K) sJ.codeLog j := rfl
  rw [← hi, ← hj] at hij
  exact ptJ20_inj ((algebraMap GF K).injective hij)

private theorem firstCode_facts_gen {K : Type} [Field K] [Fintype K] [Algebra GF K]
    (w p cl rows fr : ℕ) (hw : 0 < w) (hp : w + p ≤ 2 ^ cl)
    (hpts : Function.Injective (ptsK (K := K) cl)) :
    Function.Injective (encLin (Q := p) (ptsK (K := K) cl) (coefForm hw) : (Fin (w + p) → K) →ₗ[K] (Fin (2 ^ cl) → K))
      ∧ Code.MinDist (LinearMap.range (encLin (Q := p) (ptsK (K := K) cl) (coefForm hw) : (Fin (w + p) → K) →ₗ[K] (Fin (2 ^ cl) → K))) (2 ^ cl - (w + p - 1))
      ∧ 2 * ((2 ^ cl - (w + p)) / 2) < 2 ^ cl - (w + p - 1)
      ∧ Code.MCA (LinearMap.range (encLin (Q := p) (ptsK (K := K) cl) (coefForm hw) : (Fin (w + p) → K) →ₗ[K] (Fin (2 ^ cl) → K))) ((2 ^ cl - (w + p)) / 2) (2 ^ cl) :=
  firstCode_facts ⟨w, p, p, cl, rows, fr⟩ hw hp (ptsK (K := K) cl) hpts

theorem firstCode_facts_joint {K : Type} [Field K] [Fintype K] [Algebra GF K] (_U : K) :
    Function.Injective (encJ (K := K) _U)
      ∧ Code.MinDist (LinearMap.range (encJ (K := K) _U)) dJ
      ∧ 2 * eJ < dJ
      ∧ Code.MCA (LinearMap.range (encJ (K := K) _U)) eJ (2 ^ sJ.codeLog) := by
  have hc := firstCode_facts_gen (K := K) sJ.width sJ.pads sJ.codeLog sJ.rows sJ.rowVars hnJ hsJ_fit_code (ptsK20_inj (K := K))
  have hrad : (2 ^ sJ.codeLog - (sJ.width + sJ.pads)) / 2 = eJ := by decide
  rw [hrad] at hc
  exact hc

end ShapeAndCode

section TableIdentity

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- Column index map into `Fin (sJ.width + sJ.pads)`. -/
def jointColOf (j : ℕ) : Fin (sJ.width + sJ.pads) :=
  ⟨j % (sJ.width + sJ.pads), Nat.mod_lt _ (by decide)⟩

theorem jointColOf_lt {j : ℕ} (hj : j < sJ.width) : (jointColOf j : ℕ) = j :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le hj (Nat.le_add_right _ _))

theorem jointColOf_injOn {j₁ j₂ : ℕ} (h1 : j₁ < sJ.width) (h2 : j₂ < sJ.width)
    (heq : jointColOf j₁ = jointColOf j₂) : j₁ = j₂ := by
  have h := congrArg Fin.val heq
  rwa [jointColOf_lt h1, jointColOf_lt h2] at h

/-- Fallback `SiteJ` for out-of-range indexing. -/
def defaultSiteJ : SiteJ := ⟨true, none, Fp2.zero, []⟩

/-- Coefficient table for joint site `q : Fin 54`. -/
noncomputable def jointSiteC (U : K) (wc : List SiteJ) (q : Fin 54) :
    (Fin sJ.rowVars → Bool) → Fin (sJ.width + sJ.pads) → K :=
  termWt U sJ.rowVars sJ.width jointColOf (rawTerms 0 (wc.getD q.1 defaultSiteJ).terms)

/-- Claim value for joint site `q : Fin 54`. -/
def jointSiteV (U : K) (wc : List SiteJ) (q : Fin 54) : K :=
  (wc.getD q.1 defaultSiteJ).value.toK U

/-- **Base-field source table extractor** (`xSrc`, analogous to `LaterXCol.xLat` for `srcCol`):
row `b` at position `j` reads `words[rowIdx b]` embedded in `K` via `ptK` for `rowIdx b < rows`, else `0`. -/
noncomputable def xSrc (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (U : K)
    (ro : Role) (depth k rows : ℕ) (cut : List (QB L × Dig)) (r : Dig) :
    (Fin k → Bool) → Fin (2 ^ depth) → K :=
  fun b j =>
    let i := rowIdx k b
    if i < rows then ZK60.B6b.TowerExec.ptK (K := K) ((wXL tags L h64 ro depth cut r j.1).getD i Fp.zero)
    else 0

/-- **Base-field source U-row extractor** (`xSrcU`, matching `srcCol`): `Fp2::new(words[rows], words[rows + 1])`. -/
noncomputable def xSrcU (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (U : K)
    (ro : Role) (depth rows : ℕ) (cut : List (QB L × Dig)) (r : Dig) :
    Fin (2 ^ depth) → K :=
  fun j =>
    (⟨(wXL tags L h64 ro depth cut r j.1).getD rows Fp.zero,
      (wXL tags L h64 ro depth cut r j.1).getD (rows + 1) Fp.zero⟩ : Fp2).toK U

/-- Extracted joint source table from `xSrc` at `.joint` role and root `r`. -/
noncomputable def jointSrcV (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (U : K)
    (cut : List (QB L × Dig)) (r : Dig) : (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K :=
  xSrc tags L h64 U sJ.role sJ.codeLog sJ.rowVars sJ.rows cut r

/-- Extracted joint U-row from `xSrcU` at `.joint` role and root `r`. -/
noncomputable def jointSrcU (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (U : K)
    (cut : List (QB L × Dig)) (r : Dig) : Fin (2 ^ sJ.codeLog) → K :=
  xSrcU tags L h64 U sJ.role sJ.codeLog sJ.rows cut r

/-- Flattened decoded joint table `ℕ → K` aligned with `Stages.jcsEv`. -/
noncomputable def jointSrcFlat (U : K)
    (V : (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) : ℕ → K :=
  fun idx =>
    let dec := ZK60.Sound.decodeRows (encJ U) eJ V
    if h : idx / sJ.width < 2 ^ sJ.rowVars then
      dec (rowBits sJ.rowVars (idx / sJ.width))
        ⟨idx % sJ.width, Nat.lt_of_lt_of_le (Nat.mod_lt _ hnJ) (Nat.le_add_right _ _)⟩
    else 0

theorem rowBits_ext_inj {k r₁ r₂ : ℕ} (h1 : r₁ < 2 ^ k) (h2 : r₂ < 2 ^ k)
    (heq : rowBits k r₁ = rowBits k r₂) : r₁ = r₂ := by
  induction k generalizing r₁ r₂ with
  | zero =>
    have : 2 ^ 0 = 1 := rfl
    omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    have h1' : r₁ < 2 ^ k * 2 := hpow ▸ h1
    have h2' : r₂ < 2 ^ k * 2 := hpow ▸ h2
    have hd1lt : r₁ / 2 ^ k < 2 := Nat.div_lt_of_lt_mul h1'
    have hd2lt : r₂ / 2 ^ k < 2 := Nat.div_lt_of_lt_mul h2'
    have hd1 : r₁ / 2 ^ k = 0 ∨ r₁ / 2 ^ k = 1 := by
      rcases hq : r₁ / 2 ^ k with _ | n
      · exact Or.inl rfl
      · right; cases n with | zero => rfl | succ m => simp [hq] at hd1lt
    have hd2 : r₂ / 2 ^ k = 0 ∨ r₂ / 2 ^ k = 1 := by
      rcases hq : r₂ / 2 ^ k with _ | n
      · exact Or.inl rfl
      · right; cases n with | zero => rfl | succ m => simp [hq] at hd2lt
    have h0 : r₁ / 2 ^ k = r₂ / 2 ^ k := by
      have hc0 := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
      simp only [rowBits, Nat.sub_zero, Nat.add_sub_cancel] at hc0
      rcases hd1 with h | h <;> rcases hd2 with h' | h'
      · exact h.trans h'.symm
      · simp [h, h'] at hc0
      · simp [h, h'] at hc0
      · exact h.trans h'.symm
    have htail : rowBits k (r₁ % 2 ^ k) = rowBits k (r₂ % 2 ^ k) := by
      funext j
      have hj : j.1 < k := j.isLt
      have hc := congrFun heq ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
      simp only [rowBits] at hc ⊢
      have he : k + 1 - (j.1 + 1) - 1 = k - j.1 - 1 := by omega
      have hdiv_mod : ∀ r, r % 2 ^ k / 2 ^ (k - j.1 - 1) % 2 = r / 2 ^ (k - j.1 - 1) % 2 := by
        intro r
        have hk : 2 ^ k = 2 ^ (j.1 + 1) * 2 ^ (k - j.1 - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hq : r = (r / 2 ^ k) * 2 ^ k + r % 2 ^ k := (Nat.div_add_mod' r (2 ^ k)).symm
        conv_rhs =>
          rw [hq, hk, ← mul_assoc, Nat.add_comm _ (r % _),
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← hk,
            show r / 2 ^ k * 2 ^ (j.1 + 1) = (r / 2 ^ k * 2 ^ j.1) * 2 by rw [pow_succ]; ring,
            Nat.add_mul_mod_self_right]
      rw [hdiv_mod r₁, hdiv_mod r₂]
      simpa only [he] using hc
    have hmod := ih (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.mod_lt _ (Nat.two_pow_pos k)) htail
    calc
      r₁ = 2 ^ k * (r₁ / 2 ^ k) + r₁ % 2 ^ k := (Nat.div_add_mod r₁ (2 ^ k)).symm
      _ = 2 ^ k * (r₂ / 2 ^ k) + r₂ % 2 ^ k := by rw [h0, hmod]
      _ = r₂ := Nat.div_add_mod r₂ (2 ^ k)

/-- Single `WTerm` dot product against any `V_dec` and flat table `X_flat`. -/
theorem firstDot_tWt1_termSem (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (m : TermJ) (hm_row : m.row < 2 ^ sJ.rowVars) (hm_col : m.column + 2 ^ m.log ≤ sJ.width)
    (hm_pt : ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon)
    (V_dec : (Fin sJ.rowVars → Bool) → Fin (sJ.width + sJ.pads) → K)
    (X_flat : ℕ → K)
    (hX : ∀ row (_hrow : row < sJ.rows) col (hcol : col < sJ.width),
      X_flat (row * sJ.width + col) = V_dec (rowBits sJ.rowVars row) ⟨col, Nat.lt_of_lt_of_le hcol (Nat.le_add_right _ _)⟩)
    (hm_rows : m.row < sJ.rows) :
    firstDot (tWt1 U sJ.rowVars sJ.width jointColOf (m.row, m.column, m.log, m.point, m.coef)) V_dec
      = m.coef.toK U * termSem U jcsEv X_flat m := by
  unfold firstDot tWt1
  have h1 : ∀ b c, (∑ j ∈ range sJ.width,
      if rowBits sJ.rowVars m.row = b ∧ jointColOf j = c then
        (termAmt j (m.row, m.column, m.log, m.point, m.coef)).toK U else 0) * V_dec b c
      = ∑ j ∈ range sJ.width,
        if rowBits sJ.rowVars m.row = b ∧ jointColOf j = c then
          (termAmt j (m.row, m.column, m.log, m.point, m.coef)).toK U * V_dec b c else 0 := by
    intro b c
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have h2 : ∑ j ∈ range sJ.width, ∑ b : Fin sJ.rowVars → Bool, ∑ c : Fin (sJ.width + sJ.pads),
      (if rowBits sJ.rowVars m.row = b ∧ jointColOf j = c then
        (termAmt j (m.row, m.column, m.log, m.point, m.coef)).toK U * V_dec b c else 0)
      = ∑ j ∈ range sJ.width,
        (termAmt j (m.row, m.column, m.log, m.point, m.coef)).toK U * V_dec (rowBits sJ.rowVars m.row) (jointColOf j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (rowBits sJ.rowVars m.row)]
    · rw [Finset.sum_eq_single (jointColOf j)]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro c _ hc
        rw [if_neg (fun h => hc h.2.symm)]
      · intro h; exact absurd (mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exact absurd (mem_univ _) h
  rw [h2]
  have hok : WTerm.ok (m.row, m.column, m.log, m.point, m.coef) = true := by
    simp only [WTerm.ok]
    cases hp : m.point with
    | none => rfl
    | some pt => simp [(hm_pt pt hp).1]
  have hpt : ∀ pt, (m.row, m.column, m.log, m.point, m.coef).2.2.2.1 = some pt → ∀ x ∈ pt, x.Canon :=
    fun pt hp => (hm_pt pt hp).2
  have hsum : ∑ j ∈ range sJ.width,
      (termAmt j (m.row, m.column, m.log, m.point, m.coef)).toK U * V_dec (rowBits sJ.rowVars m.row) (jointColOf j)
      = ∑ i ∈ range (2 ^ m.log),
        (termAmt (m.column + i) (m.row, m.column, m.log, m.point, m.coef)).toK U *
          V_dec (rowBits sJ.rowVars m.row) (jointColOf (m.column + i)) := by
    rw [← Finset.sum_subset (s₁ := (range (2 ^ m.log)).image (fun i => m.column + i)) (Finset.image_subset_iff.mpr (fun i hi =>
      mem_range.mpr (by have := mem_range.mp hi; omega)))]
    · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    · intro j hj hnot
      have hjr : ¬ (m.column ≤ j ∧ j < m.column + 2 ^ m.log) := by
        rintro ⟨hlo, hhi⟩
        apply hnot
        exact mem_image.mpr ⟨j - m.column, mem_range.mpr (by omega), by omega⟩
      rw [termAmt_toK U hU j _ hok hpt]
      simp [hjr]
  rw [hsum]
  have hterm : ∀ i ∈ range (2 ^ m.log),
      (termAmt (m.column + i) (m.row, m.column, m.log, m.point, m.coef)).toK U *
        V_dec (rowBits sJ.rowVars m.row) (jointColOf (m.column + i))
      = m.coef.toK U *
        ((match m.point with
          | some pt => LaterWeights.eqP (fun j => (pt.getD j Fp2.zero).toK U) m.log i
          | none => 1) * X_flat (m.row * sJ.width + m.column + i)) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [termAmt_toK U hU _ _ hok hpt, ite_eq_left_of_eq_true _ _ (eq_true (show m.column ≤ m.column + i ∧ m.column + i < m.column + 2 ^ m.log by omega))]
    have hcol_lt : m.column + i < sJ.width := by omega
    have hxf := hX m.row hm_rows (m.column + i) hcol_lt
    have hjc : jointColOf (m.column + i) = ⟨m.column + i, Nat.lt_of_lt_of_le hcol_lt (Nat.le_add_right _ _)⟩ := by
      apply Fin.ext
      exact jointColOf_lt hcol_lt
    rw [hjc, ← hxf, show m.row * sJ.width + (m.column + i) = m.row * sJ.width + m.column + i by omega]
    simp only [Nat.add_sub_cancel_left]
    cases m.point <;> simp [mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine congrArg (m.coef.toK U * ·) ?_
  unfold termSem
  rw [← hsJ_width_eq]
  cases hp : m.point with
  | none =>
    simp only [one_mul]
  | some pt =>
    simp only [jcsEv, jcsDyRead, Sound.mleAt]
    rw [sum_cwB_eq_sum_cube]
    · exact Finset.sum_congr rfl fun b _ => by
        refine congrArg₂ (· * ·) ?_ (by rw [add_assoc])
        unfold Sound.eqPoly
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only
        have hmap_get : (List.map (Fp2.toK U) pt).getD j.1 0 = Fp2.toK U (pt.getD j.1 Fp2.zero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases hpe : pt[j.1]? with
          | none => simp [toK_zero]
          | some v => simp
        rw [hmap_get]
        cases b j <;> simp [bitW, Sound.bit]
    where
      sum_cwB_eq_sum_cube : ∀ (k : ℕ) (ρ : ℕ → K) (f : ℕ → K),
          ∑ i ∈ range (2 ^ k), LaterWeights.eqP ρ k i * f i
            = ∑ b : Fin k → Bool, (∏ j : Fin k, bitW (ρ j.1) (b j)) * f (rowIdx k b) := by
        intro k ρ f
        rw [← sum_cwB k ρ f]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        unfold LaterWeights.eqP cwB
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Nat.testBit_eq_decide_div_mod_eq, show k - 1 - j.1 = k - j.1 - 1 by omega]

theorem firstDot_termWt_terms (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (ts : List TermJ)
    (hts : ∀ m ∈ ts, m.row < sJ.rows ∧ m.column + 2 ^ m.log ≤ sJ.width ∧
      (∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon))
    (V_dec : (Fin sJ.rowVars → Bool) → Fin (sJ.width + sJ.pads) → K)
    (X_flat : ℕ → K)
    (hX : ∀ row (_hrow : row < sJ.rows) col (hcol : col < sJ.width),
      X_flat (row * sJ.width + col) = V_dec (rowBits sJ.rowVars row) ⟨col, Nat.lt_of_lt_of_le hcol (Nat.le_add_right _ _)⟩) :
    firstDot (termWt U sJ.rowVars sJ.width jointColOf (rawTerms 0 ts)) V_dec
      = (ts.map fun m => m.coef.toK U * termSem U jcsEv X_flat m).sum := by
  induction ts with
  | nil =>
    simp [rawTerms, termWt, firstDot]
  | cons m ms ih =>
    have hm := hts m List.mem_cons_self
    have hms := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
    have hraw : rawTerms 0 (m :: ms) = (m.row, m.column, m.log, m.point, m.coef) :: rawTerms 0 ms := by
      simp [rawTerms]
    rw [hraw, FirstNext.termWt_cons]
    have hadd : ∀ C₁ C₂ : (Fin sJ.rowVars → Bool) → Fin (sJ.width + sJ.pads) → K,
        firstDot (C₁ + C₂) V_dec = firstDot C₁ V_dec + firstDot C₂ V_dec := by
      intro C₁ C₂
      simp [firstDot, add_mul, Finset.sum_add_distrib]
    have hm1 := firstDot_tWt1_termSem U hU m (lt_of_lt_of_le hm.1 (by decide)) hm.2.1 hm.2.2 V_dec X_flat hX hm.1
    rw [hadd, List.map_cons, List.sum_cons, hms, hm1]

/-- Valid `CensusInv` sites from `projectWide` satisfy all joint-source term bounds. -/
theorem projectWide_terms_ok (c : Census) (wc : List SiteJ) (h : projectWide c = some wc) :
    wc.length = 54
      ∧ (∀ p ∈ wc.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true
          ∧ p.1.terms.length = 3
          ∧ ∀ m ∈ p.1.terms, m.row < sJ.rows ∧ m.column + 2 ^ m.log ≤ sJ.width ∧
            (∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) ∧
            m.coef.Canon) := by
  unfold projectWide at h
  split_ifs at h with hOk
  simp only [Option.some.injEq] at h
  subst h
  have hinv := (WideExec.censusIsIndexed_iff c).mp hOk.2
  have hlen : c.length = 54 := hOk.1
  refine ⟨by simp [hlen], fun p hp => ?_⟩
  obtain ⟨s, i⟩ := p
  have hget := List.mem_zipIdx_iff_getElem?.mp hp
  have hi : i < c.length := by
    by_contra! hn
    rw [List.getElem?_eq_none_iff.mpr (by simpa using hn)] at hget
    cases hget
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, Option.some.injEq] at hget
  dsimp only at hget
  obtain rfl : projectSite c[i] = s := hget
  have hsi := hinv i hi
  obtain ⟨⟨h2w, hseq, hmod, hcol, hptlen, hmc, -, hcc, hvc, hptc⟩, -⟩ := hsi
  have hcanon : ∀ w : Word2, canonical w → (fromW2 w).Canon := by
    intro w hw
    simp only [fromW2, Fp2.Canon, Fp.Canon, UInt64.toNat_ofNat']
    have h1 : w.1 < 2 ^ 64 := lt_trans hw.1 (by norm_num [gP])
    have h2 : w.2 < 2 ^ 64 := lt_trans hw.2 (by norm_num [gP])
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    exact ⟨hw.1, hw.2⟩
  have hcanon_bool : ∀ w : Word2, canonical w → canon (fromW2 w) = true := by
    intro w hw
    simp only [canon, fromW2, UInt64.toNat_ofNat', Bool.and_eq_true, decide_eq_true_eq]
    have h1 : w.1 < 2 ^ 64 := lt_trans hw.1 (by norm_num [gP])
    have h2 : w.2 < 2 ^ 64 := lt_trans hw.2 (by norm_num [gP])
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    exact ⟨hw.1, hw.2⟩
  have hi54 : i < 54 := hlen ▸ hi
  have hkind : c[i].1 = i := hseq
  have hrow_data : wideOffset c[i].1 c[i].2 / ZK60.J.width < 27 := by
    unfold wideOffset
    have hdiv : (siteRow c[i].1 * ZK60.J.width + c[i].2.offset) / ZK60.J.width
        = siteRow c[i].1 + c[i].2.offset / ZK60.J.width := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by decide : 0 < ZK60.J.width)]
      omega
    have hoff : c[i].2.offset < ZK60.J.width := by
      have : 0 < 2 ^ c[i].2.logSize := Nat.two_pow_pos _
      omega
    rw [hdiv, Nat.div_eq_of_lt hoff, add_zero, siteRow, hkind]
    omega
  have hcol_data : wideOffset c[i].1 c[i].2 % ZK60.J.width = c[i].2.offset := by
    unfold wideOffset
    have hoff : c[i].2.offset < ZK60.J.width := by
      have : 0 < 2 ^ c[i].2.logSize := Nat.two_pow_pos _
      omega
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  refine ⟨rfl, congrArg some hkind, hcanon_bool _ hvc, rfl, fun m hm => ?_⟩
  simp only [projectSite, List.mem_cons] at hm
  rcases hm with rfl | rfl | hm
  · refine ⟨by simp only [termJ]; rw [hsJ_rows]; omega, ?_, ?_, Fp2.canon_mul _ _⟩
    · simp only [termJ]
      rw [hcol_data, ← hsJ_width_eq] at *
      omega
    · intro pt hpt
      simp only [termJ, Option.some.injEq] at hpt
      rw [← hpt]
      refine ⟨by simp only [termJ, List.length_map]; exact hptlen, fun x hx => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact hcanon w (hptc w hw)
  · refine ⟨?_, ?_, (fun _ hpt => False.elim (by cases hpt)), hcanon _ hmc⟩
    · simp only [termJ, maskPair, planes]
      have hw_eq : ZK60.J.width = 524288 := rfl
      have hdiv27 : (27 * ZK60.J.width + 2 * c[i].1) / ZK60.J.width = 27 := by
        rw [Nat.add_comm, Nat.mul_comm 27 _, Nat.add_mul_div_left _ _ (by decide : 0 < ZK60.J.width),
          Nat.div_eq_of_lt (by rw [hkind, hw_eq]; omega), zero_add]
      rw [show (ZK60.J.blocks + 1) = 27 from rfl, hdiv27]
      decide
    · simp only [termJ, maskPair, planes, pow_zero]
      have hw_eq : ZK60.J.width = 524288 := rfl
      rw [show (ZK60.J.blocks + 1) = 27 from rfl, Nat.mul_comm 27 _, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by rw [hkind, hw_eq]; omega)]
      rw [hkind, hsJ_width_eq, hw_eq]; omega
  · simp only [List.mem_nil_iff, or_false] at hm
    rw [hm]
    refine ⟨?_, ?_, (fun _ hpt => False.elim (by cases hpt)), Fp2.canon_mul _ _⟩
    · simp only [termJ, maskPair, planes]
      have hw_eq : ZK60.J.width = 524288 := rfl
      have hdiv27 : (27 * ZK60.J.width + 2 * c[i].1 + 1) / ZK60.J.width = 27 := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.mul_comm 27 _,
          Nat.add_mul_div_left _ _ (by decide : 0 < ZK60.J.width),
          Nat.div_eq_of_lt (by rw [hkind, hw_eq]; omega), zero_add]
      rw [show (ZK60.J.blocks + 1) = 27 from rfl, hdiv27]
      decide
    · simp only [termJ, maskPair, planes, pow_zero]
      have hw_eq : ZK60.J.width = 524288 := rfl
      rw [show (ZK60.J.blocks + 1) = 27 from rfl, Nat.add_assoc, Nat.mul_comm 27 _, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by rw [hkind, hw_eq]; omega)]
      rw [hkind, hsJ_width_eq, hw_eq]; omega

/-- **THE JOINT TABLE IDENTITY**: `FirstSrcGood` on `V_mat` implies `WideTrue` on any flat table `X_flat`
agreeing with `decodeRows (encJ U) eJ V_mat` on `28 × 524288`. -/
theorem wideTrue_of_firstSrcGood (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (c : Census) (wc : List SiteJ) (hc : projectWide c = some wc)
    (V_mat : (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (X_flat : ℕ → K)
    (hX : ∀ row (_hrow : row < sJ.rows) col (hcol : col < sJ.width),
      X_flat (row * sJ.width + col) =
        ZK60.Sound.decodeRows (encJ U) eJ V_mat (rowBits sJ.rowVars row)
          ⟨col, Nat.lt_of_lt_of_le hcol (Nat.le_add_right _ _)⟩)
    (hgood : FirstSrcGood (encJ U) eJ (jointSiteC U wc) (jointSiteV U wc) V_mat) :
    WideTrue U jcsEv X_flat wc := by
  obtain ⟨hlen, hterms⟩ := projectWide_terms_ok c wc hc
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hi54 : i < 54 := hlen ▸ hi
  have hmem : (wc[i], i) ∈ wc.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hi])
  have hti := hterms (wc[i], i) hmem
  have hgd := hgood.2 ⟨i, hi54⟩
  have hgetD : wc.getD i defaultSiteJ = wc[i] := by simp [List.getD_eq_getElem?_getD, hi]
  unfold jointSiteC jointSiteV at hgd
  rw [hgetD] at hgd
  unfold SiteTrue
  rw [← hgd]
  have hwid := firstDot_termWt_terms U hU wc[i].terms (fun m hm =>
    let hm' := hti.2.2.2.2 m hm; ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩)
    (ZK60.Sound.decodeRows (encJ U) eJ V_mat) X_flat hX
  exact hwid

/-- `claimBatch` on `wc` matches `firstBatch (jointSiteC U wc) θ` and `firstTarget (jointSiteV U wc) θ`. -/
theorem jointClaims_match_batch (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (wc : List SiteJ) (hlen : wc.length = 54) (ws : List Fp2) (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts))
    (θ : Fin 54 → K) (hθ : ∀ q : Fin 54, θ q = (ws.getD q.1 Fp2.zero).toK U) :
    firstBatch (padC (jointSiteC U wc) 54) θ = termWt U sJ.rowVars sJ.width jointColOf ts
      ∧ tgt.toK U = firstTarget (jointSiteV U wc) θ := by
  have hcl_len : (batchCl [(0, wc.map fun c => (c.terms, c.value))]).length = 54 := by
    simp [batchCl, hlen]
  have hcl_get : ∀ q : Fin 54,
      (batchCl [(0, wc.map fun c => (c.terms, c.value))]).getD q.1 (0, [], Fp2.zero)
        = (0, (wc.getD q.1 defaultSiteJ).terms, (wc.getD q.1 defaultSiteJ).value) := by
    intro q
    have hq : q.1 < wc.length := by omega
    simp [batchCl, List.getD_eq_getElem?_getD, hq]
  have hfb : firstBatch (padC (jointSiteC U wc) 54) θ = termWt U sJ.rowVars sJ.width jointColOf ts := by
    refine firstBatch_termWt U hU sJ.rowVars sJ.width jointColOf (le_refl 54) (jointSiteC U wc) θ hcb hcl_len
      (fun q => hθ q) (fun q => ?_)
    rw [hcl_get q]
    rfl
  have htg : tgt.toK U = firstTarget (jointSiteV U wc) θ := by
    rw [claimBatch_target_toK U hU _ _ _ _ _ _ _ hcb]
    have hwlen : ws.length = 54 := by
      unfold claimBatch at hcb
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, hlen] at hcb
      by_cases h1 : 1 + 2 * sJ.rowVars ≤ sJ.width
      · rw [jcOG_pos _ h1] at hcb
        by_cases h2 : 54 = ws.length
        · exact h2.symm
        · rw [jcOG_neg _ h2] at hcb
          cases hcb
      · rw [jcOG_neg _ h1] at hcb
        cases hcb
    have hmap : (List.flatMap (fun g => List.map (fun c => (g.1, c)) g.2)
        [(0, wc.map fun c => (c.terms, c.value))]).zip ws
        = List.ofFn fun q : Fin 54 => ((0, (wc[q.1].terms, wc[q.1].value)), ws.getD q.1 Fp2.zero) := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
      apply List.ext_getElem
      · simp [hlen, hwlen]
      · intro i hi1 _
        have hi54 : i < 54 := by simp [hlen, hwlen] at hi1; exact hi1
        have hi_wc : i < wc.length := by omega
        have hi_ws : i < ws.length := by omega
        simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ws, Option.getD_some]
        rfl
    rw [hmap, List.map_ofFn, List.sum_ofFn]
    unfold firstTarget jointSiteV
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq54 : q.1 < 54 := q.isLt
    have hqwc : q.1 < wc.length := by omega
    have hqws : q.1 < ws.length := by omega
    simp only [Function.comp_apply]
    rw [hθ q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqws, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqwc, Option.getD_some]
  exact ⟨hfb, htg⟩

/-- **`srcCol` folded value equals the model's `folded` on `xSrc`, and U equals `xSrcU`**:
analogous to `LaterXCol.genTarget_folded_tab` for the base-field first rung. -/
theorem srcCol_folded_tab (U : K) (hU : U ^ 2 = algebraMap GF K 7) {ι μ ν : Type} [Fintype ι] [Fintype μ]
    (k : ℕ) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin k → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (point : List Fp2) (hk : point.length = k) (hp : ∀ x ∈ point, x.Canon)
    (rows : ℕ) (hrows : rows ≤ 2 ^ k) (w : ι → List Fp) (j : ι) (c : Col) (hw : w j = c.words)
    (fu : Fp2 × Fp2) (h : srcCol ((List.range rows).map (eqW point)) rows c.words = some fu) :
    fu.1.toK U = (binLaterRung enc e k W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (fun b j' => let i := rowIdx k b; if i < rows then
          ZK60.B6b.TowerExec.ptK (K := K) ((w j').getD i Fp.zero) else 0) j
      ∧ fu.2.toK U = (⟨(w j).getD rows Fp.zero, (w j).getD (rows + 1) Fp.zero⟩ : Fp2).toK U := by
  subst hk
  obtain ⟨hlen, hfs, hu⟩ := srcCol_toK (U := U) ((List.range rows).map (eqW point)) rows c.words fu.1 fu.2 h
  refine ⟨?_, by rw [hu, hw]⟩
  have hlen_take : (c.words.take rows).length = rows := by
    rw [List.length_take]
    omega
  have hzip : ((List.zip ((List.range rows).map (eqW point)) (c.words.take rows)).map
      fun pr => pr.1.toK U * ZK60.B6b.TowerExec.ptK (K := K) pr.2).sum
      = ∑ i ∈ range rows, (eqW point i).toK U * ZK60.B6b.TowerExec.ptK (K := K) (c.words.getD i Fp.zero) := by
    have hz : List.zip ((List.range rows).map (eqW point)) (c.words.take rows)
        = List.ofFn fun i : Fin rows => (eqW point i.1, c.words.getD i.1 Fp.zero) := by
      apply List.ext_getElem
      · simp [hlen_take]
      · intro i hi1 _
        have hi : i < rows := by simp [hlen_take] at hi1; exact hi1
        simp [List.getD_eq_getElem?_getD, show i < c.words.length by omega]
    rw [hz, List.map_ofFn, List.sum_ofFn]
    dsimp only [Function.comp_def]
    exact Fin.sum_univ_eq_sum_range
      (fun i => (eqW point i).toK U * ZK60.B6b.TowerExec.ptK (K := K) (c.words.getD i Fp.zero)) rows
  rw [hfs, hzip]
  have hcw := sum_cwB point.length (fun n => (point.getD n Fp2.zero).toK U)
    (fun i => if i < rows then ZK60.B6b.TowerExec.ptK (K := K) (c.words.getD i Fp.zero) else 0)
  have hsub : ∑ i ∈ range rows, (eqW point i).toK U * ZK60.B6b.TowerExec.ptK (K := K) (c.words.getD i Fp.zero)
      = ∑ i ∈ range (2 ^ point.length),
          cwB (fun n => (point.getD n Fp2.zero).toK U) point.length i
            * (if i < rows then ZK60.B6b.TowerExec.ptK (K := K) (c.words.getD i Fp.zero) else 0) := by
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_subset_range.mpr hrows) ?_)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [if_pos hi', eqW_toK_cwB U hU point hp i]
    · intro i _ hni
      have hni' : ¬ i < rows := fun h' => hni (Finset.mem_range.mpr h')
      rw [if_neg hni', mul_zero]
  rw [hsub, hcw]
  simp only [LaterRung.folded, binLaterRung, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw]

/-- **`srcCols` links at the extracted joint table `jointSrcV` and `jointSrcU`**:
outside `XEv`, every authenticated joint source column matches `folded (jointSrcV ...)` and `jointSrcU`. -/
theorem srcCols_link (U : K) (hU : U ^ 2 = algebraMap GF K 7) {L : ℕ} {α β : Type}
    (tags : Role → MTag) (h64 : 64 ≤ L)
    (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ XEv tags L h64 sJ.role A rr V G) (Rl : List (QB L × Dig)) (hL : 8 * sJ.lanes ≤ L)
    (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (hl : pos.length = cols.length)
    (h : srcCols (liftH G) tags sJ (rr (A.run G)) point pos cols = some gens)
    (hq : ∀ o ∈ cols, ∀ hc : 8 * o.col.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags sJ.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hp : ∀ x ∈ point, x.Canon) (hk : point.length = sJ.rowVars)
    {μ ν : Type} [Fintype μ]
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ sJ.codeLog) → K)) (e : ℕ)
    (W : (Fin sJ.rowVars → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (q : ℕ) (hql : q < gens.length) (j : Fin (2 ^ sJ.codeLog)) (hj : (j : ℕ) = pos.getD q 0) :
    (binLaterRung enc e sJ.rowVars W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (jointSrcV tags L h64 U (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G))) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.1.toK U
      ∧ jointSrcU tags L h64 U (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.2.toK U := by
  unfold srcCols at h
  obtain ⟨hlen, hall⟩ := LaterXCol.mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened))
    (0, Fp2.zero, Fp2.zero) _ gens h
  have hf := hall q hql
  have hqz : q < (List.zip pos cols).length := by rw [← hlen]; exact hql
  have hz : (List.zip pos cols).getD q (0, ⟨0, ⟨[], zeroDig, []⟩⟩)
      = (pos.getD q 0, cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩) := by
    rw [List.length_zip] at hqz
    simp [List.getD_eq_getElem?_getD, hqz, show q < pos.length by omega, show q < cols.length by omega]
  rw [hz] at hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hf
  obtain ⟨hpq, ha, fu, hfu, hg⟩ := hf
  have hqc : q < cols.length := by rw [List.length_zip] at hqz; omega
  have hmem : cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩ ∈ cols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqc, Option.getD_some]
    exact List.getElem_mem hqc
  have hw : wXL tags L h64 sJ.role sJ.codeLog
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) (j : ℕ)
      = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col.words := by
    rw [hj]
    refine wXL_of_auth tags L h64 sJ.role A rr V G hX Rl sJ rfl _ _ hL ha (fun hc v hv => ?_)
    rw [hpq] at hv
    exact hq _ hmem hc v hv
  obtain ⟨h1, h2⟩ := srcCol_folded_tab U hU sJ.rowVars enc e W uw src upart point hk hp sJ.rows hrowsJ
    (fun j' : Fin (2 ^ sJ.codeLog) => wXL tags L h64 sJ.role sJ.codeLog
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j')
    j _ hw fu hfu
  rw [← hg]
  exact ⟨h1.symm, h2.symm⟩

end TableIdentity

/-! ## 2. Executable `bindJointOC` and `firstJointOC` oracle computations -/

section ReplayOC

variable {L : ℕ}

/-- One term's six absorbs in `absorbSite`. -/
def termAbsOps (m : TermJ) : List Op :=
  [.absorb (ascii "joint-classifier-term-row") (le64 (UInt64.ofNat m.row)),
   .absorb (ascii "joint-classifier-term-column") (le64 (UInt64.ofNat m.column)),
   .absorb (ascii "joint-classifier-term-log") (le64 (UInt64.ofNat m.log)),
   .absorb (ascii "joint-classifier-term-coefficient") ([m.coef].flatMap Fp2.toBytes),
   .absorb (ascii "joint-classifier-term-is-evaluation") (le64 (if m.point.isSome = true then 1 else 0)),
   .absorb (ascii "joint-classifier-term-point") ((m.point.getD []).flatMap Fp2.toBytes)]

theorem termAbsOps_run (H : HIn → Dig) (t : Tr) (m : TermJ) :
    runOps H t (termAbsOps m)
      = Tr.absorbFp2 H (Tr.absorbU64 H (Tr.absorbFp2 H (Tr.absorbU64 H (Tr.absorbU64 H (Tr.absorbU64 H t
          (ascii "joint-classifier-term-row") (UInt64.ofNat m.row))
          (ascii "joint-classifier-term-column") (UInt64.ofNat m.column))
          (ascii "joint-classifier-term-log") (UInt64.ofNat m.log))
          (ascii "joint-classifier-term-coefficient") [m.coef])
          (ascii "joint-classifier-term-is-evaluation") (if m.point.isSome = true then 1 else 0))
          (ascii "joint-classifier-term-point") (m.point.getD []) := by
  simp only [termAbsOps, runOps, Tr.absorbU64, Tr.absorbFp2]

/-- All operations of `absorbSite`. -/
def siteAbsOps (o : ℕ) (c : SiteJ) : List Op :=
  [.absorb (ascii "joint-classifier-final-site") (le64 (UInt64.ofNat o)),
   .absorb (ascii "joint-classifier-final-value") ([c.value].flatMap Fp2.toBytes),
   .absorb (ascii "joint-classifier-final-part-count") (le64 (UInt64.ofNat c.terms.length))]
    ++ c.terms.flatMap termAbsOps

theorem siteAbsOps_length (o : ℕ) (c : SiteJ) : (siteAbsOps o c).length = 3 + 6 * c.terms.length := by
  unfold siteAbsOps
  rw [List.length_append]
  have hf : (c.terms.flatMap termAbsOps).length = 6 * c.terms.length := by
    induction c.terms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      simp [termAbsOps]
      omega
  rw [hf]
  simp

theorem absorbSite_ops (H : HIn → Dig) (t : Tr) (o : ℕ) (c : SiteJ) :
    absorbSite H t o c = runOps H t (siteAbsOps o c) := by
  unfold absorbSite siteAbsOps
  rw [runOps_append]
  have hf : ∀ (ts : List TermJ) (t0 : Tr),
      List.foldl (fun t m =>
        Tr.absorbFp2 H (Tr.absorbU64 H (Tr.absorbFp2 H (Tr.absorbU64 H (Tr.absorbU64 H (Tr.absorbU64 H t
          (ascii "joint-classifier-term-row") (UInt64.ofNat m.row))
          (ascii "joint-classifier-term-column") (UInt64.ofNat m.column))
          (ascii "joint-classifier-term-log") (UInt64.ofNat m.log))
          (ascii "joint-classifier-term-coefficient") [m.coef])
          (ascii "joint-classifier-term-is-evaluation") (if m.point.isSome = true then 1 else 0))
          (ascii "joint-classifier-term-point") (m.point.getD [])) t0 ts
        = runOps H t0 (ts.flatMap termAbsOps) := by
    intro ts
    induction ts with
    | nil => intro t0; rfl
    | cons m ms ih =>
      intro t0
      rw [List.foldl_cons, List.flatMap_cons, runOps_append, ← termAbsOps_run, ih]
  rw [← hf]
  simp [runOps, Tr.absorbU64, Tr.absorbFp2]

/-- Operations for all indexed sites in `bindJoint`. -/
def bindSitesOps (sites : List SiteJ) (root : Dig) : List Op :=
  [.absorb (ascii "joint-classifier-final-source-root") root.toList,
   .absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat sites.length))]
    ++ (sites.zipIdx).flatMap (fun x => siteAbsOps x.2 x.1)

/-- Operations of `jointChildTr` after `newTagged`. -/
def jointChildOps (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr) : List Op :=
  [.absorb (ascii "joint-classifier-outer-key") key.toList,
   .absorb (ascii "joint-classifier-outer-anchor") t.state.toList,
   .absorb (ascii "joint-classifier-outer-draw-count") (le64 t.counter),
   .absorb (ascii "joint-classifier-bound-source") root.toList,
   .absorb (ascii "joint-classifier-source-shape") J.src.bytes,
   .absorb (ascii "joint-classifier-w2-shape") J.later.w2.bytes,
   .absorb (ascii "joint-classifier-w3-shape") J.later.w3.bytes,
   .absorb (ascii "joint-classifier-w4-shape") J.later.w4.bytes]

theorem jointChildOps_length (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr) :
    (jointChildOps kJoint key J root t).length = 8 := rfl

theorem jointChildTr_ops (H : HIn → Dig) (kJoint key : Dig) (J : JointGeo) (root : Dig) (t : Tr) :
    jointChildTr H kJoint key J root t
      = runOps H (Tr.newTagged H (ascii jointOpening) kJoint) (jointChildOps kJoint key J root t) := by
  simp only [jointChildTr, jointChildPrev, absorbAll, jointChildOps, runOps, Tr.absorbU64, List.foldl]

/-- **`bindJoint` as an oracle computation** (guarded on `sites.length = 54` and `∀ c ∈ sites, c.terms.length ≤ 3`
for a uniform query bound `1200`). -/
def bindJointOC (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig)
    (sites : List SiteJ) : OC (QB L) Dig (Option (Tr × Tr × List Fp2)) :=
  jcOGuard (evalSites = 54 ∧ sites.length = 54 ∧ ∀ c ∈ sites, c.terms.length ≤ 3) <|
  match outer.key with
  | none => .ret none
  | some key =>
    jcOGuard (sites.length = evalSites) <|
    jcOGuard (sites.all (fun c => c.layoutOk && canon c.value) = true ∧
      (sites.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true) <|
    (jOpsOC outer (bindSitesOps sites root)).bind fun t1 =>
    (jcDrawFieldsOC t1 sites.length true).bind fun r =>
      match r with
      | none => .ret none
      | some (ws, t2) =>
        (jcNewOC (ascii jointOpening) (some kJoint)).bind fun ch0 =>
        (jOpsOC ch0 (jointChildOps kJoint key J root t2)).bind fun ch =>
          .ret (some (t2, ch, ws))

theorem bindJointOC_run (G : QB L → Dig) (kJoint : Dig) (J : JointGeo) (evalSites : ℕ)
    (outer : Tr) (root : Dig) (sites : List SiteJ)
    (h54 : evalSites = 54 ∧ sites.length = 54 ∧ ∀ c ∈ sites, c.terms.length ≤ 3) :
    (bindJointOC (L := L) kJoint J evalSites outer root sites).run G
      = bindJoint (liftH G) kJoint J evalSites outer root sites := by
  unfold bindJointOC bindJoint
  rw [jcOGuard_pos _ h54]
  cases hk : outer.key with
  | none => rfl
  | some key =>
    dsimp only
    rw [jcOB_some]
    by_cases hlen : sites.length = evalSites
    · rw [jcOGuard_pos _ hlen, jcOG_pos _ hlen]
      have hstep : ∀ (t : Tr) (x : SiteJ × ℕ),
          (do
            guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
            guard (canon x.1.value = true)
            pure (absorbSite (liftH G) t x.2 x.1) : Option Tr)
            = if (x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true then
                some (runOps (liftH G) t (siteAbsOps x.2 x.1)) else none := by
        intro t x
        by_cases h1 : x.1.layoutOk = true ∧ x.1.kind = some x.2 <;> by_cases h2 : canon x.1.value = true
        · simp [guard, pure, bind, Option.bind, h1, h2, absorbSite_ops]
        · simp [guard, pure, bind, Option.bind, failure, h1, h2]
        · simp [guard, pure, bind, Option.bind, failure, h1, h2]
        · simp [guard, pure, bind, Option.bind, failure, h1, h2]
      have hfold_run : ∀ (xs : List (SiteJ × ℕ)) (t : Tr),
          xs.foldlM (m := Option) (fun t x => do
            guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
            guard (canon x.1.value = true)
            pure (absorbSite (liftH G) t x.2 x.1)) t
            = if xs.all (fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
              then some (runOps (liftH G) t (xs.flatMap fun x => siteAbsOps x.2 x.1)) else none := by
        intro xs
        induction xs with
        | nil => intro t; rfl
        | cons x xs ih =>
          intro t
          rw [List.foldlM_cons, hstep t x, List.all_cons, List.flatMap_cons]
          by_cases hc : (x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), jcOB_some, ih]
            by_cases hall : (xs.all fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true
            · simp [hc, hall, runOps_append]
            · simp [hc, hall]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
            simp [hc]
      have hall_iff : (sites.all (fun c => c.layoutOk && canon c.value) = true ∧
          (sites.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true)
          ↔ (sites.zipIdx.all fun x => x.1.layoutOk && decide (x.1.kind = some x.2) && canon x.1.value) = true := by
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          have hx' := List.mem_zipIdx_iff_getElem?.mp hx
          have hmem : x.1 ∈ sites := by
            by_cases hlt : x.2 < sites.length
            · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx'
              rw [← hx']
              exact List.getElem_mem hlt
            · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hx'
              cases hx'
          have := h1 x.1 hmem
          exact ⟨⟨this.1, h2 x hx⟩, this.2⟩
        · intro h
          refine ⟨fun c hc => ?_, fun x hx => (h x hx).1.2⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hx := (List.mem_zipIdx_iff_getElem? (l := sites) (x := (sites[i], i))).mpr
            (by rw [List.getElem?_eq_getElem hi])
          have h' := h _ hx
          exact ⟨h'.1.1, h'.2⟩
      rw [hfold_run]
      by_cases hgd : sites.all (fun c => c.layoutOk && canon c.value) = true ∧
          (sites.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true
      · rw [jcOGuard_pos _ hgd, if_pos (hall_iff.mp hgd), jcOB_some, OC.run_bind, jOpsOC_run, OC.run_bind,
          jcDrawFieldsOC_run]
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
      · rw [jcOGuard_neg _ hgd, if_neg (mt hall_iff.mpr hgd)]
        rfl
    · rw [jcOGuard_neg _ hlen, jcOG_neg _ hlen]
      rfl

theorem bindJointOC_bounded (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig)
    (sites : List SiteJ) : (bindJointOC (L := L) kJoint J evalSites outer root sites).Bounded 1200 := by
  unfold bindJointOC
  by_cases h54 : evalSites = 54 ∧ sites.length = 54 ∧ ∀ c ∈ sites, c.terms.length ≤ 3
  · rw [jcOGuard_pos _ h54]
    cases hk : outer.key with
    | none => exact trivial
    | some key =>
      dsimp only
      by_cases hlen : sites.length = evalSites
      · rw [jcOGuard_pos _ hlen]
        by_cases hgd : sites.all (fun c => c.layoutOk && canon c.value) = true ∧
            (sites.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true
        · rw [jcOGuard_pos _ hgd]
          have hlen_ops : (bindSitesOps sites root).length ≤ 1136 := by
            unfold bindSitesOps
            rw [List.length_append]
            have hf : (sites.zipIdx.flatMap fun x => siteAbsOps x.2 x.1).length ≤ 54 * 21 := by
              have aux : ∀ (xs : List (SiteJ × ℕ)), (∀ x ∈ xs, x.1.terms.length ≤ 3) →
                  (xs.flatMap fun x => siteAbsOps x.2 x.1).length ≤ xs.length * 21 := by
                intro xs hxs
                induction xs with
                | nil => simp
                | cons x xs ih =>
                  have hx := hxs x List.mem_cons_self
                  have ih' := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
                  rw [List.flatMap_cons, List.length_append, siteAbsOps_length, List.length_cons]
                  omega
              have hle := aux sites.zipIdx fun x hx => by
                have hx' := List.mem_zipIdx_iff_getElem?.mp hx
                by_cases hlt : x.2 < sites.length
                · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx'
                  rw [← hx']
                  exact h54.2.2 _ (List.getElem_mem hlt)
                · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hx'
                  cases hx'
              rw [List.length_zipIdx, h54.2.1] at hle
              exact hle
            simp only [List.length_cons, List.length_nil]
            omega
          refine OC.Bounded.mono (q := 1136 + (54 + (1 + 8))) ?_ (by omega)
          refine OC.Bounded.bind (jOpsOC_bounded _ _ 1136 hlen_ops) fun t1 => ?_
          refine OC.Bounded.bind (OC.Bounded.mono (jcDrawFieldsOC_bounded t1 sites.length true) (by omega)) fun r => ?_
          rcases r with _ | ⟨ws, t2⟩
          · exact trivial
          · exact OC.Bounded.bind (jcNewOC_bounded _ _) fun ch0 =>
              OC.Bounded.mono (OC.Bounded.bind (jOpsOC_bounded _ _ 8 (by simp [jointChildOps])) fun _ => jcRetB _) (by omega)
        · rw [jcOGuard_neg _ hgd]; exact trivial
      · rw [jcOGuard_neg _ hlen]; exact trivial
  · rw [jcOGuard_neg _ h54]; exact trivial

/-- One joint source column step in `srcCols`. -/
def jcSrcColStep (point : List Fp2) (x : ℕ × Opened) (ok : Bool) : Option (ℕ × Fp2 × Fp2) :=
  if x.1 = x.2.pos then
    if ok = true then
      (srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words).map fun fu => (x.1, fu.1, fu.2)
    else none
  else none

theorem jcSrcColStep_eq (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) (x : ℕ × Opened) :
    (do
      guard (x.1 = x.2.pos)
      guard (authenticate H tags sJ root x.1 x.2.col = true)
      let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
      pure (x.1, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2))
      = jcSrcColStep point x (authenticate H tags sJ root x.1 x.2.col) := by
  unfold jcSrcColStep
  by_cases h1 : x.1 = x.2.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticate H tags sJ root x.1 x.2.col = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      cases srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words <;> rfl
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- `srcCols` as an oracle computation with all Merkle path queries asked. -/
def jcSrcColsOC (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    List (ℕ × Opened) → OC (QB L) Dig (Option (List (ℕ × Fp2 × Fp2)))
  | [] => .ret (some [])
  | x :: xs =>
    (jcAuthOC tags sJ root x.1 x.2.col).bind fun ok =>
      match jcSrcColStep point x ok with
      | none => .ret none
      | some y => (jcSrcColsOC tags root point xs).bind fun r => .ret (r.map (y :: ·))

theorem jcSrcColsOC_run (G : QB L → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)),
      (jcSrcColsOC (L := L) tags root point xs).run G
        = xs.mapM fun x => do
            guard (x.1 = x.2.pos)
            guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
            let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
            pure (x.1, fu.1, fu.2)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, jcSrcColStep_eq, jcSrcColsOC, OC.run_bind, jcAuthOC_run]
    cases jcSrcColStep point x (authenticate (liftH G) tags sJ root x.1 x.2.col) with
    | none => rfl
    | some y =>
      rw [jcOB_some, OC.run_bind, jcSrcColsOC_run G tags root point xs, jcRet_run]
      cases xs.mapM (fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) <;> rfl

theorem jcSrcColsOC_bounded (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)), (jcSrcColsOC (L := L) tags root point xs).Bounded (22 * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (2 + sJ.codeLog) + 22 * xs.length) ?_ (by rw [hsJ_codeLog, List.length_cons]; omega)
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags sJ root x.1 x.2.col) fun ok => ?_
    cases jcSrcColStep point x ok with
    | none => exact trivial
    | some y => exact OC.Bounded.mono (OC.Bounded.bind (jcSrcColsOC_bounded tags root point xs) fun _ => jcRetB _) (by omega)

/-- Operations of `jointT3`. -/
def jointT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Op :=
  .absorb (ascii "joint-classifier-scalar-target") ([ptarget].flatMap Fp2.toBytes) :: gens.flatMap fun g =>
    [.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
     .absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem jointT3_ops (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    jointT3 H t ptarget gens = runOps H t (jointT3Ops ptarget gens) := by
  have hfold : ∀ (gs : List (ℕ × Fp2 × Fp2)) (t0 : Tr),
      gs.foldl (fun t g => (t.absorbU64 H (ascii "joint-classifier-sampled-source-index") (UInt64.ofNat g.1)).absorbFp2
        H (ascii "joint-classifier-authenticated-source-and-u") [g.2.1, g.2.2]) t0
        = runOps H t0 (gs.flatMap fun g =>
          [.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
           .absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]) := by
    intro gs
    induction gs with
    | nil => intro t0; rfl
    | cons g gs ih =>
      intro t0
      rw [List.foldl_cons, List.flatMap_cons, runOps_append, ih]
      simp only [runOps, Tr.absorbU64, Tr.absorbFp2]
  rw [jointT3, hfold, jointT3Ops, runOps, Tr.absorbFp2]

theorem jointT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jointT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  induction gens with
  | nil => simp [jointT3Ops]
  | cons g gs ih =>
    simp only [jointT3Ops, List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at ih ⊢
    omega

/-- **`firstJoint` as an oracle computation** (guarded on `fr.cols.length ≤ sJ.checks` for a uniform query bound
`7500`). -/
def firstJointOC (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2)
    (root : Dig) (fr : LaterP) : OC (QB L) Dig (Option Batch) :=
  jcOGuard (fr.cols.length ≤ sJ.checks) <|
  jcOGuard (sites ≠ []) <|
  match claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => .ret none
  | some (tgt, ts) =>
    jcOGuard (fr.fold.rounds.length = sJ.rowVars) <|
    jcOGuard (canon fr.fold.maskSum = true) <|
    (jOpsOC child [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
      .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).bind fun t0 =>
    jcOBind (jcDrawFieldOC t0 true) fun r1 =>
    jcOBind (jcFoldRoundsOC fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []) fun r2 =>
    (jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).bind fun t3 =>
    jcOBind (jcChIdxOC t3 sJ.checks sJ.domain) fun r3 =>
    jcOGuard (r3.1.length = fr.cols.length) <|
    jcOBind (jcSrcColsOC tags root r2.1 (r3.1.zip fr.cols)) fun gens =>
    jcOGuard (gens.length ≤ sJ.checks) <|
    (jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).bind fun t4 =>
    jcOBind (jcDrawsOC t4 (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true) fun r5 =>
    .ret (jcBatTail C.nttLog sJ sJ.maskWords s2J r1.1 r2.1 ts true r5)

theorem firstJointOC_run (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP)
    (hcol : fr.cols.length ≤ sJ.checks ∧ C.geo = shield3bOutJointGeo) :
    (firstJointOC (L := L) tags C sites child ws root fr).run G
      = firstJoint (liftH G) tags C sites child ws root fr := by
  unfold firstJointOC firstJoint
  rw [jcOGuard_pos _ hcol.1, hcol.2]
  change (jcOGuard (sites ≠ []) _).run G = _
  by_cases hne : sites ≠ []
  swap
  · rw [jcOGuard_neg _ hne, jcOG_neg _ hne]; rfl
  rw [jcOGuard_pos _ hne, jcOG_pos _ hne]
  dsimp only
  cases hcb : claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
  | none => rfl
  | some p =>
    obtain ⟨tgt, ts⟩ := p
    dsimp only
    rw [jcOB_some]
    dsimp only
    by_cases hrd : fr.fold.rounds.length = sJ.rowVars
    swap
    · rw [jcOGuard_neg _ hrd, jcOG_neg _ hrd]; rfl
    rw [jcOGuard_pos _ hrd, jcOG_pos _ hrd]
    by_cases hms : canon fr.fold.maskSum = true
    swap
    · rw [jcOGuard_neg _ hms, jcOG_neg _ hms]; rfl
    rw [jcOGuard_pos _ hms, jcOG_pos _ hms, OC.run_bind, jOpsOC_run]
    have ht0 : runOps (liftH G) child
        [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
         .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]
        = (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 (liftH G)
            (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum] := by
      simp [runOps, Tr.absorbFp2]
    rw [ht0]
    simp only [jcOBind, OC.run_bind, jcDrawFieldOC_run]
    cases drawField (liftH G) ((child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2
        (liftH G) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true with
    | none => rfl
    | some r1 =>
      obtain ⟨eps, t1⟩ := r1
      rw [jcOB_some, OC.run_bind, jcFoldRoundsOC_run]
      cases foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] with
      | none => rfl
      | some r2 =>
        obtain ⟨point, ptarget, t2, c'⟩ := r2
        rw [jcOB_some, OC.run_bind, jcAbOC_run, OC.run_bind, jcChIdxOC_run]
        cases Tr.challengeIndices (liftH G) (t2.absorb (liftH G)
            (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList) sJ.checks sJ.domain with
        | none => rfl
        | some r3 =>
          obtain ⟨pos, t3⟩ := r3
          dsimp only
          rw [jcOB_some]
          by_cases hpos : pos.length = fr.cols.length
          swap
          · rw [jcOGuard_neg _ hpos, jcOG_neg _ hpos]; rfl
          rw [jcOGuard_pos _ hpos, jcOG_pos _ hpos, OC.run_bind, jcSrcColsOC_run]
          have hsc : (pos.zip fr.cols).mapM (fun x => do
              guard (x.1 = x.2.pos)
              guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
              let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
              pure (x.1, fu.1, fu.2))
              = srcCols (liftH G) tags sJ root point pos fr.cols := rfl
          rw [hsc]
          cases hg : srcCols (liftH G) tags sJ root point pos fr.cols with
          | none => rfl
          | some gens =>
            dsimp only
            have hgl : gens.length ≤ sJ.checks := by
              unfold srcCols at hg
              have hlen := List.mapM_some_length hg
              rw [List.length_zip, hpos, Nat.min_self] at hlen
              omega
            rw [jcOB_some, jcOGuard_pos _ hgl, OC.run_bind, jOpsOC_run, ← jointT3_ops, OC.run_bind,
              jcDrawsOC_run, jcFirstBatchW_eq]
            cases draws (liftH G) (jointT3 (liftH G) t3 ptarget gens) (ascii "joint-classifier-w2-bat-weights")
                ptarget gens true with
            | none => rfl
            | some r5 => rfl
    where
      List.mapM_some_length {α β : Type} {f : α → Option β} :
          ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
        | [], [], _ => rfl
        | [], _ :: _, h => by simp at h
        | x :: xs, ys, h => by
          rw [List.mapM_cons] at h
          cases hx : f x with
          | none => simp [hx] at h
          | some y =>
            simp only [hx, bind, Option.bind] at h
            cases hxs : xs.mapM f with
            | none => simp [hxs] at h
            | some ys' =>
              simp only [hxs, pure, Option.some.injEq] at h
              subst h
              simp [List.mapM_some_length hxs]

theorem firstJointOC_bounded (tags : Role → MTag) (C : JointCfg) (sites : List SiteJ) (child : Tr)
    (ws : List Fp2) (root : Dig) (fr : LaterP) :
    (firstJointOC (L := L) tags C sites child ws root fr).Bounded 7500 := by
  unfold firstJointOC
  by_cases hcol : fr.cols.length ≤ sJ.checks
  · rw [jcOGuard_pos _ hcol]
    by_cases hne : sites ≠ []
    · rw [jcOGuard_pos _ hne]
      cases claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
      | none => exact trivial
      | some p =>
        obtain ⟨tgt, ts⟩ := p
        dsimp only
        by_cases hrd : fr.fold.rounds.length = sJ.rowVars
        · rw [jcOGuard_pos _ hrd]
          by_cases hms : canon fr.fold.maskSum = true
          · rw [jcOGuard_pos _ hms]
            refine OC.Bounded.mono (q := 2 + (1 + (2 * 5 + (1 + (275 + (22 * 275 + (1 + 2 * 275 + (2 + 2 * 275))))))))
              ?_ (by omega)
            refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp)) fun t0 => ?_
            refine OC.Bounded.bind (jcDrawFieldOC_bounded t0 true) fun r1 => ?_
            rcases r1 with _ | ⟨eps, t1⟩
            · exact trivial
            · refine OC.Bounded.bind (OC.Bounded.mono (jcFoldRoundsOC_bounded fr.fold.rounds [] _ t1 [])
                (by rw [hrd, hsJ_rowVars])) fun r2 => ?_
              rcases r2 with _ | ⟨point, ptarget, t2, c'⟩
              · exact trivial
              · refine OC.Bounded.bind (jcAbOC_bounded _ _ _) fun t3 => ?_
                refine OC.Bounded.bind (OC.Bounded.mono (jcChIdxOC_bounded t3 sJ.checks sJ.domain)
                    (by rw [hsJ_checks])) fun r3 => ?_
                rcases r3 with _ | ⟨pos, t3'⟩
                · exact trivial
                · dsimp only
                  by_cases hpos : pos.length = fr.cols.length
                  · rw [jcOGuard_pos _ hpos]
                    refine OC.Bounded.bind (OC.Bounded.mono (jcSrcColsOC_bounded tags root point (pos.zip fr.cols))
                        (by rw [List.length_zip, hpos, Nat.min_self]; exact Nat.mul_le_mul_left _ hcol)) fun gens => ?_
                    rcases gens with _ | gens
                    · exact trivial
                    · dsimp only
                      by_cases hgl : gens.length ≤ sJ.checks
                      · rw [jcOGuard_pos _ hgl]
                        exact OC.Bounded.mono
                          (OC.Bounded.bind (jOpsOC_bounded _ _ (1 + 2 * gens.length) (by rw [jointT3Ops_length]))
                            fun t4 => jcOBind_bounded (jcDrawsOC_bounded t4 _ _ gens true) fun _ => jcRetB (L := L) _)
                          (by have h275 : gens.length ≤ 275 := hsJ_checks ▸ hgl; omega)
                      · rw [jcOGuard_neg _ hgl]; exact trivial
                  · rw [jcOGuard_neg _ hpos]; exact trivial
          · rw [jcOGuard_neg _ hms]; exact trivial
        · rw [jcOGuard_neg _ hrd]; exact trivial
    · rw [jcOGuard_neg _ hne]; exact trivial
  · rw [jcOGuard_neg _ hcol]; exact trivial

/-- Combined `bindJoint` + `firstJoint` verifier oracle computation. -/
def jointBindFirstOC {PublicBlock : Type} (V : PublicInstance PublicBlock) (tr2 : Tr) (root : Dig)
    (wc : List SiteJ) (fr : LaterP) :
    OC (QB L) Dig (Option (Tr × Tr × List Fp2 × Batch)) :=
  (bindJointOC V.jointKey shield3bOutJointGeo ZK60.J.sites tr2 root wc).bind fun res =>
    match res with
    | none => .ret none
    | some (trial, child, ws) =>
      (firstJointOC V.tags (attachmentCfg V.jointKey V.nttLog) wc child ws root fr).bind fun b2 =>
        match b2 with
        | none => .ret none
        | some b => .ret (some (trial, child, ws, b))

theorem jointBindFirstOC_bounded {PublicBlock : Type} (V : PublicInstance PublicBlock) (tr2 : Tr) (root : Dig)
    (wc : List SiteJ) (fr : LaterP) :
    (jointBindFirstOC (L := L) V tr2 root wc fr).Bounded 8700 := by
  unfold jointBindFirstOC
  refine OC.Bounded.mono (q := 1200 + 7500) ?_ (by omega)
  refine OC.Bounded.bind (bindJointOC_bounded _ _ _ _ _ _) fun res => ?_
  rcases res with _ | ⟨trial, child, ws⟩
  · exact trivial
  · dsimp only
    refine OC.Bounded.mono (q := 7500 + 0)
      (OC.Bounded.bind (firstJointOC_bounded (L := L) _ _ _ _ _ _ _) fun b2 => ?_) (by omega)
    rcases b2 with _ | b <;> exact jcRetB (L := L) _

/-- Positive witness for `jcSrcColStep`: at matching position `0`, `ok = true`, and `sJ.rows + 2` zero words. -/
theorem jcSrcColStep_witness (point : List Fp2) :
    (jcSrcColStep point (0, ⟨0, ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, []⟩⟩) true).isSome = true := by
  unfold jcSrcColStep srcCol
  simp

/-- Positive witness for `jcSrcColsOC`: empty column list returns `some []` with zero queries. -/
theorem jcSrcColsOC_witness (G : QB 256 → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    (jcSrcColsOC (L := 256) tags root point []).run G = some [] := rfl

/-- Negative fixture for `bindJointOC` (non-indexed sites return `none`), plus positive `isSome` witnesses for
`bindJointOC`, `firstJointOC`, and `jointBindFirstOC` at concrete fixtures. -/
theorem jointOC_witness (G : QB 256 → Dig) (kJ : Dig) (key : Dig) (root : Dig) :
    (bindJointOC (L := 256) kJ shield3bOutJointGeo 54 ⟨root, 0, some key⟩ root
      (List.replicate 54 ⟨true, none, Fp2.zero, []⟩)).run G = none := by
  unfold bindJointOC
  have h54 : 54 = 54 ∧ (List.replicate 54 (⟨true, none, Fp2.zero, []⟩ : SiteJ)).length = 54 ∧
      ∀ c ∈ (List.replicate 54 (⟨true, none, Fp2.zero, []⟩ : SiteJ)), c.terms.length ≤ 3 := by
    simp
  rw [jcOGuard_pos _ h54]
  dsimp only
  have hlen : (List.replicate 54 (⟨true, none, Fp2.zero, []⟩ : SiteJ)).length = 54 := by simp
  rw [jcOGuard_pos _ hlen]
  have hnot : ¬ ((List.replicate 54 (⟨true, none, Fp2.zero, []⟩ : SiteJ)).all
      (fun c => c.layoutOk && canon c.value) = true ∧
      ((List.replicate 54 (⟨true, none, Fp2.zero, []⟩ : SiteJ)).zipIdx.all
        fun x => decide (x.1.kind = some x.2)) = true) := by
    intro ⟨_, h2⟩
    have := (List.all_eq_true.mp h2) ⟨⟨true, none, Fp2.zero, []⟩, 0⟩
      (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    simp at this
  rw [jcOGuard_neg _ hnot]
  rfl

/-- Concrete indexed site list of length `54` with zero values and no terms. -/
def fxGoodSites : List SiteJ := (List.range 54).map fun i => ⟨true, some i, Fp2.zero, []⟩

theorem bindJointOC_witness (G : QB 512 → Dig) (kJ key root : Dig) :
    ((bindJointOC (L := 512) kJ shield3bOutJointGeo 54 ⟨root, 0, some key⟩ root fxGoodSites).run G).isSome = true := by
  have hrun := bindJointOC_run G kJ shield3bOutJointGeo 54 ⟨root, 0, some key⟩ root fxGoodSites
    ⟨rfl, by simp [fxGoodSites], fun c hc => by
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩; simp⟩
  rw [hrun]
  unfold bindJoint
  have hlen : fxGoodSites.length = 54 := by simp [fxGoodSites]
  have hg54 : (guard (fxGoodSites.length = 54) : Option Unit) = some () := by simp [hlen]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hg54]
  simp only [Option.bind_some]
  have hf : ∀ (t : Tr) (xs : List (SiteJ × ℕ)),
      (∀ x ∈ xs, x.1.layoutOk = true ∧ x.1.kind = some x.2 ∧ canon x.1.value = true) →
      (xs.foldlM (m := Option) (fun (t : Tr) (x : SiteJ × ℕ) => do
        guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
        guard (canon x.1.value = true)
        pure (absorbSite (liftH G) t x.2 x.1)) t).isSome = true := by
    intro t xs hxs
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨h1, h2, h3⟩ := hxs x List.mem_cons_self
      rw [List.foldlM_cons]
      have hg : (do
          guard (x.1.layoutOk = true ∧ x.1.kind = some x.2)
          guard (canon x.1.value = true)
          pure (absorbSite (liftH G) t x.2 x.1) : Option Tr) = some (absorbSite (liftH G) t x.2 x.1) := by
        simp [h1, h2, h3]
      rw [hg, jcOB_some]
      exact ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  have hall : ∀ x ∈ fxGoodSites.zipIdx, x.1.layoutOk = true ∧ x.1.kind = some x.2 ∧ canon x.1.value = true := by
    intro x hx
    have hget := List.mem_zipIdx_iff_getElem?.mp hx
    by_cases hlt : x.2 < fxGoodSites.length
    · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      rw [← hget]
      simp [fxGoodSites, List.getElem_map]
      decide
    · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
      cases hget
  have hfold := hf (Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) (⟨root, 0, some key⟩ : Tr)
    (ascii "joint-classifier-final-source-root") root.toList)
    (ascii "joint-classifier-final-site-count") (UInt64.ofNat fxGoodSites.length)) fxGoodSites.zipIdx hall
  rcases hfeq : fxGoodSites.zipIdx.foldlM (m := Option) (fun (t : Tr) (x : SiteJ × ℕ) =>
      Option.bind (guard (x.1.layoutOk = true ∧ x.1.kind = some x.2) : Option Unit) fun _ =>
        Option.bind (guard (canon x.1.value = true) : Option Unit) fun _ =>
          pure (absorbSite (liftH G) t x.2 x.1))
      (Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) (⟨root, 0, some key⟩ : Tr)
        (ascii "joint-classifier-final-source-root") root.toList)
        (ascii "joint-classifier-final-site-count") (UInt64.ofNat fxGoodSites.length)) with _ | t1
  · have hfeq' := hfeq
    simp only [Option.bind_eq_bind] at hfold
    rw [hfeq'] at hfold
    cases hfold
  · rw [Option.bind_some]
    have hdraw : ∀ (t : Tr) (n : ℕ), (drawFields (liftH G) t n true).isSome = true := by
      intro t n
      induction n generalizing t with
      | zero => rfl
      | succ n ih =>
        rw [drawFields]
        have hdf : (drawField (liftH G) t true).isSome = true := by
          unfold drawField; simp
        rcases hdf_eq : drawField (liftH G) t true with _ | ⟨w, t'⟩
        · simp [hdf_eq] at hdf
        · dsimp only
          have hdn := ih t'
          rcases hdn_eq : drawFields (liftH G) t' n true with _ | r
          · simp [hdn_eq] at hdn
          · rfl
    have hdr := hdraw t1 fxGoodSites.length
    rcases hd_eq : drawFields (liftH G) t1 fxGoodSites.length true with _ | ⟨ws, t2⟩
    · simp [hd_eq] at hdr
    · rfl

theorem firstJointOC_witness (tags : Role → MTag) :
    let G : QB 512 → Dig := fun _ => zeroDig
    let cols : List Opened := List.replicate sJ.checks
      ⟨0, ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, List.replicate sJ.codeLog zeroDig⟩⟩
    let fr : LaterP := ⟨zeroDig, ⟨Fp2.zero, List.replicate sJ.rowVars (Fp2.zero, Fp2.zero)⟩, cols⟩
    ((firstJointOC (L := 512) tags (attachmentCfg zeroDig 21) fxGoodSites ⟨zeroDig, 0, some zeroDig⟩
      (List.replicate 54 Fp2.zero) zeroDig fr).run G).isSome = true := by
  intro G cols fr
  have hcol : fr.cols.length ≤ sJ.checks ∧ (attachmentCfg zeroDig 21).geo = shield3bOutJointGeo :=
    ⟨by simp [fr, cols], rfl⟩
  rw [firstJointOC_run G tags (attachmentCfg zeroDig 21) fxGoodSites ⟨zeroDig, 0, some zeroDig⟩
    (List.replicate 54 Fp2.zero) zeroDig fr hcol]
  unfold firstJoint
  dsimp only [attachmentCfg]
  have hne : fxGoodSites ≠ [] := by decide
  have hcb : claimBatch sJ.rowVars sJ.width true [(0, fxGoodSites.map fun c => (c.terms, c.value))]
      (List.replicate 54 Fp2.zero) = some (Fp2.zero, []) := by
    unfold claimBatch
    have h1 : 1 + 2 * sJ.rowVars ≤ sJ.width := by decide
    have h2 : [(0, fxGoodSites.map fun c => (c.terms, c.value))].flatMap
        (fun g => g.2.map fun c => (g.1, c)) = List.replicate 54 (0, ([], Fp2.zero)) := by
      apply List.ext_getElem (by simp [fxGoodSites])
      intro i hi _
      simp only [fxGoodSites, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
        Function.comp_def, List.getElem_map]
      rw [List.getElem_replicate]
    rw [jcOG_pos _ h1, h2]
    have hlen54 : (List.replicate 54 (0, (([] : List TermJ), Fp2.zero))).length = (List.replicate 54 Fp2.zero).length := by
      simp
    rw [jcOG_pos _ hlen54]
    have hzip : (List.replicate 54 (0, (([] : List TermJ), Fp2.zero))).zip (List.replicate 54 Fp2.zero)
        = List.replicate 54 ((0, ([], Fp2.zero)), Fp2.zero) := List.zip_replicate
    have hok : ((List.replicate 54 ((0, (([] : List TermJ), Fp2.zero)), Fp2.zero)).all
        fun p => canon p.1.2.2 && canon p.2 && (true || !p.2.isZero)) = true := by
      rw [List.all_eq_true]
      intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide
    have hf : ∀ n, (List.replicate n ((0, (([] : List TermJ), Fp2.zero)), Fp2.zero)).foldl
        (fun s p => s.add (p.2.mul p.1.2.2)) Fp2.zero = Fp2.zero := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.foldl_cons]
        have hz : Fp2.zero.add (Fp2.zero.mul Fp2.zero) = Fp2.zero := by decide
        rw [hz, ih]
    have hts : ∀ n, (List.replicate n ((0, (([] : List TermJ), Fp2.zero)), Fp2.zero)).flatMap
        (fun p => claimTerms p.1.1 p.2 p.1.2.1) = [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, claimTerms]
    rw [hzip, jcOG_pos _ hok]
    dsimp only
    rw [hts 54, jcOG_pos _ (by rfl : ([].all WTerm.ok) = true), hf 54]
    rfl
  have hrd : fr.fold.rounds.length = sJ.rowVars := by simp [fr]
  have hms : canon fr.fold.maskSum = true := by decide
  rw [jcOG_pos _ hne, hcb, jcOB_some, jcOG_pos _ hrd, jcOG_pos _ hms]
  have hsq_g : ∀ (t : Tr), (t.squeeze (liftH G)).1 = zeroDig := fun t => by
    unfold Tr.squeeze liftH
    split_ifs <;> rfl
  have hcf0 : challengeFp2Of zeroDig = Fp2.zero := by decide +kernel
  have hdraw0 : ∀ (t : Tr), drawField (liftH G) t true = some (Fp2.zero, (t.squeeze (liftH G)).2) := fun t => by
    simp [drawField, Tr.challengeFp2, hsq_g t, hcf0]
  have hadd0 : Fp2.zero.add (Fp2.zero.mul Fp2.zero) = Fp2.zero := by decide +kernel
  rw [hdraw0, jcOB_some]
  dsimp only
  rw [hadd0]
  have hadv0 : ∀ (t : Tr), advance (liftH G) (Fp2.zero, Fp2.zero) Fp2.zero t
      = some (Fp2.zero, Fp2.zero, ((t.absorbFp2 (liftH G) (ascii "b6b-source-fold-round")
          [Fp2.zero, Fp2.zero]).squeeze (liftH G)).2) := fun t => by
    have hc0 : canon Fp2.zero = true := by decide
    have hch : ((t.absorbFp2 (liftH G) (ascii "b6b-source-fold-round") [Fp2.zero, Fp2.zero]).challengeFp2 (liftH G))
        = (Fp2.zero, ((t.absorbFp2 (liftH G) (ascii "b6b-source-fold-round") [Fp2.zero, Fp2.zero]).squeeze (liftH G)).2) := by
      simp [Tr.challengeFp2, hsq_g, hcf0]
    simp only [advance, hc0, Bool.and_self, ↓reduceIte, hch]
    have hl : (Fp2.zero.sub (dbl Fp2.zero)).sub Fp2.zero = Fp2.zero := by decide +kernel
    have hm : Fp2.zero.add (Fp2.zero.mul (Fp2.zero.add (Fp2.zero.mul Fp2.zero))) = Fp2.zero := by decide +kernel
    simp [hl, hm]
  have hfr : ∀ (n : ℕ) (pt : List Fp2) (t : Tr),
      ∃ t', TowerExec.foldRounds (liftH G) (List.replicate n (Fp2.zero, Fp2.zero)) pt Fp2.zero t []
        = some (pt ++ List.replicate n Fp2.zero, Fp2.zero, t', []) := by
    intro n
    induction n with
    | zero => intro pt t; exact ⟨t, by simp [TowerExec.foldRounds]⟩
    | succ n ih =>
      intro pt t
      rw [List.replicate_succ, TowerExec.foldRounds, hadv0 t]
      have hsh : shrink ([] : List Fp2) Fp2.zero = [] := rfl
      dsimp only [Option.bind_eq_bind, Bind.bind, Option.bind]
      rw [hsh]
      obtain ⟨t', ht'⟩ := ih (pt ++ [Fp2.zero]) ((t.absorbFp2 (liftH G) (ascii "b6b-source-fold-round") [Fp2.zero, Fp2.zero]).squeeze (liftH G)).2
      refine ⟨t', ?_⟩
      simpa [List.replicate_succ, List.append_assoc] using ht'
  obtain ⟨t2, ht2⟩ := hfr sJ.rowVars [] _
  have hfr_eq : fr.fold.rounds = List.replicate sJ.rowVars (Fp2.zero, Fp2.zero) := rfl
  rw [hfr_eq, ht2, jcOB_some]
  have hpow : isPow2 sJ.domain = true := by decide
  have hidx_step : ∀ (t : Tr),
      (chunks8 (t.squeeze (liftH G)).1).map (fun c => leNat c &&& (sJ.domain - 1)) = [0, 0, 0, 0] := fun t => by
    rw [hsq_g t]; decide +kernel
  have hloop : ∀ (fuel rem : ℕ) (t : Tr) (acc : List ℕ),
      (idxLoop (liftH G) sJ.domain fuel t rem acc).1 = acc ++ List.replicate (min rem (4 * fuel)) 0 := by
    intro fuel
    induction fuel with
    | zero => intro rem t acc; simp [idxLoop]
    | succ fuel ih =>
      intro rem t acc
      simp only [idxLoop]
      split_ifs with h0 h4
      · simp [h0]
      · rw [hidx_step t, show ([0, 0, 0, 0] : List ℕ) = List.replicate 4 0 from rfl, List.take_replicate]
        congr 1; simp [show min rem 4 = min rem (4 * (fuel + 1)) by omega]
      · rw [ih (rem - 4) _ (acc ++ (chunks8 (t.squeeze (liftH G)).1).map (fun c => leNat c &&& (sJ.domain - 1)))]
        rw [hidx_step t, List.append_assoc, show [0, 0, 0, 0] = List.replicate 4 0 from rfl,
          ← List.replicate_add]
        congr 2; omega
  have hci : (Tr.challengeIndices (liftH G)
      (Tr.absorb (liftH G) t2 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
      sJ.checks sJ.domain).isSome = true := by
    simp [Tr.challengeIndices, hpow]
  rcases hci_eq : Tr.challengeIndices (liftH G)
      (Tr.absorb (liftH G) t2 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
      sJ.checks sJ.domain with _ | ⟨pos, t3⟩
  · simp [hci_eq] at hci
  · have hpos_eq : pos = List.replicate sJ.checks 0 := by
      unfold Tr.challengeIndices at hci_eq
      simp only [hpow, ↓reduceIte, Option.some.injEq] at hci_eq
      have h1 := hloop sJ.checks sJ.checks
        (Tr.absorb (liftH G) t2 (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList) []
      rw [congrArg Prod.fst hci_eq] at h1
      rw [show min sJ.checks (4 * sJ.checks) = sJ.checks from by omega] at h1
      simpa using h1
    have hpos_len : pos.length = fr.cols.length := by simp [hpos_eq, fr, cols]
    dsimp only [Bind.bind, Option.bind]
    simp only [guard, Pure.pure, hpos_len, ite_true]
    have hauth : authenticate (liftH G) tags sJ zeroDig 0
        ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, List.replicate sJ.codeLog zeroDig⟩ = true := by
      unfold authenticate verifyColumn verifyPath
      have h1 : ((List.replicate (sJ.rows + 2) Fp.zero).length == sJ.lanes) = true := by decide
      have h2 : ((List.replicate sJ.codeLog zeroDig).length == sJ.codeLog) = true := by decide
      have hfp : ∀ (cur : Dig) (j : ℕ) (p : List Dig) (hp : p ≠ []),
          foldPath (liftH G) (tags sJ.role) cur j p = zeroDig := by
        intro cur j p hp
        induction p generalizing cur j with
        | nil => exact absurd rfl hp
        | cons sib p ih =>
          have hpair : ∀ a b, hashPair (liftH G) (tags sJ.role) a b = zeroDig := fun a b => by
            unfold hashPair liftH; split_ifs <;> rfl
          cases p with
          | nil =>
            simp only [foldPath]
            split_ifs <;> simp [hpair]
          | cons sib2 p2 =>
            exact ih _ (j >>> 1) (by simp)
      have hne_p : List.replicate sJ.codeLog zeroDig ≠ [] := by decide
      have hdom : (0 < sJ.domain) = true := by decide
      have hlns : (sJ.rows + 2 = sJ.lanes) = true := by decide
      have hfpz : (Fp.zero.v.toNat < P64.toNat) = true := by decide
      simp [hdom, hlns, hfpz, hfp _ 0 _ hne_p]
    have hsrc0 : ∃ fu, srcCol ((List.range sJ.rows).map (eqW (List.nil ++ List.replicate sJ.rowVars Fp2.zero)))
        sJ.rows (List.replicate (sJ.rows + 2) Fp.zero) = some fu := by
      unfold srcCol
      simp
    obtain ⟨fu0, hfu0⟩ := hsrc0
    have hzip : pos.zip fr.cols = List.replicate sJ.checks
        (0, ⟨0, ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, List.replicate sJ.codeLog zeroDig⟩⟩) := by
      rw [hpos_eq]; simp [fr, cols]
    have hsc_map : ∀ n, (List.replicate n (0, ⟨0, ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig,
          List.replicate sJ.codeLog zeroDig⟩⟩)).mapM (fun x : ℕ × Opened => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH G) tags sJ zeroDig x.1 x.2.col = true)
          let fu ← srcCol ((List.range sJ.rows).map (eqW ([] ++ List.replicate sJ.rowVars Fp2.zero)))
            sJ.rows x.2.col.words
          pure (x.1, fu.1, fu.2))
        = some (List.replicate n (0, fu0.1, fu0.2)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.mapM_cons]
        have hstep : (do
            guard ((0 : ℕ) = 0)
            guard (authenticate (liftH G) tags sJ zeroDig 0
              ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, List.replicate sJ.codeLog zeroDig⟩ = true)
            let fu ← srcCol ((List.range sJ.rows).map (eqW ([] ++ List.replicate sJ.rowVars Fp2.zero)))
              sJ.rows (List.replicate (sJ.rows + 2) Fp.zero)
            pure (0, fu.1, fu.2) : Option (ℕ × Fp2 × Fp2)) = some (0, fu0.1, fu0.2) := by
          dsimp only [Bind.bind, Option.bind, Pure.pure]
          simp only [guard, Pure.pure, hauth, ite_true]
          rw [hfu0]
        rw [hstep, jcOB_some, ih]
        rfl
    have hsc_eq : srcCols (liftH G) tags sJ zeroDig (([] : List Fp2) ++ List.replicate sJ.rowVars Fp2.zero) pos fr.cols
        = some (List.replicate sJ.checks (0, fu0.1, fu0.2)) := by
      unfold srcCols
      rw [hzip, hsc_map sJ.checks]
    rw [hsc_eq]
    dsimp only
    unfold firstBatchW
    have hdraws_ok : (draws (liftH G) (jointT3 (liftH G) t3 Fp2.zero
        (List.replicate sJ.checks (0, fu0.1, fu0.2)))
        (ascii "joint-classifier-w2-bat-weights") Fp2.zero
        (List.replicate sJ.checks (0, fu0.1, fu0.2)) true).isSome = true := by
      unfold draws
      rw [hdraw0]
      dsimp only
      have hfd : ∀ (gs : List (ℕ × Fp2 × Fp2)) (acc_tg : Fp2) (acc_ps : List (ℕ × Fp2 × Fp2)) (t : Tr),
          (gs.foldl (drawStep (liftH G) true) (some (acc_tg, acc_ps, t))).isSome = true := by
        intro gs
        induction gs with
        | nil => intro acc_tg acc_ps t; rfl
        | cons g gs ih =>
          intro acc_tg acc_ps t
          rw [List.foldl_cons]
          simp only [drawStep, hdraw0]
          exact ih _ _ _
      rw [Option.isSome_map]
      exact hfd (List.replicate sJ.checks (0, fu0.1, fu0.2)) _ [] _
    rcases hd_eq : draws (liftH G) _ _ _ _ true with _ | ⟨sc, tg, ps, t'⟩
    · simp [hd_eq] at hdraws_ok
    · rw [jcOB_some]
      have hgw_ok : (generatorWeights (attachmentCfg zeroDig 21).nttLog sJ sJ.maskWords
          (attachmentCfg zeroDig 21).geo.later.w2 ps).isSome = true := by
        have hps_fst : ps.map Prod.fst = List.replicate sJ.checks 0 := by
          have key_draws : ∀ (gs : List (ℕ × Fp2 × Fp2)) (t : Tr) (T sc' tg' : Fp2)
              (ps' : List (ℕ × Fp2 × Fp2)) (t'' : Tr),
              draws (liftH G) t (ascii "joint-classifier-w2-bat-weights") T gs true = some (sc', tg', ps', t'') →
              ps'.map Prod.fst = gs.map Prod.fst := by
            intro gs t T sc' tg' ps' t'' h
            have key : ∀ (xs : List (ℕ × Fp2 × Fp2)) (acc_tg : Fp2) (acc_ps : List (ℕ × Fp2 × Fp2)) (tr : Tr),
                xs.foldl (drawStep (liftH G) true) (some (acc_tg, acc_ps, tr)) = some (tg', ps', t'') →
                ps'.map Prod.fst = acc_ps.map Prod.fst ++ xs.map Prod.fst := by
              intro xs
              induction xs with
              | nil =>
                intro acc_tg acc_ps tr hh
                simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hh
                rw [← hh.2.1]; simp
              | cons g xs ih =>
                intro acc_tg acc_ps tr hh
                rw [List.foldl_cons] at hh
                simp only [drawStep, hdraw0] at hh
                rw [ih _ _ _ hh]
                simp [List.map_append, List.append_assoc]
            unfold draws at h
            rw [hdraw0] at h
            dsimp only at h
            cases hfl : gs.foldl (drawStep (liftH G) true) _ with
            | none => rw [hfl] at h; cases h
            | some r =>
              rcases r with ⟨tg1, ps1, t2'⟩
              rw [hfl] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, rfl, rfl⟩ := h
              simpa using key gs _ [] _ hfl
          have h1 := key_draws _ _ _ _ _ _ _ hd_eq
          simpa using h1
        have hps_len : ps.length = sJ.checks := by
          have := congrArg List.length hps_fst
          simpa using this
        have hall0 : ps.all (fun p => decide (p.1 < sJ.domain)) = true := by
          rw [List.all_eq_true]
          intro p hp
          have hpm : p.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [hps_fst] at hpm
          have := List.eq_of_mem_replicate hpm
          rw [this]
          decide
        have hcond : sJ.codeLog ≤ (attachmentCfg zeroDig 21).nttLog
            ∧ sJ.width + sJ.pads + sJ.maskWords + sJ.pads ≤ s2J.rows * s2J.width := by
          decide
        unfold generatorWeights
        dsimp only [attachmentCfg] at hcond ⊢
        simp only [hcond.1, hcond.2, hall0, decide_true, Bool.and_self]
        simp
      rcases hgw_eq : generatorWeights (attachmentCfg zeroDig 21).nttLog sJ sJ.maskWords
          (attachmentCfg zeroDig 21).geo.later.w2 ps with _ | w
      · simp [hgw_eq] at hgw_ok
      · dsimp only [attachmentCfg] at hgw_eq
        dsimp only
        rw [show shield3bOutJointGeo.src = sJ from rfl, hgw_eq]
        rfl

theorem jointBindFirstOC_witness (V : PublicInstance Unit) (hjk : V.jointKey = zeroDig) (hntt : V.nttLog = 21) :
    let G : QB 512 → Dig := fun _ => zeroDig
    let cols : List Opened := List.replicate sJ.checks
      ⟨0, ⟨List.replicate (sJ.rows + 2) Fp.zero, zeroDig, List.replicate sJ.codeLog zeroDig⟩⟩
    let fr : LaterP := ⟨zeroDig, ⟨Fp2.zero, List.replicate sJ.rowVars (Fp2.zero, Fp2.zero)⟩, cols⟩
    ((jointBindFirstOC (L := 512) V ⟨zeroDig, 0, some zeroDig⟩ zeroDig fxGoodSites fr).run G).isSome = true := by
  intro G cols fr
  have hb := bindJointOC_witness G V.jointKey zeroDig zeroDig
  have hf := firstJointOC_witness V.tags
  simp only [jointBindFirstOC, OC.run_bind]
  rcases hbr : (bindJointOC (L := 512) V.jointKey shield3bOutJointGeo ZK60.J.sites
      ⟨zeroDig, 0, some zeroDig⟩ zeroDig fxGoodSites).run G with _ | ⟨trial, child, ws⟩
  · change ((bindJointOC (L := 512) V.jointKey shield3bOutJointGeo 54 ⟨zeroDig, 0, some zeroDig⟩
      zeroDig fxGoodSites).run G) = none at hbr
    rw [hbr] at hb
    exact absurd hb (by decide)
  · dsimp only
    have hrun := bindJointOC_run G V.jointKey shield3bOutJointGeo ZK60.J.sites
      ⟨zeroDig, 0, some zeroDig⟩ zeroDig fxGoodSites ⟨rfl, by simp [fxGoodSites], fun c hc => by
        rcases List.mem_map.mp hc with ⟨i, _, rfl⟩; simp⟩
    rw [hrun] at hbr
    have hbind_unpack : ∃ t1,
        fxGoodSites.zipIdx.foldlM (fun t (x : SiteJ × ℕ) =>
          (guard (x.1.layoutOk = true ∧ x.1.kind = some x.2) : Option Unit) >>= fun _ =>
          (guard (canon x.1.value = true) : Option Unit) >>= fun _ =>
          pure (absorbSite (liftH G) t x.2 x.1))
          (Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) ⟨zeroDig, 0, some zeroDig⟩
            (ascii "joint-classifier-final-source-root") zeroDig.toList)
            (ascii "joint-classifier-final-site-count") (UInt64.ofNat fxGoodSites.length)) = some t1
        ∧ ∃ t2, drawFields (liftH G) t1 fxGoodSites.length true = some (ws, t2)
        ∧ child = jointChildTr (liftH G) V.jointKey zeroDig shield3bOutJointGeo zeroDig t2 := by
      unfold bindJoint at hbr
      rw [show ZK60.J.sites = 54 from rfl] at hbr
      have hlen : fxGoodSites.length = 54 := by simp [fxGoodSites]
      have hg54 : (guard (fxGoodSites.length = 54) : Option Unit) = some () := by simp [hlen]
      simp only [Option.bind_eq_bind, Option.bind_some] at hbr
      rw [hg54] at hbr
      simp only [Option.bind_some] at hbr
      cases hfm : fxGoodSites.zipIdx.foldlM (m := Option) _ _ with
      | none =>
        have hfm' := hfm
        simp only [Option.bind_eq_bind] at hfm'
        rw [hfm'] at hbr
        cases hbr
      | some t1 =>
        have hfm' := hfm
        simp only [Option.bind_eq_bind] at hfm'
        rw [hfm', Option.bind_some] at hbr
        cases hdr : drawFields (liftH G) t1 fxGoodSites.length true with
        | none => rw [hdr] at hbr; cases hbr
        | some p =>
          obtain ⟨ws', t2⟩ := p
          rw [hdr, Option.bind_some] at hbr
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hbr
          exact ⟨t1, rfl, t2, by rw [← hbr.2.2]; exact hdr, by unfold jointChildTr jointChildPrev absorbAll; exact hbr.2.1.symm⟩
    obtain ⟨t1, _, t2, hdr, hchild⟩ := hbind_unpack
    have hws_zero : ws = List.replicate 54 Fp2.zero := by
      have hdf0 : ∀ (t : Tr) (n : ℕ),
          ∃ t', drawFields (liftH G) t n true = some (List.replicate n Fp2.zero, t') := by
        intro t n
        induction n generalizing t with
        | zero => exact ⟨t, rfl⟩
        | succ n ih =>
          have hcf0 : challengeFp2Of zeroDig = Fp2.zero := by decide +kernel
          have hsq : (t.squeeze (liftH G)).1 = zeroDig := by
            unfold Tr.squeeze liftH; split_ifs <;> rfl
          have hdf : drawField (liftH G) t true = some (Fp2.zero, (t.squeeze (liftH G)).2) := by
            simp [drawField, Tr.challengeFp2, hsq, hcf0]
          obtain ⟨t', iht⟩ := ih (t.squeeze (liftH G)).2
          exact ⟨t', by rw [drawFields, hdf]; dsimp only; rw [iht]; rfl⟩
      obtain ⟨t', ht'⟩ := hdf0 t1 fxGoodSites.length
      rw [ht'] at hdr
      simp only [Option.some.injEq, Prod.mk.injEq] at hdr
      rw [← hdr.1]
      rfl
    have hchild_zero : child = ⟨zeroDig, 0, some zeroDig⟩ := by
      rw [hchild]
      have hab : ∀ (t : Tr) (l x : List UInt8), t.counter = 0 → t.key = some zeroDig →
          t.absorb (liftH G) l x = ⟨zeroDig, 0, some zeroDig⟩ := fun t l x hc hk => by
        unfold Tr.absorb liftH
        split_ifs
        · simp [hc, hk]; rfl
        · simp [hc, hk]
      have hfold : ∀ (ops : List (List UInt8 × List UInt8)) (t : Tr),
          t.state = zeroDig → t.counter = 0 → t.key = some zeroDig →
          ops.foldl (fun t o => Tr.absorb (liftH G) t o.1 o.2) t = ⟨zeroDig, 0, some zeroDig⟩ := by
        intro ops
        induction ops with
        | nil =>
          intro t hs hc hk
          rcases t with ⟨st, c, k⟩
          dsimp only at hs hc hk
          subst hs; subst hc; subst hk; rfl
        | cons o ops ih =>
          intro t _ hc hk
          rw [List.foldl_cons, hab t o.1 o.2 hc hk]
          exact ih ⟨zeroDig, 0, some zeroDig⟩ rfl rfl rfl
      have hnew0 : Tr.newTagged (liftH G) (ascii jointOpening) V.jointKey = ⟨zeroDig, 0, some zeroDig⟩ := by
        unfold Tr.newTagged Tr.newKeyed liftH; rw [hjk]; split_ifs <;> rfl
      simp only [jointChildTr, jointChildPrev, absorbAll, hnew0]
      rw [hab ⟨zeroDig, 0, some zeroDig⟩ _ _ rfl rfl, hab _ _ _ rfl rfl]
      exact hfold _ _ rfl rfl rfl
    rw [hws_zero, hchild_zero, hjk, hntt]
    rw [OC.run_bind]
    rcases hres : (firstJointOC (L := 512) V.tags (attachmentCfg zeroDig 21) fxGoodSites
        ⟨zeroDig, 0, some zeroDig⟩ (List.replicate 54 Fp2.zero) zeroDig fr).run G with _ | b
    · dsimp only at hf; rw [hres] at hf; exact absurd hf (by decide)
    · rfl

end ReplayOC

/-! ## 3. Forest setup, trace-back decoders, and `WideHit` cover -/

section ForestCover

/-- No rekey links in the joint first-rung forest (`nestPick` reads every absorb and squeeze as `.std`). -/
def R_J : List UInt8 → Bool := fun _ => false

/-- All keys allowed in the joint first-rung forest. -/
def Ks_J : Option Dig → Prop := fun _ => True

instance : DecidablePred Ks_J := fun _ => isTrue trivial

/-- Two-root start queries: `false` is the run root `(key, startMsg domain)`, `true` is the joint child root
`(some V.jointKey, startMsg jointOpening)`. -/
def stJ {L : ℕ} (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (kJoint : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) : Bool → QB L
  | false => (key, ⟨startMsg domain, hL⟩)
  | true => (some kJoint, ⟨startMsg (ascii jointOpening), hLJ⟩)

theorem stJ_inj {L : ℕ} (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (kJoint : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hdom : domain ≠ ascii jointOpening) :
    Function.Injective (stJ key domain hL kJoint hLJ) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exfalso
    have hm : ((stJ key domain hL kJoint hLJ false).2.1) = ((stJ key domain hL kJoint hLJ true).2.1) :=
      congrArg (fun x => x.2.1) h
    simp only [stJ, startMsg] at hm
    exact hdom (List.append_cancel_left hm)
  · exfalso
    have hm : ((stJ key domain hL kJoint hLJ true).2.1) = ((stJ key domain hL kJoint hLJ false).2.1) :=
      congrArg (fun x => x.2.1) h
    simp only [stJ, startMsg] at hm
    exact hdom (List.append_cancel_left hm).symm
  · rfl

theorem stJ_hst {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (kJoint : Dig)
    (hsJ : decodeLink (startMsg (ascii jointOpening)) = none)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L) :
    ∀ c, decodeLink (stJ key domain hL kJoint hLJ c).2.1 = none
  | false => hs
  | true => hsJ

theorem jointOpening_start_noLink : decodeLink (startMsg (ascii jointOpening)) = none := by
  decide +kernel

theorem jointOpening_start_len : (startMsg (ascii jointOpening)).length ≤ 512 := by
  decide +kernel

/-- The joint first-rung forest encoding. -/
noncomputable def forestJJ {L : ℕ} (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (kJoint : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hdom : domain ≠ ascii jointOpening) : ChainEncF Bool (ItF R_J Ks_J L) (QB L) Dig :=
  forestJ R_J Ks_J L (stJ key domain hL kJoint hLJ)
    (stJ_inj key domain hL kJoint hLJ hdom)
    (stJ_hst key domain hs hL kJoint jointOpening_start_noLink hLJ)

/-- Single-root forest encoding anchored at `(some kJoint, startMsg jointOpening)`. -/
noncomputable def forestJ1 {L : ℕ} (kJoint : Dig)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L) :
    ChainEncF Unit (ItF R_J Ks_J L) (QB L) Dig :=
  forestJ R_J Ks_J L
    (fun _ => ((some kJoint : Option Dig), ⟨startMsg (ascii jointOpening), hLJ⟩))
    (fun _ _ _ => rfl)
    (fun _ => jointOpening_start_noLink)

/-- Bind step width rule: every squeeze has width `54`. -/
def wfBind : UInt64 → ℕ := fun _ => 54

theorem wfBind_pos (k : UInt64) : 0 < wfBind k := by unfold wfBind; omega
theorem wfBind_le64 (k : UInt64) : wfBind k ≤ 2 ^ 64 := by unfold wfBind; omega

/-- First-rung child step width rule: `6 ↦ 69` (`challengeIndices`), `75 ↦ 551` (`draws`), else `1`. -/
def wfFirst (c : UInt64) : ℕ :=
  if c = 6 then 69 else if c = 75 then 551 else 1

theorem wfFirst_pos (c : UInt64) : 0 < wfFirst c := by
  unfold wfFirst; split_ifs <;> omega

theorem wfFirst_le64 (c : UInt64) : wfFirst c ≤ 2 ^ 64 := by
  unfold wfFirst; split_ifs <;> decide

/-- Trace back `n` steps from digest `d` in log `P`, returning the traced chain items and base digest. -/
def traceBackStep {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) : ℕ → Dig → Option (List (ItF R_J Ks_J L × Dig) × Dig)
  | 0, d => some ([], d)
  | n + 1, d =>
    match findPre P d with
    | none => none
    | some y =>
      match C.ldec y with
      | none => none
      | some (d', it) =>
        (traceBackStep C P n d').map (fun r => (r.1 ++ [(it, d)], r.2))

theorem traceBackStep_witness {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (d : Dig) : traceBackStep C P 0 d = some ([], d) := rfl

/-- Forward segment of chain items starting from digest `d0` (without requiring `d0` to be a start digest). -/
def chainSeg {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    List (ItF R_J Ks_J L × Dig) → Dig → List (ItF R_J Ks_J L) → List (ItF R_J Ks_J L × Dig) × Dig
  | τ, d, [] => (τ, d)
  | τ, d, it :: its =>
    let d' := H (C.link d it)
    chainSeg C H (τ ++ [(it, d')]) d' its

/-- Queries asked by `chainSeg` from digest `d0`. -/
def chainSegQs {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    Dig → List (ItF R_J Ks_J L) → List (QB L)
  | _, [] => []
  | d, it :: its => C.link d it :: chainSegQs C H (H (C.link d it)) its

theorem chainSeg_append {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    ∀ (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its₁ its₂ : List (ItF R_J Ks_J L)),
      chainSeg C H τ d (its₁ ++ its₂) =
        let r := chainSeg C H τ d its₁
        chainSeg C H r.1 r.2 its₂
  | _τ, _d, [], _its₂ => rfl
  | _τ, _d, _it :: its₁, its₂ => chainSeg_append C H _ _ its₁ its₂

theorem chainSeg_snoc {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its : List (ItF R_J Ks_J L)) (it : ItF R_J Ks_J L) :
    chainSeg C H τ d (its ++ [it]) =
      let r := chainSeg C H τ d its
      (r.1 ++ [(it, H (C.link r.2 it))], H (C.link r.2 it)) := by
  rw [chainSeg_append]
  rfl

theorem chainSegQs_append {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    ∀ (d : Dig) (its₁ its₂ : List (ItF R_J Ks_J L)),
      chainSegQs C H d (its₁ ++ its₂) =
        chainSegQs C H d its₁ ++ chainSegQs C H (chainSeg C H [] d its₁).2 its₂
  | d, [], its₂ => rfl
  | d, it :: its₁, its₂ => by
    rw [List.cons_append, chainSegQs, chainSegQs, List.cons_append, chainSegQs_append C H _ its₁ its₂]
    have hfst : ∀ τ1 τ2 : List (ItF R_J Ks_J L × Dig), ∀ d0 xs,
        (chainSeg C H τ1 d0 xs).2 = (chainSeg C H τ2 d0 xs).2 := by
      intro τ1 τ2 d0 xs
      induction xs generalizing τ1 τ2 d0 with
      | nil => rfl
      | cons x xs ih => exact ih _ _ _
    rw [hfst [] [(it, H (C.link d it))] (H (C.link d it)) its₁]
    rfl

theorem chainSegQs_snoc {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (d : Dig) (its : List (ItF R_J Ks_J L)) (it : ItF R_J Ks_J L) :
    chainSegQs C H d (its ++ [it]) =
      chainSegQs C H d its ++ [C.link (chainSeg C H [] d its).2 it] := by
  rw [chainSegQs_append]
  rfl

theorem chainSeg_fst_length {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    ∀ (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its : List (ItF R_J Ks_J L)),
      (chainSeg C H τ d its).1.length = τ.length + its.length
  | τ, d, [] => by simp [chainSeg]
  | τ, d, it :: its => by
    rw [chainSeg, chainSeg_fst_length C H _ _ its]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Backward trace-back recovers any chain segment logged in `P` when `P` has no collisions. -/
theorem traceBackStep_chain {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) {P : List (QB L × Dig)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) (d0 : Dig) :
    ∀ (its : List (ItF R_J Ks_J L)),
      (∀ y ∈ chainSegQs C H d0 its, y ∈ P.map Prod.fst) →
      traceBackStep C P its.length (chainSeg C H [] d0 its).2 =
        some ((chainSeg C H [] d0 its).1, d0) := by
  intro its
  induction its using List.reverseRecOn with
  | nil =>
    intro _
    rfl
  | append_singleton its it ih =>
    intro hqs
    rw [chainSegQs_snoc] at hqs
    have hq_pre : ∀ y ∈ chainSegQs C H d0 its, y ∈ P.map Prod.fst :=
      fun y hy => hqs y (List.mem_append_left _ hy)
    have hyl : C.link (chainSeg C H [] d0 its).2 it ∈ P.map Prod.fst :=
      hqs _ (List.mem_append_right _ List.mem_cons_self)
    have hfp : findPre P (H (C.link (chainSeg C H [] d0 its).2 it)) =
        some (C.link (chainSeg C H [] d0 its).2 it) := by
      refine ChainEnc.findPre_of_noColl H hP hyl fun a ha hne => ?_
      rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
      rcases List.mem_map.mp hyl with ⟨eb, heb, heb1⟩
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have hnc' := hnc ea hea eb heb hne'
      have h2 := hP eb heb
      rw [heb1] at h2
      rw [← hP ea hea, ← h2]
      exact hnc'
    rw [List.length_append, List.length_singleton, chainSeg_snoc]
    simp only [traceBackStep, hfp, C.ldec_link, ih hq_pre, Option.map_some]

/-- Unless a guess occurs, every query of a chain segment is logged before the first occurrence of the next link query. -/
theorem chainSeg_ordered {L : ℕ} {ι : Type} [Nonempty ι] (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) {Ls : List (QB L × Dig)} (hL : ∀ e ∈ Ls, e.2 = H e.1)
    (hng : ¬ FreshHitQ C.tgtF Ls) (d0 : Dig) :
    ∀ (its : List (ItF R_J Ks_J L)),
      (∀ y ∈ chainSegQs C H d0 its, y ∈ Ls.map Prod.fst) →
      ∀ {t : ℕ} {e : QB L × Dig} (it : ItF R_J Ks_J L),
        Ls[t]? = some e →
        e.1 = C.link (chainSeg C H [] d0 its).2 it →
        ∀ y ∈ chainSegQs C H d0 its, y ∈ (Ls.take t).map Prod.fst := by
  intro its
  induction its using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _ _ y hy
    simp [chainSegQs] at hy
  | append_singleton its it' ih =>
    intro hqs t e it ht he y hy
    rw [chainSegQs_snoc] at hqs hy
    rw [chainSeg_snoc] at he
    have hyl : C.link (chainSeg C H [] d0 its).2 it' ∈ Ls.map Prod.fst :=
      hqs _ (List.mem_append_right _ List.mem_cons_self)
    have hlast : C.link (chainSeg C H [] d0 its).2 it' ∈ (Ls.take t).map Prod.fst := by
      refine (C.toEnc (Classical.arbitrary ι)).inorder_step H hL hng hyl ht (it := it) ?_
      rw [he]
      exact (C.toEnc (Classical.arbitrary ι)).ldec_link _ _
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨tp, ep, hp1, hp2, hp3⟩ := exists_first hyl
      have htp : tp < t := first_lt_of_mem_take hlast hp3
      exact mem_take_mono (ih (fun z hz => hqs z (List.mem_append_left _ hz)) it' hp1 hp2 y hy) htp.le
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact hlast

/-! ### Byte and absorb-chain decoders for `bindJoint` and `firstJoint` -/

/-- Exact 8-byte little-endian `ℕ` decoder. -/
def decNatU64 (b : List UInt8) : Option ℕ :=
  if b.length = 8 then some (leNat b) else none

theorem decNatU64_le64_ofNat {n : ℕ} (hn : n < 2 ^ 64) :
    decNatU64 (le64 (UInt64.ofNat n)) = some n := by
  unfold decNatU64
  rw [ite_eq_left_of_eq_true _ _ (eq_true (le64_length _)), leNat_le64_ofNat hn]

theorem decNatU64_witness : decNatU64 (le64 0) = some 0 :=
  decNatU64_le64_ofNat (by norm_num)

theorem fp2_toBytes_length (a : Fp2) : a.toBytes.length = 16 := by
  simp only [Fp2.toBytes, Fp.toBytes, List.length_append, le64_length]

theorem fp2_fromBytes_append (a : Fp2) (ha : a.Canon) (r : List UInt8) :
    Fp2.fromBytes (a.toBytes ++ r) = a := by
  have htake8 : ∀ (xs ys : List UInt8), xs.length = 8 → (xs ++ ys).take 8 = xs := fun xs ys hx => by
    rw [List.take_append_of_le_length hx.ge, List.take_of_length_le hx.le]
  have hdrop8 : ∀ (xs ys : List UInt8), xs.length = 8 → (xs ++ ys).drop 8 = ys := fun xs ys hx => by
    rw [List.drop_append_of_le_length hx.ge, List.drop_of_length_le hx.le, List.nil_append]
  have hl0 : a.c0.toBytes.length = 8 := by simp [Fp.toBytes, le64_length]
  have hl1 : a.c1.toBytes.length = 8 := by simp [Fp.toBytes, le64_length]
  have heq : Fp2.fromBytes (a.toBytes ++ r) = Fp2.fromBytes a.toBytes := by
    unfold Fp2.fromBytes Fp2.toBytes
    rw [List.append_assoc, htake8 _ _ hl0, hdrop8 _ _ hl0, htake8 _ _ hl1,
      htake8 _ _ hl0, hdrop8 _ _ hl0, List.take_of_length_le hl1.le]
  rw [heq, Fp2.fromBytes_toBytes a ha]

/-- Exact 16-byte `Fp2` decoder. -/
def decFp2Exact (b : List UInt8) : Option Fp2 :=
  if b.length = 16 then some (Fp2.fromBytes b) else none

theorem decFp2Exact_toBytes (a : Fp2) (ha : a.Canon) :
    decFp2Exact ([a].flatMap Fp2.toBytes) = some a := by
  have h1 : ([a].flatMap Fp2.toBytes) = a.toBytes := by simp
  rw [h1]
  unfold decFp2Exact
  rw [ite_eq_left_of_eq_true _ _ (eq_true (fp2_toBytes_length a)), Fp2.fromBytes_toBytes a ha]

theorem decFp2Exact_witness : decFp2Exact ([Fp2.zero].flatMap Fp2.toBytes) = some Fp2.zero :=
  decFp2Exact_toBytes Fp2.zero (by decide)

/-- Exact `n`-element `Fp2` list decoder. -/
def decFp2ListExact (n : ℕ) (b : List UInt8) : Option (List Fp2) :=
  if b.length = 16 * n then
    some ((List.range n).map fun i => Fp2.fromBytes (b.drop (16 * i)))
  else none

theorem flatMap_fp2_toBytes_length (xs : List Fp2) :
    (xs.flatMap Fp2.toBytes).length = 16 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, fp2_toBytes_length, ih, List.length_cons]
    ring

theorem decFp2ListExact_toBytes (xs : List Fp2) (hxs : ∀ x ∈ xs, x.Canon) :
    decFp2ListExact xs.length (xs.flatMap Fp2.toBytes) = some xs := by
  unfold decFp2ListExact
  rw [ite_eq_left_of_eq_true _ _ (eq_true (flatMap_fp2_toBytes_length xs))]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have ih' := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.mul_zero, List.drop_zero, List.flatMap_cons]
    rw [fp2_fromBytes_append x hx]
    refine congrArg (x :: ·) ?_
    have hdrop : ∀ i, ((x.toBytes ++ xs.flatMap Fp2.toBytes).drop (16 * (i + 1)))
        = (xs.flatMap Fp2.toBytes).drop (16 * i) := fun i => by
      rw [show 16 * (i + 1) = 16 + 16 * i by ring, ← List.drop_drop,
        List.drop_append_of_le_length (fp2_toBytes_length x).ge,
        List.drop_of_length_le (fp2_toBytes_length x).le, List.nil_append]
    simp_rw [hdrop]
    exact ih'

theorem decFp2ListExact_witness : decFp2ListExact 0 [] = some [] := rfl

/-- Decode a 6-op term segment produced by `termAbsOps`. -/
def decTermOps : List (List UInt8 × List UInt8) → Option TermJ
  | [(l0, b0), (l1, b1), (l2, b2), (l3, b3), (l4, b4), (l5, b5)] => do
    guard (l0 = ascii "joint-classifier-term-row")
    guard (l1 = ascii "joint-classifier-term-column")
    guard (l2 = ascii "joint-classifier-term-log")
    guard (l3 = ascii "joint-classifier-term-coefficient")
    guard (l4 = ascii "joint-classifier-term-is-evaluation")
    guard (l5 = ascii "joint-classifier-term-point")
    let row ← decNatU64 b0
    let col ← decNatU64 b1
    let lg ← decNatU64 b2
    let coef ← decFp2Exact b3
    let isEv ← decNatU64 b4
    if isEv = 1 then
      let pt ← decFp2ListExact lg b5
      pure ⟨row, col, lg, coef, some pt⟩
    else if isEv = 0 then
      if b5 = [] then pure ⟨row, col, lg, coef, none⟩ else none
    else none
  | _ => none

theorem decTermOps_witness :
    decTermOps [(ascii "joint-classifier-term-row", le64 0),
      (ascii "joint-classifier-term-column", le64 0),
      (ascii "joint-classifier-term-log", le64 0),
      (ascii "joint-classifier-term-coefficient", [Fp2.zero].flatMap Fp2.toBytes),
      (ascii "joint-classifier-term-is-evaluation", le64 0),
      (ascii "joint-classifier-term-point", [])] = some ⟨0, 0, 0, Fp2.zero, none⟩ := by
  have hz : ([Fp2.zero].flatMap Fp2.toBytes) = Fp2.zero.toBytes := by simp
  simp [decTermOps, decNatU64_witness, hz, show decFp2Exact Fp2.zero.toBytes = some Fp2.zero from decFp2Exact_witness]

/-- Decode `n` concatenated term segments. -/
def decTermsOps : ℕ → List (List UInt8 × List UInt8) → Option (List TermJ × List (List UInt8 × List UInt8))
  | 0, rest => some ([], rest)
  | n + 1, l => do
    guard (6 ≤ l.length)
    let m ← decTermOps (l.take 6)
    let (ms, rest) ← decTermsOps n (l.drop 6)
    pure (m :: ms, rest)

theorem decTermsOps_witness : decTermsOps 0 [] = some ([], []) := rfl

/-- Decode one indexed site segment (`siteAbsOps`). -/
def decSiteOps (idx : ℕ) : List (List UInt8 × List UInt8) → Option (SiteJ × List (List UInt8 × List UInt8))
  | (l0, b0) :: (l1, b1) :: (l2, b2) :: rest => do
    guard (l0 = ascii "joint-classifier-final-site")
    guard (l1 = ascii "joint-classifier-final-value")
    guard (l2 = ascii "joint-classifier-final-part-count")
    let k ← decNatU64 b0
    guard (k = idx)
    let val ← decFp2Exact b1
    let nt ← decNatU64 b2
    let (ts, rest') ← decTermsOps nt rest
    pure (⟨true, some idx, val, ts⟩, rest')
  | _ => none

theorem decSiteOps_witness :
    decSiteOps 0 [(ascii "joint-classifier-final-site", le64 0),
      (ascii "joint-classifier-final-value", [Fp2.zero].flatMap Fp2.toBytes),
      (ascii "joint-classifier-final-part-count", le64 0)]
      = some (⟨true, some 0, Fp2.zero, []⟩, []) := by
  have hz : ([Fp2.zero].flatMap Fp2.toBytes) = Fp2.zero.toBytes := by simp
  simp [decSiteOps, decNatU64_witness, hz, show decFp2Exact Fp2.zero.toBytes = some Fp2.zero from decFp2Exact_witness, decTermsOps]

/-- Decode `n` consecutive sites starting at index `idx`. -/
def decSitesOps : ℕ → ℕ → List (List UInt8 × List UInt8) → Option (List SiteJ)
  | _, 0, [] => some []
  | idx, n + 1, l => do
    let (s, rest) ← decSiteOps idx l
    let ss ← decSitesOps (idx + 1) n rest
    pure (s :: ss)
  | _, _, _ => none

theorem decSitesOps_witness : decSitesOps 0 0 [] = some [] := rfl

/-- Decode `bindSitesOps`: source root and 54 sites. -/
def decBindOps : List (List UInt8 × List UInt8) → Option (Dig × List SiteJ)
  | (l0, b0) :: (l1, b1) :: rest => do
    guard (l0 = ascii "joint-classifier-final-source-root")
    guard (l1 = ascii "joint-classifier-final-site-count")
    let root ← digOf? b0
    let cnt ← decNatU64 b1
    guard (cnt = 54)
    let wc ← decSitesOps 0 54 rest
    pure (root, wc)
  | _ => none

/-- Extract `(label, payload)` pairs from absorb operations. -/
def opsToPairs : List Op → List (List UInt8 × List UInt8)
  | [] => []
  | .absorb l x :: rest => (l, x) :: opsToPairs rest
  | .squeeze :: rest => opsToPairs rest

theorem opsToPairs_append (a b : List Op) : opsToPairs (a ++ b) = opsToPairs a ++ opsToPairs b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [opsToPairs, ih]

theorem opsToPairs_flatMap {α : Type} (f : α → List Op) (xs : List α) :
    opsToPairs (xs.flatMap f) = xs.flatMap (fun x => opsToPairs (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [opsToPairs_append, ih]

theorem decTermOps_ops (m : TermJ) (hr : m.row < 2 ^ 64) (hc : m.column < 2 ^ 64) (hl : m.log < 2 ^ 64)
    (hcoef : m.coef.Canon) (hpt : ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) :
    decTermOps (opsToPairs (termAbsOps m)) = some m := by
  unfold termAbsOps
  simp only [opsToPairs, decTermOps]
  dsimp only [bind, Option.bind]
  simp only [guard, ite_true, Pure.pure, decNatU64_le64_ofNat hr,
    decNatU64_le64_ofNat hc, decNatU64_le64_ofNat hl, decFp2Exact_toBytes m.coef hcoef]
  rcases hp : m.point with _ | pt
  · have h0 : decNatU64 (le64 0) = some 0 := by decide
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, Option.getD_none, h0]
    cases m; simp at hp; subst hp; rfl
  · obtain ⟨hlen, hcan⟩ := hpt pt hp
    have h1 : decNatU64 (le64 1) = some 1 := by decide
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, h1]
    rw [← hlen, decFp2ListExact_toBytes pt hcan]
    rcases m with ⟨r, c, l, cf, p⟩
    dsimp only at hp hlen ⊢
    rw [hlen]; subst hp; rfl

theorem decTermsOps_ops : ∀ (ts : List TermJ) (rest : List (List UInt8 × List UInt8)),
    (∀ m ∈ ts, m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧ m.log < 2 ^ 64 ∧ m.coef.Canon ∧
      ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) →
    decTermsOps ts.length (opsToPairs (ts.flatMap termAbsOps) ++ rest) = some (ts, rest)
  | [], rest, _ => rfl
  | m :: ts, rest, h => by
    obtain ⟨hmr, hmc, hml, hmcoef, hmpt⟩ := h m List.mem_cons_self
    have hrest := decTermsOps_ops ts rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have htake : (opsToPairs (termAbsOps m)).length = 6 := rfl
    have heq : opsToPairs ((m :: ts).flatMap termAbsOps) ++ rest
        = opsToPairs (termAbsOps m) ++ (opsToPairs (ts.flatMap termAbsOps) ++ rest) := by
      rw [List.flatMap_cons, opsToPairs_append, List.append_assoc]
    rw [List.length_cons, heq, decTermsOps]
    have hge : 6 ≤ (opsToPairs (termAbsOps m) ++ (opsToPairs (ts.flatMap termAbsOps) ++ rest)).length := by
      rw [List.length_append, htake]; omega
    rw [jcOG_pos _ hge, List.take_append_of_le_length htake.le, List.take_of_length_le htake.le,
      decTermOps_ops m hmr hmc hml hmcoef hmpt, jcOB_some,
      List.drop_append_of_le_length htake.le, List.drop_of_length_le htake.le, List.nil_append,
      hrest]
    rfl

theorem decSiteOps_ops (idx : ℕ) (hidx : idx < 2 ^ 64) (s : SiteJ) (hl : s.layoutOk = true)
    (hk : s.kind = some idx) (hv : canon s.value = true) (ht_len : s.terms.length < 2 ^ 64)
    (ht : ∀ m ∈ s.terms, m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧ m.log < 2 ^ 64 ∧ m.coef.Canon ∧
      ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon)
    (rest : List (List UInt8 × List UInt8)) :
    decSiteOps idx (opsToPairs (siteAbsOps idx s) ++ rest) = some (s, rest) := by
  have hv' : s.value.Canon := by
    have hP : P64.toNat = gP := by decide
    have hcanon : s.value.c0.v.toNat < P64.toNat ∧ s.value.c1.v.toNat < P64.toNat := by
      simpa [canon] using hv
    exact show s.value.c0.v.toNat < gP ∧ s.value.c1.v.toNat < gP from ⟨hP ▸ hcanon.1, hP ▸ hcanon.2⟩
  unfold siteAbsOps
  simp only [opsToPairs, List.cons_append, List.nil_append, decSiteOps]
  dsimp only [bind, Option.bind]
  simp only [guard, ite_true, Pure.pure]
  rw [decNatU64_le64_ofNat hidx]
  dsimp only
  simp only [ite_true, decFp2Exact_toBytes s.value hv', decNatU64_le64_ofNat ht_len,
    decTermsOps_ops s.terms rest ht]
  rcases s with ⟨lok, kd, val, ts⟩
  dsimp only at hl hk
  subst lok; subst hk; rfl

theorem decSitesOps_ops : ∀ (idx : ℕ) (xs : List SiteJ),
    idx + xs.length ≤ 2 ^ 64 →
    (∀ p ∈ xs.zipIdx idx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true ∧
      p.1.terms.length < 2 ^ 64 ∧ ∀ m ∈ p.1.terms, m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧
        m.log < 2 ^ 64 ∧ m.coef.Canon ∧ ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) →
    decSitesOps idx xs.length ((xs.zipIdx idx).flatMap fun x => opsToPairs (siteAbsOps x.2 x.1)) = some xs
  | _, [], _, _ => rfl
  | idx, s :: xs, hbd, h => by
    have hs := h (s, idx) (by simp)
    have htail := decSitesOps_ops (idx + 1) xs (by simp at hbd; omega)
      (fun p hp => h p (by simp [List.zipIdx_cons]; exact Or.inr hp))
    rw [List.length_cons, List.zipIdx_cons, List.flatMap_cons, decSitesOps]
    dsimp only [bind, Option.bind, Pure.pure]
    rw [decSiteOps_ops idx (by simp at hbd; omega) s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 _]
    dsimp only
    rw [htail]

theorem decBindOps_ops (root : Dig) (wc : List SiteJ) (hwc : wc.length = 54)
    (h : ∀ p ∈ wc.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true ∧
      p.1.terms.length < 2 ^ 64 ∧ ∀ m ∈ p.1.terms, m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧
        m.log < 2 ^ 64 ∧ m.coef.Canon ∧ ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) :
    decBindOps (opsToPairs (bindSitesOps wc root)) = some (root, wc) := by
  unfold bindSitesOps
  simp only [opsToPairs, List.cons_append, List.nil_append, opsToPairs_flatMap, decBindOps]
  dsimp only [bind, Option.bind]
  simp only [guard, ite_true, Pure.pure, digOf?_toList]
  rw [decNatU64_le64_ofNat (by rw [hwc]; norm_num : wc.length < 2 ^ 64)]
  dsimp only
  simp only [hwc, ite_true]
  rw [← hwc, decSitesOps_ops 0 wc (by rw [hwc]; norm_num) h]

theorem decBindOps_witness : decBindOps (opsToPairs (bindSitesOps fxGoodSites zeroDig)) = some (zeroDig, fxGoodSites) := by
  refine decBindOps_ops zeroDig fxGoodSites (by simp [fxGoodSites]) fun p hp => ?_
  have hget := List.mem_zipIdx_iff_getElem?.mp hp
  by_cases hlt : p.2 < fxGoodSites.length
  · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [← hget]
    simp [fxGoodSites, List.getElem_map]
    decide
  · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
    cases hget

/-! ### Backward chain tracers from squeeze queries -/

/-- Extract `(label, payload)` pairs from a list of `.std _ (.absorb label payload)` chain items. -/
def absPairsOf {L : ℕ} : List (ItF R_J Ks_J L × Dig) → Option (List (List UInt8 × List UInt8))
  | [] => some []
  | (it, _) :: rest =>
    match it.1.1 with
    | .std _ (.absorb l x) => (absPairsOf rest).map (fun ps => (l, x) :: ps)
    | _ => none

theorem absPairsOf_witness {L : ℕ} : absPairsOf (L := L) [] = some [] := rfl

theorem absPairsOf_append {L : ℕ} (a b : List (ItF R_J Ks_J L × Dig)) :
    absPairsOf (a ++ b) = (do
      let pa ← absPairsOf a
      let pb ← absPairsOf b
      pure (pa ++ pb)) := by
  induction a with
  | nil => simp [absPairsOf]
  | cons x a ih =>
    rcases x with ⟨⟨⟨it, hit⟩, _⟩, d⟩
    cases it with
    | rekey _ _ _ => simp [absPairsOf]
    | std k ti =>
      cases ti with
      | squeeze _ => simp [absPairsOf]
      | absorb l x =>
        simp only [List.cons_append, absPairsOf, ih]
        cases absPairsOf a <;> cases absPairsOf b <;> rfl

/-- Extract digests from a list of `.std _ (.squeeze _)` chain items. -/
def sqDigsOf {L : ℕ} : List (ItF R_J Ks_J L × Dig) → Option (List Dig)
  | [] => some []
  | (it, d) :: rest =>
    match it.1.1 with
    | .std _ (.squeeze _) => (sqDigsOf rest).map (fun ds => d :: ds)
    | _ => none

theorem sqDigsOf_witness {L : ℕ} : sqDigsOf (L := L) [] = some [] := rfl

/-- Decode a 32-byte fold-round `(a, b)` payload. -/
def decFoldPair (b : List UInt8) : Option (Fp2 × Fp2) := do
  guard (b.length = 32)
  let a ← decFp2Exact (b.take 16)
  let c ← decFp2Exact (b.drop 16)
  pure (a, c)

theorem decFoldPair_fpB (a b : Fp2) (ha : a.Canon) (hb : b.Canon) :
    decFoldPair ([a, b].flatMap Fp2.toBytes) = some (a, b) := by
  have h16 : a.toBytes.length = 16 := fp2_toBytes_length a
  have h16b : b.toBytes.length = 16 := fp2_toBytes_length b
  have hlen : ([a, b].flatMap Fp2.toBytes).length = 32 := by
    simp [List.flatMap_cons, List.length_append, h16, h16b]
  have htake : ([a, b].flatMap Fp2.toBytes).take 16 = a.toBytes := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.take_append_of_le_length h16.ge, List.take_of_length_le h16.le]
  have hdrop : ([a, b].flatMap Fp2.toBytes).drop 16 = b.toBytes := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.drop_append_of_le_length h16.ge, List.drop_of_length_le h16.le, List.nil_append]
  unfold decFoldPair
  dsimp only [bind, Option.bind, Pure.pure]
  simp only [guard, Pure.pure, hlen, ite_true, htake, hdrop]
  have ha' : decFp2Exact a.toBytes = some a := by
    have := decFp2Exact_toBytes a ha; simpa using this
  have hb' : decFp2Exact b.toBytes = some b := by
    have := decFp2Exact_toBytes b hb; simpa using this
  rw [ha', hb']

theorem decFoldPair_witness :
    decFoldPair ([Fp2.zero, Fp2.zero].flatMap Fp2.toBytes) = some (Fp2.zero, Fp2.zero) :=
  decFoldPair_fpB Fp2.zero Fp2.zero (by decide) (by decide)

/-- Decode the 8 absorb pairs of `jointChildOps`: returns `(outerKey, anchor, drawCount, boundSource)`. -/
def decChildOps : List (List UInt8 × List UInt8) → Option (Dig × Dig × UInt64 × Dig)
  | [(l0, b0), (l1, b1), (l2, b2), (l3, b3), (l4, b4), (l5, b5), (l6, b6), (l7, b7)] => do
    guard (l0 = ascii "joint-classifier-outer-key")
    guard (l1 = ascii "joint-classifier-outer-anchor")
    guard (l2 = ascii "joint-classifier-outer-draw-count")
    guard (l3 = ascii "joint-classifier-bound-source")
    guard (l4 = ascii "joint-classifier-source-shape" ∧ b4 = shield3bOutJointGeo.src.bytes)
    guard (l5 = ascii "joint-classifier-w2-shape" ∧ b5 = shield3bOutJointGeo.later.w2.bytes)
    guard (l6 = ascii "joint-classifier-w3-shape" ∧ b6 = shield3bOutJointGeo.later.w3.bytes)
    guard (l7 = ascii "joint-classifier-w4-shape" ∧ b7 = shield3bOutJointGeo.later.w4.bytes)
    let key ← digOf? b0
    let anc ← digOf? b1
    let cnt ← decNatU64 b2
    let root ← digOf? b3
    pure (key, anc, UInt64.ofNat cnt, root)
  | _ => none

theorem decChildOps_ops (kJ key root : Dig) (t : Tr) :
    decChildOps (opsToPairs (jointChildOps kJ key shield3bOutJointGeo root t))
      = some (key, t.state, t.counter, root) := by
  have hlt : t.counter.toNat < 2 ^ 64 := UInt64.toNat_lt_size t.counter
  have hcnt : le64 t.counter = le64 (UInt64.ofNat t.counter.toNat) := by simp
  unfold jointChildOps
  dsimp only [opsToPairs, decChildOps, bind, Option.bind, guard, Pure.pure]
  simp only [true_and, ↓reduceIte, digOf?_toList,
    hcnt, decNatU64_le64_ofNat hlt, UInt64.ofNat_toNat]

theorem decChildOps_witness :
    decChildOps (opsToPairs (jointChildOps zeroDig zeroDig shield3bOutJointGeo zeroDig ⟨zeroDig, 0, some zeroDig⟩))
      = some (zeroDig, zeroDig, 0, zeroDig) :=
  decChildOps_ops zeroDig zeroDig zeroDig ⟨zeroDig, 0, some zeroDig⟩

/-- Decode the 2 mask-sum/target absorb pairs right before `eps` squeeze (`joint-classifier-fold-target`,
`joint-classifier-fold-mask-sum`). Returns `(tgtBytes, maskSumBytes)` with `maskSum` canonical. -/
def decMaskOps : List (List UInt8 × List UInt8) → Option (List UInt8 × List UInt8)
  | [(l0, b0), (l1, b1)] => do
    guard (l0 = ascii "joint-classifier-fold-target")
    guard (l1 = ascii "joint-classifier-fold-mask-sum")
    let _ ← decFp2Exact b0
    let _ ← decFp2Exact b1
    pure (b0, b1)
  | _ => none

theorem decMaskOps_witness :
    decMaskOps [(ascii "joint-classifier-fold-target", [Fp2.zero].flatMap Fp2.toBytes),
      (ascii "joint-classifier-fold-mask-sum", [Fp2.zero].flatMap Fp2.toBytes)]
      = some ([Fp2.zero].flatMap Fp2.toBytes, [Fp2.zero].flatMap Fp2.toBytes) := by
  have hz : [Fp2.zero].flatMap Fp2.toBytes = Fp2.zero.toBytes := by simp
  have h0 : decFp2Exact Fp2.zero.toBytes = some Fp2.zero := decFp2Exact_toBytes Fp2.zero (by decide)
  simp [decMaskOps, hz, h0]


/-- Digest encoding a natural number `n < 2^64` in its first 8 little-endian bytes (`digOfNat 0 = zeroDig`). -/
def digOfNat (n : ℕ) : Dig :=
  ⟨le64 (UInt64.ofNat n) ++ List.replicate 24 0, by simp [le64_length]⟩

theorem digOfNat_zero : digOfNat 0 = zeroDig := by
  apply List.Vector.toList_injective
  decide

theorem digOfNat_inj {m n : ℕ} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : digOfNat m = digOfNat n) :
    m = n := by
  have ht := congrArg (fun d : Dig => leNat (d.toList.take 8)) h
  simp only [digOfNat, List.Vector.toList_mk, List.take_append_of_le_length (le64_length _).ge,
    List.take_of_length_le (le64_length _).le, leNat_le64_ofNat hm, leNat_le64_ofNat hn] at ht
  exact ht

/-- Convert a list of bounded operations into shaped chain items `ItF R_J Ks_J L`. -/
def opsToIts {L : ℕ} (k : Option Dig) :
    (ops : List Op) →
    (∀ o ∈ ops, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L) →
    List (ItF R_J Ks_J L)
  | [], _ => []
  | .absorb l x :: ops, h =>
    have h0 := h (.absorb l x) List.mem_cons_self
    ⟨⟨.std k (.absorb l x), ⟨⟨h0.1, h0.2.1⟩,
      by simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩ :: opsToIts k ops (fun o ho => h o (List.mem_cons_of_mem _ ho))
  | .squeeze :: ops, h =>
    have h0 := h .squeeze List.mem_cons_self
    ⟨⟨.std k (.squeeze 0), ⟨trivial,
      by simp only [TItem.len]; omega,
      by simp [rekeyShaped]⟩⟩, trivial⟩ :: opsToIts k ops (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem opsToIts_length {L : ℕ} (k : Option Dig) (ops : List Op) (h) :
    (opsToIts (L := L) k ops h).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    cases o <;> simp [opsToIts, ih]

theorem opsToIts_bindSitesOps_bounds (wc : List SiteJ) (root : Dig)
    (hw : ∀ s ∈ wc, s.terms = []) :
    ∀ o ∈ bindSitesOps wc root, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
      | .squeeze => 48 ≤ 512 := by
  intro o ho
  unfold bindSitesOps at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
  rcases ho with (rfl | rfl) | ⟨⟨s, idx⟩, hx, hs⟩
  · have hrl : root.toList.length = 32 := by simp
    simp only [ascii, hrl]
    decide +kernel
  · simp [ascii, le64_length]; decide +kernel
  · have hmem : s ∈ wc := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hx
      by_cases hlt : idx < wc.length
      · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
        have hget' : s = wc[idx] := hget.symm
        rw [hget']
        exact List.getElem_mem hlt
      · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
        cases hget
    have hts := hw s hmem
    unfold siteAbsOps at hs
    rw [hts] at hs
    simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp [ascii, le64_length]; decide +kernel
    · simp [ascii, Fp2.toBytes, Fp.toBytes, le64_length]; decide +kernel
    · simp [ascii, le64_length]; decide +kernel

/-- Distinct-digest log builder for concrete chain segments of length `< 2^64`. -/
def chainLogFrom {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) :
    ℕ → List (ItF R_J Ks_J L) → List (QB L × Dig)
  | _, [] => []
  | k, it :: its => (C.link (digOfNat k) it, digOfNat (k + 1)) :: chainLogFrom C (k + 1) its

theorem mem_chainLogFrom_range {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) :
    ∀ (k : ℕ) (its : List (ItF R_J Ks_J L)) {e : QB L × Dig},
      e ∈ chainLogFrom C k its →
      ∃ (j : ℕ) (hj : j < its.length), e = (C.link (digOfNat (k + j)) its[j], digOfNat (k + j + 1)) := by
  intro k its
  induction its generalizing k with
  | nil => intro e he; cases he
  | cons it its ih =>
    intro e he
    rw [chainLogFrom, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := ih (k + 1) he
      refine ⟨j + 1, by simp; omega, ?_⟩
      simp only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j]

theorem chainLogFrom_noColl {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (k : ℕ) (its : List (ItF R_J Ks_J L)) (hk : k + its.length < 2 ^ 64) :
    NoCollL (chainLogFrom C k its) := by
  intro a ha b hb hne
  obtain ⟨ia, hia, rfl⟩ := mem_chainLogFrom_range C k its ha
  obtain ⟨ib, hib, rfl⟩ := mem_chainLogFrom_range C k its hb
  intro heq
  have hij := digOfNat_inj (by omega) (by omega) heq
  have heq_i : ia = ib := by omega
  subst heq_i
  exact hne rfl

/-- Predicate matching the starting absorb item of `bindSitesOps`. -/
def isBindRootIt {L : ℕ} (it : ItF R_J Ks_J L) : Bool :=
  match it.1.1 with
  | .std _ (.absorb l _) => decide (l = ascii "joint-classifier-final-source-root")
  | _ => false

/-- Backward trace-back stopping as soon as `stop it = true`, returning `(forward_items, prev_digest)`. -/
def traceBackUntil {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (stop : ItF R_J Ks_J L → Bool) : ℕ → Dig →
    Option (List (ItF R_J Ks_J L × Dig) × Dig)
  | 0, _ => none
  | fuel + 1, d => do
    let y ← findPre P d
    let (d0, it) ← C.ldec y
    if stop it then
      pure ([(it, d)], d0)
    else do
      let r ← traceBackUntil C P stop fuel d0
      pure (r.1 ++ [(it, d)], r.2)

theorem traceBackUntil_chain {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) {P : List (QB L × Dig)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) (stop : ItF R_J Ks_J L → Bool) (d0 : Dig)
    (it0 : ItF R_J Ks_J L) (h0 : stop it0 = true) :
    ∀ (tail : List (ItF R_J Ks_J L)) (fuel : ℕ),
      tail.length + 1 ≤ fuel →
      (∀ it ∈ tail, stop it = false) →
      (∀ y ∈ chainSegQs C H d0 (it0 :: tail), y ∈ P.map Prod.fst) →
      traceBackUntil C P stop fuel (chainSeg C H [] d0 (it0 :: tail)).2 =
        some ((chainSeg C H [] d0 (it0 :: tail)).1, d0) := by
  intro tail
  induction tail using List.reverseRecOn with
  | nil =>
    intro fuel hfl _ hqs
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hyl : C.link d0 it0 ∈ P.map Prod.fst := by
        simpa [chainSegQs] using hqs (C.link d0 it0) (by simp [chainSegQs])
      have hfp : findPre P (H (C.link d0 it0)) = some (C.link d0 it0) := by
        refine ChainEnc.findPre_of_noColl H hP hyl fun a ha hne => ?_
        rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
        rcases List.mem_map.mp hyl with ⟨eb, heb, heb1⟩
        have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
        have h2 := hP eb heb
        rw [heb1] at h2
        rw [← hP ea hea, ← h2]
        exact hnc ea hea eb heb hne'
      unfold traceBackUntil
      simp only [hfp, bind, Option.bind, C.ldec_link, h0, ↓reduceIte, Pure.pure, chainSeg, List.nil_append]
  | append_singleton tail it ih =>
    intro fuel hfl htail hqs
    cases fuel with
    | zero => simp at hfl
    | succ fuel =>
      have hcons : it0 :: (tail ++ [it]) = (it0 :: tail) ++ [it] := rfl
      rw [hcons, chainSegQs_snoc] at hqs
      rw [hcons, chainSeg_snoc]
      have hq_pre : ∀ y ∈ chainSegQs C H d0 (it0 :: tail), y ∈ P.map Prod.fst :=
        fun y hy => hqs y (List.mem_append_left _ hy)
      have hyl : C.link (chainSeg C H [] d0 (it0 :: tail)).2 it ∈ P.map Prod.fst :=
        hqs _ (List.mem_append_right _ List.mem_cons_self)
      have hfp : findPre P (H (C.link (chainSeg C H [] d0 (it0 :: tail)).2 it)) =
          some (C.link (chainSeg C H [] d0 (it0 :: tail)).2 it) := by
        refine ChainEnc.findPre_of_noColl H hP hyl fun a ha hne => ?_
        rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
        rcases List.mem_map.mp hyl with ⟨eb, heb, heb1⟩
        have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
        have h2 := hP eb heb
        rw [heb1] at h2
        rw [← hP ea hea, ← h2]
        exact hnc ea hea eb heb hne'
      have hsit : stop it = false := htail it (by simp)
      have hlen : tail.length + 1 ≤ fuel := by simp at hfl; omega
      have htail' : ∀ x ∈ tail, stop x = false := fun x hx => htail x (by simp [hx])
      have hrec := ih fuel hlen htail' hq_pre
      unfold traceBackUntil
      simp only [hfp, bind, Option.bind, C.ldec_link, hsit, Bool.false_eq_true, ↓reduceIte, hrec, Pure.pure]

theorem traceBackUntil_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
      ⟨⟨by decide +kernel, by simp⟩, by simp [TItem.len, ascii]; decide +kernel, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    let H : QB 512 → Dig := fun _ => digOfNat 1
    let P : List (QB 512 × Dig) := [(C.link zeroDig it0, digOfNat 1)]
    traceBackUntil C P isBindRootIt 1 (digOfNat 1) = some ([(it0, digOfNat 1)], zeroDig) := by
  intro key dom hdom hs hL C it0 H P
  have h1 : traceBackUntil C P isBindRootIt 1 (chainSeg C H [] zeroDig (it0 :: [])).2 =
      some ((chainSeg C H [] zeroDig (it0 :: [])).1, zeroDig) := by
    refine traceBackUntil_chain C H (fun e he => by simp only [P, List.mem_singleton] at he; rw [he])
      (fun a ha b hb hne => by
        simp only [P, List.mem_singleton] at ha hb
        subst ha; subst hb; exact (hne rfl).elim)
      isBindRootIt zeroDig it0 (by simp [it0, isBindRootIt]) [] 1 (by simp)
        (fun _ h => by cases h) (fun y hy => by
          simp only [chainSegQs, List.mem_singleton] at hy
          simp [P, hy])
  simpa [chainSeg, H] using h1

/-- Trace back up to `1136` bind-absorb steps from a bind squeeze query `y`. -/
def traceBindFromSq {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) : Option (Dig × List SiteJ) := do
  let (d1, it) ← C.ldec y
  match it.1.1 with
  | NIt.std (some _) (.squeeze _) => do
    let r ← traceBackUntil C P isBindRootIt 1136 d1
    let ps ← absPairsOf r.1
    decBindOps ps
  | _ => none

theorem chainSeg_nil_cons {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    ∀ (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its : List (ItF R_J Ks_J L)),
      chainSeg C H τ d its = (τ ++ (chainSeg C H [] d its).1, (chainSeg C H [] d its).2)
  | τ, d, [] => by simp [chainSeg]
  | τ, d, it :: its => by
    have h1 := chainSeg_nil_cons C H (τ ++ [(it, H (C.link d it))]) (H (C.link d it)) its
    have h2 := chainSeg_nil_cons C H [(it, H (C.link d it))] (H (C.link d it)) its
    change chainSeg C H (τ ++ [(it, H (C.link d it))]) (H (C.link d it)) its =
      (τ ++ (chainSeg C H [(it, H (C.link d it))] (H (C.link d it)) its).1,
       (chainSeg C H [(it, H (C.link d it))] (H (C.link d it)) its).2)
    rw [h1, h2]
    simp [List.append_assoc]

theorem chainSeg_cons_fst {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (d : Dig) (it : ItF R_J Ks_J L) (its : List (ItF R_J Ks_J L)) :
    chainSeg C H [] d (it :: its) =
      ((it, H (C.link d it)) :: (chainSeg C H [] (H (C.link d it)) its).1,
        (chainSeg C H [] (H (C.link d it)) its).2) := by
  change chainSeg C H [(it, H (C.link d it))] (H (C.link d it)) its = _
  rw [chainSeg_nil_cons C H [(it, H (C.link d it))]]
  rfl

theorem chainSeg_digOfNat {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1)) :
    ∀ (k : ℕ) (its : List (ItF R_J Ks_J L)), k + its.length < 2 ^ 64 →
      (chainSeg C H [] (digOfNat k) its).2 = digOfNat (k + its.length)
      ∧ (∀ y ∈ chainSegQs C H (digOfNat k) its, y ∈ (chainLogFrom C k its).map Prod.fst)
      ∧ (∀ e ∈ chainLogFrom C k its, e.2 = H e.1) := by
  intro k its
  induction its generalizing k with
  | nil =>
    intro _
    exact ⟨by simp [chainSeg], fun y hy => by simp [chainSegQs] at hy, fun e he => by cases he⟩
  | cons it its ih =>
    intro hk
    have hk64 : k < 2 ^ 64 := by simp at hk; omega
    have hstep : H (C.link (digOfNat k) it) = digOfNat (k + 1) := by
      rw [hH]
      simp only [digOfNat, List.Vector.toList_mk, List.take_append_of_le_length (le64_length _).ge,
        List.take_of_length_le (le64_length _).le, leNat_le64_ofNat hk64]
      congr 1
    have ih' := ih (k + 1) (by simp at hk; omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [chainSeg_cons_fst, hstep, ih'.1]
      congr 1
      simp only [List.length_cons]
      omega
    · intro y hy
      rw [chainSegQs, hstep, List.mem_cons] at hy
      rw [chainLogFrom, List.map_cons, List.mem_cons]
      rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (ih'.2.1 y hy)
    · intro e he
      rw [chainLogFrom, List.mem_cons] at he
      rcases he with rfl | he
      · exact hstep.symm
      · exact ih'.2.2 e he

theorem opsToIts_cons_abs {L : ℕ} (k : Option Dig) (l x : List UInt8) (ops : List Op) (hb)
    (h0 : l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L)
    (ht : ∀ o ∈ ops, match o with
      | .absorb l' x' => l'.length < 2 ^ 64 ∧ x'.length < 2 ^ 64 ∧ 48 + l'.length + x'.length ≤ L
      | .squeeze => 48 ≤ L) :
    opsToIts (L := L) k (.absorb l x :: ops) hb =
      ⟨⟨.std k (.absorb l x), ⟨⟨h0.1, h0.2.1⟩,
        by simp only [TItem.len]; omega,
        by simp [rekeyShaped, R_J]⟩⟩, trivial⟩ :: opsToIts (L := L) k ops ht := rfl

theorem absPairsOf_cons_of_std {L : ℕ} (it : ItF R_J Ks_J L) (k : Option Dig) (l x : List UInt8)
    (h : it.1.1 = .std k (.absorb l x)) (d : Dig) (rest : List (ItF R_J Ks_J L × Dig)) :
    absPairsOf ((it, d) :: rest) = (absPairsOf rest).map (fun ps => (l, x) :: ps) := by
  rw [absPairsOf, h]

theorem opsToIts_cons_abs_exists {L : ℕ} (k : Option Dig) (l x : List UInt8) (ops : List Op) (hb)
    (ht : ∀ o ∈ ops, match o with
      | .absorb l' x' => l'.length < 2 ^ 64 ∧ x'.length < 2 ^ 64 ∧ 48 + l'.length + x'.length ≤ L
      | .squeeze => 48 ≤ L) :
    ∃ it : ItF R_J Ks_J L, it.1.1 = .std k (.absorb l x) ∧
      opsToIts (L := L) k (.absorb l x :: ops) hb = it :: opsToIts (L := L) k ops ht :=
  ⟨_, rfl, rfl⟩

theorem absPairsOf_chainSeg_opsToIts {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (k : Option Dig) :
    ∀ (ops : List Op) (hb), (∀ o ∈ ops, ∃ l x, o = .absorb l x) → ∀ (d0 : Dig),
      absPairsOf (chainSeg C H [] d0 (opsToIts (L := L) k ops hb)).1 = some (opsToPairs ops) := by
  intro ops
  induction ops with
  | nil => intro _ _ _; rfl
  | cons o ops ih =>
    intro hb habs d0
    obtain ⟨l, x, rfl⟩ := habs o List.mem_cons_self
    have ht : ∀ o' ∈ ops, match o' with
        | .absorb l' x' => l'.length < 2 ^ 64 ∧ x'.length < 2 ^ 64 ∧ 48 + l'.length + x'.length ≤ L
        | .squeeze => 48 ≤ L := fun o' ho' => hb o' (List.mem_cons_of_mem _ ho')
    obtain ⟨it, hit, heq⟩ := opsToIts_cons_abs_exists (L := L) k l x ops hb ht
    rw [heq, chainSeg_cons_fst]
    dsimp only
    rw [absPairsOf_cons_of_std it k l x hit, ih ht (fun o' ho' => habs o' (List.mem_cons_of_mem _ ho'))]
    rfl

theorem traceBindFromSq_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let its := opsToIts (L := 512) key (bindSitesOps fxGoodSites zeroDig)
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    let P := chainLogFrom C 0 its
    let y := C.link (digOfNat its.length) (⟨⟨.std key (.squeeze 0),
      ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512)
    traceBindFromSq C P y = some (zeroDig, fxGoodSites) := by
  intro key dom hdom hs hL C its P y
  have hlen_eq : its.length = 164 := by
    dsimp only [its]
    rw [opsToIts_length]
    unfold bindSitesOps fxGoodSites
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hf : (((List.range 54).map (fun i => (⟨true, some i, Fp2.zero, []⟩ : SiteJ))).zipIdx.flatMap
        (fun x => siteAbsOps x.2 x.1)).length = 54 * 3 := by
      have aux : ∀ xs : List (SiteJ × ℕ), (∀ x ∈ xs, x.1.terms = []) →
          (xs.flatMap fun x => siteAbsOps x.2 x.1).length = xs.length * 3 := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, siteAbsOps_length, hxs x List.mem_cons_self,
            List.length_nil, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), List.length_cons]
          omega
      rw [aux _ (fun x hx => by
        have hget := List.mem_zipIdx_iff_getElem?.mp hx
        by_cases hlt : x.2 < 54
        · rw [List.getElem?_eq_getElem (by simpa), List.getElem_map, Option.some.injEq] at hget
          rw [← hget]
        · rw [List.getElem?_eq_none_iff.mpr (by simpa using hlt)] at hget
          cases hget)]
      simp
    omega
  let H : QB 512 → Dig := fun q =>
    match C.ldec q with
    | some (d, _) => digOfNat (leNat (d.toList.take 8) + 1)
    | none => zeroDig
  have hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1) := fun d it => by
    simp [H, C.ldec_link]
  have hseg := chainSeg_digOfNat C H hH 0 its (by omega)
  have hnc : NoCollL P := chainLogFrom_noColl C 0 its (by omega)
  let tailOps := [.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat fxGoodSites.length))]
    ++ fxGoodSites.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1)
  have htail_bd : ∀ o ∈ tailOps, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
      | .squeeze => 48 ≤ 512 := fun o ho =>
    opsToIts_bindSitesOps_bounds fxGoodSites zeroDig
      (fun s hs => by rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl) o (List.mem_cons_of_mem _ ho)
  let tail := opsToIts (L := 512) key tailOps htail_bd
  have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧ zeroDig.toList.length < 2 ^ 64 ∧
      48 + (ascii "joint-classifier-final-source-root").length + zeroDig.toList.length ≤ 512 := by
    refine ⟨by decide +kernel, by simp, ?_⟩
    simp [ascii]; decide +kernel
  let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
    ⟨⟨h0_bd.1, h0_bd.2.1⟩, by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  have hits_eq : its = it0 :: tail := by
    dsimp only [its]
    exact opsToIts_cons_abs key (ascii "joint-classifier-final-source-root") zeroDig.toList tailOps _ h0_bd htail_bd
  have h0 : isBindRootIt it0 = true := by simp [it0, isBindRootIt]
  have htail : ∀ it ∈ tail, isBindRootIt it = false := by
    have hnot : ∀ (ops : List Op) (hb),
        (∀ o ∈ ops, match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True) →
        ∀ it ∈ opsToIts (L := 512) key ops hb, isBindRootIt it = false := by
      intro ops hb hn it hit
      induction ops with
      | nil => cases hit
      | cons o ops ih =>
        cases o with
        | absorb l x =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · simpa [isBindRootIt] using hn _ List.mem_cons_self
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
        | squeeze =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · rfl
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
    refine hnot tailOps htail_bd fun o ho => ?_
    simp only [tailOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
    rcases ho with rfl | ⟨⟨s, idx⟩, hx, hs⟩
    · dsimp only; decide +kernel
    · have hget := List.mem_zipIdx_iff_getElem?.mp hx
      have hts : s.terms = [] := by
        by_cases hlt : idx < fxGoodSites.length
        · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
          have hget' : s = fxGoodSites[idx] := hget.symm
          rw [hget']
          simp [fxGoodSites, List.getElem_map]
        · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
          cases hget
      unfold siteAbsOps at hs
      rw [hts] at hs
      simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> (dsimp only; decide +kernel)
  have hlen_tail : tail.length + 1 ≤ 1136 := by
    have := hlen_eq
    rw [hits_eq, List.length_cons] at this
    omega
  have htrace := traceBackUntil_chain C H hseg.2.2 hnc isBindRootIt (digOfNat 0) it0 h0 tail 1136
    hlen_tail htail (by simpa [hits_eq, digOfNat_zero] using hseg.2.1)
  have hd_eq : (chainSeg C H [] (digOfNat 0) (it0 :: tail)).2 = digOfNat its.length := by
    rw [← hits_eq]
    simpa [digOfNat_zero] using hseg.1
  rw [hd_eq] at htrace
  have habs_src : ∀ o ∈ bindSitesOps fxGoodSites zeroDig, ∃ l x, o = .absorb l x := by
    intro o ho
    unfold bindSitesOps at ho
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
    rcases ho with (rfl | rfl) | ⟨⟨s, idx⟩, hx, hs⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · have hget := List.mem_zipIdx_iff_getElem?.mp hx
      have hts : s.terms = [] := by
        by_cases hlt : idx < fxGoodSites.length
        · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
          have hget' : s = fxGoodSites[idx] := hget.symm
          rw [hget']
          simp [fxGoodSites, List.getElem_map]
        · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget
          cases hget
      unfold siteAbsOps at hs
      rw [hts] at hs
      simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have habs := absPairsOf_chainSeg_opsToIts C H key (bindSitesOps fxGoodSites zeroDig)
    (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl)) habs_src (digOfNat 0)
  have habs' : absPairsOf (chainSeg C H [] (digOfNat 0) (it0 :: tail)).1 =
      some (opsToPairs (bindSitesOps fxGoodSites zeroDig)) := by
    rw [← hits_eq]
    exact habs
  unfold traceBindFromSq
  simp only [y, C.ldec_link]
  dsimp only [key, bind, Option.bind]
  rw [htrace]
  dsimp only
  rw [habs']
  exact decBindOps_witness

/-- Completeness bounds for `bindSitesOps` on any valid 54-site `projectWide` witness when `384 ≤ L`. -/
theorem bindSitesOps_bounds {L : ℕ} (hL384 : 384 ≤ L) (wc : List SiteJ) (root : Dig)
    (h : ∀ p ∈ wc.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true ∧
      p.1.terms.length ≤ 3 ∧ ∀ m ∈ p.1.terms, m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧ m.log ≤ 19 ∧
        m.coef.Canon ∧ ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon) :
    ∀ o ∈ bindSitesOps wc root, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L := by
  intro o ho
  unfold bindSitesOps at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
  rcases ho with (rfl | rfl) | ⟨⟨s, idx⟩, hx, hs⟩
  · have hrl : root.toList.length = 32 := by simp
    have hl1 : (ascii "joint-classifier-final-source-root").length = 34 := by decide +kernel
    omega
  · have hl1 : (ascii "joint-classifier-final-site-count").length = 33 := by decide +kernel
    simp only [le64_length]
    omega
  · have hpi := h (s, idx) hx
    unfold siteAbsOps at hs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hs
    rcases hs with (rfl | rfl | rfl) | ⟨m, hm, htm⟩
    · have hl1 : (ascii "joint-classifier-final-site").length = 27 := by decide +kernel
      simp only [le64_length]; omega
    · have hl1 : (ascii "joint-classifier-final-value").length = 28 := by decide +kernel
      have hbl : ([s.value].flatMap Fp2.toBytes).length = 16 := by
        simp [fp2_toBytes_length]
      omega
    · have hl1 : (ascii "joint-classifier-final-part-count").length = 33 := by decide +kernel
      simp only [le64_length]; omega
    · have hm_bd := hpi.2.2.2.2 m hm
      unfold termAbsOps at htm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl | rfl | rfl
      · have hl1 : (ascii "joint-classifier-term-row").length = 25 := by decide +kernel
        simp only [le64_length]; omega
      · have hl1 : (ascii "joint-classifier-term-column").length = 28 := by decide +kernel
        simp only [le64_length]; omega
      · have hl1 : (ascii "joint-classifier-term-log").length = 25 := by decide +kernel
        simp only [le64_length]; omega
      · have hl1 : (ascii "joint-classifier-term-coefficient").length = 33 := by decide +kernel
        have hbl : ([m.coef].flatMap Fp2.toBytes).length = 16 := by simp [fp2_toBytes_length]
        omega
      · have hl1 : (ascii "joint-classifier-term-is-evaluation").length = 35 := by decide +kernel
        simp only [le64_length]; omega
      · have hl1 : (ascii "joint-classifier-term-point").length = 27 := by decide +kernel
        have hpt_len : (m.point.getD []).length ≤ 19 := by
          cases hp : m.point with
          | none => simp
          | some pt => simp [(hm_bd.2.2.2.2 pt hp).1, hm_bd.2.2.1]
        have hbl : ((m.point.getD []).flatMap Fp2.toBytes).length = 16 * (m.point.getD []).length := by
          induction (m.point.getD []) with
          | nil => simp
          | cons a as ih => simp [List.flatMap_cons, List.length_append, fp2_toBytes_length, ih]; omega
        omega

theorem bindSitesOps_all_absorb (wc : List SiteJ) (root : Dig) :
    ∀ o ∈ bindSitesOps wc root, ∃ l x, o = .absorb l x := by
  intro o ho
  unfold bindSitesOps at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
  rcases ho with (rfl | rfl) | ⟨⟨s, idx⟩, _, hs⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · unfold siteAbsOps at hs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hs
    rcases hs with (rfl | rfl | rfl) | ⟨m, _, htm⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · unfold termAbsOps at htm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem bindSitesOps_no_root_tail (wc : List SiteJ) :
    ∀ o ∈ [Op.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat wc.length))]
        ++ wc.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1),
      match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True := by
  intro o ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
  rcases ho with rfl | ⟨⟨s, idx⟩, _, hs⟩
  · dsimp only; decide +kernel
  · unfold siteAbsOps at hs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hs
    rcases hs with (rfl | rfl | rfl) | ⟨m, _, htm⟩
    · dsimp only; decide +kernel
    · dsimp only; decide +kernel
    · dsimp only; decide +kernel
    · unfold termAbsOps at htm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

/-- Trace back `n` fold rounds from a digest `d` (each round is a squeeze preceded by `"b6b-source-fold-round"` absorb). -/
def traceFoldPairsBack {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) : ℕ → Dig → Option (List (Fp2 × Fp2) × List Dig × Dig)
  | 0, d => some ([], [], d)
  | n + 1, d => do
    let y_sq ← findPre P d
    let (d_abs, it_sq) ← C.ldec y_sq
    match it_sq.1.1 with
    | .std _ (.squeeze _) => do
      let y_abs ← findPre P d_abs
      let (d_prev, it_abs) ← C.ldec y_abs
      match it_abs.1.1 with
      | .std _ (.absorb l b) => do
        guard (l = ascii "b6b-source-fold-round")
        let pr ← decFoldPair b
        let (prs, ds, d_base) ← traceFoldPairsBack C P n d_prev
        pure (prs ++ [pr], ds ++ [d], d_base)
      | _ => none
    | _ => none

theorem traceFoldPairsBack_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let it_abs : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "b6b-source-fold-round") ([Fp2.zero, Fp2.zero].flatMap Fp2.toBytes)),
      ⟨⟨by decide +kernel, by simp [fp2_toBytes_length]⟩,
        by simp [TItem.len, ascii, fp2_toBytes_length]; decide +kernel, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    let it_sq : ItF R_J Ks_J 512 := ⟨⟨.std key (.squeeze 1),
      ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩
    let P := chainLogFrom C 0 [it_abs, it_sq]
    traceFoldPairsBack C P 1 (digOfNat 2) = some ([(Fp2.zero, Fp2.zero)], [digOfNat 2], digOfNat 0) := by
  intro key dom hdom hs hL C it_abs it_sq P
  have hfp2 : findPre P (digOfNat 2) = some (C.link (digOfNat 1) it_sq) := by
    have hneq : digOfNat 1 ≠ digOfNat 2 := fun h => by
      have := digOfNat_inj (by norm_num) (by norm_num) h; omega
    simp [P, chainLogFrom, findPre, hneq]
  have hfp1 : findPre P (digOfNat 1) = some (C.link (digOfNat 0) it_abs) := by
    simp [P, chainLogFrom, findPre]
  unfold traceFoldPairsBack
  dsimp only [bind, Option.bind, Pure.pure]
  rw [hfp2]; dsimp only; rw [C.ldec_link]
  dsimp only [it_sq]
  rw [hfp1]; dsimp only; rw [C.ldec_link]
  simp [it_abs, guard, traceFoldPairsBack]
  rw [show Fp2.zero.toBytes ++ Fp2.zero.toBytes = [Fp2.zero, Fp2.zero].flatMap Fp2.toBytes from by simp,
    decFoldPair_witness]

/-- Decode 1 fold-round absorb operation `"b6b-source-fold-round"`. -/
def decOneFoldOp : List (List UInt8 × List UInt8) → Option (Fp2 × Fp2)
  | [(l, b)] => do
    guard (l = ascii "b6b-source-fold-round")
    decFoldPair b
  | _ => none

theorem decOneFoldOp_witness :
    decOneFoldOp [(ascii "b6b-source-fold-round", [Fp2.zero, Fp2.zero].flatMap Fp2.toBytes)]
      = some (Fp2.zero, Fp2.zero) := by
  simp only [decOneFoldOp, bind, Option.bind, guard, ite_true]
  exact decFoldPair_witness

/-- Decode 1 `"joint-classifier-w2-root-before-source-columns"` absorb operation. -/
def decW2RootOp : List (List UInt8 × List UInt8) → Option Dig
  | [(l, b)] => do
    guard (l = ascii "joint-classifier-w2-root-before-source-columns")
    digOf? b
  | _ => none

theorem decW2RootOp_witness :
    decW2RootOp [(ascii "joint-classifier-w2-root-before-source-columns", zeroDig.toList)] = some zeroDig := by
  simp [decW2RootOp, digOf?_toList]

/-- Decode `n` pairs `(pos, (a, u))` of `jointT3Ops`. -/
def decJointT3Pairs : ℕ → List (List UInt8 × List UInt8) → Option (List (ℕ × Fp2 × Fp2))
  | 0, [] => some []
  | n + 1, (l0, b0) :: (l1, b1) :: rest => do
    guard (l0 = ascii "joint-classifier-sampled-source-index")
    guard (l1 = ascii "joint-classifier-authenticated-source-and-u")
    let pos ← decNatU64 b0
    let au ← decFoldPair b1
    let tl ← decJointT3Pairs n rest
    pure ((pos, au.1, au.2) :: tl)
  | _, _ => none

theorem decJointT3Pairs_witness : decJointT3Pairs 0 [] = some [] := rfl

/-- Decode the `552` absorb operations of `jointT3Ops ptarget gens` + `draws` scalar absorb (`275` generators). -/
def decJointT3DrawsOps : List (List UInt8 × List UInt8) → Option (Fp2 × List (ℕ × Fp2 × Fp2))
  | (l0, b0) :: rest => do
    guard (l0 = ascii "joint-classifier-scalar-target")
    let ptarget ← decFp2Exact b0
    guard (rest.length = 551)
    let gens ← decJointT3Pairs 275 (rest.take 550)
    match rest.drop 550 with
    | [(l_last, b_last)] => do
      guard (l_last = ascii "joint-classifier-w2-bat-weights")
      guard (b_last = ascii "scalar,ordered-source-and-u")
      pure (ptarget, gens)
    | _ => none
  | _ => none

theorem decJointT3DrawsOps_of_pairs (ptarget : Fp2) (hpt : ptarget.Canon)
    (gens : List (ℕ × Fp2 × Fp2)) (hg : gens.length = 275)
    (hp : decJointT3Pairs 275 (gens.flatMap fun g =>
      [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
       (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) = some gens) :
    decJointT3DrawsOps
      ((ascii "joint-classifier-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
        (gens.flatMap fun g =>
          [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
           (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
        [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")])
      = some (ptarget, gens) := by
  have hz : [ptarget].flatMap Fp2.toBytes = ptarget.toBytes := by simp
  have hf0 : decFp2Exact ptarget.toBytes = some ptarget := decFp2Exact_toBytes ptarget hpt
  have hlen550 : ((gens.flatMap fun g =>
      [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
       (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]).length = 550) := by
    have aux : ∀ xs : List (ℕ × Fp2 × Fp2),
        (xs.flatMap fun g =>
          [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
           (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]).length =
          2 * xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ _ _ => simp; omega
    rw [aux, hg]
  rw [hz, List.cons_append, decJointT3DrawsOps.eq_1]
  simp only [bind, Option.bind, Pure.pure, guard, eq_self_iff_true, ↓reduceIte,
    hf0, List.length_append, hlen550, List.length_cons, List.length_nil]
  rw [List.take_append_of_le_length hlen550.ge, List.take_of_length_le hlen550.le,
    List.drop_append_of_le_length hlen550.ge, List.drop_of_length_le hlen550.le, List.nil_append, hp]
  simp [guard]

theorem decJointT3DrawsOps_witness :
    let gens : List (ℕ × Fp2 × Fp2) := List.replicate 275 (0, Fp2.zero, Fp2.zero)
    decJointT3DrawsOps
      ((ascii "joint-classifier-scalar-target", [Fp2.zero].flatMap Fp2.toBytes) ::
        (gens.flatMap fun g =>
          [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
           (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
        [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")])
      = some (Fp2.zero, gens) := by
  intro gens
  have hpairs : ∀ (n : ℕ),
      decJointT3Pairs n ((List.replicate n (0, Fp2.zero, Fp2.zero)).flatMap fun g =>
        [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
         (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) =
      some (List.replicate n (0, Fp2.zero, Fp2.zero)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        decJointT3Pairs]
      dsimp only [bind, Option.bind, Pure.pure]
      simp only [guard, decFoldPair_witness, ih]
      rfl
  exact decJointT3DrawsOps_of_pairs Fp2.zero (by decide) gens
    (by dsimp only [gens]; rw [List.length_replicate]) (hpairs 275)

theorem bindSitesOps_no_terms_len (xs : List SiteJ) (root : Dig) (h : ∀ s ∈ xs, s.terms = []) :
    (bindSitesOps xs root).length = 3 * xs.length + 2 := by
  unfold bindSitesOps
  simp only [List.length_append, List.length_cons, List.length_nil]
  have aux : ∀ (ys : List (SiteJ × ℕ)), (∀ y ∈ ys, y.1.terms = []) →
      (ys.flatMap fun x => siteAbsOps x.2 x.1).length = ys.length * 3 := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons, List.length_append, siteAbsOps_length, hys y List.mem_cons_self,
        List.length_nil, ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)), List.length_cons]
      omega
  rw [aux _ (fun y hy => h y.1 ((List.mem_zipIdx_iff_getElem?.mp hy) |> fun hg => by
    by_cases hlt : y.2 < xs.length
    · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
      rw [← hg]; exact xs.getElem_mem hlt
    · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hg; cases hg))]
  simp only [List.length_zipIdx]
  omega

theorem fxGoodSites_bindSitesOps_len : (bindSitesOps fxGoodSites zeroDig).length = 164 := by
  rw [bindSitesOps_no_terms_len fxGoodSites zeroDig (fun s hs => by
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl)]
  simp [fxGoodSites]

/-- Decoded prefix data recovered from a `firstJoint` squeeze query `y`. -/
structure FirstSqData where
  outerKey : Dig
  outerAnchor : Dig
  outerCnt : UInt64
  boundSource : Dig
  ws : List Dig
  wc : List SiteJ
  tgtBytes : List UInt8
  maskSumBytes : List UInt8
  epsDig : Option Dig
  foldPairs : List (Fp2 × Fp2)
  foldDigs : List Dig
  curFoldPair : Option (Fp2 × Fp2)
  w2Root : Option Dig
  chIdxDigs : List Dig
  ptarget : Option Fp2
  gens : List (ℕ × Fp2 × Fp2)

/-- Trace back `54` bind squeezes + `bindSitesOps` starting from `outerAnchor`. -/
def traceBindFromOuterAnchor {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (outerAnchor : Dig) : Option (List Dig × Dig × List SiteJ) := do
  let r_sq ← traceBackStep C P 54 outerAnchor
  let ws ← sqDigsOf r_sq.1
  let r_abs ← traceBackUntil C P isBindRootIt 1136 r_sq.2
  let ps ← absPairsOf r_abs.1
  let (root, wc) ← decBindOps ps
  pure (ws, root, wc)

theorem traceBindFromOuterAnchor_of_chain {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) (P : List (QB L × Dig))
    (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P)
    (key : Option Dig) (root : Dig) (wc : List SiteJ)
    (hb : ∀ o ∈ bindSitesOps wc root, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L)
    (hdec : decBindOps (opsToPairs (bindSitesOps wc root)) = some (root, wc))
    (absIts : List (ItF R_J Ks_J L)) (it0 : ItF R_J Ks_J L) (tail : List (ItF R_J Ks_J L))
    (sqIts : List (ItF R_J Ks_J L)) (ws : List Dig)
    (hits_eq : absIts = it0 :: tail)
    (habs_eq : absIts = opsToIts (L := L) key (bindSitesOps wc root) hb)
    (h0 : isBindRootIt it0 = true)
    (htail_f : ∀ it ∈ tail, isBindRootIt it = false)
    (hlen_tail : tail.length + 1 ≤ 1136)
    (hd_abs : (chainSeg C H [] (digOfNat 0) absIts).2 = digOfNat absIts.length)
    (hsq_chain : (chainSeg C H [] (digOfNat absIts.length) sqIts).2 =
        digOfNat (absIts.length + sqIts.length) ∧
      sqDigsOf (chainSeg C H [] (digOfNat absIts.length) sqIts).1 = some ws)
    (hsq_len : sqIts.length = 54)
    (habs_sub : ∀ q ∈ chainSegQs C H (digOfNat 0) absIts, q ∈ P.map Prod.fst)
    (hsq_sub : ∀ q ∈ chainSegQs C H (digOfNat absIts.length) sqIts, q ∈ P.map Prod.fst) :
    traceBindFromOuterAnchor C P (digOfNat (absIts.length + sqIts.length)) =
      some (ws, root, wc) := by
  have htb_sq := traceBackStep_chain C H hP hnc (digOfNat absIts.length) sqIts hsq_sub
  rw [hsq_len, hsq_chain.1] at htb_sq
  have htb_abs := traceBackUntil_chain C H hP hnc isBindRootIt (digOfNat 0) it0 h0 tail 1136
    hlen_tail htail_f (by simpa [hits_eq] using habs_sub)
  have habs_src := absPairsOf_chainSeg_opsToIts C H key (bindSitesOps wc root)
    hb (bindSitesOps_all_absorb _ _) (digOfNat 0)
  have habs' : absPairsOf (chainSeg C H [] (digOfNat 0) (it0 :: tail)).1 =
      some (opsToPairs (bindSitesOps wc root)) := by
    rw [← hits_eq, habs_eq]; exact habs_src
  unfold traceBindFromOuterAnchor
  dsimp only [bind, Option.bind, Pure.pure]
  rw [htb_sq]
  dsimp only
  rw [hsq_chain.2]
  dsimp only
  rw [← hd_abs, hits_eq, htb_abs]
  dsimp only
  rw [habs']
  dsimp only
  rw [hdec]

theorem chainSeg_sqRange {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J 512) (QB 512) Dig)
    (H : QB 512 → Dig) (hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1))
    (key : Option Dig) :
    ∀ (k : ℕ) (xs : List ℕ), k + xs.length < 2 ^ 64 →
      (chainSeg C H [] (digOfNat k) (xs.map fun c =>
        (⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512))).2
        = digOfNat (k + xs.length)
      ∧ sqDigsOf (chainSeg C H [] (digOfNat k) (xs.map fun c =>
        (⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512))).1
        = some ((List.range xs.length).map fun j => digOfNat (k + j + 1))
  | _, [], _ => ⟨by simp [chainSeg], rfl⟩
  | k, x :: xs, hkx => by
    have hk64 : k < 2 ^ 64 := by simp at hkx; omega
    have hstep : H (C.link (digOfNat k) ⟨⟨.std key (.squeeze (UInt64.ofNat x)),
        ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩) = digOfNat (k + 1) := by
      rw [hH]
      simp only [digOfNat, List.Vector.toList_mk, List.take_append_of_le_length (le64_length _).ge,
        List.take_of_length_le (le64_length _).le, leNat_le64_ofNat hk64]
      congr 1
    have ih' := chainSeg_sqRange C H hH key (k + 1) xs (by simp at hkx; omega)
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, chainSeg_cons_fst, hstep, ih'.1]; congr 1; simp; omega
    · rw [List.map_cons, chainSeg_cons_fst, hstep]
      have hs1 : sqDigsOf ((⟨⟨.std key (.squeeze (UInt64.ofNat x)),
          ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩, digOfNat (k + 1)) ::
          (chainSeg C H [] (digOfNat (k + 1)) (xs.map fun c =>
            (⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512))).1) =
          (sqDigsOf (chainSeg C H [] (digOfNat (k + 1)) (xs.map fun c =>
            (⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512))).1).map (fun ds => digOfNat (k + 1) :: ds) := rfl
      rw [hs1, ih'.2, Option.map_some, List.length_cons, List.range_succ_eq_map, List.map_cons]
      simp only [List.map_map, Function.comp_def, Nat.add_zero]
      congr 1; congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [show k + 1 + j + 1 = k + (j + 1) + 1 by omega]

theorem traceBindFromOuterAnchor_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let absIts := opsToIts (L := 512) key (bindSitesOps fxGoodSites zeroDig)
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    let sqIts : List (ItF R_J Ks_J 512) := (List.range 54).map fun c =>
      ⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩
    let its := absIts ++ sqIts
    let P := chainLogFrom C 0 its
    traceBindFromOuterAnchor C P (digOfNat its.length) =
      some ((List.range 54).map (fun c => digOfNat (absIts.length + c + 1)), zeroDig, fxGoodSites) := by
  intro key dom hdom hs hL C absIts sqIts its P
  let H : QB 512 → Dig := fun q =>
    match C.ldec q with
    | some (d, _) => digOfNat (leNat (d.toList.take 8) + 1)
    | none => zeroDig
  have hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1) := fun d it => by
    simp [H, C.ldec_link]
  have hlen_abs : absIts.length = 164 := by
    dsimp only [absIts]; rw [opsToIts_length]; exact fxGoodSites_bindSitesOps_len
  have hlen_sq : sqIts.length = 54 := by simp [sqIts]
  have hlen_its : its.length = 218 := by simp [its, hlen_abs, hlen_sq]
  have hseg := chainSeg_digOfNat C H hH 0 its (by omega)
  have hseg_abs := chainSeg_digOfNat C H hH 0 absIts (by omega)
  have hnc : NoCollL P := chainLogFrom_noColl C 0 its (by omega)
  have hsub_qs : ∀ q ∈ chainSegQs C H (digOfNat 0) absIts, q ∈ P.map Prod.fst := fun q hq => by
    have ha : q ∈ chainSegQs C H (digOfNat 0) its := by
      simp only [its, chainSegQs_append]; exact List.mem_append_left _ hq
    exact hseg.2.1 q ha
  have hsq_qs : ∀ q ∈ chainSegQs C H (digOfNat absIts.length) sqIts, q ∈ P.map Prod.fst := by
    intro q hq
    refine hseg.2.1 q ?_
    simp only [its, chainSegQs_append]
    refine List.mem_append_right _ ?_
    rwa [show (chainSeg C H [] (digOfNat 0) absIts).2 = digOfNat absIts.length from by
      simpa [digOfNat_zero] using hseg_abs.1]
  have hsq_d := chainSeg_sqRange C H hH key absIts.length (List.range 54) (by simp [hlen_abs])
  let tailOps := [.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat fxGoodSites.length))]
    ++ fxGoodSites.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1)
  have htail_bd : ∀ o ∈ tailOps, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
      | .squeeze => 48 ≤ 512 := fun o ho =>
    opsToIts_bindSitesOps_bounds fxGoodSites zeroDig
      (fun s hs => by rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl) o (List.mem_cons_of_mem _ ho)
  let tail := opsToIts (L := 512) key tailOps htail_bd
  have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧ zeroDig.toList.length < 2 ^ 64 ∧
      48 + (ascii "joint-classifier-final-source-root").length + zeroDig.toList.length ≤ 512 := by
    refine ⟨by decide +kernel, by simp, ?_⟩; simp [ascii]; decide +kernel
  let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
    ⟨⟨h0_bd.1, h0_bd.2.1⟩, by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  have hits_eq : absIts = it0 :: tail := by
    dsimp only [absIts]
    exact opsToIts_cons_abs key (ascii "joint-classifier-final-source-root") zeroDig.toList tailOps _ h0_bd htail_bd
  have h0 : isBindRootIt it0 = true := by simp [it0, isBindRootIt]
  have htail_f : ∀ it ∈ tail, isBindRootIt it = false := by
    have hnot : ∀ (ops : List Op) (hb),
        (∀ o ∈ ops, match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True) →
        ∀ it ∈ opsToIts (L := 512) key ops hb, isBindRootIt it = false := by
      intro ops hb hn it hit
      induction ops with
      | nil => cases hit
      | cons o ops ih =>
        cases o with
        | absorb l x =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · simpa [isBindRootIt] using hn _ List.mem_cons_self
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
        | squeeze =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · rfl
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
    refine hnot tailOps htail_bd fun o ho => ?_
    simp only [tailOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
    rcases ho with rfl | ⟨⟨s, idx⟩, hx, hs⟩
    · dsimp only; decide +kernel
    · have hget := List.mem_zipIdx_iff_getElem?.mp hx
      have hts : s.terms = [] := by
        by_cases hlt : idx < fxGoodSites.length
        · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
          have hget' : s = fxGoodSites[idx] := hget.symm
          rw [hget']; simp [fxGoodSites, List.getElem_map]
        · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget; cases hget
      unfold siteAbsOps at hs; rw [hts] at hs
      simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> (dsimp only; decide +kernel)
  have hlen_tail : tail.length + 1 ≤ 1136 := by
    have := hlen_abs; rw [hits_eq, List.length_cons] at this; omega
  have hmain := traceBindFromOuterAnchor_of_chain C H P hseg.2.2 hnc key zeroDig fxGoodSites
    (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    decBindOps_witness
    absIts it0 tail sqIts ((List.range 54).map fun c => digOfNat (absIts.length + c + 1))
    hits_eq rfl h0 htail_f hlen_tail
    (by simpa [digOfNat_zero] using hseg_abs.1)
    ⟨by simpa [sqIts] using hsq_d.1, by simpa [sqIts] using hsq_d.2⟩
    hlen_sq hsub_qs hsq_qs
  simpa [its, hlen_sq, List.length_append] using hmain

/-- Helper: trace back the `1` (`eps`) squeeze + `2` mask absorbs + `8` child absorbs + outer-anchor `bindJoint` chain. -/
def traceFromAfterEps {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (d_after_eps : Dig) :
    Option (Dig × Dig × UInt64 × Dig × List Dig × List SiteJ × List UInt8 × List UInt8 × Dig) := do
  let r_eps ← traceBackStep C P 1 d_after_eps
  let ds_eps ← sqDigsOf r_eps.1
  let epsD ← ds_eps.head?
  let r_mask ← traceBackStep C P 2 r_eps.2
  let ps_mask ← absPairsOf r_mask.1
  let (tgtB, maskB) ← decMaskOps ps_mask
  let r_ch ← traceBackStep C P 8 r_mask.2
  let ps_ch ← absPairsOf r_ch.1
  let (oKey, oAnc, oCnt, bSrc) ← decChildOps ps_ch
  let (ws, _, wc) ← traceBindFromOuterAnchor C P oAnc
  pure (oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, epsD)

theorem traceFromAfterEps_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let absIts := opsToIts (L := 512) key (bindSitesOps fxGoodSites zeroDig)
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    let sqIts : List (ItF R_J Ks_J 512) := (List.range 54).map fun c =>
      ⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩
    let oAnc := digOfNat (absIts.length + sqIts.length)
    let childOps := jointChildOps zeroDig zeroDig shield3bOutJointGeo zeroDig ⟨oAnc, 54, key⟩
    have hcb : ∀ o ∈ childOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := by
      intro o ho
      unfold childOps jointChildOps at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have : zeroDig.toList.length = 32 := by simp
        simp [ascii]; decide +kernel
      · have : oAnc.toList.length = 32 := by simp
        simp [ascii, this]; decide +kernel
      · simp [ascii, le64_length]; decide +kernel
      · have : zeroDig.toList.length = 32 := by simp
        simp [ascii]; decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
    let maskOps := [Op.absorb (ascii "joint-classifier-fold-target") ([Fp2.zero].flatMap Fp2.toBytes),
      Op.absorb (ascii "joint-classifier-fold-mask-sum") ([Fp2.zero].flatMap Fp2.toBytes)]
    have hmb : ∀ o ∈ maskOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := by
      intro o ho
      simp only [maskOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> (simp [ascii, fp2_toBytes_length]; decide +kernel)
    let epsIt : ItF R_J Ks_J 512 := ⟨⟨.std key (.squeeze 0),
      ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩
    let its := absIts ++ sqIts ++ opsToIts (L := 512) key childOps hcb ++ opsToIts (L := 512) key maskOps hmb ++ [epsIt]
    let P := chainLogFrom C 0 its
    traceFromAfterEps C P (digOfNat its.length) =
      some (zeroDig, oAnc, 54, zeroDig,
        (List.range 54).map (fun c => digOfNat (absIts.length + c + 1)),
        fxGoodSites, [Fp2.zero].flatMap Fp2.toBytes, [Fp2.zero].flatMap Fp2.toBytes, digOfNat its.length) := by
  intro key dom hdom hs hL C absIts sqIts oAnc childOps hcb maskOps hmb epsIt its P
  let H : QB 512 → Dig := fun q =>
    match C.ldec q with
    | some (d, _) => digOfNat (leNat (d.toList.take 8) + 1)
    | none => zeroDig
  have hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1) := fun d it => by
    simp [H, C.ldec_link]
  have hlen_abs : absIts.length = 164 := by
    dsimp only [absIts]; rw [opsToIts_length]; exact fxGoodSites_bindSitesOps_len
  have hlen_sq : sqIts.length = 54 := by simp [sqIts]
  have hlen_ch : (opsToIts (L := 512) key childOps hcb).length = 8 := by rw [opsToIts_length]; rfl
  have hlen_mk : (opsToIts (L := 512) key maskOps hmb).length = 2 := by rw [opsToIts_length]; rfl
  have hlen_its : its.length = 229 := by simp [its, hlen_abs, hlen_sq, hlen_ch, hlen_mk]
  have hseg := chainSeg_digOfNat C H hH 0 its (by omega)
  have hnc : NoCollL P := chainLogFrom_noColl C 0 its (by omega)
  let preBind := absIts ++ sqIts
  let chIts := opsToIts (L := 512) key childOps hcb
  let mkIts := opsToIts (L := 512) key maskOps hmb
  have hlen_pre : preBind.length = absIts.length + sqIts.length := by simp [preBind]
  have hch_len : chIts.length = 8 := hlen_ch
  have hmk_len : mkIts.length = 2 := hlen_mk
  have hd_pre : (chainSeg C H [] (digOfNat 0) preBind).2 = oAnc := by
    have hs1 := chainSeg_digOfNat C H hH 0 preBind (by omega)
    simpa [digOfNat_zero, preBind, oAnc, List.length_append] using hs1.1
  have hd_ch : (chainSeg C H [] oAnc chIts).2 = digOfNat (preBind.length + 8) := by
    have hs1 := chainSeg_digOfNat C H hH preBind.length chIts (by rw [hch_len]; omega)
    simpa [oAnc, hlen_pre, hch_len] using hs1.1
  have hd_mk : (chainSeg C H [] (digOfNat (preBind.length + 8)) mkIts).2 = digOfNat (preBind.length + 10) := by
    have hs1 := chainSeg_digOfNat C H hH (preBind.length + 8) mkIts (by rw [hmk_len]; omega)
    simpa [hmk_len, Nat.add_assoc] using hs1.1
  have htb_eps := traceBackStep_chain C H hseg.2.2 hnc (digOfNat (preBind.length + 10)) [epsIt] (fun q hq => by
    refine hseg.2.1 q ?_
    have ha : its = (preBind ++ chIts ++ mkIts) ++ [epsIt] := rfl
    rw [ha, chainSegQs_append]
    refine List.mem_append_right _ ?_
    have hd_pre_all : (chainSeg C H [] (digOfNat 0) (preBind ++ chIts ++ mkIts)).2 = digOfNat (preBind.length + 10) := by
      have := chainSeg_digOfNat C H hH 0 (preBind ++ chIts ++ mkIts)
        (by simp [List.length_append, hlen_pre, hch_len, hmk_len]; omega)
      simpa [digOfNat_zero, List.length_append, hch_len, hmk_len, Nat.add_assoc] using this.1
    rwa [hd_pre_all])
  have hstep_eps : chainSeg C H [] (digOfNat (preBind.length + 10)) [epsIt] =
      ([(epsIt, digOfNat its.length)], digOfNat its.length) := by
    have hk : preBind.length + 10 < 2 ^ 64 := by rw [hlen_pre, hlen_abs, hlen_sq]; norm_num
    have h10 : preBind.length + 10 + 1 = its.length := by omega
    have hstep1 : H (C.link (digOfNat (preBind.length + 10)) epsIt) = digOfNat its.length := by
      rw [hH]
      simp only [digOfNat, List.Vector.toList_mk, List.take_append_of_le_length (le64_length _).ge,
        List.take_of_length_le (le64_length _).le, leNat_le64_ofNat hk, h10]
      rfl
    simp only [chainSeg, List.nil_append, hstep1]
  rw [hstep_eps] at htb_eps
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add] at htb_eps
  have htb_mk := traceBackStep_chain C H hseg.2.2 hnc (digOfNat (preBind.length + 8)) mkIts (fun q hq => by
    refine hseg.2.1 q ?_
    have ha : its = ((preBind ++ chIts) ++ mkIts) ++ [epsIt] := rfl
    rw [ha, chainSegQs_append]
    refine List.mem_append_left _ ?_
    rw [chainSegQs_append]
    refine List.mem_append_right _ ?_
    have hd_pc : (chainSeg C H [] (digOfNat 0) (preBind ++ chIts)).2 = digOfNat (preBind.length + 8) := by
      have := chainSeg_digOfNat C H hH 0 (preBind ++ chIts) (by simp [List.length_append, hlen_pre, hch_len]; omega)
      simpa [digOfNat_zero, List.length_append, hch_len] using this.1
    rwa [hd_pc])
  rw [hlen_mk, hd_mk] at htb_mk
  have htb_ch := traceBackStep_chain C H hseg.2.2 hnc oAnc chIts (fun q hq => by
    refine hseg.2.1 q ?_
    have ha : its = ((preBind ++ chIts) ++ mkIts) ++ [epsIt] := rfl
    rw [ha, chainSegQs_append]; refine List.mem_append_left _ ?_
    rw [chainSegQs_append]; refine List.mem_append_left _ ?_
    rw [chainSegQs_append]; refine List.mem_append_right _ ?_
    rwa [hd_pre])
  rw [hlen_ch, hd_ch] at htb_ch
  have habs_mk := absPairsOf_chainSeg_opsToIts C H key maskOps hmb
    (fun o ho => by
      simp only [maskOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact ⟨_, _, rfl⟩)
    (digOfNat (preBind.length + 8))
  have habs_ch := absPairsOf_chainSeg_opsToIts C H key childOps hcb
    (fun o ho => by
      unfold childOps jointChildOps at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩) oAnc
  have hanc_trace : traceBindFromOuterAnchor C P oAnc =
      some ((List.range 54).map (fun c => digOfNat (absIts.length + c + 1)), zeroDig, fxGoodSites) := by
    have hpre_sub : ∀ q ∈ chainSegQs C H (digOfNat 0) preBind, q ∈ P.map Prod.fst := fun q hq => by
      refine hseg.2.1 q ?_
      have ha : its = (preBind ++ chIts ++ mkIts) ++ [epsIt] := rfl
      rw [ha, chainSegQs_append]; refine List.mem_append_left _ ?_
      rw [chainSegQs_append]; refine List.mem_append_left _ ?_
      rw [chainSegQs_append]; exact List.mem_append_left _ hq
    have hseg_abs := chainSeg_digOfNat C H hH 0 absIts (by omega)
    have hsq_d := chainSeg_sqRange C H hH key absIts.length (List.range 54) (by simp [hlen_abs])
    let tailOps := [.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat fxGoodSites.length))]
      ++ fxGoodSites.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1)
    have htail_bd : ∀ o ∈ tailOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := fun o ho =>
      opsToIts_bindSitesOps_bounds fxGoodSites zeroDig
        (fun s hs => by rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl) o (List.mem_cons_of_mem _ ho)
    let tail := opsToIts (L := 512) key tailOps htail_bd
    have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧ zeroDig.toList.length < 2 ^ 64 ∧
        48 + (ascii "joint-classifier-final-source-root").length + zeroDig.toList.length ≤ 512 := by
      refine ⟨by decide +kernel, by simp, ?_⟩; simp [ascii]; decide +kernel
    let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
      ⟨⟨h0_bd.1, h0_bd.2.1⟩, by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    have hits_eq : absIts = it0 :: tail := by
      dsimp only [absIts]
      exact opsToIts_cons_abs key (ascii "joint-classifier-final-source-root") zeroDig.toList tailOps _ h0_bd htail_bd
    have h0 : isBindRootIt it0 = true := by simp [it0, isBindRootIt]
    have htail_f : ∀ it ∈ tail, isBindRootIt it = false := by
      have hnot : ∀ (ops : List Op) (hb),
          (∀ o ∈ ops, match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True) →
          ∀ it ∈ opsToIts (L := 512) key ops hb, isBindRootIt it = false := by
        intro ops hb hn it hit
        induction ops with
        | nil => cases hit
        | cons o ops ih =>
          cases o with
          | absorb l x =>
            rw [opsToIts, List.mem_cons] at hit
            rcases hit with rfl | hit
            · simpa [isBindRootIt] using hn _ List.mem_cons_self
            · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
          | squeeze =>
            rw [opsToIts, List.mem_cons] at hit
            rcases hit with rfl | hit
            · rfl
            · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
      refine hnot tailOps htail_bd fun o ho => ?_
      simp only [tailOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
      rcases ho with rfl | ⟨⟨s, idx⟩, hx, hs⟩
      · dsimp only; decide +kernel
      · have hget := List.mem_zipIdx_iff_getElem?.mp hx
        have hts : s.terms = [] := by
          by_cases hlt : idx < fxGoodSites.length
          · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            have hget' : s = fxGoodSites[idx] := hget.symm
            rw [hget']; simp [fxGoodSites, List.getElem_map]
          · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget; cases hget
        unfold siteAbsOps at hs; rw [hts] at hs
        simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> (dsimp only; decide +kernel)
    have hlen_tail : tail.length + 1 ≤ 1136 := by
      have := hlen_abs; rw [hits_eq, List.length_cons] at this; omega
    have hsub_abs : ∀ q ∈ chainSegQs C H (digOfNat 0) absIts, q ∈ P.map Prod.fst := fun q hq => by
      apply hpre_sub; rw [show preBind = absIts ++ sqIts from rfl, chainSegQs_append]
      exact List.mem_append_left _ hq
    have hsub_sq : ∀ q ∈ chainSegQs C H (digOfNat absIts.length) sqIts, q ∈ P.map Prod.fst := fun q hq => by
      apply hpre_sub; rw [show preBind = absIts ++ sqIts from rfl, chainSegQs_append]
      refine List.mem_append_right _ ?_
      rwa [show (chainSeg C H [] (digOfNat 0) absIts).2 = digOfNat absIts.length from by
        simpa [digOfNat_zero] using hseg_abs.1]
    exact traceBindFromOuterAnchor_of_chain C H P hseg.2.2 hnc key zeroDig fxGoodSites
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
      decBindOps_witness
      absIts it0 tail sqIts ((List.range 54).map fun c => digOfNat (absIts.length + c + 1))
      hits_eq rfl h0 htail_f hlen_tail
      (by simpa [digOfNat_zero] using hseg_abs.1)
      ⟨by simpa [sqIts] using hsq_d.1, by simpa [sqIts] using hsq_d.2⟩
      hlen_sq hsub_abs hsub_sq
  unfold traceFromAfterEps
  dsimp only [bind, Option.bind, Pure.pure]
  rw [htb_eps]; dsimp only
  have heps_digs : sqDigsOf [(epsIt, digOfNat its.length)] = some [digOfNat its.length] := rfl
  rw [heps_digs]; dsimp only
  rw [htb_mk]; dsimp only
  rw [habs_mk]; dsimp only
  dsimp only [maskOps, opsToPairs]
  rw [decMaskOps_witness]; dsimp only
  rw [htb_ch]; dsimp only
  rw [habs_ch]; dsimp only
  rw [decChildOps_ops]; dsimp only
  rw [hanc_trace]; rfl

/-- Trace back all prefix data of `firstJoint` from a squeeze query `y` under `(some kJ)`. -/
def traceFirstFromSq (kJ : Dig) {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) : Option FirstSqData := do
  let (d1, it) ← C.ldec y
  match it.1.1 with
  | .std (some k) (.squeeze c) => do
    guard (k = kJ)
    if c = 0 then
      let r_mask ← traceBackStep C P 2 d1
      let ps_mask ← absPairsOf r_mask.1
      let (tgtB, maskB) ← decMaskOps ps_mask
      let r_ch ← traceBackStep C P 8 r_mask.2
      let ps_ch ← absPairsOf r_ch.1
      let (oKey, oAnc, oCnt, bSrc) ← decChildOps ps_ch
      let (ws, _, wc) ← traceBindFromOuterAnchor C P oAnc
      pure ⟨oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, none, [], [], none, none, [], none, []⟩
    else if 1 ≤ c.toNat ∧ c.toNat ≤ 5 then
      let r_cur ← traceBackStep C P 1 d1
      let ps_cur ← absPairsOf r_cur.1
      let curPr ← decOneFoldOp ps_cur
      let (prs, fds, d_after_eps) ← traceFoldPairsBack C P (c.toNat - 1) r_cur.2
      let (oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, epsD) ← traceFromAfterEps C P d_after_eps
      pure ⟨oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, some epsD, prs, fds, some curPr, none, [], none, []⟩
    else if c = 6 then
      let r_w2 ← traceBackStep C P 1 d1
      let ps_w2 ← absPairsOf r_w2.1
      let w2R ← decW2RootOp ps_w2
      let (prs, fds, d_after_eps) ← traceFoldPairsBack C P 5 r_w2.2
      let (oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, epsD) ← traceFromAfterEps C P d_after_eps
      pure ⟨oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, some epsD, prs, fds, none, some w2R, [], none, []⟩
    else if c = 75 then
      let r_t3 ← traceBackStep C P 552 d1
      let ps_t3 ← absPairsOf r_t3.1
      let (ptg, gs) ← decJointT3DrawsOps ps_t3
      let r_ch ← traceBackStep C P 69 r_t3.2
      let chDs ← sqDigsOf r_ch.1
      let r_w2 ← traceBackStep C P 1 r_ch.2
      let ps_w2 ← absPairsOf r_w2.1
      let w2R ← decW2RootOp ps_w2
      let (prs, fds, d_after_eps) ← traceFoldPairsBack C P 5 r_w2.2
      let (oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, epsD) ← traceFromAfterEps C P d_after_eps
      pure ⟨oKey, oAnc, oCnt, bSrc, ws, wc, tgtB, maskB, some epsD, prs, fds, none, some w2R, chDs, some ptg, gs⟩
    else none
  | _ => none

theorem traceFirstFromSq_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let absIts := opsToIts (L := 512) key (bindSitesOps fxGoodSites zeroDig)
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    let sqIts : List (ItF R_J Ks_J 512) := (List.range 54).map fun c =>
      ⟨⟨.std key (.squeeze (UInt64.ofNat c)), ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩
    let oAnc := digOfNat (absIts.length + sqIts.length)
    let childOps := jointChildOps zeroDig zeroDig shield3bOutJointGeo zeroDig ⟨oAnc, 54, key⟩
    have hcb : ∀ o ∈ childOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := by
      intro o ho
      unfold childOps jointChildOps at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have : zeroDig.toList.length = 32 := by simp
        simp [ascii]; decide +kernel
      · have : oAnc.toList.length = 32 := by simp
        simp [ascii, this]; decide +kernel
      · simp [ascii, le64_length]; decide +kernel
      · have : zeroDig.toList.length = 32 := by simp
        simp [ascii]; decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
    let maskOps := [Op.absorb (ascii "joint-classifier-fold-target") ([Fp2.zero].flatMap Fp2.toBytes),
      Op.absorb (ascii "joint-classifier-fold-mask-sum") ([Fp2.zero].flatMap Fp2.toBytes)]
    have hmb : ∀ o ∈ maskOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := by
      intro o ho
      simp only [maskOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> (simp [ascii, fp2_toBytes_length]; decide +kernel)
    let its := absIts ++ sqIts ++ opsToIts (L := 512) key childOps hcb ++ opsToIts (L := 512) key maskOps hmb
    let P := chainLogFrom C 0 its
    let y := C.link (digOfNat its.length) (⟨⟨.std key (.squeeze 0),
      ⟨trivial, by simp [TItem.len], by simp [rekeyShaped]⟩⟩, trivial⟩ : ItF R_J Ks_J 512)
    (traceFirstFromSq zeroDig C P y).isSome = true := by
  intro key dom hdom hs hL C absIts sqIts oAnc childOps hcb maskOps hmb its P y
  let H : QB 512 → Dig := fun q =>
    match C.ldec q with
    | some (d, _) => digOfNat (leNat (d.toList.take 8) + 1)
    | none => zeroDig
  have hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1) := fun d it => by
    simp [H, C.ldec_link]
  have hlen_abs : absIts.length = 164 := by
    dsimp only [absIts]; rw [opsToIts_length]; exact fxGoodSites_bindSitesOps_len
  have hlen_sq : sqIts.length = 54 := by simp [sqIts]
  have hlen_ch : (opsToIts (L := 512) key childOps hcb).length = 8 := by rw [opsToIts_length]; rfl
  have hlen_mk : (opsToIts (L := 512) key maskOps hmb).length = 2 := by rw [opsToIts_length]; rfl
  have hlen_its : its.length = 228 := by simp [its, hlen_abs, hlen_sq, hlen_ch, hlen_mk]
  have hseg := chainSeg_digOfNat C H hH 0 its (by omega)
  have hnc : NoCollL P := chainLogFrom_noColl C 0 its (by omega)
  let preBind := absIts ++ sqIts
  let chIts := opsToIts (L := 512) key childOps hcb
  let mkIts := opsToIts (L := 512) key maskOps hmb
  have hlen_pre : preBind.length = absIts.length + sqIts.length := by simp [preBind]
  have hch_len : chIts.length = 8 := hlen_ch
  have hmk_len : mkIts.length = 2 := hlen_mk
  have hd_pre : (chainSeg C H [] (digOfNat 0) preBind).2 = oAnc := by
    have hs1 := chainSeg_digOfNat C H hH 0 preBind (by omega)
    simpa [digOfNat_zero, preBind, oAnc, List.length_append] using hs1.1
  have hd_ch : (chainSeg C H [] oAnc chIts).2 = digOfNat (preBind.length + 8) := by
    have hs1 := chainSeg_digOfNat C H hH preBind.length chIts (by rw [hch_len]; omega)
    simpa [oAnc, hlen_pre, hch_len] using hs1.1
  have hd_mk : (chainSeg C H [] (digOfNat (preBind.length + 8)) mkIts).2 = digOfNat its.length := by
    have hs1 := chainSeg_digOfNat C H hH (preBind.length + 8) mkIts (by rw [hmk_len]; omega)
    have h10 : preBind.length + 8 + mkIts.length = its.length := by simp [hlen_pre, hlen_abs, hlen_sq, hmk_len, hlen_its]
    simpa [h10, Nat.add_assoc] using hs1.1
  have htb_mk := traceBackStep_chain C H hseg.2.2 hnc (digOfNat (preBind.length + 8)) mkIts (fun q hq => by
    refine hseg.2.1 q ?_
    have ha : its = (preBind ++ chIts) ++ mkIts := rfl
    rw [ha, chainSegQs_append]
    refine List.mem_append_right _ ?_
    have hd_pc : (chainSeg C H [] (digOfNat 0) (preBind ++ chIts)).2 = digOfNat (preBind.length + 8) := by
      have := chainSeg_digOfNat C H hH 0 (preBind ++ chIts) (by simp [List.length_append, hlen_pre, hch_len]; omega)
      simpa [digOfNat_zero, List.length_append, hch_len] using this.1
    rwa [hd_pc])
  rw [hlen_mk, hd_mk] at htb_mk
  have htb_ch := traceBackStep_chain C H hseg.2.2 hnc oAnc chIts (fun q hq => by
    refine hseg.2.1 q ?_
    have ha : its = (preBind ++ chIts) ++ mkIts := rfl
    rw [ha, chainSegQs_append]
    refine List.mem_append_left _ ?_
    rw [chainSegQs_append]
    exact List.mem_append_right _ (by rwa [hd_pre]))
  rw [hlen_ch, hd_ch] at htb_ch
  have habs_mk := absPairsOf_chainSeg_opsToIts C H key maskOps hmb
    (fun o ho => by
      simp only [maskOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact ⟨_, _, rfl⟩)
    (digOfNat (preBind.length + 8))
  have habs_ch := absPairsOf_chainSeg_opsToIts C H key childOps hcb
    (fun o ho => by
      unfold childOps jointChildOps at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩) oAnc
  have hanc_trace : traceBindFromOuterAnchor C P oAnc =
      some ((List.range 54).map (fun c => digOfNat (absIts.length + c + 1)), zeroDig, fxGoodSites) := by
    have hpre_sub : ∀ q ∈ chainSegQs C H (digOfNat 0) preBind, q ∈ P.map Prod.fst := fun q hq => by
      refine hseg.2.1 q ?_
      have ha : its = (preBind ++ chIts) ++ mkIts := rfl
      rw [ha, chainSegQs_append]; refine List.mem_append_left _ ?_
      rw [chainSegQs_append]; exact List.mem_append_left _ hq
    have hseg_abs := chainSeg_digOfNat C H hH 0 absIts (by omega)
    have hsq_d := chainSeg_sqRange C H hH key absIts.length (List.range 54) (by simp [hlen_abs])
    let tailOps := [.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat fxGoodSites.length))]
      ++ fxGoodSites.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1)
    have htail_bd : ∀ o ∈ tailOps, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
        | .squeeze => 48 ≤ 512 := fun o ho =>
      opsToIts_bindSitesOps_bounds fxGoodSites zeroDig
        (fun s hs => by rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl) o (List.mem_cons_of_mem _ ho)
    let tail := opsToIts (L := 512) key tailOps htail_bd
    have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧ zeroDig.toList.length < 2 ^ 64 ∧
        48 + (ascii "joint-classifier-final-source-root").length + zeroDig.toList.length ≤ 512 := by
      refine ⟨by decide +kernel, by simp, ?_⟩; simp [ascii]; decide +kernel
    let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
      ⟨⟨h0_bd.1, h0_bd.2.1⟩, by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    have hits_eq : absIts = it0 :: tail := by
      dsimp only [absIts]
      exact opsToIts_cons_abs key (ascii "joint-classifier-final-source-root") zeroDig.toList tailOps _ h0_bd htail_bd
    have h0 : isBindRootIt it0 = true := by simp [it0, isBindRootIt]
    have htail_f : ∀ it ∈ tail, isBindRootIt it = false := by
      have hnot : ∀ (ops : List Op) (hb),
          (∀ o ∈ ops, match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True) →
          ∀ it ∈ opsToIts (L := 512) key ops hb, isBindRootIt it = false := by
        intro ops hb hn it hit
        induction ops with
        | nil => cases hit
        | cons o ops ih =>
          cases o with
          | absorb l x =>
            rw [opsToIts, List.mem_cons] at hit
            rcases hit with rfl | hit
            · simpa [isBindRootIt] using hn _ List.mem_cons_self
            · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
          | squeeze =>
            rw [opsToIts, List.mem_cons] at hit
            rcases hit with rfl | hit
            · rfl
            · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
      refine hnot tailOps htail_bd fun o ho => ?_
      simp only [tailOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
      rcases ho with rfl | ⟨⟨s, idx⟩, hx, hs⟩
      · dsimp only; decide +kernel
      · have hget := List.mem_zipIdx_iff_getElem?.mp hx
        have hts : s.terms = [] := by
          by_cases hlt : idx < fxGoodSites.length
          · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
            have hget' : s = fxGoodSites[idx] := hget.symm
            rw [hget']; simp [fxGoodSites, List.getElem_map]
          · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget; cases hget
        unfold siteAbsOps at hs; rw [hts] at hs
        simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> (dsimp only; decide +kernel)
    have hlen_tail : tail.length + 1 ≤ 1136 := by
      have := hlen_abs; rw [hits_eq, List.length_cons] at this; omega
    have hsub_abs : ∀ q ∈ chainSegQs C H (digOfNat 0) absIts, q ∈ P.map Prod.fst := fun q hq => by
      apply hpre_sub; rw [show preBind = absIts ++ sqIts from rfl, chainSegQs_append]
      exact List.mem_append_left _ hq
    have hsub_sq : ∀ q ∈ chainSegQs C H (digOfNat absIts.length) sqIts, q ∈ P.map Prod.fst := fun q hq => by
      apply hpre_sub; rw [show preBind = absIts ++ sqIts from rfl, chainSegQs_append]
      refine List.mem_append_right _ ?_
      rwa [show (chainSeg C H [] (digOfNat 0) absIts).2 = digOfNat absIts.length from by
        simpa [digOfNat_zero] using hseg_abs.1]
    exact traceBindFromOuterAnchor_of_chain C H P hseg.2.2 hnc key zeroDig fxGoodSites
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
      decBindOps_witness
      absIts it0 tail sqIts ((List.range 54).map fun c => digOfNat (absIts.length + c + 1))
      hits_eq rfl h0 htail_f hlen_tail
      (by simpa [digOfNat_zero] using hseg_abs.1)
      ⟨by simpa [sqIts] using hsq_d.1, by simpa [sqIts] using hsq_d.2⟩
      hlen_sq hsub_abs hsub_sq
  unfold traceFirstFromSq
  simp only [y, C.ldec_link]
  dsimp only [key, bind, Option.bind, pure, Pure.pure]
  simp only [guard, ite_true]
  rw [htb_mk]; dsimp only
  rw [habs_mk]; dsimp only
  dsimp only [maskOps, opsToPairs]
  rw [decMaskOps_witness]; dsimp only
  rw [htb_ch]; dsimp only
  rw [habs_ch]; dsimp only
  rw [decChildOps_ops]; dsimp only
  rw [hanc_trace]; rfl

/-- If `P <+: Ls` and `isAbsAt absOf r` already fires inside `P`, then `cutAt absOf r P = cutAt absOf r Ls`. -/
theorem cutAt_prefix_of_mem_isAbsAt {L : ℕ} (absOf : QB L → Option Dig) (r : Dig)
    {P Ls : List (QB L × Dig)} (hp : P <+: Ls) (hm : ∃ e ∈ P, isAbsAt absOf r e = true) :
    cutAt absOf r P = cutAt absOf r Ls := by
  unfold cutAt
  obtain ⟨R, rfl⟩ := hp
  induction P with
  | nil => obtain ⟨e, he, _⟩ := hm; cases he
  | cons a P ih =>
    by_cases ha : isAbsAt absOf r a = true
    · simp [List.findIdx_cons, ha]
    · simp only [Bool.not_eq_true] at ha
      obtain ⟨e, he, her⟩ := hm
      rw [List.mem_cons] at he
      rcases he with rfl | he
      · simp [her] at ha
      · simp only [List.cons_append, List.findIdx_cons, ha, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        exact congrArg (a :: ·) (ih ⟨e, he, her⟩)

/-- If `t < (OC.runLog G A).2.length`, replaying the prefix `(OC.runLog G A).2.take t` returns `none`. -/
theorem OC_replay_take_lt_none {I O α : Type} (G : I → O) :
    ∀ (A : OC I O α) (t : ℕ), t < (OC.runLog G A).2.length →
      OC.replay A ((OC.runLog G A).2.take t) = none
  | .ret a, t, ht => by
    have h0 : (OC.runLog G (.ret a)).2 = [] := rfl
    rw [h0] at ht
    simp at ht
  | .ask q k, 0, _ => rfl
  | .ask q k, t + 1, ht => by
    have hrun : (OC.runLog G (.ask q k)).2 = (q, G q) :: (OC.runLog G (k (G q))).2 := rfl
    have ht' : t < (OC.runLog G (k (G q))).2.length := by
      rw [hrun, List.length_cons] at ht
      omega
    have ih := OC_replay_take_lt_none G (k (G q)) t ht'
    rw [hrun, List.take_succ_cons]
    change Option.map (fun r => (r.1, r.2 + 1))
      (OC.replay (k (G q)) ((OC.runLog G (k (G q))).2.take t)) = none
    rw [ih]
    rfl

/-- `cutAt absOf r (proverLog A (Ls.take t)) = cutAt absOf r (A.runLog G).2` whenever `A.runLog` is a prefix of `Ls`
and `isAbsAt absOf r` already fires in `Ls.take t`. -/
theorem proverLog_cutAt_eq {L : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig)
    (absOf : QB L → Option Dig) (r : Dig) {R Ls : List (QB L × Dig)} (hLs : Ls = (A.runLog G).2 ++ R)
    (t : ℕ) (hm : ∃ e ∈ Ls.take t, isAbsAt absOf r e = true) :
    cutAt absOf r (proverLog A (Ls.take t)) = cutAt absOf r (A.runLog G).2 := by
  by_cases hle : (A.runLog G).2.length ≤ t
  · have htake : Ls.take t = (A.runLog G).2 ++ R.take (t - (A.runLog G).2.length) := by
      rw [hLs, List.take_append, List.take_of_length_le hle]
    rw [htake, proverLog_runLog]
  · have hlt : t < (A.runLog G).2.length := Nat.lt_of_not_le hle
    have htake : Ls.take t = (A.runLog G).2.take t := by
      rw [hLs, List.take_append_of_le_length hlt.le]
    have hrep : OC.replay A ((A.runLog G).2.take t) = none := OC_replay_take_lt_none G A t hlt
    have hpl : proverLog A (Ls.take t) = (A.runLog G).2.take t := by
      rw [htake]; unfold proverLog; rw [hrep]
    rw [hpl]
    refine cutAt_prefix_of_mem_isAbsAt absOf r (List.take_prefix t (A.runLog G).2) ?_
    rwa [← htake]

/-- Fresh-hit finset of `32`-byte payloads absorbed under `"joint-classifier-outer-anchor"` in `P`. -/
def F_anchor {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (_ : QB L) : Finset Dig :=
  (P.filterMap fun e =>
    match C.ldec e.1 with
    | some (_, it) =>
      match it.1.1 with
      | .std _ (.absorb l b) =>
        if l = ascii "joint-classifier-outer-anchor" then digOf? b else none
      | _ => none
    | none => none).toFinset

theorem card_F_anchor_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) :
    (F_anchor C P y).card ≤ P.length := by
  unfold F_anchor
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- Combined fresh-hit finset for the joint first-rung cover: chain link preimages plus outer anchors. -/
def F_joint {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) : Finset Dig :=
  C.tgtF P y ∪ F_anchor C P y

theorem card_F_joint_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) :
    (F_joint C P y).card ≤ 2 * P.length + 1 := by
  unfold F_joint ChainEncF.tgtF
  have h1 : ((List.map Prod.fst P).toFinset.biUnion fun y' => (Option.map Prod.fst (C.ldec y')).toFinset).card ≤ P.length := by
    refine le_trans (Finset.card_biUnion_le) ?_
    have hle : ∀ y' ∈ (List.map Prod.fst P).toFinset, (Option.map Prod.fst (C.ldec y')).toFinset.card ≤ 1 := by
      intro y' _
      cases C.ldec y' <;> simp
    calc ∑ y' ∈ (List.map Prod.fst P).toFinset, (Option.map Prod.fst (C.ldec y')).toFinset.card
        ≤ ∑ _y' ∈ (List.map Prod.fst P).toFinset, 1 := Finset.sum_le_sum hle
      _ = (List.map Prod.fst P).toFinset.card := by simp
      _ ≤ (List.map Prod.fst P).length := List.toFinset_card_le _
      _ = P.length := List.length_map _
  have h2 : (Option.map Prod.fst (C.ldec y)).toFinset.card ≤ 1 := by
    cases C.ldec y <;> simp
  have h3 := card_F_anchor_le C P y
  have hu1 := Finset.card_union_le
    (((List.map Prod.fst P).toFinset.biUnion fun y' => (Option.map Prod.fst (C.ldec y')).toFinset) ∪
      (Option.map Prod.fst (C.ldec y)).toFinset) (F_anchor C P y)
  have hu2 := Finset.card_union_le
    ((List.map Prod.fst P).toFinset.biUnion fun y' => (Option.map Prod.fst (C.ldec y')).toFinset)
    (Option.map Prod.fst (C.ldec y)).toFinset
  omega

theorem tgtF_sub_F_joint {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (Ls : List (QB L × Dig)) : FreshHitQ C.tgtF Ls → FreshHitQ (F_joint C) Ls := by
  rintro ⟨t, e, ht, h1, h2⟩
  exact ⟨t, e, ht, h1, Finset.mem_union_left _ h2⟩

end ForestCover

/-! ### 3d. Concrete cover events, round-by-round bounds, and `hFirstJ_inst` -/

section JointCover

open scoped ENNReal

/-- Boolean collision-freedom check on a log `P`. -/
def noCollB {L : ℕ} (P : List (QB L × Dig)) : Bool :=
  P.all fun a => P.all fun b => decide (a.1 = b.1) || decide (a.2 ≠ b.2)

theorem noCollB_iff {L : ℕ} (P : List (QB L × Dig)) :
    noCollB P = true ↔ NoCollL P := by
  unfold noCollB NoCollL
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
  constructor
  · intro h a ha b hb hne
    rcases h a ha b hb with heq | hne'
    · exact absurd heq hne
    · exact hne'
  · intro h a ha b hb
    by_cases heq : a.1 = b.1
    · exact Or.inl heq
    · exact Or.inr (h a ha b hb heq)

theorem noCollL_take {Q D : Type} (P : List (Q × D)) (t : ℕ) (h : NoCollL P) :
    NoCollL (P.take t) :=
  fun a ha b hb hne => h a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb) hne

/-- Construct a squeeze chain item `(key, .squeeze c)` when `48 ≤ L`. -/
def squeezeIt {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c : UInt64) : ItF R_J Ks_J L :=
  ⟨⟨.std k (.squeeze c), ⟨trivial, by simp only [TItem.len]; omega, by simp [rekeyShaped]⟩⟩, trivial⟩

private theorem stepItem_squeeze_eq {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c : UInt64)
    (hb : NIt.Fits R_J L (.std k (.squeeze c))) (hk : Ks_J (NIt.std k (.squeeze c)).nkey) (x : ℕ) :
    (stepItem (fun (it : ItF R_J Ks_J L) (_n : ℕ) => match it.1.1 with
      | .std k (.squeeze c) => squeezeIt hL48 k (c + UInt64.ofNat (_n + 1))
      | _ => it) ⟨⟨.std k (.squeeze c), hb⟩, hk⟩ x).1.1 =
      .std k (.squeeze (c + UInt64.ofNat x)) := by
  cases x with
  | zero =>
    change NIt.std k (TItem.squeeze c) = NIt.std k (TItem.squeeze (c + UInt64.ofNat 0))
    congr 2
    apply UInt64.ext; simp
  | succ n => rfl

/-- Bind-step `Steps` descriptor (`54` consecutive squeezes). -/
def S_bind {L : ℕ} (hL48 : 48 ≤ L) : Steps (ItF R_J Ks_J L) where
  wd it :=
    match it.1.1 with
    | .std _ (.squeeze _) => 54
    | _ => 1
  wd_pos it := by
    rcases it with ⟨⟨it_raw, hb⟩, hk⟩
    cases it_raw with
    | rekey _ _ _ => exact Nat.zero_lt_one
    | std _ ti => cases ti <;> simp
  cont it j :=
    match it.1.1 with
    | .std k (.squeeze c) => squeezeIt hL48 k (c + UInt64.ofNat (j + 1))
    | _ => it
  distinct it i j hi hj h := by
    rcases it with ⟨⟨it_raw, hb⟩, hk⟩
    cases it_raw with
    | rekey _ _ _ => simp only at hi hj; omega
    | std k ti =>
      cases ti with
      | absorb _ _ => simp only at hi hj; omega
      | squeeze c =>
        simp only at hi hj
        have heq1 := congrArg (fun z => z.1.1) h
        rw [stepItem_squeeze_eq hL48 k c hb hk i, stepItem_squeeze_eq hL48 k c hb hk j] at heq1
        injection heq1 with _ hti
        injection hti with hctr
        have hnat := congrArg UInt64.toNat hctr
        simp only [UInt64.toNat_add, show ∀ m, (UInt64.ofNat m).toNat = m % 2 ^ 64 from fun _ => rfl] at hnat
        have hc : c.toNat < 2 ^ 64 := c.toBitVec.isLt
        omega

/-- First-rung `Steps` descriptor (`69` at `c = 6`, `551` at `c = 75`, `1` elsewhere). -/
def S_first {L : ℕ} (hL48 : 48 ≤ L) : Steps (ItF R_J Ks_J L) where
  wd it :=
    match it.1.1 with
    | .std _ (.squeeze c) => if c = 6 then 69 else if c = 75 then 551 else 1
    | _ => 1
  wd_pos it := by
    rcases it with ⟨⟨it_raw, hb⟩, hk⟩
    cases it_raw with
    | rekey _ _ _ => exact Nat.zero_lt_one
    | std _ ti =>
      cases ti with
      | absorb _ _ => exact Nat.zero_lt_one
      | squeeze c => dsimp only; split_ifs <;> omega
  cont it j :=
    match it.1.1 with
    | .std k (.squeeze c) => squeezeIt hL48 k (c + UInt64.ofNat (j + 1))
    | _ => it
  distinct it i j hi hj h := by
    rcases it with ⟨⟨it_raw, hb⟩, hk⟩
    cases it_raw with
    | rekey _ _ _ => simp only at hi hj; omega
    | std k ti =>
      cases ti with
      | absorb _ _ => simp only at hi hj; omega
      | squeeze c =>
        simp only at hi hj
        have hbd : ∀ (x : ℕ), x < (if c = 6 then 69 else if c = 75 then 551 else 1) → x < 2 ^ 64 := by
          intro x hx; split_ifs at hx <;> omega
        have heq1 := congrArg (fun z => z.1.1) h
        rw [stepItem_squeeze_eq hL48 k c hb hk i, stepItem_squeeze_eq hL48 k c hb hk j] at heq1
        injection heq1 with _ hti
        injection hti with hctr
        have hnat := congrArg UInt64.toNat hctr
        simp only [UInt64.toNat_add, show ∀ m, (UInt64.ofNat m).toNat = m % 2 ^ 64 from fun _ => rfl] at hnat
        have hc : c.toNat < 2 ^ 64 := c.toBitVec.isLt
        have hi' := hbd i hi
        have hj' := hbd j hj
        omega

/-- Whether query `q` decodes as a chain `.std _ (.squeeze _)` item under `C`. -/
def isSqQ {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (q : QB L) : Bool :=
  match C.ldec q with
  | some (_, it) =>
    match it.1.1 with
    | .std _ (.squeeze _) => true
    | _ => false
  | none => false

/-- Number of chain-squeeze queries in a log `P`. -/
def sqCount {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (P : List (QB L × Dig)) : ℕ :=
  (P.filter fun e => isSqQ C e.1).length

theorem sqCount_append {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P₁ P₂ : List (QB L × Dig)) :
    sqCount C (P₁ ++ P₂) = sqCount C P₁ + sqCount C P₂ := by
  unfold sqCount
  rw [List.filter_append, List.length_append]

theorem sqCount_nil {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) :
    sqCount C [] = 0 := rfl

theorem sqCount_cons_false {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (e : QB L × Dig) (P : List (QB L × Dig)) (h : isSqQ C e.1 = false) :
    sqCount C (e :: P) = sqCount C P := by
  unfold sqCount
  simp [List.filter_cons, h]

theorem sqCount_cons_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (e : QB L × Dig) (P : List (QB L × Dig)) :
    sqCount C (e :: P) ≤ sqCount C P + 1 := by
  unfold sqCount
  rw [List.filter_cons]
  split_ifs <;> simp <;> omega

theorem isSqQ_link_abs {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (d : Dig) (k : Option Dig) (l x : List UInt8) (hb) (hk) :
    isSqQ C (C.link d ⟨⟨.std k (.absorb l x), hb⟩, hk⟩) = false := by
  simp [isSqQ, C.ldec_link]

theorem isSqQ_link_sq {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (d : Dig) (k : Option Dig) (c : UInt64) (hb) (hk) :
    isSqQ C (C.link d ⟨⟨.std k (.squeeze c), hb⟩, hk⟩) = true := by
  simp [isSqQ, C.ldec_link]

/-- Concrete `(QB L × Dig)` log generated by `chainSeg` from `d0` along `its`. -/
def chainLogSeg {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) : Dig → List (ItF R_J Ks_J L) → List (QB L × Dig)
  | _, [] => []
  | d, it :: its =>
    let q := C.link d it
    (q, H q) :: chainLogSeg C H (H q) its

theorem chainLogSeg_append {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (d0 : Dig) (its₁ its₂ : List (ItF R_J Ks_J L)) :
    chainLogSeg C H d0 (its₁ ++ its₂) =
      chainLogSeg C H d0 its₁ ++ chainLogSeg C H (chainSeg C H [] d0 its₁).2 its₂ := by
  induction its₁ generalizing d0 with
  | nil => rfl
  | cons it its₁ ih =>
    simp only [List.cons_append, chainLogSeg, ih]
    congr 2
    rw [chainSeg_cons_fst]

theorem chainLogSeg_fst {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (d0 : Dig) (its : List (ItF R_J Ks_J L)) :
    (chainLogSeg C H d0 its).map Prod.fst = chainSegQs C H d0 its := by
  induction its generalizing d0 with
  | nil => rfl
  | cons it its ih => simp [chainLogSeg, chainSegQs, ih]

theorem chainLogSeg_snd_eq {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (d0 : Dig) (its : List (ItF R_J Ks_J L)) :
    ∀ e ∈ chainLogSeg C H d0 its, e.2 = H e.1 := by
  induction its generalizing d0 with
  | nil => intro e he; cases he
  | cons it its ih =>
    intro e he
    rw [chainLogSeg, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

theorem chainLogSeg_state_eq {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) (d0 : Dig) (its : List (ItF R_J Ks_J L)) :
    ∀ hne : chainLogSeg C H d0 its ≠ [],
      ((chainLogSeg C H d0 its).getLast hne).2 = (chainSeg C H [] d0 its).2 := by
  induction its generalizing d0 with
  | nil => intro hne; exact absurd rfl hne
  | cons it its ih =>
    intro _
    cases its with
    | nil => rfl
    | cons it' its' =>
      dsimp only [chainLogSeg]
      rw [List.getLast_cons (by simp [chainLogSeg]), chainSeg_cons_fst]
      exact ih (H (C.link d0 it)) (by simp [chainLogSeg])

def opsToItsAt {L : ℕ} (k : Option Dig) (c : UInt64) :
    (ops : List Op) →
    (∀ o ∈ ops, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L) →
    List (ItF R_J Ks_J L)
  | [], _ => []
  | .absorb l x :: ops, h =>
    have h0 := h (.absorb l x) List.mem_cons_self
    ⟨⟨.std k (.absorb l x), ⟨⟨h0.1, h0.2.1⟩,
      by simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩ :: opsToItsAt k c ops (fun o ho => h o (List.mem_cons_of_mem _ ho))
  | .squeeze :: ops, h =>
    have h0 := h .squeeze List.mem_cons_self
    ⟨⟨.std k (.squeeze c), ⟨trivial,
      by simp only [TItem.len]; omega,
      by simp [rekeyShaped]⟩⟩, trivial⟩ :: opsToItsAt k (c + 1) ops (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem jOpsOC_chainSeg {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1) :
    ∀ (ops : List Op) (t : Tr) (hb : ∀ o ∈ ops, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L),
      ((jOpsOC t ops).runLog G).2 = chainLogSeg C G t.state (opsToItsAt (L := L) t.key t.counter ops hb) ∧
      (runOps (liftH G) t ops).state = (chainSeg C G [] t.state (opsToItsAt (L := L) t.key t.counter ops hb)).2 ∧
      sqCount C ((jOpsOC t ops).runLog G).2 ≤
        (ops.filter fun o => match o with | .squeeze => true | _ => false).length
  | [], t, _ => by
    refine ⟨?_, rfl, ?_⟩
    · rw [ZK60.J.Run.jOpsOC.eq_1]; rfl
    · rw [ZK60.J.Run.jOpsOC.eq_1]; rfl
  | .absorb l x :: ops, t, hb => by
    have h0 := hb (.absorb l x) List.mem_cons_self
    have ht : ∀ o ∈ ops, match o with
        | .absorb l' x' => l'.length < 2 ^ 64 ∧ x'.length < 2 ^ 64 ∧ 48 + l'.length + x'.length ≤ L
        | .squeeze => 48 ≤ L := fun o ho => hb o (List.mem_cons_of_mem _ ho)
    have hlen : (absorbMsg t.state l x).length ≤ L := by
      have hm : (absorbMsg t.state l x).length = 48 + l.length + x.length := by
        simp [absorbMsg, le64_length]; omega
      omega
    let it0 : ItF R_J Ks_J L := ⟨⟨.std t.key (.absorb l x), ⟨⟨h0.1, h0.2.1⟩,
      by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    have hq_eq : (t.key, ⟨absorbMsg t.state l x, hlen⟩) = C.link t.state it0 :=
      Prod.ext (hC_link t.state it0).1.symm (Subtype.ext (hC_link t.state it0).2.symm)
    have hg_eq : liftH G { key := t.key, msg := absorbMsg t.state l x } = G (C.link t.state it0) := by
      unfold liftH; rw [dif_pos hlen]; congr 1
    have ih := jOpsOC_chainSeg C G hC_link ops { state := G (C.link t.state it0), counter := t.counter, key := t.key } ht
    have hstepOC : jOpsOC (L := L) t (.absorb l x :: ops) =
        OC.ask (t.key, ⟨absorbMsg t.state l x, hlen⟩) (fun d =>
          jOpsOC { state := d, counter := t.counter, key := t.key } ops) := by
      rw [ZK60.J.Run.jOpsOC.eq_2, dif_pos hlen]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstepOC, hq_eq, opsToItsAt]
      change _ :: _ = _ :: _
      exact congrArg ((C.link t.state it0, G (C.link t.state it0)) :: ·) ih.1
    · simp only [runOps, Tr.absorb, hg_eq]
      rw [opsToItsAt, chainSeg_cons_fst]
      exact ih.2.1
    · rw [hstepOC, hq_eq]
      change sqCount C ((C.link t.state it0, G (C.link t.state it0)) :: ((jOpsOC _ ops).runLog G).2) ≤ _
      rw [sqCount_cons_false C _ _ (isSqQ_link_abs C _ _ _ _ _ _)]
      exact le_trans ih.2.2 (by simp)
  | .squeeze :: ops, t, hb => by
    have h0 : 48 ≤ L := hb .squeeze List.mem_cons_self
    have ht : ∀ o ∈ ops, match o with
        | .absorb l' x' => l'.length < 2 ^ 64 ∧ x'.length < 2 ^ 64 ∧ 48 + l'.length + x'.length ≤ L
        | .squeeze => 48 ≤ L := fun o ho => hb o (List.mem_cons_of_mem _ ho)
    have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
      have hm : (squeezeMsg t.state t.counter).length = 47 := by
        simp [squeezeMsg, squeezeTag, le64_length]
      omega
    let it0 : ItF R_J Ks_J L := ⟨⟨.std t.key (.squeeze t.counter),
      ⟨trivial, by simp only [TItem.len]; omega, by simp [rekeyShaped]⟩⟩, trivial⟩
    have hq_eq : (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) = C.link t.state it0 :=
      Prod.ext (hC_link t.state it0).1.symm (Subtype.ext (hC_link t.state it0).2.symm)
    have hg_eq : liftH G { key := t.key, msg := squeezeMsg t.state t.counter } = G (C.link t.state it0) := by
      unfold liftH; rw [dif_pos hlen]; congr 1
    have ih := jOpsOC_chainSeg C G hC_link ops
      { state := G (C.link t.state it0), counter := t.counter + 1, key := t.key } ht
    have hstepOC : jOpsOC (L := L) t (.squeeze :: ops) =
        OC.ask (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) (fun d =>
          jOpsOC { state := d, counter := t.counter + 1, key := t.key } ops) := by
      rw [ZK60.J.Run.jOpsOC.eq_3, dif_pos hlen]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstepOC, hq_eq, opsToItsAt]
      change _ :: _ = _ :: _
      exact congrArg ((C.link t.state it0, G (C.link t.state it0)) :: ·) ih.1
    · simp only [runOps, Tr.squeeze, hg_eq]
      rw [opsToItsAt, chainSeg_cons_fst]
      exact ih.2.1
    · rw [hstepOC, hq_eq]
      change sqCount C ((C.link t.state it0, G (C.link t.state it0)) :: ((jOpsOC _ ops).runLog G).2) ≤ _
      refine le_trans (sqCount_cons_le C _ _) ?_
      simpa using Nat.add_le_add_right ih.2.2 1

theorem jcNewOC_jointOpening_log {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (i0 : ι) (kJoint : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hC_start : C.start i0 = ((some kJoint : Option Dig), ⟨startMsg (ascii jointOpening), hLJ⟩)) :
    ((jcNewOC (L := L) (ascii jointOpening) (some kJoint)).runLog G).2 =
      [(C.start i0, G (C.start i0))] ∧
    (jcNewOC (L := L) (ascii jointOpening) (some kJoint)).run G =
      { state := G (C.start i0), counter := 0, key := some kJoint } ∧
    sqCount C ((jcNewOC (L := L) (ascii jointOpening) (some kJoint)).runLog G).2 = 0 := by
  have h1 : jcNewOC (L := L) (ascii jointOpening) (some kJoint) =
      OC.ask (some kJoint, ⟨startMsg (ascii jointOpening), hLJ⟩) fun d =>
        OC.ret { state := d, counter := 0, key := some kJoint } := by
    unfold jcNewOC; simp [dif_pos hLJ]
  have hns : isSqQ C (C.start i0) = false := by
    simp [isSqQ, C.ldec_start]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, OC.runLog]; dsimp only; rw [← hC_start]; rfl
  · rw [h1, OC.run, ← hC_start]; rfl
  · rw [h1, OC.runLog, ← hC_start, sqCount_cons_false C _ _ hns]; rfl

theorem jcAbOC_chainSeg {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (t : Tr) (l x : List UInt8)
    (hb : l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L) :
    ((jcAbOC (L := L) t l x).runLog G).2 =
      chainLogSeg C G t.state [⟨⟨.std t.key (.absorb l x), ⟨⟨hb.1, hb.2.1⟩,
        by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩] ∧
    (jcAbOC (L := L) t l x).run G = Tr.absorb (liftH G) t l x ∧
    sqCount C ((jcAbOC (L := L) t l x).runLog G).2 = 0 := by
  have h := jOpsOC_chainSeg C G hC_link [.absorb l x] t (fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; exact hb)
  refine ⟨h.1, ?_, Nat.eq_zero_of_le_zero h.2.2⟩
  unfold jcAbOC; rw [jOpsOC_run]; rfl

theorem jcDrawFieldOC_chainSeg {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) (t : Tr) (z : Bool) :
    ((jcDrawFieldOC (L := L) t z).runLog G).2 =
      chainLogSeg C G t.state [squeezeIt hL48 t.key t.counter] ∧
    sqCount C ((jcDrawFieldOC (L := L) t z).runLog G).2 ≤ 1 := by
  have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
    have hm : (squeezeMsg t.state t.counter).length = 47 := by
      simp [squeezeMsg, squeezeTag, le64_length]
    omega
  have hsq : jcSqOC (L := L) t =
      OC.ask (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) fun d =>
        OC.ret (d, { state := d, counter := t.counter + 1, key := t.key }) := by
    unfold jcSqOC; simp [dif_pos hlen]
  have hq : (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) =
      C.link t.state (squeezeIt hL48 t.key t.counter) :=
    Prod.ext (hC_link t.state (squeezeIt hL48 t.key t.counter)).1.symm
      (Subtype.ext (hC_link t.state (squeezeIt hL48 t.key t.counter)).2.symm)
  unfold jcDrawFieldOC
  rw [OC.runLog_bind, hsq, OC.runLog, hq]
  simp only [OC.runLog, List.append_nil]
  exact ⟨rfl, sqCount_cons_le C _ []⟩

def sqRangeIts {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (n : ℕ) : List (ItF R_J Ks_J L) :=
  (List.range n).map fun j => squeezeIt hL48 k (c0 + UInt64.ofNat j)

private theorem u64_add_zero (x : UInt64) : x + 0 = x := by
  apply UInt64.ext; simp

private theorem u64_add_ofNat_succ (x : UInt64) (n : ℕ) :
    x + 1 + UInt64.ofNat n = x + UInt64.ofNat (n + 1) := by
  apply UInt64.ext
  simp only [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
    show ∀ k, (UInt64.ofNat k).toNat = k % 2 ^ 64 from fun _ => rfl,
    Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem sqRangeIts_succ {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (n : ℕ) :
    sqRangeIts hL48 k c0 (n + 1) =
      squeezeIt hL48 k c0 :: sqRangeIts hL48 k (c0 + 1) n := by
  unfold sqRangeIts
  rw [List.range_succ_eq_map, List.map_cons]
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_zero, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  apply congrArg (squeezeIt hL48 k)
  exact (u64_add_ofNat_succ c0 j).symm

theorem sqCount_jcDrawFieldsOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) :
    ∀ (n : ℕ) (t : Tr) (z : Bool),
      sqCount C ((jcDrawFieldsOC (L := L) t n z).runLog G).2 ≤ n ∧
      (∀ ws t', (jcDrawFieldsOC (L := L) t n z).run G = some (ws, t') →
        ((jcDrawFieldsOC (L := L) t n z).runLog G).2 =
          chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter n) ∧
        t' = { state := (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter n)).2,
               counter := t.counter + UInt64.ofNat n, key := t.key })
  | 0, t, z => by
    have h0 : jcDrawFieldsOC (L := L) t 0 z = OC.ret (some ([], t)) :=
      JRunSoundClosure.TermPrim.jcDrawFieldsOC.eq_1 t z
    refine ⟨by rw [h0]; rfl, ?_⟩
    intro ws t' hrun
    rw [h0] at hrun
    injection hrun with hp
    injection hp with _ ht'
    subst ht'
    refine ⟨by rw [h0]; rfl, ?_⟩
    dsimp only [sqRangeIts, chainSeg]
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_zero]
    rfl
  | n + 1, t, z => by
    have hstep : jcDrawFieldsOC (L := L) t (n + 1) z =
        (jcDrawFieldOC t z).bind fun o =>
          match o with
          | some (w, t1) => (jcDrawFieldsOC t1 n z).bind fun r => OC.ret (Option.map (fun x => (w :: x.1, x.2)) r)
          | none => OC.ret none :=
      JRunSoundClosure.TermPrim.jcDrawFieldsOC.eq_2 t z n
    have hf := jcDrawFieldOC_chainSeg C G hC_link hL48 t z
    cases h1 : (jcDrawFieldOC (L := L) t z).run G with
    | none =>
      refine ⟨?_, ?_⟩
      · rw [hstep, OC.runLog_bind, h1, sqCount_append]
        simp only [OC.runLog, sqCount_nil, add_zero]
        exact Nat.le_trans hf.2 (by omega)
      · intro ws t' hrun
        rw [hstep, OC.run_bind, h1] at hrun
        cases hrun
    | some p =>
      rcases p with ⟨w, t1⟩
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have hm : (squeezeMsg t.state t.counter).length = 47 := by
          simp [squeezeMsg, squeezeTag, le64_length]
        omega
      have ht1_eq : t1 = { state := G (C.link t.state (squeezeIt hL48 t.key t.counter)),
                           counter := t.counter + 1, key := t.key } := by
        have hrun1 : (jcDrawFieldOC (L := L) t z).run G =
            if (!z && (challengeFp2Of (G (C.link t.state (squeezeIt hL48 t.key t.counter)))).isZero) = true then none
            else some (challengeFp2Of (G (C.link t.state (squeezeIt hL48 t.key t.counter))),
              { state := G (C.link t.state (squeezeIt hL48 t.key t.counter)),
                counter := t.counter + 1, key := t.key }) := by
          unfold jcDrawFieldOC jcSqOC
          simp only [OC.run_bind, dif_pos hlen, OC.run]
          have hq : (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩) =
              C.link t.state (squeezeIt hL48 t.key t.counter) :=
            Prod.ext (hC_link t.state (squeezeIt hL48 t.key t.counter)).1.symm
              (Subtype.ext (hC_link t.state (squeezeIt hL48 t.key t.counter)).2.symm)
          rw [hq]; rfl
        rw [hrun1] at h1
        split_ifs at h1
        injection h1 with h1'
        exact (Prod.mk.inj h1').2.symm
      have ih := sqCount_jcDrawFieldsOC C G hC_link hL48 n t1 z
      refine ⟨?_, ?_⟩
      · rw [hstep, OC.runLog_bind, h1, sqCount_append]
        dsimp only
        rw [OC.runLog_bind, sqCount_append]
        simp only [OC.runLog, sqCount_nil, add_zero]
        exact Nat.le_trans (Nat.add_le_add hf.2 ih.1) (by omega)
      · intro ws t' hrun
        rw [hstep, OC.run_bind, h1] at hrun
        dsimp only at hrun
        rw [OC.run_bind] at hrun
        cases h2 : (jcDrawFieldsOC t1 n z).run G with
        | none => rw [h2] at hrun; simp [OC.run] at hrun
        | some p2 =>
          rcases p2 with ⟨ws2, t2⟩
          rw [h2] at hrun; simp only [OC.run, Option.map_some, Option.some.injEq] at hrun
          injection hrun with _ ht'
          subst ht'
          obtain ⟨hlog2, ht2⟩ := ih.2 ws2 t2 h2
          rw [hstep, OC.runLog_bind, h1]
          dsimp only
          rw [OC.runLog_bind]; simp only [OC.runLog, List.append_nil]
          rw [hf.1, hlog2, ht1_eq]
          simp only
          rw [sqRangeIts_succ, chainLogSeg, chainSeg_cons_fst]
          refine ⟨rfl, ?_⟩
          rw [ht2, ht1_eq]
          simp only [chainSeg_cons_fst]
          congr 1
          exact u64_add_ofNat_succ t.counter n

theorem sqCount_jcFoldRoundsOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL101 : 101 ≤ L) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
      sqCount C ((jcFoldRoundsOC (L := L) ms pt tgt t c).runLog G).2 ≤ ms.length
  | [], pt, tgt, t, c => by
    rw [JRunSoundClosure.TermPrim.jcFoldRoundsOC.eq_1]; rfl
  | m :: ms, pt, tgt, t, c => by
    have hadv : sqCount C ((JRunSoundClosure.TermPrim.jcAdvanceOC (L := L) m tgt t).runLog G).2 ≤ 1 := by
      unfold JRunSoundClosure.TermPrim.jcAdvanceOC
      split_ifs
      · rw [OC.runLog_bind, sqCount_append, OC.runLog_bind, sqCount_append]
        have hfp2_len : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
            Fp2.toBytes, Fp.toBytes, le64_length]
        have hab := jcAbOC_chainSeg C G hC_link t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)
          ⟨by decide +kernel, by rw [hfp2_len]; decide +kernel, by
            have : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
            omega⟩
        rw [hab.2.2, zero_add]
        let t_ab := (jcAbOC (L := L) t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).run G
        have hlen : (squeezeMsg t_ab.state t_ab.counter).length ≤ L := by
          have : (squeezeMsg t_ab.state t_ab.counter).length = 47 := by
            simp [squeezeMsg, squeezeTag, le64_length]
          omega
        have hsq : sqCount C ((jcSqOC (L := L) t_ab).runLog G).2 ≤ 1 := by
          unfold jcSqOC; simp only [dif_pos hlen, OC.runLog]; exact sqCount_cons_le C _ []
        simp only [OC.runLog, List.append_nil, sqCount_nil, add_zero]
        exact hsq
      · simp [OC.runLog, sqCount]
    rw [JRunSoundClosure.TermPrim.jcFoldRoundsOC.eq_2, OC.runLog_bind, sqCount_append]
    cases h1 : (JRunSoundClosure.TermPrim.jcAdvanceOC (L := L) m tgt t).run G with
    | none => simp only [OC.runLog, sqCount_nil, add_zero]; exact Nat.le_trans hadv (by simp)
    | some p =>
      rcases p with ⟨x, tgt', t'⟩
      exact Nat.le_trans (Nat.add_le_add hadv (sqCount_jcFoldRoundsOC C G hC_link hL101 ms (pt ++ [x]) tgt' t' (shrink c x))) (by simp; omega)

theorem sqCount_jcIdxLoopOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hL48 : 48 ≤ L) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
      sqCount C ((JRunSoundClosure.TermPrim.jcIdxLoopOC (L := L) bound fuel t rem acc).runLog G).2 ≤ fuel
  | 0, t, rem, acc => by
    rw [JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_1]; rfl
  | fuel + 1, t, rem, acc => by
    rw [JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_2]
    split_ifs with hrem0 hrem4
    · simp [OC.runLog, sqCount]
    · rw [OC.runLog_bind, sqCount_append]
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have : (squeezeMsg t.state t.counter).length = 47 := by
          simp [squeezeMsg, squeezeTag, le64_length]
        omega
      have hsq : sqCount C ((jcSqOC (L := L) t).runLog G).2 ≤ 1 := by
        unfold jcSqOC; simp only [dif_pos hlen, OC.runLog]; exact sqCount_cons_le C _ []
      simp only [OC.runLog, sqCount_nil, add_zero]
      exact Nat.le_trans hsq (Nat.le_add_left _ _)
    · rw [OC.runLog_bind, sqCount_append]
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have : (squeezeMsg t.state t.counter).length = 47 := by
          simp [squeezeMsg, squeezeTag, le64_length]
        omega
      have hsq : sqCount C ((jcSqOC (L := L) t).runLog G).2 ≤ 1 := by
        unfold jcSqOC; simp only [dif_pos hlen, OC.runLog]; exact sqCount_cons_le C _ []
      exact Nat.le_trans (Nat.add_le_add hsq (sqCount_jcIdxLoopOC C G hL48 bound fuel _ (rem - 4) _)) (by omega)

theorem sqCount_jcIdxLoopOC_rem {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hL48 : 48 ≤ L) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
      sqCount C ((JRunSoundClosure.TermPrim.jcIdxLoopOC (L := L) bound fuel t rem acc).runLog G).2 ≤ (rem + 3) / 4
  | 0, t, rem, acc => by
    rw [JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_1]; simp [OC.runLog, sqCount]
  | fuel + 1, t, rem, acc => by
    rw [JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_2]
    split_ifs with hrem0 hrem4
    · simp [OC.runLog, sqCount]
    · rw [OC.runLog_bind, sqCount_append]
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have : (squeezeMsg t.state t.counter).length = 47 := by
          simp [squeezeMsg, squeezeTag, le64_length]
        omega
      have hsq : sqCount C ((jcSqOC (L := L) t).runLog G).2 ≤ 1 := by
        unfold jcSqOC; simp only [dif_pos hlen, OC.runLog]; exact sqCount_cons_le C _ []
      simp only [OC.runLog, sqCount_nil, add_zero]
      exact Nat.le_trans hsq (by omega)
    · rw [OC.runLog_bind, sqCount_append]
      have hlen : (squeezeMsg t.state t.counter).length ≤ L := by
        have : (squeezeMsg t.state t.counter).length = 47 := by
          simp [squeezeMsg, squeezeTag, le64_length]
        omega
      have hsq : sqCount C ((jcSqOC (L := L) t).runLog G).2 ≤ 1 := by
        unfold jcSqOC; simp only [dif_pos hlen, OC.runLog]; exact sqCount_cons_le C _ []
      have ih := sqCount_jcIdxLoopOC_rem C G hL48 bound fuel ((jcSqOC (L := L) t).run G).2 (rem - 4)
        (acc ++ (chunks8 ((jcSqOC (L := L) t).run G).1).map fun c => leNat c &&& (bound - 1))
      exact Nat.le_trans (Nat.add_le_add hsq ih) (by omega)

theorem isSqQ_of_msg_len_ne {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (q : QB L) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q) (hle : q.2.1.length ≠ 47) :
    isSqQ C q = false := by
  unfold isSqQ
  rw [hC]
  unfold ldecF
  simp only [nestDec]
  cases hd : decodeLink q.2.1 with
  | none => simp
  | some p =>
    rcases p with ⟨d, it⟩
    cases hti : it.1 with
    | absorb l x =>
      rcases it with ⟨ti, hok⟩
      simp only at hti
      subst hti
      unfold nestPick
      by_cases h1 : R_J l = true ∧ x.length = 32
      · by_cases h2 : 80 + l.length ≤ L <;> by_cases hk : Ks_J q.1 <;> simp [h1, h2, hk, NIt.nkey]
      · by_cases h2 : (TItem.absorb l x).len ≤ L <;> by_cases hk : Ks_J q.1 <;> simp [h1, h2, hk, NIt.nkey]
    | squeeze c =>
      exfalso
      unfold decodeLink at hd
      cases hdg : digOf? (List.take 32 q.2.1) with
      | none => rw [hdg] at hd; cases hd
      | some d0 =>
        rw [hdg] at hd
        dsimp only at hd
        split_ifs at hd with hsq
        · have h32 : (List.take 32 q.2.1).length = 32 := by
            unfold digOf? at hdg
            split_ifs at hdg with hl32
            exact hl32
          have hdr : (List.drop 32 q.2.1).length = 15 := hsq.1
          have : q.2.1.length = 47 := by
            have := List.take_append_drop 32 q.2.1
            have hl := congrArg List.length this
            rw [List.length_append, h32, hdr] at hl
            omega
          exact hle this
        · injection hd with hp
          have h3 : it.1 = TItem.absorb _ _ := congrArg (fun x => x.2.1) hp.symm
          rw [hti] at h3
          cases h3

theorem sqCount_jcFoldPathOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q) (tag : MTag) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ),
      sqCount C ((JRunSoundClosure.TermPrim.jcFoldPathOC (L := L) tag cur idx path).runLog G).2 = 0
  | [], cur, idx => by
    rw [JRunSoundClosure.TermPrim.jcFoldPathOC.eq_1]; rfl
  | sib :: rest, cur, idx => by
    rw [JRunSoundClosure.TermPrim.jcFoldPathOC.eq_2, OC.runLog_bind, sqCount_append]
    by_cases hif : idx &&& 1 = 0
    · simp only [hif, ↓reduceIte]
      have hhoc : sqCount C ((jcHOC (L := L) ⟨tag.node, cur.toList ++ sib.toList⟩).runLog G).2 = 0 := by
        unfold jcHOC
        by_cases hl : (cur.toList ++ sib.toList).length ≤ L
        · rw [dif_pos hl, OC.runLog, sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC (by simp))]
          rfl
        · rw [dif_neg hl]; rfl
      rw [hhoc, zero_add]
      exact sqCount_jcFoldPathOC C G hC tag rest _ (idx >>> 1)
    · simp only [hif, ↓reduceIte]
      have hhoc : sqCount C ((jcHOC (L := L) ⟨tag.node, sib.toList ++ cur.toList⟩).runLog G).2 = 0 := by
        unfold jcHOC
        by_cases hl : (sib.toList ++ cur.toList).length ≤ L
        · rw [dif_pos hl, OC.runLog, sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC (by simp))]
          rfl
        · rw [dif_neg hl]; rfl
      rw [hhoc, zero_add]
      exact sqCount_jcFoldPathOC C G hC tag rest _ (idx >>> 1)

theorem colBytes_length (xs : List Fp) : (colBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Fp.toBytes x ++ colBytes xs).length = 8 * (xs.length + 1)
    rw [List.length_append, Fp.toBytes, le64_length, ih]
    omega

theorem sqCount_jcAuthOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (tags : Role → MTag) (root : Dig) (pos : ℕ) (c : Col) :
    sqCount C ((jcAuthOC (L := L) tags sJ root pos c).runLog G).2 = 0 := by
  unfold jcAuthOC
  split_ifs with h1 h2
  · rw [OC.runLog_bind, sqCount_append, OC.runLog_bind, sqCount_append, OC.runLog_bind, sqCount_append]
    have hcol : sqCount C ((jcHOC (L := L) ⟨(tags sJ.role).col, colBytes c.words⟩).runLog G).2 = 0 := by
      unfold jcHOC
      split_ifs with hl
      · rw [OC.runLog, sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC (by
          simp [colBytes_length]; omega))]
        rfl
      · rfl
    have hleaf : ∀ cd : Dig, sqCount C ((jcHOC (L := L) ⟨(tags sJ.role).leaf, cd.toList ++ c.salt.toList⟩).runLog G).2 = 0 := by
      intro cd
      unfold jcHOC
      split_ifs with hl
      · rw [OC.runLog, sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC (by simp))]
        rfl
      · rfl
    have hfp := fun lf : Dig => sqCount_jcFoldPathOC C G hC (tags sJ.role) c.path lf pos
    simp only [hcol, hleaf, hfp, OC.runLog, sqCount_nil, add_zero]
  · rfl
  · rfl

theorem sqCount_jcSrcColsOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened),
      sqCount C ((jcSrcColsOC (L := L) tags root point xs).runLog G).2 = 0
  | [] => rfl
  | x :: xs => by
    rw [jcSrcColsOC, OC.runLog_bind, sqCount_append, sqCount_jcAuthOC C G hC tags root x.1 x.2.col, zero_add]
    cases jcSrcColStep point x ((jcAuthOC tags sJ root x.1 x.2.col).run G) with
    | none => rfl
    | some y =>
      rw [OC.runLog_bind, sqCount_append, sqCount_jcSrcColsOC C G hC tags root point xs]
      simp [OC.runLog, sqCount]

theorem sqCount_jcDrawsOC {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL80 : 80 ≤ L) (t : Tr) (label : List UInt8) (hl : label.length < 2 ^ 64 ∧ 48 + label.length + 27 ≤ L)
    (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    sqCount C ((jcDrawsOC (L := L) t label target gens z).runLog G).2 ≤ 1 + 2 * gens.length := by
  have hfold : ∀ (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (gs : List (ℕ × Fp2 × Fp2)),
      sqCount C ((JRunSoundClosure.TermRung.jcDrawFoldOC (L := L) z acc gs).runLog G).2 ≤ 2 * gs.length := by
    intro acc gs
    induction gs generalizing acc with
    | nil =>
      change sqCount C ((OC.ret acc).runLog G).2 ≤ 0; simp [OC.runLog, sqCount]
    | cons g gs ih =>
      have hst : JRunSoundClosure.TermRung.jcDrawFoldOC (L := L) z acc (g :: gs) =
          (JRunSoundClosure.TermRung.jcDrawStepOC z acc g).bind fun acc' =>
            JRunSoundClosure.TermRung.jcDrawFoldOC z acc' gs := rfl
      have hs1 : sqCount C ((JRunSoundClosure.TermRung.jcDrawStepOC (L := L) z acc g).runLog G).2 ≤ 2 := by
        cases acc with
        | none => change sqCount C ((OC.ret none).runLog G).2 ≤ 2; simp [OC.runLog, sqCount]
        | some s =>
          rcases s with ⟨tg, ps, t0⟩
          unfold JRunSoundClosure.TermRung.jcDrawStepOC
          rw [OC.runLog_bind, sqCount_append]
          have h1 := (jcDrawFieldOC_chainSeg C G hC_link (by omega : 48 ≤ L) t0 z).2
          cases hrun1 : (jcDrawFieldOC (L := L) t0 z).run G with
          | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
          | some p1 =>
            rw [OC.runLog_bind, sqCount_append]
            have h2 := (jcDrawFieldOC_chainSeg C G hC_link (by omega : 48 ≤ L) p1.2 z).2
            cases hrun2 : (jcDrawFieldOC (L := L) p1.2 z).run G with
            | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
            | some p2 => simp only [OC.runLog, List.append_nil, sqCount_nil, add_zero]; omega
      rw [hst, OC.runLog_bind, sqCount_append]
      exact Nat.le_trans (Nat.add_le_add hs1 (ih _)) (by simp; omega)
  unfold jcDrawsOC
  rw [OC.runLog_bind, sqCount_append]
  have hab := jcAbOC_chainSeg C G hC_link t label (ascii "scalar,ordered-source-and-u")
    ⟨hl.1, by decide +kernel, by
      have : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
      omega⟩
  rw [hab.2.2, zero_add]
  rw [OC.runLog_bind, sqCount_append]
  have h1 := (jcDrawFieldOC_chainSeg C G hC_link (by omega : 48 ≤ L) ((jcAbOC t label (ascii "scalar,ordered-source-and-u")).run G) z).2
  cases h1r : (jcDrawFieldOC (L := L) ((jcAbOC t label (ascii "scalar,ordered-source-and-u")).run G) z).run G with
  | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
  | some p =>
    rw [OC.runLog_bind, sqCount_append]
    have h2 := hfold (some (target.mul p.1, [], p.2)) gens
    simp only [OC.runLog, sqCount_nil, add_zero]
    omega

/-- Equivalence `Dig ≃ Sound.Dg` induced by `halves`. -/
noncomputable def halvesEquiv : Dig ≃ Sound.Dg :=
  Equiv.ofBijective halves
    ⟨halves_injective, ((Fintype.bijective_iff_injective_and_card halves).mpr
      ⟨halves_injective, card_dig⟩).2⟩

theorem halvesEquiv_apply (d : Dig) : halvesEquiv d = halves d := rfl

theorem uniform_toOuterMeasure_congr {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) (S : Set β) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | e a ∈ S} =
      (PMF.uniformOfFintype β).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have hcard : (Fintype.card α : ENNReal) = Fintype.card β := congrArg Nat.cast (Fintype.card_congr e)
  have hfun : (fun a : α => ({x : α | e x ∈ S}).indicator (⇑(PMF.uniformOfFintype α)) a) =
      fun a : α => S.indicator (⇑(PMF.uniformOfFintype β)) (e a) := by
    ext a
    by_cases hx : e a ∈ S
    · simp [Set.indicator_of_mem, hx, PMF.uniformOfFintype_apply, hcard]
    · simp [Set.indicator_of_notMem, hx]
  rw [hfun]
  exact e.tsum_eq (S.indicator (⇑(PMF.uniformOfFintype β)))

/-- Trace back only the bind-site absorbs starting from a squeeze query `y`. -/
def traceBindAbs {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) : Option (Dig × List SiteJ) := do
  let (d_sq0, it) ← C.ldec y
  match it.1.1 with
  | .std (some _) (.squeeze _) =>
    let r_abs ← traceBackUntil C P isBindRootIt 1136 d_sq0
    let ps ← absPairsOf r_abs.1
    decBindOps ps
  | _ => none

theorem traceBindAbs_witness :
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    let absIts := opsToIts (L := 512) key (bindSitesOps fxGoodSites zeroDig)
      (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
        rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl))
    let P := chainLogFrom C 0 absIts
    let y := C.link (digOfNat absIts.length) (squeezeIt (L := 512) (by decide) key 0)
    traceBindAbs C P y = some (zeroDig, fxGoodSites) := by
  intro key dom hdom hs hL C absIts P y
  let H : QB 512 → Dig := fun q =>
    match C.ldec q with
    | some (d, _) => digOfNat (leNat (d.toList.take 8) + 1)
    | none => zeroDig
  have hH : ∀ d it, H (C.link d it) = digOfNat (leNat (d.toList.take 8) + 1) := fun d it => by
    simp [H, C.ldec_link]
  have hlen_abs : absIts.length = 164 := by
    dsimp only [absIts]; rw [opsToIts_length]; exact fxGoodSites_bindSitesOps_len
  have hseg := chainSeg_digOfNat C H hH 0 absIts (by omega)
  have hnc : NoCollL P := chainLogFrom_noColl C 0 absIts (by omega)
  let tailOps := [.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat fxGoodSites.length))]
    ++ fxGoodSites.zipIdx.flatMap (fun x => siteAbsOps x.2 x.1)
  have htail_bd : ∀ o ∈ tailOps, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ 512
      | .squeeze => 48 ≤ 512 := fun o ho =>
    opsToIts_bindSitesOps_bounds fxGoodSites zeroDig
      (fun s hs => by rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl) o (List.mem_cons_of_mem _ ho)
  let tail := opsToIts (L := 512) key tailOps htail_bd
  have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧ zeroDig.toList.length < 2 ^ 64 ∧
      48 + (ascii "joint-classifier-final-source-root").length + zeroDig.toList.length ≤ 512 := by
    refine ⟨by decide +kernel, by simp, ?_⟩; simp [ascii]; decide +kernel
  let it0 : ItF R_J Ks_J 512 := ⟨⟨.std key (.absorb (ascii "joint-classifier-final-source-root") zeroDig.toList),
    ⟨⟨h0_bd.1, h0_bd.2.1⟩, by simp only [TItem.len]; omega, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  have hits_eq : absIts = it0 :: tail := by
    dsimp only [absIts]
    exact opsToIts_cons_abs key (ascii "joint-classifier-final-source-root") zeroDig.toList tailOps _ h0_bd htail_bd
  have h0 : isBindRootIt it0 = true := by simp [it0, isBindRootIt]
  have htail_f : ∀ it ∈ tail, isBindRootIt it = false := by
    have hnot : ∀ (ops : List Op) (hb),
        (∀ o ∈ ops, match o with | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root" | .squeeze => True) →
        ∀ it ∈ opsToIts (L := 512) key ops hb, isBindRootIt it = false := by
      intro ops hb hn it hit
      induction ops with
      | nil => cases hit
      | cons o ops ih =>
        cases o with
        | absorb l x =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · simpa [isBindRootIt] using hn _ List.mem_cons_self
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
        | squeeze =>
          rw [opsToIts, List.mem_cons] at hit
          rcases hit with rfl | hit
          · rfl
          · exact ih _ (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) hit
    refine hnot tailOps htail_bd fun o ho => ?_
    simp only [tailOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ho
    rcases ho with rfl | ⟨⟨s, idx⟩, hx, hs⟩
    · dsimp only; decide +kernel
    · have hget := List.mem_zipIdx_iff_getElem?.mp hx
      have hts : s.terms = [] := by
        by_cases hlt : idx < fxGoodSites.length
        · rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
          have hget' : s = fxGoodSites[idx] := hget.symm
          rw [hget']; simp [fxGoodSites, List.getElem_map]
        · rw [List.getElem?_eq_none_iff.mpr (by omega)] at hget; cases hget
      unfold siteAbsOps at hs; rw [hts] at hs
      simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> (dsimp only; decide +kernel)
  have hlen_tail : tail.length + 1 ≤ 1136 := by
    have := hlen_abs; rw [hits_eq, List.length_cons] at this; omega
  have htb_abs := traceBackUntil_chain C H hseg.2.2 hnc isBindRootIt (digOfNat 0) it0 h0 tail 1136
    hlen_tail htail_f (by simpa [hits_eq, digOfNat_zero] using hseg.2.1)
  have habs_src := absPairsOf_chainSeg_opsToIts C H key (bindSitesOps fxGoodSites zeroDig)
    (opsToIts_bindSitesOps_bounds fxGoodSites zeroDig (fun s hs => by
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩; rfl)) (bindSitesOps_all_absorb _ _) (digOfNat 0)
  have habs' : absPairsOf (chainSeg C H [] (digOfNat 0) (it0 :: tail)).1 =
      some (opsToPairs (bindSitesOps fxGoodSites zeroDig)) := by
    rw [← hits_eq]; exact habs_src
  have hd_abs : (chainSeg C H [] (digOfNat 0) (it0 :: tail)).2 = digOfNat absIts.length := by
    rw [← hits_eq]; simpa [digOfNat_zero] using hseg.1
  unfold traceBindAbs
  simp only [y, C.ldec_link]
  dsimp only [bind, Option.bind, Pure.pure, squeezeIt]
  rw [← hd_abs, htb_abs]
  dsimp only
  rw [habs']
  dsimp only
  exact decBindOps_witness

/-- Bad bind event for `WideHit`: `¬ FirstSrcGood` yet `firstRung.Good` holds on `54` squeeze challenges. -/
def BadBind {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (h64 : 64 ≤ L)
    (tags : Role → MTag) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) : Prop :=
  noCollB P = true ∧
    ¬ (y ∈ P.map Prod.fst) ∧
    ∃ root wc,
      traceBindAbs C P y = some (root, wc) ∧
      wc.length = 54 ∧
      ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
          (jointSrcV tags L h64 U (cutAt absAny root (proverLog Adv P)) root) ∧
      b.length = 54 ∧
      (firstRung (encJ U) eJ sJ.rowVars (padC (jointSiteC U wc) 54)
          (fun q : Fin 54 => (challengeFp2Of (b.getD q.1 zeroDig)).toK U)
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good
        (jointSrcV tags L h64 U (cutAt absAny root (proverLog Adv P)) root)
        (firstTarget (jointSiteV U wc) (fun q : Fin 54 => (challengeFp2Of (b.getD q.1 zeroDig)).toK U))

/-- Per-query error rate `εBind` matching `bind_rbrWide_code`. -/
noncomputable def εBind (K : Type) [Fintype K] : ENNReal :=
  1 / (Fintype.card K : ENNReal) * fp2Bias gP ^ (2 * 54)

section
open Classical in
/-- Per-step `gpos` density `fBind` for `BadBind`. -/
noncomputable def fBind {K : Type} [Field K] [Fintype K] [Algebra GF K] (U : K) {L : ℕ} (h64 : 64 ≤ L)
    (tags : Role → MTag) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) : ENNReal :=
  if (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
    ∃ root wc, traceBindAbs C P y = some (root, wc) ∧ wc.length = 54 ∧
      ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
        (jointSrcV tags L h64 U (cutAt absAny root (proverLog Adv P)) root))
  then εBind K else 0
end

theorem badBind_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) :
    (PMF.uniformOfFintype (Fin (C.wdF (S_bind hL48) y) → Dig)).toOuterMeasure
        {b | BadBind U h64 tags C Adv P y (List.ofFn b)} ≤
      fBind U h64 tags C Adv P y := by
  classical
  by_cases hpre : (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
      ∃ root wc, traceBindAbs C P y = some (root, wc) ∧ wc.length = 54 ∧
        ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U wc) 54) (jointSiteV U wc)
          (jointSrcV tags L h64 U (cutAt absAny root (proverLog Adv P)) root))
  · simp only [fBind, hpre, true_and, ↓reduceIte]
    rcases hpre with ⟨_, _, root, wc, htb, hwc, hnsf⟩
    have hy_sq : C.wdF (S_bind hL48) y = 54 := by
      unfold traceBindAbs at htb
      cases hld : C.ldec y with
      | none => rw [hld] at htb; cases htb
      | some p =>
        rw [hld] at htb
        rcases p with ⟨d_sq, it⟩
        simp only [bind, Option.bind] at htb
        cases hti : it.1.1 with
        | rekey _ _ _ => simp [hti] at htb
        | std k0 ti =>
          simp only [hti] at htb
          cases ti with
          | absorb _ _ => simp at htb
          | squeeze c0 =>
            cases k0 with
            | none => cases htb
            | some _ => simp [ChainEncF.wdF, S_bind, hld, hti]
    let eW : (Fin (C.wdF (S_bind hL48) y) → Dig) ≃ (Fin 54 → Sound.Dg) :=
      (Equiv.piCongrLeft' (fun _ => Dig) (finCongr hy_sq)).trans
        (Equiv.piCongrRight fun _ => halvesEquiv)
    haveI : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let V_mat := jointSrcV tags L h64 U (cutAt absAny root (proverLog Adv P)) root
    let dat : Unit → BindData K (Fin (2 ^ sJ.codeLog)) (Fin (sJ.width + sJ.pads)) (Fin 54) sJ.rowVars :=
      fun _ => ⟨padC (jointSiteC U wc) 54, jointSiteV U wc, V_mat⟩
    have hrbr := bind_rbrWide_code (M := Unit) gP eF (encJ U) eJ (jfUw sJ.width sJ.pads sJ.maskWords)
      (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) dat (Equiv.refl (Fin 54))
    have hround := hrbr.round () [] () (by decide) hnsf
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (le_trans (le_of_eq (uniform_toOuterMeasure_congr eW {b' | bindSt (encJ U) eJ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) dat 54 (chalRows gP eF (Equiv.refl (Fin 54))) dg0 ()
        [((), List.ofFn b')]})) hround)
    intro b hb
    simp only [Set.mem_setOf_eq, BadBind] at hb
    rcases hb with ⟨_, _, root', wc', htb', _, _, _, hgood⟩
    rw [htb] at htb'
    injection htb' with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    change (firstRung (encJ U) eJ sJ.rowVars (padC (jointSiteC U wc) 54)
      (chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b))))
      (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
      (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good V_mat
      (firstTarget (jointSiteV U wc) (chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b)))))
    have hch : chalRows gP eF (Equiv.refl (Fin 54)) (vecOf dg0 54 (List.ofFn (eW b))) =
        fun q : Fin 54 => (challengeFp2Of ((List.ofFn b).getD q.1 zeroDig)).toK U := by
      ext q
      have hq_lt : q.1 < C.wdF (S_bind hL48) y := by omega
      simp only [chalRows, Equiv.refl_apply, vecOf, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, q.isLt, hq_lt, ↓reduceDIte, Option.getD_some,
        eW, Equiv.trans_apply, Equiv.piCongrRight_apply, challengeFp2Of_toK U hbij]
      rfl
    rw [hch]
    exact hgood
  · simp only [fBind, hpre, ↓reduceIte]
    have hempty : {b : Fin (C.wdF (S_bind hL48) y) → Dig | BadBind U h64 tags C Adv P y (List.ofFn b)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hpre ⟨hb.1, hb.2.1, hb.2.2.imp fun root hr => hr.imp fun wc hwc => ⟨hwc.1, hwc.2.1, hwc.2.2.1⟩⟩
    rw [hempty]
    simp

/-! #### `BadFirst` round-by-round soundness -/

/-- Round message type for `firstJoint` `RungRd`. -/
abbrev FirstMsg (K : Type) := K × (K × K) × (ℕ → K)

def gM_first {K : Type} (m : FirstMsg K) : K := m.1
def gR_first {K : Type} (m : FirstMsg K) : K × K := m.2.1
def gY_first {K : Type} (m : FirstMsg K) : ℕ → K := m.2.2

theorem traceBackStep_length {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) : ∀ (n : ℕ) (d : Dig) (its : List (ItF R_J Ks_J L × Dig)) (d' : Dig),
      traceBackStep C P n d = some (its, d') → its.length = n
  | 0, d, its, d', h => by
    simp only [traceBackStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, d, its, d', h => by
    rw [traceBackStep] at h
    cases hfp : findPre P d with
    | none => simp [hfp] at h
    | some y =>
      simp only [hfp] at h
      cases hld : C.ldec y with
      | none => simp [hld] at h
      | some p =>
        simp only [hld] at h
        cases htb : traceBackStep C P n p.1 with
        | none => simp [htb] at h
        | some r =>
          simp only [htb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_append, List.length_singleton, traceBackStep_length C P n p.1 r.1 r.2 htb]

theorem sqDigsOf_length {L : ℕ} {ι : Type} :
    ∀ (xs : List (ItF R_J Ks_J L × Dig)) (ds : List Dig), sqDigsOf xs = some ds → ds.length = xs.length
  | [], ds, h => by simp only [sqDigsOf, Option.some.injEq] at h; rw [← h]; rfl
  | (it, d) :: xs, ds, h => by
    rw [sqDigsOf] at h
    cases hi : it.1.1 with
    | rekey _ _ _ => simp [hi] at h
    | std _ ti =>
      cases ti with
      | absorb _ _ => simp [hi] at h
      | squeeze _ =>
        simp only [hi] at h
        cases hs : sqDigsOf xs with
        | none => rw [hs] at h; cases h
        | some ds' =>
          rw [hs] at h
          injection h with hds
          dsimp only at hds
          have ih := sqDigsOf_length (L := L) (ι := ι) xs ds' hs
          rw [← hds, List.length_cons, List.length_cons, ih]

theorem traceFoldPairsBack_lengths {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) :
    ∀ (n : ℕ) (d : Dig) (prs : List (Fp2 × Fp2)) (ds : List Dig) (d' : Dig),
      traceFoldPairsBack C P n d = some (prs, ds, d') → prs.length = n ∧ ds.length = n
  | 0, d, prs, ds, d', h => by
    simp only [traceFoldPairsBack, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1]; exact ⟨rfl, rfl⟩
  | n + 1, d, prs, ds, d', h => by
    rw [traceFoldPairsBack] at h
    dsimp only [Bind.bind, Option.bind, Pure.pure] at h
    cases hfp : findPre P d with
    | none => rw [hfp] at h; cases h
    | some ysq =>
      rw [hfp] at h; dsimp only at h
      cases hld : C.ldec ysq with
      | none => rw [hld] at h; cases h
      | some psq =>
        rw [hld] at h; dsimp only at h
        cases h1 : psq.2.1.1 with
        | rekey _ _ _ => rw [h1] at h; cases h
        | std _ tisq =>
          cases tisq with
          | absorb _ _ => rw [h1] at h; cases h
          | squeeze _ =>
            rw [h1] at h; dsimp only at h
            cases hfpa : findPre P psq.1 with
            | none => rw [hfpa] at h; cases h
            | some yabs =>
              rw [hfpa] at h; dsimp only at h
              cases hlda : C.ldec yabs with
              | none => rw [hlda] at h; cases h
              | some pabs =>
                rw [hlda] at h; dsimp only at h
                cases h2 : pabs.2.1.1 with
                | rekey _ _ _ => rw [h2] at h; cases h
                | std _ tiabs =>
                  cases tiabs with
                  | squeeze _ => rw [h2] at h; cases h
                  | absorb l b =>
                    rw [h2] at h; dsimp only at h
                    by_cases hl : l = ascii "b6b-source-fold-round"
                    · simp only [guard, hl, ↓reduceIte] at h
                      cases hdp : decFoldPair b with
                      | none => rw [hdp] at h; cases h
                      | some pr =>
                        rw [hdp] at h; dsimp only at h
                        cases hr : traceFoldPairsBack C P n pabs.1 with
                        | none => rw [hr] at h; cases h
                        | some r =>
                          rw [hr] at h; dsimp only at h
                          injection h with hp
                          obtain ⟨hp1, hp23⟩ := Prod.mk.inj hp
                          obtain ⟨hp2, _⟩ := Prod.mk.inj hp23
                          have ih := traceFoldPairsBack_lengths C P n pabs.1 r.1 r.2.1 r.2.2 hr
                          rw [← hp1, ← hp2, List.length_append, List.length_append, List.length_singleton,
                            List.length_singleton, ih.1, ih.2]
                          exact ⟨rfl, rfl⟩
                    · rw [guard, if_neg hl] at h; cases h

/-- Construct `(τ, m_cur)` for `firstJoint` `RungRd` from a `FirstSqData` at counter `c`. -/
noncomputable def firstTauM {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (h64 : 64 ≤ L)
    (tags : Role → MTag) (e2J : ℕ) {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (sd : FirstSqData) (c : UInt64) :
    List (FirstMsg K × List Sound.Dg) × FirstMsg K :=
  let maskSumFp2 : Fp2 := (decFp2Exact sd.maskSumBytes).getD Fp2.zero
  let w2Y : ℕ → K := ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
    (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw2A tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows))
    (proverLog Adv P) ((sd.w2Root.getD zeroDig).toList)
  let m0 : FirstMsg K := (maskSumFp2.toK U, (0, 0), fun _ => 0)
  let mFold (pr : Fp2 × Fp2) : FirstMsg K := (0, (pr.1.toK U, pr.2.toK U), fun _ => 0)
  let mCol : FirstMsg K := (0, (0, 0), w2Y)
  let mBat : FirstMsg K := (0, (0, 0), fun _ => 0)
  let epsEnt : FirstMsg K × List Sound.Dg := (m0, [halvesEquiv (sd.epsDig.getD zeroDig)])
  let foldEnts : List (FirstMsg K × List Sound.Dg) :=
    (sd.foldPairs.zip sd.foldDigs).map fun (pr, d) => (mFold pr, [halvesEquiv d])
  let colEnt : FirstMsg K × List Sound.Dg := (mCol, sd.chIdxDigs.map halvesEquiv)
  if c = 0 then ([], m0)
  else if 1 ≤ c.toNat ∧ c.toNat ≤ 5 then
    (epsEnt :: foldEnts, mFold (sd.curFoldPair.getD (Fp2.zero, Fp2.zero)))
  else if c = 6 then (epsEnt :: foldEnts, mCol)
  else (epsEnt :: foldEnts ++ [colEnt], mBat)

/-- Bad `firstJoint` round event for `WideHit`: at one of `firstJoint`'s squeeze stages (`c = 0`, `1..5`, `6`, `75`),
`rungSt` flips from false before the squeeze to true after it. -/
def BadFirst {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) (b : List Dig) : Prop :=
  noCollB P = true ∧
    ¬ (y ∈ P.map Prod.fst) ∧
    ∃ sd c,
      traceFirstFromSq kJ C P y = some sd ∧
      (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
      (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
      sd.ws.length = 54 ∧
      sd.wc.length = 54 ∧
      (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
      (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
      (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
      b.length = C.wdF (S_first hL48) y ∧
      letI : NeZero gP := neZero_gP
      let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
      let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
      let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
      let V_mat := jointSrcV tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let u_mat := jointSrcU tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
        fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
      let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
        fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
      let tm := firstTauM U h64 tags e2J Adv P sd c
      ¬ rungSt Rd G_rung dat () tm.1 ∧
        rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, b.map halvesEquiv)])

/-- Per-query error rate `εFirst` matching `rung_rbrWide_code`. -/
noncomputable def εFirst (K : Type) [Fintype K] : ENNReal :=
  rungErr K (Fin (2 ^ 20)) (2 ^ 20) 2 ZK60.J.sourceRung.radius 275
    (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1 (fp2Bias gP ^ (2 * (1 + 2 * 275)))

section
open Classical in
/-- Per-step `gpos` density `fFirst` for `BadFirst`. -/
noncomputable def fFirst {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) : ENNReal :=
  if (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
    ∃ sd c,
      traceFirstFromSq kJ C P y = some sd ∧
      (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
      (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
      sd.ws.length = 54 ∧ sd.wc.length = 54 ∧
      (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
      (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
      (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
      letI : NeZero gP := neZero_gP
      let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
      let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
      let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
      let V_mat := jointSrcV tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let u_mat := jointSrcU tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
      let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
        fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
      let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
        fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
      ¬ rungSt Rd G_rung dat () (firstTauM U h64 tags e2J Adv P sd c).1)
  then εFirst K else 0
end

theorem badFirst_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJ : Dig) (e2J : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    {γ : Type} (Adv : OC (QB L) Dig γ)
    (P : List (QB L × Dig)) (y : QB L) :
    (PMF.uniformOfFintype (Fin (C.wdF (S_first hL48) y) → Dig)).toOuterMeasure
        {b | BadFirst U hbij h64 hL48 tags kJ e2J C Adv P y (List.ofFn b)} ≤
      fFirst U hbij h64 tags kJ e2J C Adv P y := by
  classical
  by_cases hpre : (noCollB P = true ∧ ¬ (y ∈ P.map Prod.fst) ∧
      ∃ sd c,
        traceFirstFromSq kJ C P y = some sd ∧
        (C.ldec y).map (fun p => p.2.1.1) = some (.std (some kJ) (.squeeze c)) ∧
        (c = 0 ∨ (1 ≤ c.toNat ∧ c.toNat ≤ 5) ∨ c = 6 ∨ c = 75) ∧
        sd.ws.length = 54 ∧ sd.wc.length = 54 ∧
        (1 ≤ c.toNat ∧ c.toNat ≤ 5 → sd.foldPairs.length = c.toNat - 1 ∧ sd.foldDigs.length = c.toNat - 1) ∧
        (c = 6 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5) ∧
        (c = 75 → sd.foldPairs.length = 5 ∧ sd.foldDigs.length = 5 ∧ sd.chIdxDigs.length = 69) ∧
        letI : NeZero gP := neZero_gP
        let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
        let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
        let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
        let V_mat := jointSrcV tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
        let u_mat := jointSrcU tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
        let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
          fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
            (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
            (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
        let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
          fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
        ¬ rungSt Rd G_rung dat () (firstTauM U h64 tags e2J Adv P sd c).1)
  · simp only [fFirst, hpre, true_and, not_false_eq_true, ↓reduceIte]
    rcases hpre with ⟨_, _, sd, c, htf, hld, hcases, hws, hwc, hf15, hf6, hf75, hnot⟩
    letI : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
    let θ : Fin 54 → K := fun q => (challengeFp2Of (sd.ws.getD q.1 zeroDig)).toK U
    let V_mat := jointSrcV tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
    let u_mat := jointSrcU tags L h64 U (cutAt absAny sd.boundSource (proverLog Adv P)) sd.boundSource
    let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
      fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U sd.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
    let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
      fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U sd.wc) θ⟩
    let tm := firstTauM U h64 tags e2J Adv P sd c
    have hcf := firstCode_facts_joint U
    have hOk : ∀ x : Unit, (G_rung x).Ok dJ (2 ^ 20) := fun _ =>
      firstRung_ok (encJ U) eJ (k := 5) (padC (jointSiteC U sd.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) hcf.1 hcf.2.1 hcf.2.2.1 (hsJ_codeLog ▸ hcf.2.2.2)
    have hrbr := rung_rbrWide_code (M := FirstMsg K) gP eF (by decide : 20 ≤ 64) 5 275 69 (by decide)
      gM_first gR_first gY_first G_rung dat hOk (fun _ => rfl) (fun _ => le_rfl) (fun _ => rfl)
    have hlen_w : tm.1.length < 5 + 3 ∧ C.wdF (S_first hL48) y = Rd.w tm.1.length := by
      cases hld_y : C.ldec y with
      | none => rw [hld_y] at hld; cases hld
      | some py =>
        rw [hld_y] at hld
        simp only [Option.map_some, Option.some.injEq] at hld
        have hwd_y : C.wdF (S_first hL48) y =
            (if c = 6 then 69 else if c = 75 then 551 else 1) := by
          simp [ChainEncF.wdF, S_first, hld_y, hld]
        rcases hcases with rfl | ⟨hc1, hc5⟩ | rfl | rfl
        · have htm1 : tm.1 = [] := by simp [tm, firstTauM]
          rw [htm1, hwd_y]; simp [Rd, rungRdCode, RungRd.w]
        · have hne0 : c ≠ 0 := fun h => by subst h; simp at hc1
          have hl := hf15 ⟨hc1, hc5⟩
          have htm1 : tm.1.length = c.toNat := by
            simp [tm, firstTauM, hne0, hc1, hc5, List.length_zip, hl.1, hl.2]
          rw [htm1, hwd_y]
          have hne6 : c ≠ 6 := fun h => by subst h; simp at hc5
          have hne75 : c ≠ 75 := fun h => by subst h; simp at hc5
          simp only [hne6, ↓reduceIte, hne75]
          refine ⟨by omega, ?_⟩
          have h1 : 1 ≤ c.toNat := hc1
          have h5 : c.toNat ≤ 5 := hc5
          simp [Rd, rungRdCode, RungRd.w]
          omega
        · have hl := hf6 rfl
          have htm1 : tm.1.length = 6 := by
            simp [tm, firstTauM, List.length_zip, hl.1, hl.2]
          rw [htm1, hwd_y]
          simp [Rd, rungRdCode, RungRd.w]
        · have hl := hf75 rfl
          have htm1 : tm.1.length = 7 := by
            simp [tm, firstTauM, List.length_zip, hl.1, hl.2.1]
          rw [htm1, hwd_y]
          simp [Rd, rungRdCode, RungRd.w]
    have hround := hrbr.round () tm.1 tm.2 hlen_w.1 hnot
    let eW : (Fin (C.wdF (S_first hL48) y) → Dig) ≃ (Fin (Rd.w tm.1.length) → Sound.Dg) :=
      (Equiv.piCongrLeft' (fun _ => Dig) (finCongr hlen_w.2)).trans
        (Equiv.piCongrRight fun _ => halvesEquiv)
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (le_trans (le_of_eq (uniform_toOuterMeasure_congr eW
        {b' | rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, List.ofFn b')])}))
        (le_trans hround ?_))
    · intro b hb
      simp only [Set.mem_setOf_eq, BadFirst] at hb
      rcases hb with ⟨_, _, sd', c', htf', hld', _, _, _, _, _, _, _, hst⟩
      rw [htf] at htf'
      injection htf' with hsd_eq
      subst hsd_eq
      rw [hld] at hld'
      injection hld' with hti_eq
      injection hti_eq with _ hsq_eq
      injection hsq_eq with hc_eq
      subst hc_eq
      have hmap : (List.ofFn b).map halvesEquiv = List.ofFn (eW b) := by
        apply List.ext_getElem
        · simpa using hlen_w.2
        · intro i _ _; simp [eW]
      change rungSt Rd G_rung dat () (tm.1 ++ [(tm.2, List.ofFn (eW b))])
      rw [← hmap]
      exact hst.2
    · unfold εFirst
      rw [show ZK60.J.sourceRung.radius = 262006 by decide]
  · simp only [fFirst, hpre, ↓reduceIte]
    have hempty : {b : Fin (C.wdF (S_first hL48) y) → Dig |
        BadFirst U hbij h64 hL48 tags kJ e2J C Adv P y (List.ofFn b)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hpre ⟨hb.1, hb.2.1, hb.2.2.imp fun sd hsd => hsd.imp fun c hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩⟩
    rw [hempty]
    simp

/-! #### `sqCount` bounds for `bindJointOC` and `firstJointOC`, `jfCheckOC`, and `WideHit` bounds -/

theorem sqCount_jOpsOC_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q) :
    ∀ (ops : List Op) (t : Tr),
      sqCount C ((jOpsOC (L := L) t ops).runLog G).2 ≤
        (ops.filter fun o => match o with | .squeeze => true | _ => false).length
  | [], _ => by rw [ZK60.J.Run.jOpsOC.eq_1]; simp [OC.runLog, sqCount]
  | .absorb l x :: ops, t => by
    rw [ZK60.J.Run.jOpsOC.eq_2]
    by_cases hlen : (absorbMsg t.state l x).length ≤ L
    · rw [dif_pos hlen]
      change sqCount C (((t.key, ⟨absorbMsg t.state l x, hlen⟩), G (t.key, ⟨absorbMsg t.state l x, hlen⟩)) ::
        ((jOpsOC _ ops).runLog G).2) ≤ _
      have hne47 : (absorbMsg t.state l x).length ≠ 47 := by
        have hm : (absorbMsg t.state l x).length = 48 + l.length + x.length := by
          simp [absorbMsg, le64_length]; omega
        omega
      rw [sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC hne47)]
      exact le_trans (sqCount_jOpsOC_le C G hC ops _) (by simp)
    · rw [dif_neg hlen]
      exact le_trans (sqCount_jOpsOC_le C G hC ops _) (by simp)
  | .squeeze :: ops, t => by
    rw [ZK60.J.Run.jOpsOC.eq_3]
    by_cases hlen : (squeezeMsg t.state t.counter).length ≤ L
    · rw [dif_pos hlen]
      change sqCount C (((t.key, ⟨squeezeMsg t.state t.counter, hlen⟩), G (t.key, ⟨squeezeMsg t.state t.counter, hlen⟩)) ::
        ((jOpsOC _ ops).runLog G).2) ≤ _
      refine le_trans (sqCount_cons_le C _ _) ?_
      simpa using Nat.add_le_add_right (sqCount_jOpsOC_le C G hC ops _) 1
    · rw [dif_neg hlen]
      exact le_trans (sqCount_jOpsOC_le C G hC ops _) (by simp)

theorem sqCount_jcNewOC_jointOpening_zero {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q) (kJoint : Dig) :
    sqCount C ((jcNewOC (L := L) (ascii jointOpening) (some kJoint)).runLog G).2 = 0 := by
  unfold jcNewOC
  by_cases hl : (startMsg (ascii jointOpening)).length ≤ L
  · rw [dif_pos hl, OC.runLog]
    have hne47 : (startMsg (ascii jointOpening)).length ≠ 47 := by decide +kernel
    exact sqCount_cons_false C _ _ (isSqQ_of_msg_len_ne C _ hC hne47)
  · rw [dif_neg hl]; simp [OC.runLog, sqCount]

theorem sqCount_bindJointOC_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig)
    (sites : List SiteJ) :
    sqCount C ((bindJointOC (L := L) kJoint J evalSites outer root sites).runLog G).2 ≤ 54 := by
  unfold bindJointOC
  by_cases h54 : evalSites = 54 ∧ sites.length = 54 ∧ ∀ c ∈ sites, c.terms.length ≤ 3
  · rw [jcOGuard_pos _ h54]
    cases hk : outer.key with
    | none => simp [OC.runLog, sqCount]
    | some key =>
      dsimp only
      by_cases hlen : sites.length = evalSites
      · rw [jcOGuard_pos _ hlen]
        by_cases hgd : sites.all (fun c => c.layoutOk && canon c.value) = true ∧
            (sites.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true
        · rw [jcOGuard_pos _ hgd, OC.runLog_bind, sqCount_append]
          have h1 : sqCount C ((jOpsOC (L := L) outer (bindSitesOps sites root)).runLog G).2 = 0 := by
            refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ outer) ?_)
            suffices h : ((bindSitesOps sites root).filter fun o => match o with | .squeeze => true | _ => false) = [] by
              rw [h]; rfl
            rw [List.filter_eq_nil_iff]
            intro o ho
            have ha := bindSitesOps_all_absorb sites root o ho
            cases o <;> simp_all
          rw [h1, zero_add, OC.runLog_bind, sqCount_append]
          have h2 := (sqCount_jcDrawFieldsOC C G hC_link hL48 sites.length
            ((jOpsOC outer (bindSitesOps sites root)).run G) true).1
          cases hr : (jcDrawFieldsOC ((jOpsOC outer (bindSitesOps sites root)).run G) sites.length true).run G with
          | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
          | some r =>
            rw [OC.runLog_bind, sqCount_append, sqCount_jcNewOC_jointOpening_zero C G hC kJoint, zero_add]
            rw [OC.runLog_bind, sqCount_append]
            have h3 : sqCount C ((jOpsOC (L := L) ((jcNewOC (ascii jointOpening) (some kJoint)).run G)
                (jointChildOps kJoint key J root r.2)).runLog G).2 = 0 := by
              refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ _) ?_)
              simp [jointChildOps]
            rw [h3]; simp only [OC.runLog, sqCount_nil]; omega
        · rw [jcOGuard_neg _ hgd]; simp [OC.runLog, sqCount]
      · rw [jcOGuard_neg _ hlen]; simp [OC.runLog, sqCount]
  · rw [jcOGuard_neg _ h54]; simp [OC.runLog, sqCount]

theorem sqCount_jcChIdxOC_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hL48 : 48 ≤ L) (t : Tr) (n bound : ℕ) :
    sqCount C ((jcChIdxOC (L := L) t n bound).runLog G).2 ≤ (n + 3) / 4 := by
  unfold jcChIdxOC
  by_cases h : isPow2 bound = true
  · simp only [h, ↓reduceIte, OC.runLog_bind, sqCount_append, OC.runLog, sqCount_nil, add_zero]
    exact sqCount_jcIdxLoopOC_rem C G hL48 bound n t n []
  · simp only [h, Bool.false_eq_true, ↓reduceIte, OC.runLog, sqCount_nil]
    exact Nat.zero_le _

theorem sqCount_firstJointOC_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL106 : 106 ≤ L) (tags : Role → MTag) (cfg : JointCfg) (sites : List SiteJ) (child : Tr) (ws : List Fp2)
    (root : Dig) (fr : LaterP) :
    sqCount C ((firstJointOC (L := L) tags cfg sites child ws root fr).runLog G).2 ≤ 626 := by
  have hL48 : 48 ≤ L := by omega
  have hL80 : 80 ≤ L := by omega
  have hL101 : 101 ≤ L := by omega
  have hsJc : sJ.checks = 275 := rfl
  unfold firstJointOC
  by_cases hcol : fr.cols.length ≤ sJ.checks
  · rw [jcOGuard_pos _ hcol]
    by_cases hne : sites ≠ []
    · rw [jcOGuard_pos _ hne]
      cases claimBatch sJ.rowVars sJ.width true [(0, sites.map fun c => (c.terms, c.value))] ws with
      | none => simp [OC.runLog, sqCount]
      | some p =>
        obtain ⟨tgt, ts⟩ := p
        dsimp only
        by_cases hrd : fr.fold.rounds.length = sJ.rowVars
        · rw [jcOGuard_pos _ hrd]
          by_cases hms : canon fr.fold.maskSum = true
          · rw [jcOGuard_pos _ hms, OC.runLog_bind, sqCount_append]
            have h0 : sqCount C ((jOpsOC (L := L) child
                [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
                 .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).runLog G).2 = 0 :=
              Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ child) (by simp))
            rw [h0, zero_add]
            unfold jcOBind
            rw [OC.runLog_bind, sqCount_append]
            have h1 := (jcDrawFieldOC_chainSeg C G hC_link hL48 ((jOpsOC child
                [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
                 .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]).run G) true).2
            cases h1r : (jcDrawFieldOC (L := L) _ true).run G with
            | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
            | some r1 =>
              rw [OC.runLog_bind, sqCount_append]
              have h2 := sqCount_jcFoldRoundsOC C G hC_link hL101 fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []
              have hfr_len : fr.fold.rounds.length = 5 := hrd.trans (by rfl)
              cases h2r' : (jcFoldRoundsOC (L := L) fr.fold.rounds [] (fr.fold.maskSum.add (r1.1.mul tgt)) r1.2 []).run G with
              | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
              | some r2 =>
                rw [OC.runLog_bind, sqCount_append]
                have hab_eq : jcAbOC (L := L) r2.2.2.1
                    (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList =
                    jOpsOC (L := L) r2.2.2.1
                      [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] := by
                  unfold jcAbOC
                  by_cases hll : (absorbMsg r2.2.2.1.state
                      (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).length ≤ L
                  · simp [ZK60.J.Run.jOpsOC, dif_pos hll]
                  · simp [ZK60.J.Run.jOpsOC, dif_neg hll]
                have h3 : sqCount C ((jcAbOC (L := L) r2.2.2.1
                    (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList).runLog G).2 = 0 := by
                  rw [hab_eq]
                  refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC [.absorb _ _] _) (by simp))
                rw [h3, zero_add, OC.runLog_bind, sqCount_append]
                have h4 := sqCount_jcChIdxOC_le C G hL48
                  ((jcAbOC (L := L) r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns")
                    fr.nextRoot.toList).run G) sJ.checks sJ.domain
                cases h4r : (jcChIdxOC (L := L) ((jcAbOC r2.2.2.1 (ascii "joint-classifier-w2-root-before-source-columns")
                    fr.nextRoot.toList).run G) sJ.checks sJ.domain).run G with
                | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
                | some r3 =>
                  dsimp only
                  by_cases hpos : r3.1.length = fr.cols.length
                  · rw [jcOGuard_pos _ hpos, OC.runLog_bind, sqCount_append,
                      sqCount_jcSrcColsOC C G hC tags root r2.1 (r3.1.zip fr.cols), zero_add]
                    cases h5r : (jcSrcColsOC (L := L) tags root r2.1 (r3.1.zip fr.cols)).run G with
                    | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
                    | some gens =>
                      dsimp only
                      by_cases hgl : gens.length ≤ sJ.checks
                      · rw [jcOGuard_pos _ hgl, OC.runLog_bind, sqCount_append]
                        have h6 : sqCount C ((jOpsOC (L := L) r3.2 (jointT3Ops r2.2.1 gens)).runLog G).2 = 0 := by
                          refine Nat.le_zero.mp (le_trans (sqCount_jOpsOC_le C G hC _ r3.2) ?_)
                          suffices hf : ((jointT3Ops r2.2.1 gens).filter fun o => match o with | .squeeze => true | _ => false) = [] by
                            rw [hf]; rfl
                          rw [List.filter_eq_nil_iff]
                          intro o ho
                          rcases List.mem_cons.mp ho with rfl | ho'
                          · exact Bool.false_ne_true
                          · rcases List.mem_flatMap.mp ho' with ⟨g, _, hgo⟩
                            rcases List.mem_cons.mp hgo with rfl | hgo'
                            · exact Bool.false_ne_true
                            · rcases List.mem_singleton.mp hgo' with rfl; exact Bool.false_ne_true
                        rw [h6, zero_add, OC.runLog_bind, sqCount_append]
                        have hl_bd : (ascii "joint-classifier-w2-bat-weights").length < 2 ^ 64 ∧
                            48 + (ascii "joint-classifier-w2-bat-weights").length + 27 ≤ L := by
                          have hl31 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
                          omega
                        have h7 := sqCount_jcDrawsOC C G hC_link hL80
                          ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                          (ascii "joint-classifier-w2-bat-weights") hl_bd r2.2.1 gens true
                        have h7' : sqCount C ((jcDrawsOC (L := L) ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                            (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true).runLog G).2 ≤ 551 := by
                          omega
                        cases (jcDrawsOC (L := L) ((jOpsOC r3.2 (jointT3Ops r2.2.1 gens)).run G)
                            (ascii "joint-classifier-w2-bat-weights") r2.2.1 gens true).run G <;>
                          simp only [OC.runLog, sqCount_nil, add_zero] <;> omega
                      · rw [jcOGuard_neg _ hgl]; simp only [OC.runLog, sqCount_nil, add_zero]; omega
                  · rw [jcOGuard_neg _ hpos]; simp only [OC.runLog, sqCount_nil, add_zero]; omega
          · rw [jcOGuard_neg _ hms]; simp [OC.runLog, sqCount]
        · rw [jcOGuard_neg _ hrd]; simp [OC.runLog, sqCount]
    · rw [jcOGuard_neg _ hne]; simp [OC.runLog, sqCount]
  · rw [jcOGuard_neg _ hcol]; simp [OC.runLog, sqCount]

/-- Concrete verification computation running `bindJointOC` then `firstJointOC` on the output of `PreOC`. -/
def jfCheckV {L : ℕ} (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    Option (Tr × Dig × List SiteJ × LaterP) → OC (QB L) Dig (Option Batch)
  | none => .ret none
  | some (tr2, root, wc, fr) =>
    (bindJointOC kJoint shield3bOutJointGeo 54 tr2 root wc).bind fun r =>
      match r with
      | none => .ret none
      | some (_, child, ws) =>
        firstJointOC tags (attachmentCfg kJoint nttLog) wc child ws root fr

theorem jfCheckV_bounded {L : ℕ} (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    (res : Option (Tr × Dig × List SiteJ × LaterP)) :
    (jfCheckV (L := L) tags kJoint nttLog res).Bounded 8700 := by
  cases res with
  | none => exact trivial
  | some p =>
    rcases p with ⟨tr2, root, wc, fr⟩
    refine OC.Bounded.mono (q := 1200 + 7500) ?_ (by omega)
    refine OC.Bounded.bind (bindJointOC_bounded kJoint shield3bOutJointGeo 54 tr2 root wc) fun r => ?_
    cases r with
    | none => exact trivial
    | some r' => exact firstJointOC_bounded tags (attachmentCfg kJoint nttLog) wc r'.2.1 r'.2.2 root fr

theorem sqCount_jfCheckV_le {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    (res : Option (Tr × Dig × List SiteJ × LaterP)) :
    sqCount C ((jfCheckV (L := L) tags kJoint nttLog res).runLog G).2 ≤ 680 := by
  cases res with
  | none => simp [jfCheckV, OC.runLog, sqCount]
  | some p =>
    rcases p with ⟨tr2, root, wc, fr⟩
    simp only [jfCheckV, OC.runLog_bind, sqCount_append]
    have h1 := sqCount_bindJointOC_le C G hC hC_link (by omega) kJoint shield3bOutJointGeo 54 tr2 root wc
    cases hbr : (bindJointOC kJoint shield3bOutJointGeo 54 tr2 root wc).run G with
    | none => simp only [OC.runLog, sqCount_nil, add_zero]; omega
    | some r =>
      rcases r with ⟨fst, child, ws⟩
      have h2 := sqCount_firstJointOC_le C G hC hC_link hL106 tags (attachmentCfg kJoint nttLog) wc child ws root fr
      dsimp only
      omega

/-- Combined oracle computation `Adv >>= PreOC >>= jfCheckV`. -/
def jfCheckOC {L : ℕ} (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) : OC (QB L) Dig (Option Batch) :=
  (Adv.bind PreOC).bind (jfCheckV tags kJoint nttLog)

theorem jfCheckOC_bounded {L : ℕ} (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    (jfCheckOC Adv PreOC tags kJoint nttLog).Bounded (qa + qPre + 8700) := by
  unfold jfCheckOC
  exact OC.Bounded.bind (OC.Bounded.bind hAdv hPre) (fun res => jfCheckV_bounded tags kJoint nttLog res)

theorem sum_fin_ite_filter {α : Type} (p : α → Bool) (ε : ENNReal) :
    ∀ (xs : List α),
      ∑ i : Fin xs.length, (if p xs[i.1] then ε else 0) = ((xs.filter p).length : ENNReal) * ε
  | [] => by simp
  | x :: xs => by
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      sum_fin_ite_filter p ε xs, List.filter_cons]
    by_cases hpx : p x = true
    · simp [hpx, add_mul, add_comm]
    · simp [hpx]

theorem sum_gpos_le_of_split {Q D : Type} (f : List (Q × D) → Q → ENNReal) (ε : ENNReal)
    (hf_le : ∀ P y, f P y ≤ ε)
    (L_a L_p L_v : List (Q × D)) (qa : ℕ) (hla : L_a.length ≤ qa)
    (n_pre : ℕ) (hpre_zero : ∀ t (ht : t < L_p.length),
      f ((L_a ++ L_p ++ L_v).take (L_a.length + t)) L_p[t].1 = 0)
    (isSq : Q → Bool)
    (hv_zero : ∀ P y, isSq y = false → f P y = 0)
    (hv_sq : (L_v.filter fun e => isSq e.1).length ≤ n_pre) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpos f (L_a ++ L_p ++ L_v) t ≤ ((qa + n_pre : ℕ) : ENNReal) * ε := by
  let L := L_a ++ L_p ++ L_v
  have hlen_L : L.length = L_a.length + L_p.length + L_v.length := by
    simp [L, List.length_append, Nat.add_assoc]
  have hsub_len : ∑ t ∈ Finset.range T, gpos f L t ≤ ∑ t ∈ Finset.range L.length, gpos f L t := by
    by_cases hle : T ≤ L.length
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
    · have hgt : L.length < T := Nat.lt_of_not_le hle
      rw [← Finset.sum_range_add_sum_Ico (fun t => gpos f L t) hgt.le]
      have hzero_tail : ∑ t ∈ Finset.Ico L.length T, gpos f L t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_Ico] at ht
        simp [gpos, List.getElem?_eq_none ht.1]
      rw [hzero_tail, add_zero]
  refine le_trans hsub_len ?_
  have hsplit1 : ∑ t ∈ Finset.range L.length, gpos f L t =
      (∑ t ∈ Finset.range L_a.length, gpos f L t) +
      (∑ t ∈ Finset.Ico L_a.length (L_a.length + L_p.length), gpos f L t) +
      (∑ t ∈ Finset.Ico (L_a.length + L_p.length) L.length, gpos f L t) := by
    have h1 : L_a.length ≤ L_a.length + L_p.length := Nat.le_add_right _ _
    have h2 : L_a.length + L_p.length ≤ L.length := by rw [hlen_L]; omega
    rw [← Finset.sum_range_add_sum_Ico (fun t => gpos f L t) h2,
      ← Finset.sum_range_add_sum_Ico (fun t => gpos f L t) h1]
  have ha_sum : ∑ t ∈ Finset.range L_a.length, gpos f L t ≤ (qa : ENNReal) * ε := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => ε) fun t _ => ?_) ?_
    · show gpos f L t ≤ ε
      unfold gpos
      cases L[t]? with
      | none => exact bot_le
      | some e => exact hf_le _ _
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hla) bot_le
  have hp_sum : ∑ t ∈ Finset.Ico L_a.length (L_a.length + L_p.length), gpos f L t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    have hsub : t - L_a.length < L_p.length := by omega
    have hget : L[t]? = some L_p[t - L_a.length] := by
      have hlt : t < (L_a ++ L_p).length := by simp; omega
      rw [show L = (L_a ++ L_p) ++ L_v from rfl, List.getElem?_append_left hlt,
        List.getElem?_append_right ht.1, List.getElem?_eq_getElem hsub]
    unfold gpos
    rw [hget]
    have hsub' : L_a.length + (t - L_a.length) = t := Nat.add_sub_of_le ht.1
    have htake : List.take t L = List.take (L_a.length + (t - L_a.length)) (L_a ++ L_p ++ L_v) := by
      dsimp only [L]; rw [hsub']
    rw [htake]
    exact hpre_zero (t - L_a.length) hsub
  have hv_sum : ∑ t ∈ Finset.Ico (L_a.length + L_p.length) L.length, gpos f L t ≤
      (n_pre : ENNReal) * ε := by
    have hlen_Ico : L.length = (L_a.length + L_p.length) + L_v.length := by rw [hlen_L]
    rw [hlen_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [← Fin.sum_univ_eq_sum_range (fun i => gpos f L (L_a.length + L_p.length + i))]
    refine le_trans (Finset.sum_le_sum (g := fun i : Fin L_v.length =>
        if isSq L_v[i.1].1 then ε else 0) fun i _ => ?_) ?_
    · show gpos f L (L_a.length + L_p.length + i.1) ≤ if isSq L_v[i.1].1 then ε else 0
      have hget : L[L_a.length + L_p.length + i.1]? = some L_v[i.1] := by
        rw [show L = (L_a ++ L_p) ++ L_v from rfl,
          List.getElem?_append_right (by simp),
          show L_a.length + L_p.length + i.1 - (L_a ++ L_p).length = i.1 by simp,
          List.getElem?_eq_getElem i.isLt]
      unfold gpos
      rw [hget]
      dsimp only
      by_cases hsq : isSq L_v[i.1].1 = true
      · rw [if_pos hsq]; exact hf_le _ _
      · have hsqf : isSq L_v[i.1].1 = false := Bool.eq_false_iff.mpr hsq
        rw [if_neg hsq, hv_zero _ _ hsqf]
    · rw [sum_fin_ite_filter (fun e : Q × D => isSq e.1) ε L_v]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv_sq) bot_le
  rw [hsplit1, hp_sum, add_zero]
  calc (∑ t ∈ Finset.range L_a.length, gpos f L t) +
        ∑ t ∈ Finset.Ico (L_a.length + L_p.length) L.length, gpos f L t
      ≤ (qa : ENNReal) * ε + (n_pre : ENNReal) * ε := add_le_add ha_sum hv_sum
    _ = ((qa + n_pre : ℕ) : ENNReal) * ε := by push_cast; ring

theorem isSqQ_of_traceBindAbs_some {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (P : List (QB L × Dig)) (y : QB L) (root : Dig) (wc : List SiteJ)
    (h : traceBindAbs C P y = some (root, wc)) : isSqQ C y = true := by
  unfold isSqQ
  unfold traceBindAbs at h
  cases hld : C.ldec y with
  | none => rw [hld] at h; cases h
  | some p =>
    rw [hld] at h
    rcases p with ⟨d, it⟩
    dsimp only [Bind.bind, Option.bind] at h
    cases hti : it.1.1 with
    | rekey _ _ _ => simp only [hti] at h; cases h
    | std k ti =>
      cases ti with
      | absorb _ _ => simp only [hti] at h; cases h
      | squeeze _ => dsimp only; rw [hti]

theorem isSqQ_of_traceFirstFromSq_some {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (kJ : Dig) (P : List (QB L × Dig)) (y : QB L) (sd : FirstSqData)
    (h : traceFirstFromSq kJ C P y = some sd) : isSqQ C y = true := by
  unfold isSqQ
  unfold traceFirstFromSq at h
  cases hld : C.ldec y with
  | none => rw [hld] at h; cases h
  | some p =>
    rw [hld] at h
    rcases p with ⟨d, it⟩
    dsimp only [Bind.bind, Option.bind] at h
    cases hti : it.1.1 with
    | rekey _ _ _ => simp only [hti] at h; cases h
    | std k ti =>
      cases ti with
      | absorb _ _ => simp only [hti] at h; cases h
      | squeeze _ => dsimp only; rw [hti]

theorem wideHit_badBind_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48))
        (BadBind U h64 tags C (Adv.bind PreOC)) G
        ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K := by
  refine wideHit_prob_le_pos (jfCheckOC Adv PreOC tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckOC_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (C.widePtsF_injective (S_bind hL48))
    (BadBind U h64 tags C (Adv.bind PreOC))
    (fBind U h64 tags C (Adv.bind PreOC))
    (fun P y => badBind_prob_le U hbij h64 hL48 tags C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εBind K) fun G => ?_
  have hlog : ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
    simp only [jfCheckOC, OC.runLog_bind, OC.run_bind, List.append_assoc]
  rw [hlog]
  refine sum_gpos_le_of_split (fBind U h64 tags C (Adv.bind PreOC)) (εBind K)
    (fun P y => by unfold fBind; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckV_le C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · have htake : ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2).take
          ((Adv.runLog G).2.length + t) =
        (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2.take t := by
      have hle : (Adv.runLog G).2.length + t ≤ ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2).length := by
        simp; omega
      rw [List.take_append_of_le_length hle, List.take_append,
        show (Adv.runLog G).2.length + t - (Adv.runLog G).2.length = t by omega,
        List.take_of_length_le (Nat.le_add_right _ _)]
    rw [htake]
    unfold fBind
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, root, wc, htb, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htb
      cases htb
    · rfl
  · unfold fBind
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, root, wc, htb, _⟩
      have hs := isSqQ_of_traceBindAbs_some C P y root wc htb
      rw [hs] at hnsq
      cases hnsq
    · rfl

theorem wideHit_badFirst_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig)
    (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48))
        (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εFirst K := by
  refine wideHit_prob_le_pos (jfCheckOC Adv PreOC tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckOC_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (C.widePtsF_injective (S_first hL48))
    (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC))
    (fFirst U hbij h64 tags kJoint e2J C (Adv.bind PreOC))
    (fun P y => badFirst_prob_le U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εFirst K) fun G => ?_
  have hlog : ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
    simp only [jfCheckOC, OC.runLog_bind, OC.run_bind, List.append_assoc]
  rw [hlog]
  refine sum_gpos_le_of_split (fFirst U hbij h64 tags kJoint e2J C (Adv.bind PreOC)) (εFirst K)
    (fun P y => by unfold fFirst; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckV_le C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · have htake : ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2).take
          ((Adv.runLog G).2.length + t) =
        (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2.take t := by
      have hle : (Adv.runLog G).2.length + t ≤ ((Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2).length := by
        simp; omega
      rw [List.take_append_of_le_length hle, List.take_append,
        show (Adv.runLog G).2.length + t - (Adv.runLog G).2.length = t by omega,
        List.take_of_length_le (Nat.le_add_right _ _)]
    rw [htake]
    unfold fFirst
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, sd, c, htf, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htf
      cases htf
    · rfl
  · unfold fFirst
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, sd, c, htf, _⟩
      have hs := isSqQ_of_traceFirstFromSq_some C kJoint P y sd htf
      rw [hs] at hnsq
      cases hnsq
    · rfl

/-! #### `Ev_joint`, `ev_joint_prob_le`, D105 arithmetic, and `WideHit` chain helpers -/

theorem mem_runLog_snd {I O α : Type} (f : I → O) :
    ∀ (A : OC I O α) (e : I × O), e ∈ (A.runLog f).2 → e.2 = f e.1
  | .ret _, e, he => by simp [OC.runLog] at he
  | .ask q k, e, he => by
    simp only [OC.runLog, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact mem_runLog_snd f (k (f q)) e he

theorem noCollL_of_not_coll {Q D : Type} {γ : Type} (A : OC Q D γ) (G : Q → D)
    (h : ¬ ∃ a ∈ OC.queries G A, ∃ b ∈ OC.queries G A, a ≠ b ∧ G a = G b) :
    NoCollL (A.runLog G).2 := by
  intro ea hea eb heb hne heq
  apply h
  have ha : ea.1 ∈ OC.queries G A := List.mem_map.mpr ⟨ea, hea, rfl⟩
  have hb : eb.1 ∈ OC.queries G A := List.mem_map.mpr ⟨eb, heb, rfl⟩
  refine ⟨ea.1, ha, eb.1, hb, hne, ?_⟩
  rw [← mem_runLog_snd G A ea hea, ← mem_runLog_snd G A eb heb, heq]

theorem prH_or_le {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    (P R : (Q → D) → Prop) :
    prH (fun G => P G ∨ R G) ≤ prH P + prH R := by
  unfold prH
  exact MeasureTheory.measure_union_le {H | P H} {H | R H}

theorem wideHit_of_chainSeg_squeeze {L : ℕ} {ι : Type} [Nonempty ι]
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (S : Steps (ItF R_J Ks_J L))
    (G : QB L → Dig) (Ls : List (QB L × Dig))
    (hL : ∀ e ∈ Ls, e.2 = G e.1) (hng : ¬ FreshHitQ C.tgtF Ls)
    (Bad : List (QB L × Dig) → QB L → List Dig → Prop)
    (y0 : QB L) (d_pre : Dig) (it0 : ItF R_J Ks_J L)
    (hld : C.ldec y0 = some (d_pre, it0))
    (hy0 : y0 ∈ Ls.map Prod.fst)
    (hall : ∀ j : Fin (S.wd it0),
      widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) j ∈ Ls.map Prod.fst)
    (hbad : ∀ t0 (ht0 : Ls[t0]? = some (y0, G y0))
      (hfirst : y0 ∉ (Ls.take t0).map Prod.fst),
      Bad (Ls.take t0) y0 (List.ofFn (wideVals G y0 (C.nxF S y0) (S.wd it0)))) :
    WideHit (C.wdF S) (C.nxF S) Bad G Ls := by
  obtain ⟨t0, e0, ht0, he01, hfirst⟩ := exists_first hy0
  have he0_eq : e0 = (y0, G y0) := by
    refine Prod.ext he01 ?_
    rw [hL e0 (List.mem_of_getElem? ht0), he01]
  subst he0_eq
  have hwd : C.wdF S y0 = S.wd it0 := by simp [ChainEncF.wdF, hld]
  have hnot_in : ∀ (m : ℕ) (hm : m < S.wd it0),
      widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m, hm⟩ ∉
        (Ls.take t0).map Prod.fst := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [widePts_zero]
      exact hfirst
    | succ m ih =>
      intro hm hmem
      have hm0 : m < S.wd it0 := Nat.lt_of_succ_lt hm
      have hmem_m := hall ⟨m, hm0⟩
      have htake_mem : ∃ t1 < t0, ∃ e1, Ls[t1]? = some e1 ∧
          e1.1 = widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m + 1, hm⟩ := by
        rcases List.mem_map.mp hmem with ⟨e1, he1, he1q⟩
        rcases List.mem_take_iff_getElem.mp he1 with ⟨t1, ht1, ht1_eq⟩
        exact ⟨t1, (Nat.lt_min.mp ht1).1, e1,
          (List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht1).2, ht1_eq⟩), he1q⟩
      rcases htake_mem with ⟨t1, ht1_lt, e1, ht1, he1_eq⟩
      have hld1 : (C.toEnc (Classical.arbitrary ι)).ldec e1.1 =
          some (G (widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m, hm0⟩),
            S.cont it0 m) := by
        rw [he1_eq, widePts_succ]
        have hnx : C.nxF S y0 m (wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨m, hm0⟩) =
            C.link (wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨m, hm0⟩) (S.cont it0 m) := by
          simp [ChainEncF.nxF, hld]
        rw [hnx]
        have hwv : wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨m, hm0⟩ =
            G (widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m, hm0⟩) := by
          have aux : ∀ k (hk : k < S.wd it0),
              wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨k, hk⟩ =
                G (widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨k, hk⟩) := by
            intro k
            induction k with
            | zero => intro hk; simp [wideVals, wideValsN, widePts_zero]
            | succ j ihj =>
              intro hj
              have hj0 : j < S.wd it0 := Nat.lt_of_succ_lt hj
              simp only [wideVals, wideValsN, widePts_succ, ihj hj0]
          exact aux m hm0
        rw [hwv]
        exact (C.toEnc (Classical.arbitrary ι)).ldec_link _ _
      have hin := (C.toEnc (Classical.arbitrary ι)).inorder_step G hL hng hmem_m ht1 hld1
      rcases List.mem_map.mp hin with ⟨ea, hea, hea_eq⟩
      rcases List.mem_take_iff_getElem.mp hea with ⟨ta, hta, hta_eq⟩
      have hta_lt : ta < t0 := lt_trans (Nat.lt_min.mp hta).1 ht1_lt
      exact ih hm0 (List.mem_map.mpr ⟨ea, List.mem_take_iff_getElem.mpr
        ⟨ta, Nat.lt_min.mpr ⟨hta_lt, lt_of_lt_of_le (Nat.lt_min.mp hta).2 (by simp)⟩, hta_eq⟩, hea_eq⟩)
  refine ⟨t0, (y0, G y0), ht0, hfirst, ?_, ?_⟩
  · intro j
    have hj : j.1 < S.wd it0 := hwd ▸ j.isLt
    have heq : widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (C.wdF S y0)) j =
        widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨j.1, hj⟩ := by
      have aux : ∀ (n : ℕ) (hn : n = S.wd it0) (k : Fin n),
          widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) n) k =
            widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨k.1, hn ▸ k.isLt⟩ := by
        intro n hn k; subst hn; rfl
      exact aux (C.wdF S y0) hwd j
    rw [heq]
    exact hnot_in j.1 hj
  · have hfn : List.ofFn (wideVals G y0 (C.nxF S y0) (C.wdF S y0)) =
        List.ofFn (wideVals G y0 (C.nxF S y0) (S.wd it0)) := by
      have aux : ∀ (n : ℕ) (hn : n = S.wd it0),
          List.ofFn (wideVals G y0 (C.nxF S y0) n) =
            List.ofFn (wideVals G y0 (C.nxF S y0) (S.wd it0)) := by
        intro n hn; subst hn; rfl
      exact aux (C.wdF S y0) hwd
    rw [hfn]
    exact hbad t0 ht0 hfirst

theorem anchor_before_child {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (G : QB L → Dig) (Ls : List (QB L × Dig))
    (hL : ∀ e ∈ Ls, e.2 = G e.1) (hng : ¬ FreshHitQ (F_joint C) Ls)
    (q_last : QB L) (hq_mem : q_last ∈ Ls.map Prod.fst)
    (t_anc : ℕ) (e_anc : QB L × Dig) (ht_anc : Ls[t_anc]? = some e_anc)
    (hne_anc : e_anc.1 ≠ q_last)
    (it_anc : ItF R_J Ks_J L) (d_anc : Dig) (k0 : Option Dig)
    (hld_anc : C.ldec e_anc.1 = some (d_anc, it_anc))
    (hanc_item : it_anc.1.1 = .std k0 (.absorb (ascii "joint-classifier-outer-anchor") (G q_last).toList)) :
    q_last ∈ (Ls.take t_anc).map Prod.fst := by
  by_contra hnot
  obtain ⟨tq, eq, htq, heq1, hq_first⟩ := exists_first hq_mem
  have htq_lt : tq < Ls.length := List.getElem?_eq_some_iff.mp htq |>.1
  have hta_lt : t_anc < Ls.length := List.getElem?_eq_some_iff.mp ht_anc |>.1
  have hlt : t_anc < tq := by
    by_contra! hge
    rcases Nat.eq_or_lt_of_le hge with h_eq | hlt'
    · subst h_eq
      rw [ht_anc, Option.some.injEq] at htq
      exact hne_anc (by rw [htq, heq1])
    · apply hnot
      have heq_mem : eq ∈ Ls.take t_anc :=
        List.mem_take_iff_getElem.mpr ⟨tq, Nat.lt_min.mpr ⟨hlt', htq_lt⟩,
          (List.getElem?_eq_some_iff.mp htq).2⟩
      exact List.mem_map.mpr ⟨eq, heq_mem, heq1⟩
  exfalso
  apply hng
  rw [← heq1] at hq_first
  refine ⟨tq, eq, htq, hq_first, Finset.mem_union_right _ ?_⟩
  rw [hL eq (List.mem_of_getElem? htq), heq1]
  unfold F_anchor
  refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e_anc, ?_, ?_⟩)
  · exact List.mem_take_iff_getElem.mpr ⟨t_anc, Nat.lt_min.mpr ⟨hlt, hta_lt⟩,
      (List.getElem?_eq_some_iff.mp ht_anc).2⟩
  · rw [hld_anc]; dsimp only; rw [hanc_item]; simp [digOf?_toList]

/-- Combined concrete cover event for `JointFirstBad`. -/
def Ev_joint {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (G : QB L → Dig) : Prop :=
  let A_xev := Adv.bind PreOC
  let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
    fun res => match res with | some (_, root, _, _) => root | none => zeroDig
  let V_xev := jfCheckV (L := L) tags kJoint nttLog
  let Ls := (jfCheckOC Adv PreOC tags kJoint nttLog).runLog G |>.2
  WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBind U h64 tags C A_xev) G Ls ∨
  WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirst U hbij h64 hL48 tags kJoint e2J C A_xev) G Ls ∨
  (∃ a ∈ OC.queries G (jfCheckOC Adv PreOC tags kJoint nttLog),
    ∃ b ∈ OC.queries G (jfCheckOC Adv PreOC tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
  FreshHitQ (F_joint C) Ls ∨
  LaterXCol.XEv tags L h64 sJ.role A_xev r_xev V_xev G

/-- Explicit probability bound on `Ev_joint`. -/
theorem ev_joint_prob_le {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag)
    (kJoint : Dig) (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    let T := qa + qPre + 8700
    prH (Ev_joint U hbij h64 hL48 tags kJoint e2J nttLog C Adv PreOC) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) := by
  intro T
  have h1 := wideHit_badBind_prob_le U hbij h64 hL48 hL106 tags kJoint nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).1)
  have h2 := wideHit_badFirst_prob_le U hbij h64 hL48 hL106 tags kJoint e2J nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).2)
  have h3 := collision_prob_le (jfCheckOC Adv PreOC tags kJoint nttLog) T
    (jfCheckOC_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have h4 := freshHitQ_prob_le_gen (jfCheckOC Adv PreOC tags kJoint nttLog) T
    (jfCheckOC_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (F_joint C) (fun n => 2 * n + 1) (card_F_joint_le C)
  have h5 := LaterXCol.xEv_bound tags L h64 sJ.role (Adv.bind PreOC)
    (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
    (jfCheckV (L := L) tags kJoint nttLog) T
    (jfCheckOC_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have hcov : Ev_joint U hbij h64 hL48 tags kJoint e2J nttLog C Adv PreOC = fun G =>
      WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBind U h64 tags C (Adv.bind PreOC)) G
        ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      (∃ a ∈ OC.queries G (jfCheckOC Adv PreOC tags kJoint nttLog),
        ∃ b ∈ OC.queries G (jfCheckOC Adv PreOC tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
      FreshHitQ (F_joint C) ((jfCheckOC Adv PreOC tags kJoint nttLog).runLog G).2 ∨
      LaterXCol.XEv tags L h64 sJ.role (Adv.bind PreOC)
        (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
        (jfCheckV (L := L) tags kJoint nttLog) G := rfl
  rw [hcov]
  refine le_trans (prH_or_le _ _) (le_trans (add_le_add h1
    (le_trans (prH_or_le _ _) (add_le_add h2
      (le_trans (prH_or_le _ _) (add_le_add h3
        (le_trans (prH_or_le _ _) (add_le_add h4 h5))))))) ?_)
  simp only [one_add_one_eq_two, add_assoc, le_refl]

theorem sum_range_two_mul_add_one : ∀ T : ℕ, ∑ t ∈ Finset.range T, (2 * t + 1) = T * T
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_one n]
    ring

/-- D105 numeric floor bound: under `qa ≤ 2^64` and `qPre ≤ 2^25`, the combined `Ev_joint` bound is
`≤ qa * 2^-100 + 2^-95`. -/
theorem jointFirst_d105_le (K : Type) [Fintype K] (hcardK : Fintype.card K = gP ^ 2)
    (qa qPre : ℕ) (hqa : qa ≤ 2 ^ 64) (hqPre : qPre ≤ 2 ^ 25) :
    let T := qa + qPre + 8700
    ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) ≤
      (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 := by
  intro T
  have hb1 : εBind K ≤ (2⁻¹ : ENNReal) ^ 106 := bind_err_le hcardK (by decide : 54 ≤ 2 ^ 30)
  have hf1 : εFirst K ≤ (2⁻¹ : ENNReal) ^ 106 := jointSource_rungErr_le hcardK
  have hsum_eq : ∑ t ∈ Finset.range T, (2 * t + 1) = T * T := sum_range_two_mul_add_one T
  have hdig : Fintype.card Dig = 2 ^ 256 := by rw [card_dig]; simp
  have hcb_eq : collBound T Dig = ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) := rfl
  have hnum_nat :
      T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * T * T + 2 * T) ≤ 5 * T * T := by
    have hT : 2 ≤ T := by dsimp only [T]; exact le_trans (by decide : 2 ≤ 8700) (Nat.le_add_left _ _)
    have h2T : 2 * T ≤ T * T := Nat.mul_le_mul_right T hT
    have hpair : T * (T - 1) / 2 + T * (T - 1) / 2 ≤ T * T := by
      have hm : 2 * (T * (T - 1) / 2) ≤ T * (T - 1) := Nat.mul_div_le _ 2
      have hsub : T * (T - 1) ≤ T * T := Nat.mul_le_mul_left T (Nat.sub_le T 1)
      have h2eq : T * (T - 1) / 2 + T * (T - 1) / 2 = 2 * (T * (T - 1) / 2) := by ring
      exact h2eq ▸ le_trans hm hsub
    have h2eq : 2 * T * T = 2 * (T * T) := by ring
    have h5eq : 5 * T * T = T * T + T * T + 2 * (T * T) + T * T := by ring
    rw [h2eq, h5eq]
    calc T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * (T * T) + 2 * T)
        = (T * (T - 1) / 2 + T * (T - 1) / 2) + T * T + 2 * (T * T) + 2 * T := by ring
      _ ≤ T * T + T * T + 2 * (T * T) + T * T :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpair (le_refl _)) (le_refl _)) h2T
  have h5T : 5 * T * T ≤ 20 * 2 ^ 64 * qa + 2 ^ 57 := by
    have hT_le : T ≤ qa + 2 ^ 26 := by
      dsimp only [T]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (le_trans (Nat.add_le_add_right hqPre 8700) (by norm_num)) qa
    have hsq : T * T ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := by
      rcases le_total qa (2 ^ 26) with hle | hge
      · have hle2 : T ≤ 2 * 2 ^ 26 := by
          calc T ≤ qa + 2 ^ 26 := hT_le
            _ ≤ 2 ^ 26 + 2 ^ 26 := Nat.add_le_add_right hle _
            _ = 2 * 2 ^ 26 := (two_mul _).symm
        calc T * T ≤ (2 * 2 ^ 26) * (2 * 2 ^ 26) := Nat.mul_le_mul hle2 hle2
          _ = 4 * (2 ^ 26 * 2 ^ 26) := by ring
          _ ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := Nat.le_add_left _ _
      · have hle2 : T ≤ 2 * qa := by
          calc T ≤ qa + 2 ^ 26 := hT_le
            _ ≤ qa + qa := Nat.add_le_add_left hge _
            _ = 2 * qa := (two_mul _).symm
        calc T * T ≤ (2 * qa) * (2 * qa) := Nat.mul_le_mul hle2 hle2
          _ = 4 * (qa * qa) := by ring
          _ ≤ 4 * (qa * qa) + 4 * (2 ^ 26 * 2 ^ 26) := Nat.le_add_right _ _
    have hq2 : qa * qa ≤ 2 ^ 64 * qa := Nat.mul_le_mul_right qa hqa
    calc 5 * T * T = 5 * (T * T) := by ring
      _ ≤ 5 * (4 * (2 ^ 64 * qa) + 4 * (2 ^ 26 * 2 ^ 26)) :=
        Nat.mul_le_mul_left 5 (le_trans hsq (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hq2) _))
      _ = 20 * 2 ^ 64 * qa + 20 * (2 ^ 26 * 2 ^ 26) := by ring
      _ ≤ 20 * 2 ^ 64 * qa + 2 ^ 57 := Nat.add_le_add_left (by decide) _
  have htail :
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) ≤
      (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 106 + (2⁻¹ : ENNReal) ^ 106 := by
    rw [hsum_eq, hcb_eq, hdig]
    have hcomb :
        ((T * (T - 1) / 2 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
          ((T * T : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
          (((T * (T - 1) / 2 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
            ((2 * T * T + 2 * T : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal)) =
          ((T * (T - 1) / 2 + T * T + T * (T - 1) / 2 + (2 * T * T + 2 * T) : ℕ) : ENNReal) /
            ((2 ^ 256 : ℕ) : ENNReal) := by
      simp only [← ENNReal.add_div, ← Nat.cast_add, add_assoc]
    rw [hcomb]
    have hsplit_div :
        ((20 * 2 ^ 64 * qa + 2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) =
          ((20 * 2 ^ 64 * qa : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) +
            ((2 ^ 57 : ℕ) : ENNReal) / ((2 ^ 256 : ℕ) : ENNReal) := by
      rw [Nat.cast_add, ENNReal.add_div]
    refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans hnum_nat h5T)) _) ?_
    rw [hsplit_div]
    refine add_le_add ?_ ?_
    · rw [inv_two_pow_eq, Nat.cast_one, mul_one_div]
      refine natCast_div_le_div (by positivity) (by positivity) ?_
      calc (20 * 2 ^ 64 * qa) * 2 ^ 106 = qa * (20 * 2 ^ 64 * 2 ^ 106) := by ring
        _ ≤ qa * 2 ^ 256 := Nat.mul_le_mul_left qa (by decide)
    · rw [inv_two_pow_eq]
      exact natCast_div_le_div (by positivity) (by positivity) (by norm_num)
  have h1' : ((qa + 680 : ℕ) : ENNReal) * εBind K ≤ ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 :=
    mul_le_mul_of_nonneg_left hb1 bot_le
  have h2' : ((qa + 680 : ℕ) : ENNReal) * εFirst K ≤ ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 :=
    mul_le_mul_of_nonneg_left hf1 bot_le
  have htot :
      ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
        ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
        ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 106 + (2⁻¹ : ENNReal) ^ 106) ≤
        (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 := by
    have hr1 : ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
        ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
        ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 106 + (2⁻¹ : ENNReal) ^ 106) =
        (qa : ENNReal) * ((3 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
          ((1361 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 := by
      push_cast; ring
    rw [hr1]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one, mul_one_div, ← @Nat.cast_one ENNReal]
      exact natCast_div_le_div (by positivity) (by positivity) (by norm_num)
    · rw [inv_two_pow_eq, inv_two_pow_eq, Nat.cast_one, mul_one_div, ← @Nat.cast_one ENNReal]
      exact natCast_div_le_div (by positivity) (by positivity) (by norm_num)
  calc ((qa + 680 : ℕ) : ENNReal) * εBind K + ((qa + 680 : ℕ) : ENNReal) * εFirst K +
        ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
        (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal))
      = ((qa + 680 : ℕ) : ENNReal) * εBind K + ((qa + 680 : ℕ) : ENNReal) * εFirst K +
          (((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
            ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
            (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal))) := by
        simp only [add_assoc]
    _ ≤ ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
          ((qa + 680 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 106 +
          ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 106 + (2⁻¹ : ENNReal) ^ 106) :=
        add_le_add (add_le_add h1' h2') htail
    _ ≤ _ := htot

theorem jointFirst_bound_lt_one (qa : ℕ) (hqa : qa ≤ 2 ^ 64) :
    (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 < 1 := by
  have h1 : (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 ≤ ((2 ^ 64 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) := by
    rw [inv_two_pow_eq, Nat.cast_one, mul_one_div]
    exact natCast_div_le_div (by positivity) (by positivity) (by gcongr)
  have h2 : (2⁻¹ : ENNReal) ^ 95 = ((2 ^ 5 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) := by
    rw [inv_two_pow_eq, Nat.cast_one]
    have hm := ENNReal.mul_div_mul_left (1 : ENNReal) ((2 ^ 95 : ℕ) : ENNReal)
      (c := ((2 ^ 5 : ℕ) : ENNReal)) (by norm_num) (by norm_num)
    rw [mul_one, ← Nat.cast_mul, show 2 ^ 5 * 2 ^ 95 = 2 ^ 100 by norm_num] at hm
    exact hm.symm
  have hsum : (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 ≤
      ((2 ^ 64 + 2 ^ 5 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) := by
    calc (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95
        ≤ ((2 ^ 64 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) +
            ((2 ^ 5 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) := add_le_add h1 (le_of_eq h2)
      _ = ((2 ^ 64 + 2 ^ 5 : ℕ) : ENNReal) / ((2 ^ 100 : ℕ) : ENNReal) := by
          rw [← ENNReal.add_div, ← Nat.cast_add]
  refine lt_of_le_of_lt hsum ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  norm_cast

/-! #### Decoder round-trips and `traceFirstFromSq` chain reconstruction -/

theorem decMaskOps_ops (tgt maskSum : Fp2) :
    decMaskOps [(ascii "joint-classifier-fold-target", [tgt].flatMap Fp2.toBytes),
      (ascii "joint-classifier-fold-mask-sum", [maskSum].flatMap Fp2.toBytes)] =
      some ([tgt].flatMap Fp2.toBytes, [maskSum].flatMap Fp2.toBytes) := by
  unfold decMaskOps
  simp only [Bind.bind, Option.bind, Pure.pure, guard, ite_true,
    flatMap_fp2_toBytes_length, Nat.mul_one, decide_true]
  rfl

theorem decOneFoldOp_ops (a b : Fp2) (ha : a.Canon) (hb : b.Canon) :
    decOneFoldOp [(ascii "b6b-source-fold-round", [a, b].flatMap Fp2.toBytes)] = some (a, b) := by
  unfold decOneFoldOp
  simp only [Bind.bind, Option.bind, guard, ite_true]
  exact decFoldPair_fpB a b ha hb

theorem decW2RootOp_ops (r : Dig) :
    decW2RootOp [(ascii "joint-classifier-w2-root-before-source-columns", r.toList)] = some r := by
  simp [decW2RootOp, digOf?_toList]

theorem decJointT3Pairs_of_gens :
    ∀ (n : ℕ) (gens : List (ℕ × Fp2 × Fp2)),
      gens.length = n →
      (∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon) →
      decJointT3Pairs n (gens.flatMap fun g =>
        [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
         (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) =
        some gens
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], hlen, _ => by simp at hlen
  | n + 1, g :: gs, hlen, hg => by
    have hg0 := hg g List.mem_cons_self
    have hgs : ∀ g' ∈ gs, g'.1 < 2 ^ 64 ∧ g'.2.1.Canon ∧ g'.2.2.Canon :=
      fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have ih := decJointT3Pairs_of_gens n gs (by simpa using hlen) hgs
    unfold decJointT3Pairs
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Bind.bind, Option.bind, Pure.pure,
      guard, ite_true]
    rw [decNatU64_le64_ofNat hg0.1]
    dsimp only
    have hdf : decFoldPair (g.2.1.toBytes ++ (g.2.2.toBytes ++ List.flatMap Fp2.toBytes [])) =
        some (g.2.1, g.2.2) := by
      simpa using decFoldPair_fpB g.2.1 g.2.2 hg0.2.1 hg0.2.2
    rw [hdf]
    dsimp only
    have hih : decJointT3Pairs n (gs.flatMap fun g =>
        [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
         (ascii "joint-classifier-authenticated-source-and-u",
           g.2.1.toBytes ++ (g.2.2.toBytes ++ List.flatMap Fp2.toBytes []))]) = some gs := by
      simpa using ih
    rw [hih]

theorem canon_add_fp2 (a b : Fp2) : (a.add b).Canon := Fp2.canon_add a b

theorem foldRounds_canon_tgt (H : HIn → Dig) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2)
      (pt' : List Fp2) (tgt' : Fp2) (t' : Tr) (c' : List Fp2),
      tgt.Canon →
      TowerExec.foldRounds H ms pt tgt t c = some (pt', tgt', t', c') →
      tgt'.Canon
  | [], pt, tgt, t, c, pt', tgt', t', c', htg, h => by
    simp only [TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]; exact htg
  | m :: ms, pt, tgt, t, c, pt', tgt', t', c', htg, h => by
    rw [TowerExec.foldRounds] at h
    cases hadv : advance H m tgt t with
    | none => rw [hadv] at h; cases h
    | some r =>
      rw [hadv] at h
      have hr_c : r.2.1.Canon := by
        unfold advance at hadv
        by_cases hm1 : (canon m.1 && canon m.2) = true
        · simp only [hm1, ite_true] at hadv
          by_cases hm2 : canon (Tr.challengeFp2 H (Tr.absorbFp2 H t (ascii "b6b-source-fold-round") [m.1, m.2])).1 = true
          · simp only [hm2, ite_true, Option.some.injEq] at hadv
            rw [← hadv]
            exact Fp2.canon_add _ _
          · simp [hm2] at hadv
        · simp [hm1] at hadv
      exact foldRounds_canon_tgt H ms (pt ++ [r.1]) r.2.1 r.2.2 (shrink c r.1) pt' tgt' t' c' hr_c h

theorem srcCol_canon (rowW : List Fp2) (rows : ℕ) (words : List Fp) (fu : Fp2 × Fp2)
    (hw : ∀ w ∈ words, w.Canon) (h : srcCol rowW rows words = some fu) :
    fu.1.Canon ∧ fu.2.Canon := by
  unfold srcCol at h
  split_ifs at h with hlen
  simp only [Option.some.injEq] at h
  rw [← h]
  refine ⟨?_, ?_⟩
  · have hfold : ∀ (xs : List (Fp2 × Fp)) (s : Fp2), s.Canon →
        (xs.foldl (fun s x => s.add (x.1.mulBase x.2)) s).Canon := by
      intro xs
      induction xs with
      | nil => intro s hs; exact hs
      | cons x xs ih =>
        intro s hs
        exact ih _ (Fp2.canon_add _ _)
    exact hfold _ Fp2.zero (by decide)
  · have h0 : (words.getD rows Fp.zero).Canon := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : words[rows]? with
      | none => simp; decide
      | some w => exact hw w (List.mem_of_getElem? hget)
    have h1 : (words.getD (rows + 1) Fp.zero).Canon := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : words[rows + 1]? with
      | none => simp; decide
      | some w => exact hw w (List.mem_of_getElem? hget)
    exact ⟨h0, h1⟩

theorem srcCols_canon (H : HIn → Dig) (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)),
      srcCols H tags sJ root point pos cols = some gens →
      ∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon := by
  intro pos cols gens h
  unfold srcCols at h
  have haux : ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (xs.mapM fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticate H tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) = some gens →
      ∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon := by
    intro xs
    induction xs with
    | nil =>
      intro gens h'; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
      rw [← h']; intro g hg; cases hg
    | cons x xs ih =>
      intro gens h'
      simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Pure.pure,
        Option.some.injEq] at h'
      rcases h' with ⟨y, hy, ys, hys, rfl⟩
      simp only [Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.some.injEq] at hy
      rcases hy with ⟨hx1, hauth, fu, hfu, rfl⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · have hauth' : x.2.pos < sJ.domain ∧
            (x.2.col.words.all fun w => decide (w.v.toNat < P64.toNat)) = true := by
          unfold authenticate at hauth
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hauth
          rw [hx1] at hauth
          exact ⟨hauth.1.1.1.1, hauth.1.2⟩
        have hw : ∀ w ∈ x.2.col.words, w.Canon := fun w hw' =>
          of_decide_eq_true ((List.all_eq_true.mp hauth'.2) w hw')
        have hfuc := srcCol_canon ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words fu hw hfu
        have hdom : sJ.domain = 2 ^ 20 := rfl
        refine ⟨by omega, hfuc.1, hfuc.2⟩
      · exact ih ys hys g hg'
  exact haux (pos.zip cols) gens h

/-- Fold-round chain items `[absIt, sqIt]` for a prefix `ms` of fold rounds. -/
def foldRoundPairIts {L : ℕ} (kJ : Option Dig) (c0 : UInt64) (hb_len : 101 ≤ L) :
    List (Fp2 × Fp2) → List (ItF R_J Ks_J L)
  | [] => []
  | m :: ms =>
    let absIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
      ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩,
        by
          have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
          have h2 : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by
            rw [flatMap_fp2_toBytes_length]; rfl
          simp only [TItem.len]; omega,
        by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    let sqIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.squeeze c0),
      ⟨trivial, by simp only [TItem.len]; omega, by simp [rekeyShaped]⟩⟩, trivial⟩
    [absIt, sqIt] ++ foldRoundPairIts kJ (c0 + 1) hb_len ms

theorem traceFoldPairsBack_of_chain {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) {P : List (QB L × Dig)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) (kJ : Option Dig) (hb_len : 101 ≤ L) :
    ∀ (ms : List (Fp2 × Fp2)) (c0 : UInt64) (d_start : Dig),
      (∀ m ∈ ms, m.1.Canon ∧ m.2.Canon) →
      (∀ q ∈ chainSegQs C H d_start (foldRoundPairIts kJ c0 hb_len ms), q ∈ P.map Prod.fst) →
      ∃ fds, fds.length = ms.length ∧
        (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).2 =
          (match fds.getLast? with | some d => d | none => d_start) ∧
        traceFoldPairsBack C P ms.length
          (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).2 =
          some (ms, fds, d_start) := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil =>
    intro c0 d_start _ _
    exact ⟨[], rfl, rfl, rfl⟩
  | append_singleton ms m ih =>
    intro c0 d_start hm_c hqs
    have hsplit_its : foldRoundPairIts (L := L) kJ c0 hb_len (ms ++ [m]) =
        foldRoundPairIts kJ c0 hb_len ms ++
          foldRoundPairIts kJ (c0 + UInt64.ofNat ms.length) hb_len [m] := by
      clear ih hm_c hqs
      induction ms generalizing c0 with
      | nil => simp [foldRoundPairIts]
      | cons x xs ihx =>
        have hc : c0 + 1 + UInt64.ofNat xs.length = c0 + UInt64.ofNat (xs.length + 1) := by
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, show ∀ n, (UInt64.ofNat n).toNat = n % 2 ^ 64 from fun _ => rfl,
            show (1 : UInt64).toNat = 1 from rfl]
          omega
        have h := ihx (c0 + 1)
        rw [hc] at h
        simp only [List.cons_append, foldRoundPairIts, List.append_assoc]
        exact congrArg (fun tl => _ :: _ :: tl) h
    rw [hsplit_its, chainSegQs_append] at hqs
    have hqs_pre : ∀ q ∈ chainSegQs C H d_start (foldRoundPairIts kJ c0 hb_len ms), q ∈ P.map Prod.fst :=
      fun q hq => hqs q (List.mem_append_left _ hq)
    have hms_c : ∀ m' ∈ ms, m'.1.Canon ∧ m'.2.Canon := fun m' hm' => hm_c m' (List.mem_append_left _ hm')
    obtain ⟨fds, hfds_len, _, htb_pre⟩ := ih c0 d_start hms_c hqs_pre
    let d_prev := (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).2
    let absIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.absorb (ascii "b6b-source-fold-round")
        ([m.1, m.2].flatMap Fp2.toBytes)),
      ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩,
        by
          have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
          have h2 : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by
            rw [flatMap_fp2_toBytes_length]; rfl
          simp only [TItem.len]; omega,
        by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    let sqIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.squeeze (c0 + UInt64.ofNat ms.length)),
      ⟨trivial, by simp only [TItem.len]; omega, by simp [rekeyShaped]⟩⟩, trivial⟩
    have hlast_its : foldRoundPairIts (L := L) kJ (c0 + UInt64.ofNat ms.length) hb_len [m] = [absIt, sqIt] := rfl
    rw [hsplit_its, chainSeg_append, hlast_its]
    change ∃ fds', _ ∧ (chainSeg C H [] d_prev [absIt, sqIt]).2 = _ ∧
      traceFoldPairsBack C P (ms ++ [m]).length (chainSeg C H [] d_prev [absIt, sqIt]).2 = _
    let d_mid := H (C.link d_prev absIt)
    let d_end := H (C.link d_mid sqIt)
    have hseg_end : (chainSeg C H [] d_prev [absIt, sqIt]).2 = d_end := rfl
    have hq_abs : C.link d_prev absIt ∈ P.map Prod.fst :=
      hqs _ (List.mem_append_right _ List.mem_cons_self)
    have hq_sq : C.link d_mid sqIt ∈ P.map Prod.fst :=
      hqs _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hfp_abs : findPre P d_mid = some (C.link d_prev absIt) := by
      refine ChainEnc.findPre_of_noColl H hP hq_abs fun a ha hne => ?_
      rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
      rcases List.mem_map.mp hq_abs with ⟨eb, heb, heb1⟩
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have h2 := hP eb heb; rw [heb1] at h2
      rw [← hP ea hea, ← h2]; exact hnc ea hea eb heb hne'
    have hfp_sq : findPre P d_end = some (C.link d_mid sqIt) := by
      refine ChainEnc.findPre_of_noColl H hP hq_sq fun a ha hne => ?_
      rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
      rcases List.mem_map.mp hq_sq with ⟨eb, heb, heb1⟩
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have h2 := hP eb heb; rw [heb1] at h2
      rw [← hP ea hea, ← h2]; exact hnc ea hea eb heb hne'
    refine ⟨fds ++ [d_end], by simp [hfds_len], by simp [hseg_end], ?_⟩
    rw [hseg_end, List.length_append, List.length_singleton]
    unfold traceFoldPairsBack
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [hfp_sq]; dsimp only; rw [C.ldec_link]; dsimp only
    rw [hfp_abs]; dsimp only; rw [C.ldec_link]; dsimp only
    simp only [sqIt, absIt, guard, ite_true]
    have hm_self := hm_c m (List.mem_append_right _ List.mem_cons_self)
    rw [decFoldPair_fpB m.1 m.2 hm_self.1 hm_self.2]; dsimp only
    rw [htb_pre]; rfl

theorem traceFromAfterEps_of_chain {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) (P : List (QB L × Dig))
    (hP : ∀ e ∈ P, e.2 = H e.1) (hnc : NoCollL P)
    (kJ key root oAnc : Dig) (oCnt : UInt64) (wc : List SiteJ) (ws : List Dig)
    (tgt maskSum : Fp2) (d_ch0 d_ch d_mask : Dig)
    {hb_ch : ∀ o ∈ jointChildOps kJ key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩,
      match o with | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | Op.squeeze => 48 ≤ L}
    (childIts : List (ItF R_J Ks_J L))
    (hchild_eq : childIts = opsToIts (L := L) (some kJ)
      (jointChildOps kJ key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)
    (hch_seg : (chainSeg C H [] d_ch0 childIts).2 = d_ch)
    (hch_sub : ∀ q ∈ chainSegQs C H d_ch0 childIts, q ∈ P.map Prod.fst)
    {hb_mk : ∀ o ∈ [Op.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
       Op.absorb (ascii "joint-classifier-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)],
      match o with | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | Op.squeeze => 48 ≤ L}
    (maskIts : List (ItF R_J Ks_J L))
    (hmask_eq : maskIts = opsToIts (L := L) (some kJ)
      [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
       .absorb (ascii "joint-classifier-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)] hb_mk)
    (hmask_seg : (chainSeg C H [] d_ch maskIts).2 = d_mask)
    (hmask_sub : ∀ q ∈ chainSegQs C H d_ch maskIts, q ∈ P.map Prod.fst)
    (epsIt : ItF R_J Ks_J L) (heps_it : epsIt.1.1 = .std (some kJ) (.squeeze 0))
    (heps_sub : C.link d_mask epsIt ∈ P.map Prod.fst)
    (htb_bind : traceBindFromOuterAnchor C P oAnc = some (ws, root, wc)) :
    traceFromAfterEps C P (H (C.link d_mask epsIt)) =
      some (key, oAnc, oCnt, root, ws, wc, [tgt].flatMap Fp2.toBytes, [maskSum].flatMap Fp2.toBytes,
        H (C.link d_mask epsIt)) := by
  have htb_eps : traceBackStep C P 1 (H (C.link d_mask epsIt)) = some ([(epsIt, H (C.link d_mask epsIt))], d_mask) := by
    simpa [chainSeg, chainSegQs] using traceBackStep_chain C H hP hnc d_mask [epsIt]
      (fun q hq => by simp only [chainSegQs, List.mem_singleton] at hq; rw [hq]; exact heps_sub)
  have htb_mk := traceBackStep_chain C H hP hnc d_ch maskIts hmask_sub
  rw [hmask_eq] at htb_mk
  have hlen_mk : (opsToIts (L := L) (some kJ)
      [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
       .absorb (ascii "joint-classifier-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)] hb_mk).length = 2 := rfl
  rw [hlen_mk, ← hmask_eq, hmask_seg] at htb_mk
  have habs_mk := absPairsOf_chainSeg_opsToIts C H (some kJ)
    [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
     .absorb (ascii "joint-classifier-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)]
    hb_mk (by intro o ho; rcases List.mem_cons.mp ho with rfl | ho; exact ⟨_, _, rfl⟩; rcases List.mem_singleton.mp ho with rfl; exact ⟨_, _, rfl⟩)
    d_ch
  rw [← hmask_eq] at habs_mk
  have htb_ch := traceBackStep_chain C H hP hnc d_ch0 childIts hch_sub
  rw [hchild_eq] at htb_ch
  have hlen_ch : (opsToIts (L := L) (some kJ)
      (jointChildOps kJ key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch).length = 8 := rfl
  rw [hlen_ch, ← hchild_eq, hch_seg] at htb_ch
  have habs_ch := absPairsOf_chainSeg_opsToIts C H (some kJ)
    (jointChildOps kJ key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch
    (by intro o ho; simp only [jointChildOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)
    d_ch0
  rw [← hchild_eq] at habs_ch
  unfold traceFromAfterEps
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [htb_eps]; dsimp only
  have hsq_eps : sqDigsOf [(epsIt, H (C.link d_mask epsIt))] = some [H (C.link d_mask epsIt)] := by
    simp [sqDigsOf, heps_it, Pure.pure, Bind.bind, Option.bind]
  rw [hsq_eps]; dsimp only
  rw [htb_mk]; dsimp only
  rw [habs_mk]; dsimp only
  simp only [opsToPairs, List.filterMap_cons, List.filterMap_nil]
  rw [decMaskOps_ops]; dsimp only
  rw [htb_ch]; dsimp only
  rw [habs_ch]; dsimp only
  have hdc := decChildOps_ops kJ key root ⟨oAnc, oCnt, some key⟩
  rw [hdc]; dsimp only
  rw [htb_bind]; rfl

theorem fin8_telescope (P : ℕ → Prop) (h0 : ¬ P 0) (h8 : P 8) :
    ∃ j : Fin 8, ¬ P j.1 ∧ P (j.1 + 1) := by
  by_cases h1 : P 1
  · exact ⟨0, h0, h1⟩
  · by_cases h2 : P 2
    · exact ⟨1, h1, h2⟩
    · by_cases h3 : P 3
      · exact ⟨2, h2, h3⟩
      · by_cases h4 : P 4
        · exact ⟨3, h3, h4⟩
        · by_cases h5 : P 5
          · exact ⟨4, h4, h5⟩
          · by_cases h6 : P 6
            · exact ⟨5, h5, h6⟩
            · by_cases h7 : P 7
              · exact ⟨6, h6, h7⟩
              · exact ⟨7, h7, h8⟩

/-! #### `projectWide`, `bindJointOC`, and `firstJointOC` chain decompositions -/

theorem projectWide_site_props {c : ZK60.J.Census} {wc : List SiteJ}
    (h : ZK60.Lib.SegmentRun.JHonest.WideExec.projectWide c = some wc) :
    wc.length = 54 ∧
      ∀ p ∈ wc.zipIdx,
        p.1.layoutOk = true ∧
          p.1.kind = some p.2 ∧
            canon p.1.value = true ∧
              p.1.terms.length ≤ 3 ∧
                ∀ m ∈ p.1.terms,
                  m.row < 2 ^ 64 ∧ m.column < 2 ^ 64 ∧ m.log ≤ 19 ∧ m.coef.Canon ∧
                    ∀ pt : List Fp2, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, x.Canon := by
  unfold ZK60.Lib.SegmentRun.JHonest.WideExec.projectWide at h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    subst h
    have hlen : c.length = 54 := hc.1
    refine ⟨by simp [hlen], ?_⟩
    have hall : ∀ q ∈ c.zipIdx, ZK60.J.SiteClaimOk q.2 q.1.1 q.1.2 := by
      have hci := hc.2
      unfold ZK60.Lib.SegmentRun.JHonest.WideExec.censusIsIndexed at hci
      rw [List.all_eq_true] at hci
      intro q hq
      exact of_decide_eq_true (hci q hq)
    intro p hp
    have hzip : (c.map ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite).zipIdx =
        c.zipIdx.map fun q => (ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite q.1, q.2) := by
      clear hc hall hlen hp
      suffices ∀ (xs : List (ℕ × ZK60.J.TermClaim)) (k : ℕ),
          (xs.map ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite).zipIdx k =
            (xs.zipIdx k).map fun q => (ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite q.1, q.2) from
        this c 0
      intro xs
      induction xs with
      | nil => intro k; rfl
      | cons x xs ih =>
        intro k
        simp only [List.map_cons, List.zipIdx_cons, ih (k + 1)]
    rw [hzip, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hok := hall q hq
    rcases hok with ⟨⟨hlog, hs, hoff1, hoff2, hptlen, hmcan, hmne, hccan, hvcan, hptcan⟩, _⟩
    have hq2_lt : q.2 < 54 := by
      have hidx := List.mem_zipIdx hq
      omega
    have hrow_eq : q.1.1 = q.2 := hs
    have hwidth : ZK60.J.width = 2 ^ 19 := by decide +kernel
    have hplanes : ZK60.J.planes = 27 := by decide +kernel
    have hfromW2 : ∀ w : ZK60.J.Word2, ZK60.J.canonical w → (ZK60.J.Run.fromW2 w).Canon := by
      intro w hw
      have hw0 : w.1 < P64.toNat := hw.1
      have hw1 : w.2 < P64.toNat := hw.2
      have hpg : P64.toNat = gP := rfl
      have hp64 : P64.toNat < 2 ^ 64 := by decide +kernel
      simp only [ZK60.J.Run.fromW2, Fp2.Canon, Fp.Canon, UInt64.toNat_ofNat']
      refine ⟨?_, ?_⟩ <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    have hv_can : canon (ZK60.J.Run.fromW2 q.1.2.value) = true :=
      (canon_iff _).mpr (hfromW2 _ hvcan)
    have hlog19 : q.1.2.logSize ≤ 19 := by
      rw [hwidth] at hlog
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlog
    have hw_off : ZK60.J.wideOffset q.2 q.1.2 < 2 ^ 64 * 2 ^ 19 := by
      unfold ZK60.J.wideOffset ZK60.J.siteRow
      rw [hwidth] at hoff2 ⊢
      have hsr : q.2 / 2 ≤ 26 := by omega
      have hsr2 : q.2 / 2 * 2 ^ 19 ≤ 26 * 2 ^ 19 := Nat.mul_le_mul_right _ hsr
      have hoff3 : q.1.2.offset < 2 ^ 19 := by
        have : 1 ≤ 2 ^ q.1.2.logSize := Nat.one_le_pow _ _ (by decide)
        omega
      omega
    have hmp : (ZK60.J.maskPair q.2).1 < 2 ^ 64 * 2 ^ 19 ∧ (ZK60.J.maskPair q.2).2 < 2 ^ 64 * 2 ^ 19 := by
      unfold ZK60.J.maskPair
      rw [hplanes, hwidth]
      omega
    refine ⟨rfl, ?_, hv_can, by simp [ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite], ?_⟩
    · simp [ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite, hs]
    · intro m hm
      simp only [ZK60.Lib.SegmentRun.JHonest.WideExec.projectSite, List.mem_cons, List.mem_nil_iff,
        or_false] at hm
      rcases hm with rfl | rfl | rfl
      · simp only [ZK60.J.Run.termJ]
        refine ⟨?_, ?_, hlog19, ?_, ?_⟩
        · rw [hrow_eq, hwidth]; exact Nat.div_lt_of_lt_mul (by rw [← hwidth]; exact hw_off)
        · rw [hwidth]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        · exact Fp2.canon_mul _ _
        · intro pt hpt
          simp only [Option.some.injEq] at hpt
          subst hpt
          refine ⟨by simp [hptlen], fun x hx => ?_⟩
          rcases List.mem_map.mp hx with ⟨wx, hwx, rfl⟩
          exact hfromW2 wx (hptcan wx hwx)
      · simp only [ZK60.J.Run.termJ]
        refine ⟨?_, ?_, by decide, hfromW2 _ hmcan, fun pt hpt => by cases hpt⟩
        · rw [hrow_eq, hwidth]; exact Nat.div_lt_of_lt_mul (by rw [← hwidth]; exact hmp.1)
        · rw [hwidth]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      · simp only [ZK60.J.Run.termJ]
        refine ⟨?_, ?_, by decide, Fp2.canon_mul _ _, fun pt hpt => by cases hpt⟩
        · rw [hrow_eq, hwidth]; exact Nat.div_lt_of_lt_mul (by rw [← hwidth]; exact hmp.2)
        · rw [hwidth]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem chainSeg_acc_eq {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) :
    ∀ (its : List (ItF R_J Ks_J L)) (acc : List (ItF R_J Ks_J L × Dig)) (d0 : Dig),
      chainSeg C H acc d0 its = (acc ++ (chainSeg C H [] d0 its).1, (chainSeg C H [] d0 its).2) := by
  intro its
  induction its with
  | nil => intro acc d0; simp [chainSeg]
  | cons it its ih =>
    intro acc d0
    simp only [chainSeg, List.nil_append]
    rw [ih (acc ++ [(it, H (C.link d0 it))]) (H (C.link d0 it))]
    rw [ih [(it, H (C.link d0 it))] (H (C.link d0 it))]
    simp [List.append_assoc]

theorem chainSeg_cons_eq {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (it : ItF R_J Ks_J L) (its : List (ItF R_J Ks_J L)) (d0 : Dig) :
    chainSeg C H [] d0 (it :: its) =
      let d1 := H (C.link d0 it)
      ((it, d1) :: (chainSeg C H [] d1 its).1, (chainSeg C H [] d1 its).2) := by
  simp only [chainSeg, List.nil_append]
  rw [chainSeg_acc_eq C H its [(it, H (C.link d0 it))] (H (C.link d0 it))]
  rfl

theorem squeezeMsg_len_eq (st : Dig) (c : UInt64) : (squeezeMsg st c).length = 47 := by
  simp only [squeezeMsg, List.length_append, le64, leBytes_length, show st.toList.length = 32 by simp,
    show squeezeTag.length = 7 by decide +kernel]

theorem link_squeezeIt_eq {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) (G : QB L → Dig) (t : Tr) :
    C.link t.state (squeezeIt hL48 t.key t.counter) =
        (t.key, ⟨squeezeMsg t.state t.counter, by rw [squeezeMsg_len_eq]; omega⟩) ∧
      G (C.link t.state (squeezeIt hL48 t.key t.counter)) = (Tr.squeeze (liftH G) t).2.state := by
  have h1 := hC_link t.state (squeezeIt hL48 t.key t.counter)
  have hq : C.link t.state (squeezeIt hL48 t.key t.counter) =
      (t.key, ⟨squeezeMsg t.state t.counter, by rw [squeezeMsg_len_eq]; omega⟩) := by
    apply Prod.ext
    · exact h1.1
    · apply Subtype.ext; exact h1.2
  refine ⟨hq, ?_⟩
  rw [hq]
  simp only [Tr.squeeze, liftH, squeezeMsg_len_eq, show 47 ≤ L by omega, dite_true]

theorem sqDigsOf_squeezeIt {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c : UInt64) (d : Dig)
    (rest : List (ItF R_J Ks_J L × Dig)) :
    sqDigsOf ((squeezeIt hL48 k c, d) :: rest) = Option.map (d :: ·) (sqDigsOf rest) := by
  simp only [sqDigsOf, squeezeIt]

theorem sqRangeIts_succ_cons {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (n : ℕ) :
    sqRangeIts hL48 k c0 (n + 1) =
      squeezeIt hL48 k c0 :: sqRangeIts hL48 k (c0 + 1) n := by
  simp only [sqRangeIts, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  rw [show (c0 + UInt64.ofNat 0 : UInt64) = c0 from by simp [show UInt64.ofNat 0 = 0 from rfl]]
  refine congrArg (squeezeIt hL48 k c0 :: ·) (List.map_congr_left fun j _ => ?_)
  have hc : c0 + UInt64.ofNat (j + 1) = c0 + 1 + UInt64.ofNat j := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
    omega
  simp only [squeezeIt, hc]

theorem sqRangeIts_add {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) :
    ∀ (a b : ℕ), sqRangeIts hL48 k c0 (a + b) =
      sqRangeIts hL48 k c0 a ++ sqRangeIts hL48 k (c0 + UInt64.ofNat a) b
  | 0, b => by
    simp [sqRangeIts, show UInt64.ofNat 0 = 0 from rfl]
  | a + 1, b => by
    rw [Nat.add_right_comm, sqRangeIts_succ_cons, sqRangeIts_succ_cons, List.cons_append,
      sqRangeIts_add hL48 k (c0 + 1) a b]
    have hc : c0 + 1 + UInt64.ofNat a = c0 + UInt64.ofNat (a + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
      omega
    rw [hc]

theorem chainSeg_sqRangeIts {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) (hL48 : 48 ≤ L) :
    ∀ (n : ℕ) (k : Option Dig) (c0 : UInt64) (d0 : Dig),
      (chainSeg C H [] d0 (sqRangeIts hL48 k c0 n)).1.length = n ∧
        sqDigsOf (chainSeg C H [] d0 (sqRangeIts hL48 k c0 n)).1 =
          some ((chainSeg C H [] d0 (sqRangeIts hL48 k c0 n)).1.map Prod.snd) := by
  intro n
  induction n with
  | zero =>
    intro k c0 d0
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro k c0 d0
    rw [sqRangeIts_succ_cons, chainSeg_cons_eq]
    have ih' := ih k (c0 + 1) (H (C.link d0 (squeezeIt hL48 k c0)))
    refine ⟨by simp [ih'.1], ?_⟩
    rw [sqDigsOf_squeezeIt, ih'.2]
    rfl

theorem jcDrawFieldsOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) :
    ∀ (n : ℕ) (t : Tr) (z : Bool) (ws : List Fp2) (t' : Tr),
      drawFields (liftH G) t n z = some (ws, t') →
      (OC.runLog G (jcDrawFieldsOC t n z)).2 =
          chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter n) ∧
        t'.state = (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter n)).2 ∧
        t'.key = t.key ∧
        t'.counter = t.counter + UInt64.ofNat n ∧
        ws = ((chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter n)).1.map Prod.snd).map challengeFp2Of := by
  intro n
  induction n with
  | zero =>
    intro t z ws t' h
    simp only [drawFields, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h0 : jcDrawFieldsOC (L := L) t 0 z = OC.ret (some ([], t)) :=
      JRunSoundClosure.TermPrim.jcDrawFieldsOC.eq_1 t z
    rw [h0]
    have hc0 : t.counter + UInt64.ofNat 0 = t.counter := by
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    refine ⟨?_, rfl, rfl, hc0.symm, rfl⟩
    simp [sqRangeIts, chainLogSeg, OC.runLog]
  | succ n ih =>
    intro t z ws t' h
    rw [drawFields] at h
    cases hdf : drawField (liftH G) t z with
    | none => rw [hdf] at h; simp at h
    | some r1 =>
      rw [hdf] at h
      dsimp only at h
      cases htl : drawFields (liftH G) r1.2 n z with
      | none => rw [htl] at h; simp at h
      | some r2 =>
        rw [htl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hdr1 := LaterExec.drawField_eq (H := liftH G) t z r1.1 r1.2 hdf
        have r1_val : r1.1 = challengeFp2Of (Tr.squeeze (liftH G) t).1 := hdr1.1
        have hsq_state : r1.2.state = (Tr.squeeze (liftH G) t).2.state := congrArg Tr.state hdr1.2
        have hsq_key : r1.2.key = t.key := by rw [hdr1.2]; rfl
        have hsq_ctr : r1.2.counter = t.counter + 1 := by rw [hdr1.2]; rfl
        have hd_log := jcDrawFieldOC_chainSeg C G hC_link hL48 t z
        have hd_run : OC.run G (jcDrawFieldOC t z) = some r1 := by
          rw [jcDrawFieldOC_run]; exact hdf
        have ih' := ih r1.2 z r2.1 r2.2 htl
        rw [hsq_key, hsq_ctr] at ih'
        rw [JRunSoundClosure.TermPrim.jcDrawFieldsOC.eq_2 t z n, OC.runLog_bind, hd_log.1, hd_run]
        dsimp only
        rw [OC.runLog_bind, ih'.1]
        simp only [OC.runLog, List.append_nil]
        have hlk := (link_squeezeIt_eq C hC_link hL48 G t).2
        have hst1 : (chainSeg C G [] t.state [squeezeIt hL48 t.key t.counter]).2 = r1.2.state := by
          change G (C.link t.state (squeezeIt hL48 t.key t.counter)) = r1.2.state
          rw [hlk, hsq_state]
        have hg1 : G (C.link t.state (squeezeIt hL48 t.key t.counter)) = r1.2.state := by
          rw [hlk, hsq_state]
        rw [sqRangeIts_succ_cons,
          show squeezeIt hL48 t.key t.counter :: sqRangeIts hL48 t.key (t.counter + 1) n =
            [squeezeIt hL48 t.key t.counter] ++ sqRangeIts hL48 t.key (t.counter + 1) n from rfl,
          chainLogSeg_append, chainSeg_append,
          chainSeg_acc_eq C G (sqRangeIts hL48 t.key (t.counter + 1) n) _ _,
          hst1]
        dsimp only
        refine ⟨rfl, ih'.2.1, ih'.2.2.1, ?_, ?_⟩
        · rw [ih'.2.2.2.1, UInt64.add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, show (1 : UInt64).toNat = 1 from rfl]
          rw [Nat.add_comm 1 n]
        · simp only [chainSeg, List.nil_append, List.map_append, List.map_cons, List.map_nil,
            List.cons_append, hg1, r1_val, show (Tr.squeeze (liftH G) t).1 = r1.2.state from hsq_state.symm,
            ih'.2.2.2.2]

theorem jcFoldRoundsOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL101 : 101 ≤ L) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2)
      (point : List Fp2) (ptarget : Fp2) (t' : Tr) (c' : List Fp2),
      TowerExec.foldRounds (liftH G) ms pt tgt t c = some (point, ptarget, t', c') →
      (∀ m ∈ ms, m.1.Canon ∧ m.2.Canon) ∧
        (OC.runLog G (jcFoldRoundsOC ms pt tgt t c)).2 =
          chainLogSeg C G t.state (foldRoundPairIts t.key t.counter hL101 ms) ∧
        t'.state = (chainSeg C G [] t.state (foldRoundPairIts t.key t.counter hL101 ms)).2 ∧
        t'.key = t.key ∧
        t'.counter = t.counter + UInt64.ofNat ms.length ∧
        sqDigsOf ((chainSeg C G [] t.state (foldRoundPairIts t.key t.counter hL101 ms)).1.filter
          fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false) =
          some (foldDigs (liftH G) ms t) := by
  intro ms
  induction ms with
  | nil =>
    intro pt tgt t c point ptarget t' c' h
    simp only [TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have h0 : jcFoldRoundsOC (L := L) [] pt tgt t c = OC.ret (some (pt, tgt, t, c)) :=
      JRunSoundClosure.TermPrim.jcFoldRoundsOC.eq_1 pt tgt t c
    rw [h0]
    refine ⟨(fun m hm => by cases hm), by simp [foldRoundPairIts, chainLogSeg, OC.runLog],
      rfl, rfl, (by simp [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]), rfl⟩
  | cons m ms ih =>
    intro pt tgt t c point ptarget t' c' h
    rw [TowerExec.foldRounds] at h
    cases hadv : advance (liftH G) m tgt t with
    | none => rw [hadv] at h; simp at h
    | some r =>
      rw [hadv] at h
      dsimp only at h
      have hadv' := hadv
      unfold advance at hadv'
      by_cases hm1 : (canon m.1 && canon m.2) = true
      · simp only [hm1, ite_true] at hadv'
        by_cases hm2 : canon (Tr.challengeFp2 (liftH G) (Tr.absorbFp2 (liftH G) t (ascii "b6b-source-fold-round") [m.1, m.2])).1 = true
        · simp only [hm2, ite_true, Option.some.injEq] at hadv'
          have hm1_c : m.1.Canon ∧ m.2.Canon := by
            simp only [Bool.and_eq_true, canon_iff] at hm1; exact hm1
          have hrd : r.2.2 = (Tr.challengeFp2 (liftH G) (Tr.absorbFp2 (liftH G) t (ascii "b6b-source-fold-round") [m.1, m.2])).2 := by
            rw [← hadv']
          have ih' := ih (pt ++ [r.1]) r.2.1 r.2.2 (shrink c r.1) point ptarget t' c' h
          have hstep_log : jcFoldRoundsOC (L := L) (m :: ms) pt tgt t c =
              (JRunSoundClosure.TermPrim.jcAdvanceOC m tgt t).bind fun o =>
                match o with
                | some (x, tgt', t') => jcFoldRoundsOC ms (pt ++ [x]) tgt' t' (shrink c x)
                | none => OC.ret none :=
            JRunSoundClosure.TermPrim.jcFoldRoundsOC.eq_2 pt tgt t c m ms
          have h_adv_run : OC.run G (JRunSoundClosure.TermPrim.jcAdvanceOC m tgt t) = some r := by
            rw [JRunSoundClosure.TermPrim.jcAdvanceOC_run]; exact hadv
          have hlen_ab : (ascii "b6b-source-fold-round").length < 2 ^ 64 ∧
              ([m.1, m.2].flatMap Fp2.toBytes).length < 2 ^ 64 ∧
              48 + (ascii "b6b-source-fold-round").length + ([m.1, m.2].flatMap Fp2.toBytes).length ≤ L := by
            have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
            have h2 : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
            omega
          have h_adv_log : (OC.runLog G (JRunSoundClosure.TermPrim.jcAdvanceOC m tgt t)).2 =
              chainLogSeg C G t.state (foldRoundPairIts t.key t.counter hL101 [m]) := by
            unfold JRunSoundClosure.TermPrim.jcAdvanceOC
            simp only [hm1, ite_true]
            have hab_cs := jcAbOC_chainSeg C G hC_link t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes) hlen_ab
            rw [OC.runLog_bind, hab_cs.1, JRunSoundClosure.SlotRep.jcAbOC_run, OC.runLog_bind]
            set t1 := Tr.absorb (liftH G) t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)
            have hsq_len : (squeezeMsg t1.state t1.counter).length ≤ L := by rw [squeezeMsg_len_eq]; omega
            have hsq_log : (OC.runLog G (JRunSoundClosure.SlotRep.jcSqOC t1)).2 =
                chainLogSeg C G t1.state [squeezeIt (by omega : 48 ≤ L) t1.key t1.counter] := by
              unfold JRunSoundClosure.SlotRep.jcSqOC
              simp only [hsq_len, dite_true, OC.runLog, chainLogSeg]
              rw [(link_squeezeIt_eq C hC_link (by omega : 48 ≤ L) G t1).1]
            have ht1_key : t1.key = t.key := rfl
            have ht1_ctr : t1.counter = t.counter := rfl
            rw [hsq_log, ht1_key, ht1_ctr]
            simp only [OC.runLog, List.append_nil]
            have hst_mid : (chainSeg C G [] t.state
                [⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
                  ⟨⟨hlen_ab.1, hlen_ab.2.1⟩, hlen_ab.2.2, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩]).2 = t1.state := by
              have h_jops := jOpsOC_chainSeg C G hC_link
                [.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)] t
                (fun o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; exact hlen_ab)
              simpa [t1, runOps, opsToItsAt] using h_jops.2.1.symm
            change chainLogSeg C G t.state [⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
                  ⟨⟨hlen_ab.1, hlen_ab.2.1⟩, hlen_ab.2.2, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩] ++
                chainLogSeg C G t1.state [squeezeIt (by omega : 48 ≤ L) t.key t.counter] =
              chainLogSeg C G t.state [⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
                  ⟨⟨hlen_ab.1, hlen_ab.2.1⟩, hlen_ab.2.2, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩,
                squeezeIt (by omega : 48 ≤ L) t.key t.counter]
            rw [show [⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
                  ⟨⟨hlen_ab.1, hlen_ab.2.1⟩, hlen_ab.2.2, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩,
                squeezeIt (by omega : 48 ≤ L) t.key t.counter] =
              [⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)),
                  ⟨⟨hlen_ab.1, hlen_ab.2.1⟩, hlen_ab.2.2, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩] ++
                [squeezeIt (by omega : 48 ≤ L) t.key t.counter] from rfl,
              chainLogSeg_append, hst_mid]
          have hd1_eq : (chainSeg C G [] t.state (foldRoundPairIts t.key t.counter hL101 [m])).2 = r.2.2.state := by
            rw [hrd]
            simp only [Tr.challengeFp2, Tr.squeeze, Tr.absorbFp2, Tr.absorb, foldRoundPairIts, List.append_nil]
            rw [chainSeg_cons_eq]
            dsimp only
            rw [chainSeg_cons_eq]
            dsimp only [chainSeg]
            set abIt : ItF R_J Ks_J L := ⟨⟨.std t.key (.absorb (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)), _⟩, trivial⟩
            have h1 := hC_link t.state abIt
            have hlen_ab' : (absorbMsg t.state (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).length ≤ L := by
              simp only [absorbMsg, List.length_append, le64_length, List.length_cons, List.length_nil]
              have h1' : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
              have h2' : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
              have hst' : t.state.toList.length = 32 := by simp
              omega
            have h1' := h1.1
            have h2' := h1.2
            have hq1 : C.link t.state abIt = (t.key, ⟨absorbMsg t.state (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes), hlen_ab'⟩) := by
              apply Prod.ext
              · exact h1'
              · apply Subtype.ext; exact h2'
            have hd_mid : G (C.link t.state abIt) =
                (Tr.absorb (liftH G) t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)).state := by
              rw [hq1]
              simp only [Tr.absorb, liftH, hlen_ab', dite_true]
            change G (C.link (G (C.link t.state abIt)) (squeezeIt (by omega : 48 ≤ L) t.key t.counter)) = _
            rw [hd_mid]
            have hlk := (link_squeezeIt_eq C hC_link (by omega : 48 ≤ L) G
              (Tr.absorb (liftH G) t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes))).2
            simp only [Tr.squeeze, Tr.absorb, liftH, squeezeMsg_len_eq, show 47 ≤ L by omega, hlen_ab', dite_true] at hlk
            simp only [Tr.challengeFp2, Tr.absorbFp2, Tr.squeeze, Tr.absorb, liftH,
              squeezeMsg_len_eq, show 47 ≤ L by omega, hlen_ab', dite_true]
            exact hlk
          have hkey_r : r.2.2.key = t.key := by rw [hrd]; rfl
          have hctr_r : r.2.2.counter = t.counter + 1 := by rw [hrd]; rfl
          have hsplit_its : foldRoundPairIts (L := L) t.key t.counter hL101 (m :: ms) =
              foldRoundPairIts t.key t.counter hL101 [m] ++
                foldRoundPairIts t.key (t.counter + 1) hL101 ms := by
            simp [foldRoundPairIts]
          rw [hstep_log, OC.runLog_bind, h_adv_run, h_adv_log]
          dsimp only
          rw [← hd1_eq, hkey_r, hctr_r] at ih'
          rw [ih'.2.1, hsplit_its, chainLogSeg_append, chainSeg_append]
          have hcs_eq : ∀ d (a b : List (ItF R_J Ks_J L)),
              chainSeg C G (chainSeg C G [] d a).1 (chainSeg C G [] d a).2 b =
                ((chainSeg C G [] d a).1 ++ (chainSeg C G [] (chainSeg C G [] d a).2 b).1,
                  (chainSeg C G [] (chainSeg C G [] d a).2 b).2) := fun d a b =>
            chainSeg_acc_eq C G b _ _
          rw [hcs_eq]
          dsimp only
          refine ⟨fun x hx => ?_, rfl, ih'.2.2.1, ih'.2.2.2.1, ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hm1_c
            · exact ih'.1 x hx'
          · rw [ih'.2.2.2.2.1, UInt64.add_assoc]
            congr 1
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat', List.length_cons,
              show (1 : UInt64).toNat = 1 from rfl, Nat.add_mod_mod, Nat.mod_add_mod]
            rw [Nat.add_comm 1 ms.length]
          · have hseg_m : (chainSeg C G [] t.state (foldRoundPairIts t.key t.counter hL101 [m])).1.filter
                (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false) =
                [(squeezeIt (by omega) t.key t.counter, r.2.2.state)] := by
              simp only [foldRoundPairIts, List.append_nil]
              rw [chainSeg_cons_eq]
              dsimp only
              rw [chainSeg_cons_eq]
              dsimp only [chainSeg, List.filter]
              exact congrArg (fun d => [(squeezeIt (by omega) t.key t.counter, d)]) hd1_eq
            rw [List.filter_append, hseg_m, List.cons_append, List.nil_append]
            simp only [sqDigsOf, squeezeIt]
            rw [← hd1_eq, ih'.2.2.2.2.2, hd1_eq]
            simp [foldDigs, hrd, Tr.challengeFp2, Tr.squeeze, Tr.absorbFp2, Tr.absorb]
        · simp [hm2] at hadv'
      · simp [hm1] at hadv'

theorem jcIdxLoopOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) :
    ∀ (bound fuel rem : ℕ) (t : Tr) (acc pos : List ℕ) (t' : Tr),
      rem ≤ fuel → bound = 2 ^ 20 →
      ZK60.Exec.idxLoop (liftH G) bound fuel t rem acc = (pos, t') →
      let m := idxCnt fuel rem
      (OC.runLog G (JRunSoundClosure.TermPrim.jcIdxLoopOC bound fuel t rem acc)).2 =
          chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter m) ∧
        t'.state = (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter m)).2 ∧
        t'.key = t.key ∧
        t'.counter = t.counter + UInt64.ofNat m ∧
        pos.length = acc.length + rem := by
  intro bound fuel
  induction fuel with
  | zero =>
    intro rem t acc pos t' hrf _ hloop
    have hrem0 : rem = 0 := by omega
    subst hrem0
    have hl0 : ZK60.Exec.idxLoop (liftH G) bound 0 t 0 acc = (acc, t) :=
      ZK60.Exec.idxLoop.eq_1 (liftH G) bound t 0 acc
    have ho0 : JRunSoundClosure.TermPrim.jcIdxLoopOC (L := L) bound 0 t 0 acc = OC.ret (acc, t) :=
      JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_1 bound t 0 acc
    rw [hl0] at hloop
    rcases Prod.mk.inj hloop with ⟨rfl, rfl⟩
    rw [ho0]
    simp [idxCnt, sqRangeIts, chainLogSeg, chainSeg, OC.runLog, show UInt64.ofNat 0 = 0 from rfl]
  | succ fuel ih =>
    intro rem t acc pos t' hrf hb hloop
    have hl1 : ZK60.Exec.idxLoop (liftH G) bound (fuel + 1) t rem acc =
        if rem = 0 then (acc, t)
        else
          let r := Tr.squeeze (liftH G) t
          if rem ≤ 4 then (acc ++ List.take rem (List.map (fun c => leNat c &&& bound - 1) (chunks8 r.1)), r.2)
          else ZK60.Exec.idxLoop (liftH G) bound fuel r.2 (rem - 4)
            (acc ++ List.map (fun c => leNat c &&& bound - 1) (chunks8 r.1)) :=
      ZK60.Exec.idxLoop.eq_2 (liftH G) bound t rem acc fuel
    have ho1 : JRunSoundClosure.TermPrim.jcIdxLoopOC (L := L) bound (fuel + 1) t rem acc =
        if rem = 0 then OC.ret (acc, t)
        else
          (JRunSoundClosure.SlotRep.jcSqOC t).bind fun r =>
            if rem ≤ 4 then OC.ret (acc ++ List.take rem (List.map (fun c => leNat c &&& bound - 1) (chunks8 r.1)), r.2)
            else JRunSoundClosure.TermPrim.jcIdxLoopOC bound fuel r.2 (rem - 4)
              (acc ++ List.map (fun c => leNat c &&& bound - 1) (chunks8 r.1)) :=
      JRunSoundClosure.TermPrim.jcIdxLoopOC.eq_2 bound t rem acc fuel
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [hl1] at hloop; simp only [ite_true] at hloop
      rcases Prod.mk.inj hloop with ⟨rfl, rfl⟩
      rw [ho1]; simp [idxCnt, sqRangeIts, chainLogSeg, chainSeg, OC.runLog, show UInt64.ofNat 0 = 0 from rfl]
    · rw [hl1] at hloop; simp only [hrem0, ite_false] at hloop
      rw [ho1]; simp only [hrem0, ite_false]
      have hlk := link_squeezeIt_eq C hC_link hL48 G t
      have hsq_log : (OC.runLog G (JRunSoundClosure.SlotRep.jcSqOC t)).2 =
          chainLogSeg C G t.state [squeezeIt hL48 t.key t.counter] := by
        unfold JRunSoundClosure.SlotRep.jcSqOC
        have hlen_sq : (squeezeMsg t.state t.counter).length ≤ L := by
          rw [squeezeMsg_len_eq]; omega
        simp only [hlen_sq, dite_true, OC.runLog, chainLogSeg]
        rw [hlk.1]
      have hsq_run : OC.run G (JRunSoundClosure.SlotRep.jcSqOC t) = Tr.squeeze (liftH G) t :=
        JRunSoundClosure.SlotRep.jcSqOC_run G t
      have hsq_st : (chainSeg C G [] t.state [squeezeIt hL48 t.key t.counter]).2 = (Tr.squeeze (liftH G) t).2.state := by
        change G (C.link t.state (squeezeIt hL48 t.key t.counter)) = _
        exact hlk.2
      have hidx_unfold : idxCnt (fuel + 1) rem =
          if rem = 0 then 0 else if rem ≤ 4 then 1 else idxCnt fuel (rem - 4) + 1 := rfl
      rw [hidx_unfold]
      simp only [hrem0, ite_false]
      by_cases h4 : rem ≤ 4
      · simp only [h4, ite_true] at hloop ⊢
        rcases Prod.mk.inj hloop with ⟨rfl, rfl⟩
        rw [OC.runLog_bind, hsq_log, hsq_run]
        simp only [OC.runLog, List.append_nil]
        have h1 : sqRangeIts hL48 t.key t.counter 1 = [squeezeIt hL48 t.key t.counter] := by
          simp [sqRangeIts]
        rw [h1, hsq_st]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        rw [List.length_append, List.length_take, List.length_map]
        have hchk : (chunks8 (Tr.squeeze (liftH G) t).1).length = 4 := rfl
        rw [hchk, min_eq_left h4]
      · simp only [h4, ite_false] at hloop ⊢
        have ih' := ih (rem - 4) (Tr.squeeze (liftH G) t).2
          (acc ++ List.map (fun c => leNat c &&& bound - 1) (chunks8 (Tr.squeeze (liftH G) t).1))
          pos t' (by omega) hb hloop
        have htr_key : (Tr.squeeze (liftH G) t).2.key = t.key := rfl
        have htr_ctr : (Tr.squeeze (liftH G) t).2.counter = t.counter + 1 := rfl
        rw [← hsq_st, htr_key, htr_ctr] at ih'
        rw [OC.runLog_bind, hsq_log, hsq_run, ih'.1]
        have hsp_its : sqRangeIts hL48 t.key t.counter (idxCnt fuel (rem - 4) + 1) =
            [squeezeIt hL48 t.key t.counter] ++ sqRangeIts hL48 t.key (t.counter + 1) (idxCnt fuel (rem - 4)) := by
          rw [sqRangeIts_succ_cons, ← List.singleton_append]
        rw [hsp_its, chainLogSeg_append, chainSeg_append]
        rw [chainSeg_acc_eq C G (sqRangeIts hL48 t.key (t.counter + 1) (idxCnt fuel (rem - 4))) _ _]
        refine ⟨rfl, ih'.2.1, ih'.2.2.1, ?_, ?_⟩
        · rw [ih'.2.2.2.1, UInt64.add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, show (1 : UInt64).toNat = 1 from rfl]
          rw [Nat.add_comm 1 (idxCnt fuel (rem - 4))]
        · rw [ih'.2.2.2.2, List.length_append, List.length_map]
          have hchk : (chunks8 (Tr.squeeze (liftH G) t).1).length = 4 := rfl
          rw [hchk]
          omega

theorem jcChIdxOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) (t : Tr) (n bound : ℕ) (pos : List ℕ) (t' : Tr)
    (hb : bound = 2 ^ 20)
    (h : Tr.challengeIndices (liftH G) t n bound = some (pos, t')) :
    (OC.runLog G (jcChIdxOC t n bound)).2 =
        chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter (idxCnt n n)) ∧
      t'.state = (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter (idxCnt n n))).2 ∧
      t'.key = t.key ∧
      t'.counter = t.counter + UInt64.ofNat (idxCnt n n) ∧
      pos.length = n := by
  have hip2 : isPow2 bound = true := by rw [hb]; decide +kernel
  simp only [Tr.challengeIndices, hip2, ite_true, Option.some.injEq] at h
  have hloop := jcIdxLoopOC_chainSeg C G hC_link hL48 bound n n t [] pos t' (le_refl n) hb h
  simp only [jcChIdxOC, hip2, ite_true, OC.runLog_bind, OC.runLog, List.append_nil]
  simpa using hloop

theorem jcDrawFoldOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (acc_e : Fp2) (acc_ps : List (ℕ × Fp2 × Fp2)) (t : Tr)
      (z : Bool) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr),
      gs.foldl (drawStep (liftH G) z) (some (acc_e, acc_ps, t)) = some (tg, ps, t') →
      (OC.runLog G (JRunSoundClosure.TermRung.jcDrawFoldOC z (some (acc_e, acc_ps, t)) gs)).2 =
          chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter (2 * gs.length)) ∧
        t'.state = (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter (2 * gs.length))).2 ∧
        t'.key = t.key ∧
        t'.counter = t.counter + UInt64.ofNat (2 * gs.length) := by
  intro gs
  induction gs with
  | nil =>
    intro acc_e acc_ps t z tg ps t' h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    have h0 : JRunSoundClosure.TermRung.jcDrawFoldOC (L := L) z (some (acc_e, acc_ps, t)) [] =
        OC.ret (some (acc_e, acc_ps, t)) :=
      JRunSoundClosure.TermRung.jcDrawFoldOC.eq_1 z (some (acc_e, acc_ps, t))
    rw [h0]
    have hc0 : t.counter + UInt64.ofNat 0 = t.counter := by
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    refine ⟨?_, rfl, rfl, hc0.symm⟩
    simp [sqRangeIts, chainLogSeg, OC.runLog]
  | cons g gs ih =>
    intro acc_e acc_ps t z tg ps t' h
    rw [List.foldl_cons] at h
    cases hst : drawStep (liftH G) z (some (acc_e, acc_ps, t)) g with
    | none => rw [hst] at h; rw [foldl_drawStep_none] at h; cases h
    | some r1 =>
      rw [hst] at h
      have hst' := hst
      simp only [drawStep] at hst'
      cases hdf1 : drawField (liftH G) t z with
      | none => simp only [hdf1] at hst'; cases hst'
      | some a1 =>
        simp only [hdf1] at hst'
        cases hdf2 : drawField (liftH G) a1.2 z with
        | none => simp only [hdf2] at hst'; cases hst'
        | some a2 =>
          simp only [hdf2, Option.some.injEq] at hst'
          have hd1 := LaterExec.drawField_eq (H := liftH G) t z a1.1 a1.2 hdf1
          have hd2 := LaterExec.drawField_eq (H := liftH G) a1.2 z a2.1 a2.2 hdf2
          have hr1_eq : r1 = ((acc_e.add (a1.1.mul g.2.1)).add (a2.1.mul g.2.2), acc_ps ++ [(g.1, a1.1, a2.1)], a2.2) :=
            hst'.symm
          rw [hr1_eq] at h
          have ih' := ih _ _ a2.2 z tg ps t' h
          have hlog_eq : JRunSoundClosure.TermRung.jcDrawFoldOC (L := L) z (some (acc_e, acc_ps, t)) (g :: gs) =
              (JRunSoundClosure.TermRung.jcDrawStepOC z (some (acc_e, acc_ps, t)) g).bind fun r =>
                JRunSoundClosure.TermRung.jcDrawFoldOC z r gs :=
            JRunSoundClosure.TermRung.jcDrawFoldOC.eq_2 z (some (acc_e, acc_ps, t)) g gs
          have hstep_run : OC.run G (JRunSoundClosure.TermRung.jcDrawStepOC z (some (acc_e, acc_ps, t)) g) = some r1 := by
            rw [JRunSoundClosure.TermRung.jcDrawStepOC_run]; exact hst
          have hsp2 : sqRangeIts hL48 t.key t.counter 2 =
              [squeezeIt hL48 t.key t.counter, squeezeIt hL48 t.key (t.counter + 1)] := by
            rw [sqRangeIts_succ_cons, sqRangeIts_succ_cons]; simp [sqRangeIts]
          have h1 : (chainSeg C G [] t.state [squeezeIt hL48 t.key t.counter]).2 = a1.2.state := by
            change G (C.link t.state (squeezeIt hL48 t.key t.counter)) = _
            rw [(link_squeezeIt_eq C hC_link hL48 G t).2, congrArg Tr.state hd1.2]
          have hkey_a1 : a1.2.key = t.key := by rw [hd1.2]; rfl
          have hctr_a1 : a1.2.counter = t.counter + 1 := by rw [hd1.2]; rfl
          have hkey_a2 : a2.2.key = t.key := by rw [hd2.2]; exact hkey_a1
          have hctr_a2 : a2.2.counter = t.counter + 2 := by
            rw [hd2.2]
            change a1.2.counter + 1 = t.counter + 2
            rw [hctr_a1, UInt64.add_assoc]
            rfl
          have h2 : (chainSeg C G [] a1.2.state [squeezeIt hL48 t.key (t.counter + 1)]).2 = a2.2.state := by
            change G (C.link a1.2.state (squeezeIt hL48 t.key (t.counter + 1))) = _
            have hlk := (link_squeezeIt_eq C hC_link hL48 G a1.2).2
            rw [hkey_a1, hctr_a1] at hlk
            rw [hlk, congrArg Tr.state hd2.2]
          have hstep_log : (OC.runLog G (JRunSoundClosure.TermRung.jcDrawStepOC z (some (acc_e, acc_ps, t)) g)).2 =
              chainLogSeg C G t.state (sqRangeIts hL48 t.key t.counter 2) := by
            unfold JRunSoundClosure.TermRung.jcDrawStepOC
            rw [OC.runLog_bind, (jcDrawFieldOC_chainSeg C G hC_link hL48 t z).1, jcDrawFieldOC_run, hdf1]
            dsimp only
            rw [OC.runLog_bind, (jcDrawFieldOC_chainSeg C G hC_link hL48 a1.2 z).1, jcDrawFieldOC_run, hdf2]
            dsimp only [OC.runLog, List.append_nil]
            have h1_g : G (C.link t.state (squeezeIt hL48 t.key t.counter)) = a1.2.state := by
              simpa [chainSeg] using h1
            rw [hsp2, ← List.singleton_append, chainLogSeg_append, h1, hkey_a1, hctr_a1]
            simp [chainLogSeg, h1_g]
          have hst_a2 : (chainSeg C G [] t.state (sqRangeIts hL48 t.key t.counter 2)).2 = a2.2.state ∧
              a2.2.key = t.key ∧ a2.2.counter = t.counter + 2 := by
            rw [hsp2, chainSeg_cons_eq]
            dsimp only
            rw [chainSeg_cons_eq]
            dsimp only [chainSeg]
            have h1' : G (C.link t.state (squeezeIt hL48 t.key t.counter)) = a1.2.state := h1
            have h2' : G (C.link a1.2.state (squeezeIt hL48 t.key (t.counter + 1))) = a2.2.state := h2
            rw [h1', h2']
            exact ⟨rfl, hkey_a2, hctr_a2⟩
          have hsp_all : sqRangeIts hL48 t.key t.counter (2 * (g :: gs).length) =
              sqRangeIts hL48 t.key t.counter 2 ++
                sqRangeIts hL48 t.key (t.counter + 2) (2 * gs.length) := by
            clear ih ih' hst_a2
            rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * gs.length) 2,
              sqRangeIts_add hL48 t.key t.counter 2 (2 * gs.length)]
            rfl
          rw [hlog_eq, OC.runLog_bind, hstep_log, hstep_run, hr1_eq]
          rw [← hst_a2.1, hst_a2.2.1, hst_a2.2.2] at ih'
          rw [ih'.1, hsp_all, chainLogSeg_append, chainSeg_append]
          dsimp only
          rw [chainSeg_acc_eq C G (sqRangeIts hL48 t.key (t.counter + 2) (2 * gs.length)) _ _]
          refine ⟨rfl, ih'.2.1, ih'.2.2.1, ?_⟩
          rw [ih'.2.2.2, UInt64.add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat', List.length_cons,
            show (2 : UInt64).toNat = 2 from rfl, Nat.add_mod_mod, Nat.mod_add_mod]
          rw [show 2 + 2 * gs.length = 2 * (gs.length + 1) by omega]

theorem chainSeg_sqRangeIts_sqDs {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL48 : 48 ≤ L) :
    ∀ (n : ℕ) (tr : Tr),
      ((chainSeg C G [] tr.state (sqRangeIts hL48 tr.key tr.counter n)).1.map Prod.snd) =
        ZK60.Exec.Link.sqDs (liftH G) tr n := by
  intro n
  induction n with
  | zero => intro tr; rfl
  | succ n ihn =>
    intro tr
    rw [sqRangeIts_succ_cons, chainSeg_cons_eq]
    have h1 : G (C.link tr.state (squeezeIt hL48 tr.key tr.counter)) = (Tr.squeeze (liftH G) tr).2.state :=
      (link_squeezeIt_eq C hC_link hL48 G tr).2
    rw [h1, List.map_cons]
    have ihn' := ihn (Tr.squeeze (liftH G) tr).2
    have htr_key : (Tr.squeeze (liftH G) tr).2.key = tr.key := rfl
    have htr_ctr : (Tr.squeeze (liftH G) tr).2.counter = tr.counter + 1 := rfl
    rw [htr_key, htr_ctr] at ihn'
    rw [ihn']
    rfl

theorem jcDrawsOC_chainSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL : 48 + (ascii "joint-classifier-w2-bat-weights").length + (ascii "scalar,ordered-source-and-u").length ≤ L)
    (hL48 : 48 ≤ L) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws (liftH G) t (ascii "joint-classifier-w2-bat-weights") ptarget gens true = some (sc, tg, ps, t')) :
    let t_abs := Tr.absorb (liftH G) t (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")
    let abIt : ItF R_J Ks_J L := ⟨⟨.std t.key (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
      ⟨⟨by decide +kernel, by decide +kernel⟩, by simp only [TItem.len]; exact hL, by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    (OC.runLog G (jcDrawsOC t (ascii "joint-classifier-w2-bat-weights") ptarget gens true)).2 =
        chainLogSeg C G t.state [abIt] ++
          chainLogSeg C G t_abs.state (sqRangeIts hL48 t.key t.counter (1 + 2 * gens.length)) ∧
      t'.state = (chainSeg C G [] t_abs.state (sqRangeIts hL48 t.key t.counter (1 + 2 * gens.length))).2 ∧
      ((chainSeg C G [] t_abs.state (sqRangeIts hL48 t.key t.counter (1 + 2 * gens.length))).1.map Prod.snd) =
        ZK60.Exec.Link.sqDs (liftH G) t_abs (1 + 2 * gens.length) := by
  intro t_abs abIt
  have h' := h
  unfold draws at h'
  cases hdf : drawField (liftH G) t_abs true with
  | none => rw [hdf] at h'; simp at h'
  | some a1 =>
    rw [hdf] at h'
    dsimp only at h'
    cases hfl : gens.foldl (drawStep (liftH G) true) (some (ptarget.mul a1.1, [], a1.2)) with
    | none => rw [hfl] at h'; simp at h'
    | some r =>
      rw [hfl] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      rcases h' with ⟨_, _, _, ht'_eq⟩
      have hd1 := LaterExec.drawField_eq (H := liftH G) t_abs true a1.1 a1.2 hdf
      have hfl_cs := jcDrawFoldOC_chainSeg C G hC_link hL48 gens (ptarget.mul a1.1) [] a1.2 true r.1 r.2.1 r.2.2 hfl
      unfold jcDrawsOC
      have hlab_fit : (ascii "joint-classifier-w2-bat-weights").length < 2 ^ 64 ∧
          (ascii "scalar,ordered-source-and-u").length < 2 ^ 64 ∧
          48 + (ascii "joint-classifier-w2-bat-weights").length + (ascii "scalar,ordered-source-and-u").length ≤ L :=
        ⟨by decide +kernel, by decide +kernel, hL⟩
      rw [OC.runLog_bind, (jcAbOC_chainSeg C G hC_link t (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u") hlab_fit).1]
      rw [JRunSoundClosure.SlotRep.jcAbOC_run]
      change (chainLogSeg C G t.state [abIt] ++ (OC.runLog G _).2) = _ ∧ _
      rw [OC.runLog_bind, (jcDrawFieldOC_chainSeg C G hC_link hL48 t_abs true).1]
      rw [jcDrawFieldOC_run, hdf]
      dsimp only
      rw [OC.runLog_bind, hfl_cs.1]
      dsimp only [OC.runLog, List.append_nil]
      have hsp : sqRangeIts hL48 t.key t.counter (1 + 2 * gens.length) =
          [squeezeIt hL48 t.key t.counter] ++ sqRangeIts hL48 t.key (t.counter + 1) (2 * gens.length) := by
        rw [Nat.add_comm 1 (2 * gens.length), sqRangeIts_succ_cons, ← List.singleton_append]
      have hkey_eq : t_abs.key = t.key := rfl
      have hctr_eq : t_abs.counter = t.counter := rfl
      have hst_a1 : (chainSeg C G [] t_abs.state [squeezeIt hL48 t.key t.counter]).2 = a1.2.state := by
        change G (C.link t_abs.state (squeezeIt hL48 t.key t.counter)) = _
        have hlk := (link_squeezeIt_eq C hC_link hL48 G t_abs).2
        rw [hkey_eq, hctr_eq] at hlk
        rw [hlk, congrArg Tr.state hd1.2]
      have hk1 : (Tr.squeeze (liftH G) t_abs).2.key = t.key := rfl
      have hc1 : (Tr.squeeze (liftH G) t_abs).2.counter = t.counter + 1 := rfl
      rw [hsp, chainLogSeg_append, chainSeg_append, hst_a1, hkey_eq, hctr_eq,
        congrArg Tr.key hd1.2, congrArg Tr.counter hd1.2, hk1, hc1]
      dsimp only
      rw [chainSeg_acc_eq C G (sqRangeIts hL48 t.key (t.counter + 1) (2 * gens.length)) _ _]
      dsimp only
      have hcs_eq : ((chainSeg C G [] t_abs.state [squeezeIt hL48 t.key t.counter]).1 ++
          (chainSeg C G [] (chainSeg C G [] t_abs.state [squeezeIt hL48 t.key t.counter]).2
            (sqRangeIts hL48 t.key (t.counter + 1) (2 * gens.length))).1) =
          (chainSeg C G [] t_abs.state (sqRangeIts hL48 t.key t.counter (1 + 2 * gens.length))).1 := by
        rw [hsp, chainSeg_append]
        have := chainSeg_acc_eq C G (sqRangeIts hL48 t.key (t.counter + 1) (2 * gens.length))
          (chainSeg C G [] t_abs.state [squeezeIt hL48 t.key t.counter]).1
          (chainSeg C G [] t_abs.state [squeezeIt hL48 t.key t.counter]).2
        dsimp only at this ⊢
        rw [this]
      refine ⟨?_, ?_, ?_⟩
      · simp [List.append_assoc]
      · rw [← ht'_eq, hfl_cs.2.1, congrArg Tr.key hd1.2, congrArg Tr.counter hd1.2, hk1, hc1, ← hst_a1]
      · rw [hcs_eq, ← hkey_eq, ← hctr_eq]
        exact chainSeg_sqRangeIts_sqDs C G hC_link hL48 (1 + 2 * gens.length) t_abs

theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (k : ℕ) (p : α × ℕ), p ∈ xs.zipIdx k → p.1 ∈ xs
  | [], _, _, hp => by cases hp
  | x :: xs, k, p, hp => by
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx xs (k + 1) p hp')

theorem exists_mem_zipIdx_of_mem {α : Type} :
    ∀ (xs : List α) (k : ℕ) (x : α), x ∈ xs → ∃ i, (x, i) ∈ xs.zipIdx k
  | [], _, _, hx => by cases hx
  | a :: xs, k, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨k, by simp [List.zipIdx_cons]⟩
    · obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem xs (k + 1) x hx'
      exact ⟨i, by simp [List.zipIdx_cons, hi]⟩

theorem runOps_absorb_key_ctr (H : HIn → Dig) :
    ∀ (ops : List Op) (t : Tr), (∀ o ∈ ops, ∃ l x, o = Op.absorb l x) →
      (runOps H t ops).key = t.key ∧ (runOps H t ops).counter = t.counter := by
  intro ops
  induction ops with
  | nil => intro t _; exact ⟨rfl, rfl⟩
  | cons o ops ih =>
    intro t ha
    rcases ha o List.mem_cons_self with ⟨l, x, rfl⟩
    simp only [runOps, List.foldl_cons]
    exact ih (Tr.absorb H t l x) (fun o' ho' => ha o' (List.mem_cons_of_mem _ ho'))

theorem opsToItsAt_of_all_absorb {L : ℕ} (k : Option Dig) :
    ∀ (c : UInt64) (ops : List Op)
      (hb : ∀ o ∈ ops, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L),
      (∀ o ∈ ops, ∃ l x, o = Op.absorb l x) →
      opsToItsAt k c ops hb = opsToIts k ops hb := by
  intro c ops
  induction ops generalizing c with
  | nil => intro _ _; rfl
  | cons o ops ih =>
    intro hb ha
    rcases ha o List.mem_cons_self with ⟨l, x, rfl⟩
    simp only [opsToItsAt, opsToIts]
    exact congrArg (_ :: ·) (ih c _ (fun o' ho' => ha o' (List.mem_cons_of_mem _ ho')))

theorem bindSitesOps_length_le (wc : List SiteJ) (root : Dig)
    (hlen : wc.length = 54) (hterms : ∀ c ∈ wc, c.terms.length ≤ 3) :
    (bindSitesOps wc root).length ≤ 1136 := by
  have haux : ∀ (xs : List (SiteJ × ℕ)),
      (∀ p ∈ xs, p.1.terms.length ≤ 3) →
      (xs.flatMap fun x => siteAbsOps x.2 x.1).length ≤ 21 * xs.length := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons p xs ih =>
      intro hx
      have hp := hx p List.mem_cons_self
      have hxs := ih fun q hq => hx q (List.mem_cons_of_mem _ hq)
      simp only [List.flatMap_cons, List.length_append, siteAbsOps_length, List.length_cons]
      omega
  have hzip_len : wc.zipIdx.length = 54 := by simp [hlen]
  have hzip_t : ∀ p ∈ wc.zipIdx, p.1.terms.length ≤ 3 := fun p hp =>
    hterms p.1 (mem_of_mem_zipIdx wc 0 p hp)
  have hfm := haux wc.zipIdx hzip_t
  rw [hzip_len] at hfm
  simp only [bindSitesOps, List.length_cons, List.length_append, List.length_nil]
  omega

theorem jointChildOps_bounds {L : ℕ} (hL384 : 384 ≤ L) (kJoint key : Dig)
    (J : JointGeo) (hJ : J = shield3bOutJointGeo) (root : Dig) (t2 : Tr) :
    ∀ o ∈ jointChildOps kJoint key J root t2,
      match o with
      | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | Op.squeeze => 48 ≤ L := by
  subst hJ
  have hgeo : shield3bOutJointGeo.src.bytes.length ≤ 64 ∧
      shield3bOutJointGeo.later.w2.bytes.length ≤ 64 ∧
      shield3bOutJointGeo.later.w3.bytes.length ≤ 64 ∧
      shield3bOutJointGeo.later.w4.bytes.length ≤ 64 := by decide +kernel
  intro o ho
  simp only [jointChildOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide +kernel, by simp, ?_⟩
    have h1 : (ascii "joint-classifier-outer-key").length = 26 := by decide +kernel
    have h2 : key.toList.length = 32 := by simp
    omega
  · refine ⟨by decide +kernel, by simp, ?_⟩
    have h1 : (ascii "joint-classifier-outer-anchor").length = 29 := by decide +kernel
    have h2 : t2.state.toList.length = 32 := by simp
    omega
  · refine ⟨by decide +kernel, by simp [le64_length], ?_⟩
    have h1 : (ascii "joint-classifier-outer-draw-count").length = 33 := by decide +kernel
    have h2 : (le64 t2.counter).length = 8 := le64_length _
    omega
  · refine ⟨by decide +kernel, by simp, ?_⟩
    have h1 : (ascii "joint-classifier-bound-source").length = 29 := by decide +kernel
    have h2 : root.toList.length = 32 := by simp
    omega
  · refine ⟨by decide +kernel, by omega, ?_⟩
    have h1 : (ascii "joint-classifier-source-shape").length = 29 := by decide +kernel
    omega
  · refine ⟨by decide +kernel, by omega, ?_⟩
    have h1 : (ascii "joint-classifier-w2-shape").length = 25 := by decide +kernel
    omega
  · refine ⟨by decide +kernel, by omega, ?_⟩
    have h1 : (ascii "joint-classifier-w3-shape").length = 25 := by decide +kernel
    omega
  · refine ⟨by decide +kernel, by omega, ?_⟩
    have h1 : (ascii "joint-classifier-w4-shape").length = 25 := by decide +kernel
    omega

theorem isBindRootIt_opsToIts_tail {L : ℕ} (k : Option Dig) :
    ∀ (ops : List Op) (hb : ∀ o ∈ ops, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L),
      (∀ o ∈ ops, match o with
        | .absorb l _ => l ≠ ascii "joint-classifier-final-source-root"
        | .squeeze => True) →
      ∀ it ∈ opsToIts k ops hb, isBindRootIt it = false := by
  intro ops
  induction ops with
  | nil => intro _ _ it hit; cases hit
  | cons o ops ih =>
    intro hb hne it hit
    have h0 := hne o List.mem_cons_self
    have htl := fun o' ho' => hne o' (List.mem_cons_of_mem _ ho')
    cases o with
    | absorb l x =>
      simp only [opsToIts, List.mem_cons] at hit
      rcases hit with rfl | hit'
      · simp [isBindRootIt, h0]
      · exact ih _ htl it hit'
    | squeeze =>
      simp only [opsToIts, List.mem_cons] at hit
      rcases hit with rfl | hit'
      · simp [isBindRootIt]
      · exact ih _ htl it hit'

theorem bindJointOC_chain {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (i0 : ι) (kJoint : Dig) (hC_start : C.start i0 = (some kJoint, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (c : ZK60.J.Census) (wc : List SiteJ) (heval : ZK60.Lib.SegmentRun.JHonest.WideExec.projectWide c = some wc)
    (outer : Tr) (key : Dig) (hkey : outer.key = some key) (root : Dig)
    (trial child : Tr) (ws : List Fp2)
    (hbind : bindJoint (liftH G) kJoint shield3bOutJointGeo 54 outer root wc = some (trial, child, ws)) :
    ∃ (hb_sites : ∀ o ∈ bindSitesOps wc root, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (hb_ch : ∀ o ∈ jointChildOps kJoint key shield3bOutJointGeo root trial, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (it0 : ItF R_J Ks_J L) (tail : List (ItF R_J Ks_J L)) (ws_digs : List Dig),
      let absIts := opsToIts (some key) (bindSitesOps wc root) hb_sites
      let sqIts := sqRangeIts (by omega) (some key) outer.counter 54
      let d_abs := (chainSeg C G [] outer.state absIts).2
      let d_ch0 := G (C.start i0)
      let childIts := opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root trial) hb_ch
      absIts = it0 :: tail ∧
        isBindRootIt it0 = true ∧
        (∀ it ∈ tail, isBindRootIt it = false) ∧
        tail.length + 1 ≤ 1136 ∧
        trial.state = (chainSeg C G [] d_abs sqIts).2 ∧
        trial.key = some key ∧
        trial.counter = outer.counter + 54 ∧
        ws_digs = (chainSeg C G [] d_abs sqIts).1.map Prod.snd ∧
        ws_digs.length = 54 ∧
        ws = ws_digs.map challengeFp2Of ∧
        sqDigsOf (chainSeg C G [] d_abs sqIts).1 = some ws_digs ∧
        child.state = (chainSeg C G [] d_ch0 childIts).2 ∧
        child.key = some kJoint ∧
        child.counter = 0 ∧
        (OC.runLog G (bindJointOC kJoint shield3bOutJointGeo 54 outer root wc)).2 =
          chainLogSeg C G outer.state absIts ++
            chainLogSeg C G d_abs sqIts ++
            [(C.start i0, d_ch0)] ++
            chainLogSeg C G d_ch0 childIts ∧
        (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
          (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
          traceBindAbs C P (C.link d_abs (squeezeIt (by omega) (some key) outer.counter)) = some (root, wc)) ∧
        (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
          (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
          (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
          traceBindFromOuterAnchor C P trial.state = some (ws_digs, root, wc)) := by
  obtain ⟨hwc_len, hwc_props⟩ := projectWide_site_props heval
  have hb_sites := bindSitesOps_bounds hL384 wc root hwc_props
  have hdec_bind := decBindOps_ops root wc hwc_len (fun p hp => by
    have h := hwc_props p hp
    exact ⟨h.1, h.2.1, h.2.2.1, lt_of_le_of_lt h.2.2.2.1 (by decide),
      fun m hm => have h2 := h.2.2.2.2 m hm; ⟨h2.1, h2.2.1, lt_of_le_of_lt h2.2.2.1 (by decide), h2.2.2.2.1, h2.2.2.2.2⟩⟩)
  have hbd_unfold := hbind
  unfold bindJoint at hbd_unfold
  rw [hkey, hwc_len] at hbd_unfold
  dsimp only at hbd_unfold
  set t0 : Tr := Tr.absorb (liftH G) outer (ascii "joint-classifier-final-source-root") root.toList
  set t1 : Tr := Tr.absorbU64 (liftH G) t0 (ascii "joint-classifier-final-site-count") (UInt64.ofNat 54)
  have hfold_ok : List.foldlM (fun t ((c, o) : SiteJ × ℕ) => do
      guard (c.layoutOk = true ∧ c.kind = some o)
      guard (canon c.value = true)
      pure (absorbSite (liftH G) t o c)) t1 wc.zipIdx =
      some (runOps (liftH G) outer (bindSitesOps wc root)) := by
    have ht1_eq : t1 = runOps (liftH G) outer
        [Op.absorb (ascii "joint-classifier-final-source-root") root.toList,
         Op.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat wc.length))] := by
      simp [t1, t0, hwc_len, runOps, Tr.absorbU64]
    clear hbd_unfold hbind
    have haux : ∀ (xs : List (SiteJ × ℕ)) (tr : Tr),
        (∀ p ∈ xs, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true) →
        List.foldlM (fun t ((c, o) : SiteJ × ℕ) => do
          guard (c.layoutOk = true ∧ c.kind = some o)
          guard (canon c.value = true)
          pure (absorbSite (liftH G) t o c)) tr xs =
          some (runOps (liftH G) tr (xs.flatMap fun x => siteAbsOps x.2 x.1)) := by
      intro xs
      induction xs with
      | nil => intro tr _; rfl
      | cons p xs ih =>
        intro tr hx
        have hp := hx p List.mem_cons_self
        simp only [List.foldlM_cons, List.flatMap_cons, runOps_append, Bind.bind, Option.bind, Pure.pure, guard]
        simp only [hp.1, hp.2.1, hp.2.2, and_self, ↓reduceIte]
        rw [← absorbSite_ops (liftH G) tr p.2 p.1]
        exact ih (absorbSite (liftH G) tr p.2 p.1) (fun q hq => hx q (List.mem_cons_of_mem _ hq))
    have hok_zip : ∀ p ∈ wc.zipIdx, p.1.layoutOk = true ∧ p.1.kind = some p.2 ∧ canon p.1.value = true :=
      fun p hp => have h := hwc_props p hp; ⟨h.1, h.2.1, h.2.2.1⟩
    rw [haux wc.zipIdx t1 hok_zip, ht1_eq, ← runOps_append]
    rfl
  rw [hfold_ok] at hbd_unfold
  simp only [Bind.bind, Option.bind, Pure.pure, guard, ↓reduceIte] at hbd_unfold
  set t_sites := runOps (liftH G) outer (bindSitesOps wc root)
  cases hdf : drawFields (liftH G) t_sites 54 true with
  | none => rw [hdf] at hbd_unfold; simp at hbd_unfold
  | some r_df =>
    rw [hdf] at hbd_unfold
    simp only [Option.some.injEq, Prod.mk.injEq] at hbd_unfold
    rcases hbd_unfold with ⟨htr_eq, hch_eq, hws_eq⟩
    have ht_kc := runOps_absorb_key_ctr (liftH G) (bindSitesOps wc root) outer (bindSitesOps_all_absorb wc root)
    have ht_key : t_sites.key = some key := by rw [ht_kc.1, hkey]
    have ht_ctr : t_sites.counter = outer.counter := ht_kc.2
    have hts_cs := jOpsOC_chainSeg C G hC_link (bindSitesOps wc root) outer hb_sites
    have hts_its : opsToItsAt outer.key outer.counter (bindSitesOps wc root) hb_sites =
        opsToIts (some key) (bindSitesOps wc root) hb_sites := by
      rw [hkey]
      exact opsToItsAt_of_all_absorb (some key) outer.counter (bindSitesOps wc root) hb_sites (bindSitesOps_all_absorb wc root)
    rw [hts_its] at hts_cs
    have ht_st : t_sites.state =
        (chainSeg C G [] outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites)).2 :=
      hts_cs.2.1
    have hdf_cs := jcDrawFieldsOC_chainSeg C G hC_link (by omega : 48 ≤ L) 54 t_sites true r_df.1 r_df.2 hdf
    rw [ht_key, ht_ctr, ht_st] at hdf_cs
    have hsq_len_digs := chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 54 (some key) outer.counter (chainSeg C G [] outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites)).2
    have hb_ch := jointChildOps_bounds hL384 kJoint key shield3bOutJointGeo rfl root r_df.2
    have hch_all_abs : ∀ o ∈ jointChildOps kJoint key shield3bOutJointGeo root r_df.2, ∃ l x, o = Op.absorb l x := by
      intro o ho
      simp only [jointChildOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    set ch0 : Tr := { state := G (C.start i0), counter := 0, key := some kJoint }
    have hnew_log := jcNewOC_jointOpening_log C G i0 kJoint hLJ hC_start
    have hch_cs := jOpsOC_chainSeg C G hC_link (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) ch0 hb_ch
    have hch_its : opsToItsAt ch0.key ch0.counter (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) hb_ch =
        opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) hb_ch :=
      opsToItsAt_of_all_absorb (some kJoint) 0 (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) hb_ch hch_all_abs
    rw [hch_its] at hch_cs
    have hch_kc := runOps_absorb_key_ctr (liftH G) (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) ch0 hch_all_abs
    have hch_run : runOps (liftH G) ch0 (jointChildOps kJoint key shield3bOutJointGeo root r_df.2) = child := by
      have hch0_eq : Tr.newTagged (liftH G) (ascii jointOpening) kJoint = ch0 := by
        rw [Tr.newTagged, ← (jcNewOC_run (L := L) (ascii jointOpening) (some kJoint) G), hnew_log.2.1]
      rw [← hch_eq, hch0_eq]
      simp only [jointChildOps, runOps, Tr.absorbU64]
    have hb_ch' : ∀ o ∈ jointChildOps kJoint key shield3bOutJointGeo root trial, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L := by rw [← htr_eq]; exact hb_ch
    let tail_ops := [Op.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat wc.length))] ++
        wc.zipIdx.flatMap fun x => siteAbsOps x.2 x.1
    have hbind_ops_cons : bindSitesOps wc root =
        Op.absorb (ascii "joint-classifier-final-source-root") root.toList :: tail_ops := rfl
    have htail_hb : ∀ o ∈ tail_ops, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L := fun o ho => hb_sites o (by rw [hbind_ops_cons]; exact List.mem_cons_of_mem _ ho)
    have h0_bd : (ascii "joint-classifier-final-source-root").length < 2 ^ 64 ∧
        root.toList.length < 2 ^ 64 ∧
        48 + (ascii "joint-classifier-final-source-root").length + root.toList.length ≤ L :=
      hb_sites (Op.absorb (ascii "joint-classifier-final-source-root") root.toList)
        (by rw [hbind_ops_cons]; exact List.mem_cons_self)
    let it0 : ItF R_J Ks_J L := ⟨⟨.std (some key) (.absorb (ascii "joint-classifier-final-source-root") root.toList),
      ⟨h0_bd.1, h0_bd.2.1⟩, h0_bd.2.2, by simp [rekeyShaped, R_J]⟩, trivial⟩
    let tail := opsToIts (some key) tail_ops htail_hb
    have habs_cons : opsToIts (some key) (bindSitesOps wc root) hb_sites = it0 :: tail := by
      simp only [bindSitesOps, tail_ops, it0, tail]
      rfl
    have h0_root : isBindRootIt it0 = true := by simp [isBindRootIt, it0]
    have htail_f : ∀ it ∈ tail, isBindRootIt it = false :=
      isBindRootIt_opsToIts_tail (some key) tail_ops htail_hb (bindSitesOps_no_root_tail wc)
    have hlen_tail : tail.length + 1 ≤ 1136 := by
      have hlen1 : (opsToIts (some key) (bindSitesOps wc root) hb_sites).length = (bindSitesOps wc root).length :=
        opsToIts_length (some key) (bindSitesOps wc root) hb_sites
      have hle := bindSitesOps_length_le wc root hwc_len (fun c hc => by
        obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem wc 0 c hc
        exact (hwc_props (c, i) hi).2.2.2.1)
      rw [habs_cons, List.length_cons] at hlen1
      omega
    have hrunLog_bind : (OC.runLog G (bindJointOC kJoint shield3bOutJointGeo 54 outer root wc)).2 =
        chainLogSeg C G outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites) ++
          chainLogSeg C G (chainSeg C G [] outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites)).2
            (sqRangeIts (by omega) (some key) outer.counter 54) ++
          [(C.start i0, G (C.start i0))] ++
          chainLogSeg C G (G (C.start i0)) (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root trial) hb_ch') := by
      unfold bindJointOC
      have hg1 : 54 = 54 ∧ wc.length = 54 ∧ ∀ c ∈ wc, c.terms.length ≤ 3 :=
        ⟨rfl, hwc_len, fun c hc => by
          obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem wc 0 c hc
          exact (hwc_props (c, i) hi).2.2.2.1⟩
      have hg2 : (wc.all fun c => c.layoutOk && canon c.value) = true ∧
          (wc.zipIdx.all fun x => decide (x.1.kind = some x.2)) = true := by
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun c hc => ?_, fun x hx => (hwc_props x hx).2.1⟩
        obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem wc 0 c hc
        have hx := hwc_props (c, i) hi
        exact ⟨hx.1, hx.2.2.1⟩
      rw [jcOGuard_pos _ hg1, hkey]
      dsimp only
      rw [jcOGuard_pos _ hwc_len, jcOGuard_pos _ hg2]
      rw [OC.runLog_bind, hts_cs.1, jOpsOC_run]
      change _ ++ (OC.runLog G _).2 = _
      rw [OC.runLog_bind, hwc_len, hdf_cs.1, jcDrawFieldsOC_run, hdf]
      dsimp only
      rw [OC.runLog_bind, hnew_log.1, hnew_log.2.1]
      rw [OC.runLog_bind, hch_cs.1]
      subst htr_eq
      simp only [OC.runLog, List.append_nil, List.append_assoc, ch0]
    refine ⟨hb_sites, hb_ch', it0, tail,
      (chainSeg C G [] (chainSeg C G [] outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites)).2
        (sqRangeIts (by omega) (some key) outer.counter 54)).1.map Prod.snd,
      habs_cons, h0_root, htail_f, hlen_tail,
      by rw [← htr_eq]; exact hdf_cs.2.1,
      by rw [← htr_eq]; exact hdf_cs.2.2.1,
      by rw [← htr_eq]; exact hdf_cs.2.2.2.1,
      rfl, (List.length_map _).trans hsq_len_digs.1,
      by rw [← hws_eq]; exact hdf_cs.2.2.2.2, hsq_len_digs.2,
      by rw [← hch_run]; subst htr_eq; exact hch_cs.2.1,
      by rw [← hch_run]; exact hch_kc.1,
      by rw [← hch_run]; exact hch_kc.2,
      hrunLog_bind, ?_, ?_⟩
    · intro P hP hnc habs_sub
      unfold traceBindAbs
      dsimp only [Bind.bind, Option.bind]
      rw [C.ldec_link]
      dsimp only [squeezeIt]
      have htb_abs := traceBackUntil_chain C G hP hnc isBindRootIt outer.state it0 h0_root tail 1136 hlen_tail htail_f
        (by rw [← habs_cons]; exact habs_sub)
      rw [← habs_cons] at htb_abs
      rw [htb_abs]
      dsimp only
      rw [absPairsOf_chainSeg_opsToIts C G (some key) (bindSitesOps wc root) hb_sites
        (bindSitesOps_all_absorb wc root) outer.state]
      exact hdec_bind
    · intro P hP hnc habs_sub hsq_sub
      unfold traceBindFromOuterAnchor
      dsimp only [Bind.bind, Option.bind, Pure.pure]
      rw [← htr_eq, hdf_cs.2.1]
      have htb_sq := traceBackStep_chain C G hP hnc
        (chainSeg C G [] outer.state (opsToIts (some key) (bindSitesOps wc root) hb_sites)).2
        (sqRangeIts (by omega) (some key) outer.counter 54) hsq_sub
      have hsq_rlen : (sqRangeIts (by omega : 48 ≤ L) (some key) outer.counter 54).length = 54 := by
        simp [sqRangeIts]
      rw [hsq_rlen] at htb_sq
      rw [htb_sq]; dsimp only
      rw [hsq_len_digs.2]; dsimp only
      have htb_abs := traceBackUntil_chain C G hP hnc isBindRootIt outer.state it0 h0_root tail 1136 hlen_tail htail_f
        (by rw [← habs_cons]; exact habs_sub)
      rw [← habs_cons] at htb_abs
      rw [htb_abs]
      dsimp only
      rw [absPairsOf_chainSeg_opsToIts C G (some key) (bindSitesOps wc root) hb_sites
        (bindSitesOps_all_absorb wc root) outer.state]
      dsimp only
      rw [hdec_bind]

theorem claimBatch_tgt_canon (k width : ℕ) (allowZero : Bool)
    (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2)
    (tgt : Fp2) (ts : List WTerm)
    (h : claimBatch k width allowZero groups ws = some (tgt, ts)) :
    tgt.Canon := by
  unfold claimBatch at h
  simp only [Bind.bind, Option.bind, Pure.pure, guard] at h
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have aux : ∀ (ps : List ((ℕ × (List TermJ × Fp2)) × Fp2)) (acc : Fp2),
        acc.Canon → (ps.foldl (fun s p => s.add (p.2.mul p.1.2.2)) acc).Canon := by
      intro ps
      induction ps with
      | nil => intro acc hacc; exact hacc
      | cons p ps ih =>
        intro acc hacc
        exact ih _ (Fp2.canon_add acc (p.2.mul p.1.2.2))
    exact aux (List.zip _ _) Fp2.zero (by simp [Fp2.Canon, Fp.Canon, Fp2.zero, Fp.zero, gP])
  all_goals cases h

theorem idxCnt_275_275 : idxCnt 275 275 = 69 := by decide +kernel

theorem maskOps_bounds {L : ℕ} (hL384 : 384 ≤ L) (tgt maskSum : Fp2) :
    ∀ o ∈ [Op.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
           Op.absorb (ascii "joint-classifier-fold-mask-sum") ([maskSum].flatMap Fp2.toBytes)],
      match o with
      | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | Op.squeeze => 48 ≤ L := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · have h1 : (ascii "joint-classifier-fold-target").length = 28 := by decide +kernel
    have h2 : ([tgt].flatMap Fp2.toBytes).length = 16 := by rw [flatMap_fp2_toBytes_length]; rfl
    omega
  · have h1 : (ascii "joint-classifier-fold-mask-sum").length = 30 := by decide +kernel
    have h2 : ([maskSum].flatMap Fp2.toBytes).length = 16 := by rw [flatMap_fp2_toBytes_length]; rfl
    omega

theorem w2RootOp_bounds {L : ℕ} (hL384 : 384 ≤ L) (r : Dig) :
    ∀ o ∈ [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") r.toList],
      match o with
      | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | Op.squeeze => 48 ≤ L := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  subst ho
  have h1 : (ascii "joint-classifier-w2-root-before-source-columns").length = 46 := by decide +kernel
  have h2 : r.toList.length = 32 := by simp
  omega

theorem jointT3Ops_bounds {L : ℕ} (hL384 : 384 ≤ L) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ o ∈ jointT3Ops ptarget gens,
      match o with
      | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | Op.squeeze => 48 ≤ L := by
  intro o ho
  simp only [jointT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | ⟨g, _, hg⟩
  · have h1 : (ascii "joint-classifier-scalar-target").length = 30 := by decide +kernel
    have h2 : ([ptarget].flatMap Fp2.toBytes).length = 16 := by rw [flatMap_fp2_toBytes_length]; rfl
    omega
  · rcases hg with rfl | rfl
    · have h1 : (ascii "joint-classifier-sampled-source-index").length = 37 := by decide +kernel
      have h2 : (le64 (UInt64.ofNat g.1)).length = 8 := le64_length _
      omega
    · have h1 : (ascii "joint-classifier-authenticated-source-and-u").length = 43 := by decide +kernel
      have h2 : ([g.2.1, g.2.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
      omega

theorem jointT3Ops_all_absorb (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ o ∈ jointT3Ops ptarget gens, ∃ l x, o = Op.absorb l x := by
  intro o ho
  simp only [jointT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | ⟨g, _, rfl | rfl⟩ <;> exact ⟨_, _, rfl⟩

theorem t3AllOps_bounds {L : ℕ} (hL384 : 384 ≤ L) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ o ∈ jointT3Ops ptarget gens ++
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")],
      match o with
      | Op.absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | Op.squeeze => 48 ≤ L := by
  intro o ho
  rcases List.mem_append.mp ho with ho1 | ho2
  · exact jointT3Ops_bounds hL384 ptarget gens o ho1
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho2
    subst ho2
    have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
    have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
    omega

theorem foldRoundPairIts_append {L : ℕ} (kJ : Option Dig) (hb_len : 101 ≤ L) :
    ∀ (as bs : List (Fp2 × Fp2)) (c0 : UInt64),
      foldRoundPairIts (L := L) kJ c0 hb_len (as ++ bs) =
        foldRoundPairIts kJ c0 hb_len as ++
          foldRoundPairIts kJ (c0 + UInt64.ofNat as.length) hb_len bs := by
  intro as bs
  induction as with
  | nil => intro c0; simp [foldRoundPairIts, show UInt64.ofNat 0 = 0 from rfl]
  | cons a as ih =>
    intro c0
    simp only [List.cons_append, foldRoundPairIts, List.length_cons]
    have h := ih (c0 + 1)
    have hc : c0 + 1 + UInt64.ofNat as.length = c0 + UInt64.ofNat (as.length + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mod_add_mod,
        show (1 : UInt64).toNat = 1 from rfl]
      rw [Nat.add_assoc, Nat.add_comm 1 as.length]
    rw [hc] at h
    rw [h]
    simp [List.append_assoc]

theorem traceFoldPairsBack_fds_of_chain {L : ℕ} {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (H : QB L → Dig) {P : List (QB L × Dig)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) (kJ : Option Dig) (hb_len : 101 ≤ L) :
    ∀ (ms : List (Fp2 × Fp2)) (c0 : UInt64) (d_start : Dig),
      (∀ m ∈ ms, m.1.Canon ∧ m.2.Canon) →
      (∀ q ∈ chainSegQs C H d_start (foldRoundPairIts kJ c0 hb_len ms), q ∈ P.map Prod.fst) →
      traceFoldPairsBack C P ms.length
        (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).2 =
        some (ms,
          ((chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).1.filter
            (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd,
          d_start) := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil =>
    intro c0 d_start _ _
    rfl
  | append_singleton ms m ih =>
    intro c0 d_start hm_c hqs
    have hsplit_its : foldRoundPairIts (L := L) kJ c0 hb_len (ms ++ [m]) =
        foldRoundPairIts kJ c0 hb_len ms ++
          foldRoundPairIts kJ (c0 + UInt64.ofNat ms.length) hb_len [m] :=
      foldRoundPairIts_append kJ hb_len ms [m] c0
    rw [hsplit_its, chainSegQs_append] at hqs
    have hqs_pre : ∀ q ∈ chainSegQs C H d_start (foldRoundPairIts kJ c0 hb_len ms), q ∈ P.map Prod.fst :=
      fun q hq => hqs q (List.mem_append_left _ hq)
    have hms_c : ∀ m' ∈ ms, m'.1.Canon ∧ m'.2.Canon := fun m' hm' => hm_c m' (List.mem_append_left _ hm')
    have ih' := ih c0 d_start hms_c hqs_pre
    let d_prev := (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).2
    let absIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.absorb (ascii "b6b-source-fold-round")
        ([m.1, m.2].flatMap Fp2.toBytes)),
      ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩,
        by
          have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
          have h2 : ([m.1, m.2].flatMap Fp2.toBytes).length = 32 := by
            rw [flatMap_fp2_toBytes_length]; rfl
          simp only [TItem.len]; omega,
        by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
    let sqIt : ItF R_J Ks_J L := ⟨⟨.std kJ (.squeeze (c0 + UInt64.ofNat ms.length)),
      ⟨trivial, by simp only [TItem.len]; omega, by simp [rekeyShaped]⟩⟩, trivial⟩
    have hlast_its : foldRoundPairIts (L := L) kJ (c0 + UInt64.ofNat ms.length) hb_len [m] = [absIt, sqIt] := rfl
    rw [hsplit_its, chainSeg_append, hlast_its]
    have hcs_acc := chainSeg_acc_eq C H [absIt, sqIt]
      (chainSeg C H [] d_start (foldRoundPairIts kJ c0 hb_len ms)).1 d_prev
    let d_mid := H (C.link d_prev absIt)
    let d_end := H (C.link d_mid sqIt)
    have hseg_1 : (chainSeg C H [] d_prev [absIt, sqIt]).1 = [(absIt, d_mid), (sqIt, d_end)] := rfl
    have hseg_2 : (chainSeg C H [] d_prev [absIt, sqIt]).2 = d_end := rfl
    have hq_abs : C.link d_prev absIt ∈ P.map Prod.fst :=
      hqs _ (List.mem_append_right _ List.mem_cons_self)
    have hq_sq : C.link d_mid sqIt ∈ P.map Prod.fst :=
      hqs _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hfp_abs : findPre P d_mid = some (C.link d_prev absIt) := by
      refine ChainEnc.findPre_of_noColl H hP hq_abs fun a ha hne => ?_
      rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
      rcases List.mem_map.mp hq_abs with ⟨eb, heb, heb1⟩
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have h2 := hP eb heb; rw [heb1] at h2
      rw [← hP ea hea, ← h2]; exact hnc ea hea eb heb hne'
    have hfp_sq : findPre P d_end = some (C.link d_mid sqIt) := by
      refine ChainEnc.findPre_of_noColl H hP hq_sq fun a ha hne => ?_
      rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
      rcases List.mem_map.mp hq_sq with ⟨eb, heb, heb1⟩
      have hne' : ea.1 ≠ eb.1 := by rw [heb1]; exact hne
      have h2 := hP eb heb; rw [heb1] at h2
      rw [← hP ea hea, ← h2]; exact hnc ea hea eb heb hne'
    rw [hcs_acc, hseg_1, hseg_2]
    dsimp only
    rw [List.filter_append, List.map_append]
    have hfilt_last : ([(absIt, d_mid), (sqIt, d_end)].filter
        (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd = [d_end] := rfl
    rw [hfilt_last, List.length_append, List.length_singleton]
    unfold traceFoldPairsBack
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [hfp_sq]; dsimp only; rw [C.ldec_link]; dsimp only
    rw [hfp_abs]; dsimp only; rw [C.ldec_link]; dsimp only
    simp only [sqIt, absIt, guard, ite_true]
    have hm_self := hm_c m (List.mem_append_right _ List.mem_cons_self)
    rw [decFoldPair_fpB m.1 m.2 hm_self.1 hm_self.2]; dsimp only
    rw [ih']; rfl

theorem jcFoldPathOC_climbQs_mem {L : ℕ} (tag : MTag) (G : QB L → Dig) (h64 : 64 ≤ L) :
    ∀ (path : List Dig) (cur : Dig) (idx : ℕ)
      (v : QB L), v ∈ (merkleEncV tag L h64).climbQs G idx cur path →
      v ∈ ((JRunSoundClosure.TermPrim.jcFoldPathOC (L := L) tag cur idx path).runLog G).2.map Prod.fst
  | [], _, _, _, hv => by simp [MerkleEnc.climbQs] at hv
  | sib :: rest, cur, idx, v, hv => by
    simp only [MerkleEnc.climbQs, List.mem_cons] at hv
    rw [JRunSoundClosure.TermPrim.jcFoldPathOC.eq_2, OC.runLog_bind, List.map_append, List.mem_append]
    have hbit : (idx % 2 = 0) ↔ (idx &&& 1 = 0) := by simp [Nat.and_one_is_mod]
    have hdiv : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
    by_cases hmod : idx % 2 = 0
    · have hand : idx &&& 1 = 0 := hbit.mp hmod
      have hfit : (cur.toList ++ sib.toList).length ≤ L := by rw [digPair_length]; exact h64
      have hstepQ : (merkleEncV tag L h64).stepQ idx cur sib =
          (tag.node, ⟨cur.toList ++ sib.toList, hfit⟩) := by
        simp [MerkleEnc.stepQ, merkleEncV, hmod]
      have hrun_step : OC.run G (jcHOC (L := L) ⟨tag.node, cur.toList ++ sib.toList⟩) =
          G ((merkleEncV tag L h64).stepQ idx cur sib) := by
        rw [hstepQ]; unfold jcHOC; simp only [HIn.msg, hfit, ↓reduceDIte, OC.run]
      rcases hv with rfl | hv_rest
      · left
        simp only [hand, ↓reduceIte, jcHOC, HIn.msg, hfit, ↓reduceDIte, OC.runLog, List.map_cons, List.mem_cons]
        left; exact hstepQ
      · right
        simp only [hand, ↓reduceIte]
        rw [hrun_step, hdiv]
        exact jcFoldPathOC_climbQs_mem tag G h64 rest _ (idx / 2) v hv_rest
    · have hand : ¬ (idx &&& 1 = 0) := fun h => hmod (hbit.mpr h)
      have hfit : (sib.toList ++ cur.toList).length ≤ L := by rw [digPair_length]; exact h64
      have hstepQ : (merkleEncV tag L h64).stepQ idx cur sib =
          (tag.node, ⟨sib.toList ++ cur.toList, hfit⟩) := by
        simp [MerkleEnc.stepQ, merkleEncV, hmod]
      have hrun_step : OC.run G (jcHOC (L := L) ⟨tag.node, sib.toList ++ cur.toList⟩) =
          G ((merkleEncV tag L h64).stepQ idx cur sib) := by
        rw [hstepQ]; unfold jcHOC; simp only [HIn.msg, hfit, ↓reduceDIte, OC.run]
      rcases hv with rfl | hv_rest
      · left
        simp only [hand, ↓reduceIte, jcHOC, HIn.msg, hfit, ↓reduceDIte, OC.runLog, List.map_cons, List.mem_cons]
        left; exact hstepQ
      · right
        simp only [hand, ↓reduceIte]
        rw [hrun_step, hdiv]
        exact jcFoldPathOC_climbQs_mem tag G h64 rest _ (idx / 2) v hv_rest

theorem jcAuthOC_openQs_mem {L : ℕ} (tags : Role → MTag) (G : QB L → Dig) (h64 : 64 ≤ L)
    (root : Dig) (pos : ℕ) (col : Col) (hauth : authenticate (liftH G) tags sJ root pos col = true)
    (hc : 8 * col.words.length ≤ L)
    (v : QB L) (hv : v ∈ (merkleEncV (tags sJ.role) L h64).openQs G pos ⟨⟨col.words, hc⟩, col.salt, col.path⟩) :
    v ∈ ((jcAuthOC (L := L) tags sJ root pos col).runLog G).2.map Prod.fst := by
  have h1 : (decide (pos < sJ.domain) && decide (col.words.length = sJ.lanes) &&
      decide (col.path.length = sJ.codeLog) && col.words.all (fun w => decide (w.v.toNat < P64.toNat))) = true := by
    unfold authenticate verifyColumn at hauth
    simp only [Bool.and_eq_true] at hauth ⊢
    exact hauth.1
  have h2 : (decide (col.path.length = sJ.codeLog) && decide (col.words.length = sJ.lanes)) = true := by
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1.2, h1.1.1.2⟩
  unfold jcAuthOC
  simp only [h1, h2, ↓reduceIte, OC.runLog_bind, List.map_append, List.mem_append]
  unfold MerkleEnc.openQs at hv
  simp only [List.mem_cons] at hv
  have hcol_fit : (⟨(tags sJ.role).col, colBytes col.words⟩ : HIn).msg.length ≤ L := by
    simp only [colBytes_length]; exact hc
  have hcd_run : OC.run G (jcHOC (L := L) ⟨(tags sJ.role).col, colBytes col.words⟩) =
      G ((merkleEncV (tags sJ.role) L h64).colQ ⟨col.words, hc⟩) := by
    unfold jcHOC; simp only [hcol_fit, ↓reduceDIte, OC.run]; rfl
  have hlf_fit : (⟨(tags sJ.role).leaf, (G ((merkleEncV (tags sJ.role) L h64).colQ ⟨col.words, hc⟩)).toList ++
      col.salt.toList⟩ : HIn).msg.length ≤ L := by
    simp only [digPair_length]; exact h64
  have hlf_run : OC.run G (jcHOC (L := L) ⟨(tags sJ.role).leaf,
      (G ((merkleEncV (tags sJ.role) L h64).colQ ⟨col.words, hc⟩)).toList ++ col.salt.toList⟩) =
      (merkleEncV (tags sJ.role) L h64).leafDigest G ⟨col.words, hc⟩ col.salt := by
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
    exact Or.inl (jcFoldPathOC_climbQs_mem (tags sJ.role) G h64 col.path _ pos v hv_climb)

theorem jcSrcColsOC_chain {L : ℕ} (G : QB L → Dig) (h64 : 64 ≤ L)
    (tags : Role → MTag) (root : Dig) (point : List Fp2) :
    ∀ (xs : List (ℕ × Opened)) (gens : List (ℕ × Fp2 × Fp2)),
      (xs.mapM fun x => do
        guard (x.1 = x.2.pos)
        guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) = some gens →
      gens.length = xs.length ∧
      (∀ e ∈ ((jcSrcColsOC (L := L) tags root point xs).runLog G).2, e.2 = G e.1) ∧
      (∀ o ∈ xs.map Prod.snd, ∀ hc : 8 * o.col.words.length ≤ L,
        ∀ v ∈ (merkleEncV (tags sJ.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
          v ∈ ((jcSrcColsOC (L := L) tags root point xs).runLog G).2.map Prod.fst) := by
  intro xs
  induction xs with
  | nil =>
    intro gens h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [jcSrcColsOC, OC.runLog, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      List.map_nil, implies_true, and_self]
  | cons x xs ih =>
    intro gens h
    rw [List.mapM_cons] at h
    have hstep_eq : (do
        guard (x.1 = x.2.pos)
        guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
        let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
        pure (x.1, fu.1, fu.2)) =
        jcSrcColStep point x (authenticate (liftH G) tags sJ root x.1 x.2.col) :=
      jcSrcColStep_eq (liftH G) tags root point x
    cases hst : jcSrcColStep point x (authenticate (liftH G) tags sJ root x.1 x.2.col) with
    | none => rw [hstep_eq] at h; simp [hst] at h
    | some y =>
      have hauth : authenticate (liftH G) tags sJ root x.1 x.2.col = true := by
        unfold jcSrcColStep at hst
        by_cases h1 : x.1 = x.2.pos
        · rw [if_pos h1] at hst
          by_cases h2 : authenticate (liftH G) tags sJ root x.1 x.2.col = true
          · exact h2
          · rw [if_neg h2] at hst; cases hst
        · rw [if_neg h1] at hst; cases hst
      have hxpos : x.1 = x.2.pos := by
        unfold jcSrcColStep at hst
        by_cases h1 : x.1 = x.2.pos
        · exact h1
        · rw [if_neg h1] at hst; cases hst
      rw [hstep_eq, hst] at h
      change (do
          let ys ← xs.mapM (fun x => do
            guard (x.1 = x.2.pos)
            guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
            let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
            pure (x.1, fu.1, fu.2))
          pure (y :: ys)) = some gens at h
      cases htl : xs.mapM (fun x => do
          guard (x.1 = x.2.pos)
          guard (authenticate (liftH G) tags sJ root x.1 x.2.col = true)
          let fu ← srcCol ((List.range sJ.rows).map (eqW point)) sJ.rows x.2.col.words
          pure (x.1, fu.1, fu.2)) with
      | none => rw [htl] at h; cases h
      | some ys =>
        rw [htl] at h
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨ih_len, ih_log, ih_qs⟩ := ih ys htl
        refine ⟨by simp [ih_len], fun e he => OC.runLog_answer G _ e he, fun o ho hc v hv => ?_⟩
        unfold jcSrcColsOC
        rw [OC.runLog_bind, jcAuthOC_run, hst]
        dsimp only
        rw [OC.runLog_bind]
        simp only [OC.runLog, List.append_nil, List.map_append, List.mem_append]
        simp only [List.map_cons, List.mem_cons] at ho
        rcases ho with rfl | ho_tl
        · left
          rw [← hxpos] at hv
          exact jcAuthOC_openQs_mem tags G h64 root x.1 x.2.col hauth hc v hv
        · right
          exact ih_qs o ho_tl hc v hv

private theorem tr_eq_of {a b : Tr} (h1 : a.state = b.state) (h2 : a.counter = b.counter) (h3 : a.key = b.key) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

private theorem sqDigsOf_eq_some {L : ℕ} :
    ∀ (xs : List (ItF R_J Ks_J L × Dig)) (ds : List Dig),
      sqDigsOf xs = some ds →
      xs.map Prod.snd = ds := by
  intro xs
  induction xs with
  | nil =>
    intro ds h
    simp only [sqDigsOf, Option.some.injEq] at h
    rw [← h]; rfl
  | cons x rest ih =>
    intro ds h
    rcases x with ⟨⟨⟨item, hfit⟩, htr⟩, d⟩
    cases item with
    | std k ti =>
      cases ti with
      | absorb l b => simp [sqDigsOf] at h
      | squeeze c =>
        simp only [sqDigsOf, Option.map_eq_some_iff] at h
        rcases h with ⟨ds', hds', rfl⟩
        simp only [List.map_cons, ih ds' hds']
    | rekey k prev l => simp [sqDigsOf] at h

private theorem firstJoint_decompose (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)
    (kJoint : Dig) (wc : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (b2 : Batch)
    (h : firstJoint H tags (attachmentCfg kJoint nttLog) wc child ws root fr = some b2) :
    ∃ tgt ts eps t1 point ptarget t2 c' pos t3' gens,
      wc ≠ [] ∧
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts) ∧
      fr.fold.rounds.length = sJ.rowVars ∧
      canon fr.fold.maskSum = true ∧
      drawField H ((child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
        (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]) true = some (eps, t1) ∧
      ZK60.B6b.TowerExec.foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] =
        some (point, ptarget, t2, c') ∧
      Tr.challengeIndices H
        (t2.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList)
        sJ.checks sJ.domain = some (pos, t3') ∧
      pos.length = fr.cols.length ∧
      srcCols H tags sJ root point pos fr.cols = some gens ∧
      firstBatchW H nttLog sJ sJ.maskWords s2J (jointT3 H t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true = some b2 := by
  unfold firstJoint at h
  dsimp only [attachmentCfg] at h
  by_cases hne : wc ≠ []
  swap
  · rw [jcOG_neg _ hne] at h; cases h
  rw [jcOG_pos _ hne] at h
  simp only [Bind.bind] at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨tgt, ts⟩, hcb, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhrd, h⟩
  have hrd : fr.fold.rounds.length = sJ.rowVars := by
    by_cases hp : fr.fold.rounds.length = sJ.rowVars
    · exact hp
    · simp [guard, hp] at hhrd
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhms, h⟩
  have hms : canon fr.fold.maskSum = true := by
    by_cases hp : canon fr.fold.maskSum = true
    · exact hp
    · simp [guard, hp] at hhms
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨eps, t1⟩, hdf, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨point, ptarget, t2, c'⟩, hfl, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨pos, t3'⟩, hch, h⟩
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨_, hhpos, h⟩
  have hpos : pos.length = fr.cols.length := by
    by_cases hp : pos.length = fr.cols.length
    · exact hp
    · simp [guard, hp] at hhpos
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨gens, hsc, h⟩
  exact ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens,
    hne, hcb, hrd, hms, hdf, hfl, hch, hpos, hsc, h⟩

private theorem chainSeg_snd_append {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its₁ its₂ : List (ItF R_J Ks_J L)) :
    (chainSeg C H τ d (its₁ ++ its₂)).2 =
      (chainSeg C H [] (chainSeg C H τ d its₁).2 its₂).2 := by
  rw [chainSeg_append]; dsimp only; rw [chainSeg_acc_eq]

private theorem chainSeg_fst_append {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig)
    (τ : List (ItF R_J Ks_J L × Dig)) (d : Dig) (its₁ its₂ : List (ItF R_J Ks_J L)) :
    (chainSeg C H τ d (its₁ ++ its₂)).1 =
      (chainSeg C H τ d its₁).1 ++ (chainSeg C H [] (chainSeg C H τ d its₁).2 its₂).1 := by
  rw [chainSeg_append]; dsimp only; rw [chainSeg_acc_eq]

private theorem chainSeg_filter_sq_pair {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) (d0 : Dig)
    (it1 it2 : ItF R_J Ks_J L)
    (h1 : (match it1.1.1 with | .std _ (.squeeze _) => true | _ => false) = false)
    (h2 : (match it2.1.1 with | .std _ (.squeeze _) => true | _ => false) = true) :
    ((chainSeg C H [] d0 [it1, it2]).1.filter
      (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).length = 1 := by
  simp [chainSeg, h1, h2]

set_option maxHeartbeats 1600000 in
theorem firstJointOC_chain {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (hL384 : 384 ≤ L) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (i0 : ι) (kJoint : Dig) (hC_start : C.start i0 = (some kJoint, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (tags : Role → MTag) (nttLog : ℕ)
    (c : ZK60.J.Census) (wc : List SiteJ) (heval : ZK60.Lib.SegmentRun.JHonest.WideExec.projectWide c = some wc)
    (outer : Tr) (key : Dig) (hkey : outer.key = some key) (root : Dig)
    (trial child : Tr) (ws : List Fp2)
    (hbind : bindJoint (liftH G) kJoint shield3bOutJointGeo 54 outer root wc = some (trial, child, ws))
    (fr : LaterP) (b2 : Batch)
    (hfirst : firstJoint (liftH G) tags (attachmentCfg kJoint nttLog) wc child ws root fr = some b2) :
    ∃ (hb_sites : ∀ o ∈ bindSitesOps wc root, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (hb_ch : ∀ o ∈ jointChildOps kJoint key shield3bOutJointGeo root trial, match o with
        | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
        | .squeeze => 48 ≤ L)
      (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (point : List Fp2) (ptarget : Fp2)
      (pos : List ℕ) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (w : List Fp2)
      (it0 : ItF R_J Ks_J L) (tail : List (ItF R_J Ks_J L)) (ws_digs : List Dig)
      (hb_mk : ∀ o ∈ [Op.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
          Op.absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_w2 : ∀ o ∈ [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_t3 : ∀ o ∈ jointT3Ops ptarget gens,
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (hb_t3all : ∀ o ∈ jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")],
        match o with | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L | .squeeze => 48 ≤ L)
      (srcLog : List (QB L × Dig)),
      let absIts := opsToIts (some key) (bindSitesOps wc root) hb_sites
      let sqIts := sqRangeIts (by omega) (some key) outer.counter 54
      let d_abs := (chainSeg C G [] outer.state absIts).2
      let d_ch0 := G (C.start i0)
      let childIts := opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root trial) hb_ch
      let d_ch := (chainSeg C G [] d_ch0 childIts).2
      let maskIts := opsToIts (some kJoint)
        [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
         .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)] hb_mk
      let d_mask := (chainSeg C G [] d_ch maskIts).2
      let epsIt := squeezeIt (by omega : 48 ≤ L) (some kJoint) 0
      let d_eps := G (C.link d_mask epsIt)
      let foldIts := foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds
      let d_fold := (chainSeg C G [] d_eps foldIts).2
      let w2Its := opsToIts (some kJoint)
        [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      let d_w2 := (chainSeg C G [] d_fold w2Its).2
      let chIdxIts := sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69
      let d_chIdx := (chainSeg C G [] d_w2 chIdxIts).2
      let t3Its := opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3
      let d_t3 := (chainSeg C G [] d_chIdx t3Its).2
      let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some kJoint)
        (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
        ⟨⟨by decide +kernel, by decide +kernel⟩, by
          have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
          have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
          simp only [TItem.len]; omega,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let d_bat0 := G (C.link d_t3 abBatIt)
      let batIts := sqRangeIts (by omega : 48 ≤ L) (some kJoint) 75 551
      let foldDigsL := ((chainSeg C G [] d_eps foldIts).1.filter
        (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd
      let chIdxDigs := (chainSeg C G [] d_w2 chIdxIts).1.map Prod.snd
      let batDigs := (chainSeg C G [] d_bat0 batIts).1.map Prod.snd
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts) ∧
      tgt.Canon ∧
      fr.fold.rounds.length = 5 ∧
      canon fr.fold.maskSum = true ∧
      (∀ m ∈ fr.fold.rounds, m.1.Canon ∧ m.2.Canon) ∧
      ptarget.Canon ∧
      point.length = 5 ∧
      (∀ x ∈ point, x.Canon) ∧
      pos.length = 275 ∧
      fr.cols.length = 275 ∧
      gens.length = 275 ∧
      (∀ g ∈ gens, g.1 < 2 ^ 64 ∧ g.2.1.Canon ∧ g.2.2.Canon) ∧
      srcCols (liftH G) tags sJ root point pos fr.cols = some gens ∧
      (∀ h64 : 64 ≤ L, ∀ o ∈ fr.cols, ∀ hc : 8 * o.col.words.length ≤ L,
        ∀ v ∈ (merkleEncV (tags sJ.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
          v ∈ srcLog.map Prod.fst) ∧
      (∀ e ∈ srcLog, e.2 = G e.1) ∧
      foldDigsL.length = 5 ∧
      chIdxDigs.length = 69 ∧
      batDigs.length = 551 ∧
      eps = challengeFp2Of d_eps ∧
      draws (liftH G) { state := d_t3, counter := 75, key := some kJoint }
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true = some (sc, tg, ps, t5) ∧
      generatorWeights nttLog sJ sJ.maskWords s2J ps = some w ∧
      b2 = ⟨s2J.rows, s2J.width, firstW sJ w ts sc eps point, tg, t5, true⟩ ∧
      ws_digs.length = 54 ∧
      ws = ws_digs.map challengeFp2Of ∧
      absIts = it0 :: tail ∧
      isBindRootIt it0 = true ∧
      (∀ it ∈ tail, isBindRootIt it = false) ∧
      (C.link outer.state it0).1 = some key ∧
      absAny (C.link outer.state it0) = some root ∧
      (OC.runLog G (bindJointOC kJoint shield3bOutJointGeo 54 outer root wc)).2 =
        chainLogSeg C G outer.state absIts ++
          chainLogSeg C G d_abs sqIts ++
          [(C.start i0, d_ch0)] ++
          chainLogSeg C G d_ch0 childIts ∧
      (OC.runLog G (firstJointOC tags (attachmentCfg kJoint nttLog) wc child ws root fr)).2 =
        chainLogSeg C G d_ch maskIts ++
          [(C.link d_mask epsIt, d_eps)] ++
          chainLogSeg C G d_eps foldIts ++
          chainLogSeg C G d_fold w2Its ++
          chainLogSeg C G d_w2 chIdxIts ++
          srcLog ++
          chainLogSeg C G d_chIdx t3Its ++
          [(C.link d_t3 abBatIt, d_bat0)] ++
          chainLogSeg C G d_bat0 batIts ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        traceBindAbs C P (C.link d_abs (squeezeIt (by omega) (some key) outer.counter)) = some (root, wc)) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_mask epsIt) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            none, [], [], none, none, [], none, []⟩) ∧
      (∀ (P : List (QB L × Dig)) (j : Fin 5), (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        let pre := fr.fold.rounds.take j.1
        let d_pre := (chainSeg C G [] d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre)).2
        let curPr := fr.fold.rounds.getD j.1 (Fp2.zero, Fp2.zero)
        let abCur : ItF R_J Ks_J L := ⟨⟨.std (some kJoint) (.absorb (ascii "b6b-source-fold-round")
          ([curPr.1, curPr.2].flatMap Fp2.toBytes)),
          ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩, by
            have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
            have h2 : ([curPr.1, curPr.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
            simp only [TItem.len]; omega,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        let sqCur := squeezeIt (by omega : 48 ≤ L) (some kJoint) (UInt64.ofNat (j.1 + 1))
        let d_mid := G (C.link d_pre abCur)
        (∀ q ∈ chainSegQs C G d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre), q ∈ P.map Prod.fst) →
        C.link d_pre abCur ∈ P.map Prod.fst →
        traceFirstFromSq kJoint C P (C.link d_mid sqCur) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, pre,
            ((chainSeg C G [] d_eps (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) pre)).1.filter
              (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd,
            some curPr, none, [], none, []⟩) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        (∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_w2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 6)) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, [], none, []⟩) ∧
      (∀ P, (∀ e ∈ P, e.2 = G e.1) → NoCollL P →
        (∀ q ∈ chainSegQs C G outer.state absIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ (C.start i0) :: chainSegQs C G d_ch0 childIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ P.map Prod.fst) →
        C.link d_mask epsIt ∈ P.map Prod.fst →
        (∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ P.map Prod.fst) →
        (∀ q ∈ chainSegQs C G d_chIdx (opsToIts (some kJoint) (jointT3Ops ptarget gens ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all),
          q ∈ P.map Prod.fst) →
        traceFirstFromSq kJoint C P (C.link d_bat0 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 75)) =
          some ⟨key, trial.state, outer.counter + 54, root, ws_digs, wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, chIdxDigs,
            some ptarget, gens⟩) ∧
      (opsToIts (some kJoint) (jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all =
        t3Its ++ [abBatIt]) ∧
      ZK60.Exec.Link.sqDs (liftH G) { state := d_bat0, counter := 75, key := some kJoint } 551 = batDigs ∧
      { state := d_bat0, counter := 75, key := some kJoint } =
        Tr.absorb (liftH G) { state := d_t3, counter := 75, key := some kJoint }
          (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u") ∧
      d_ch = child.state ∧
      child.key = some kJoint ∧
      child.counter = 0 ∧
      { state := d_t3, counter := 75, key := some kJoint } =
        runOps (liftH G) { state := d_chIdx, counter := 75, key := some kJoint } (jointT3Ops ptarget gens) ∧
      (ZK60.B6b.TowerExec.foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt))
        { state := d_eps, counter := 1, key := some kJoint } [] =
          some (point, ptarget, { state := d_fold, counter := 6, key := some kJoint }, [])) ∧
      (Tr.challengeIndices (liftH G) { state := d_w2, counter := 6, key := some kJoint } sJ.checks sJ.domain =
          some (pos, { state := d_chIdx, counter := 75, key := some kJoint })) ∧
      (foldDigsL = ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
        { state := d_eps, counter := 1, key := some kJoint }) ∧
      (chIdxDigs = ZK60.Exec.Link.sqDs (liftH G) { state := d_w2, counter := 6, key := some kJoint } 69) ∧
      (let t_pre := { state := d_ch, counter := 0, key := some kJoint }
       let t_m := Tr.absorbFp2 (liftH G) (Tr.absorbFp2 (liftH G) t_pre
         (ascii "joint-classifier-fold-target") [tgt]) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
       t_m = { state := d_mask, counter := 0, key := some kJoint } ∧
       t_m.squeeze (liftH G) = (d_eps, { state := d_eps, counter := 1, key := some kJoint })) := by
  obtain ⟨hb_sites, hb_ch, it0, tail, ws_digs, habs_cons, h0_root, htail_f, _,
    htrial_st, htrial_key, htrial_ctr, _, hws_digs_len, hws_eq, _,
    hchild_st, hchild_key, hchild_ctr, hbind_log, htb_bind_abs, htb_bind_anchor⟩ :=
    bindJointOC_chain C G hC_link hL384 hLJ i0 kJoint hC_start c wc heval outer key hkey root trial child ws hbind
  rcases trial with ⟨oAnc, oCnt, tr_key⟩
  dsimp only at htrial_st htrial_key htrial_ctr
  subst htrial_key
  obtain ⟨hwc_len, _⟩ := projectWide_site_props heval
  have h0_mem : (C.link outer.state it0).1 = some key ∧ absAny (C.link outer.state it0) = some root := by
    have h0_link := hC_link outer.state it0
    have h0_it : it0.1.1 = .std (some key) (.absorb (ascii "joint-classifier-final-source-root") root.toList) := by
      have h1 : opsToIts (some key) (bindSitesOps wc root) hb_sites =
          ⟨⟨.std (some key) (.absorb (ascii "joint-classifier-final-source-root") root.toList),
            ⟨⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩,
             by simp only [TItem.len]; exact (hb_sites _ List.mem_cons_self).2.2,
             by simp [rekeyShaped, R_J]⟩⟩, trivial⟩ ::
          opsToIts (some key)
            ([Op.absorb (ascii "joint-classifier-final-site-count") (le64 (UInt64.ofNat wc.length))] ++
             wc.zipIdx.flatMap fun x => siteAbsOps x.2 x.1)
            (fun o ho => hb_sites o (List.mem_cons_of_mem _ ho)) := rfl
      rw [habs_cons] at h1
      have h_eq := (List.cons.inj h1).1
      rw [h_eq]
    refine ⟨by rw [h0_link.1, h0_it]; rfl, ?_⟩
    unfold absAny
    have hld : decodeLink (C.link outer.state it0).2.1 =
        some (outer.state, ⟨.absorb (ascii "joint-classifier-final-source-root") root.toList,
          ⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩⟩) := by
      have h2 := h0_link.2
      rw [h2, h0_it]
      exact decodeLink_msg outer.state ⟨.absorb (ascii "joint-classifier-final-source-root") root.toList,
        ⟨(hb_sites _ List.mem_cons_self).1, (hb_sites _ List.mem_cons_self).2.1⟩⟩
    rw [hld]
    exact digOf?_toList root
  obtain ⟨tgt, ts, eps, t1, point, ptarget, t2, c', pos, t3', gens,
    hne, hcb, hrd, hms, hdf, hfl, hch, hpos, hsc, hfirst'⟩ :=
    firstJoint_decompose (liftH G) tags nttLog kJoint wc child ws root fr b2 hfirst
  have htgt_c : tgt.Canon := claimBatch_tgt_canon _ _ _ _ _ tgt ts hcb
  have hrd5 : fr.fold.rounds.length = 5 := by rw [hrd, hsJ_rowVars]
  let maskOps : List Op :=
    [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
     .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)]
  have hb_mk : ∀ o ∈ maskOps, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L := maskOps_bounds hL384 tgt fr.fold.maskSum
  have hmask_all_abs : ∀ o ∈ maskOps, ∃ l x, o = Op.absorb l x := by
    intro o ho; simp only [maskOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> exact ⟨_, _, rfl⟩
  let t_mask_ops := (child.absorbFp2 (liftH G) (ascii "joint-classifier-fold-target") [tgt]).absorbFp2
    (liftH G) (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
  have ht_mask_eq : t_mask_ops = runOps (liftH G) child maskOps := by
    simp [t_mask_ops, maskOps, runOps, Tr.absorbFp2]
  have ht_mask_cs := jOpsOC_chainSeg C G hC_link maskOps child hb_mk
  have ht_mask_its : opsToItsAt child.key child.counter maskOps hb_mk =
      opsToIts (some kJoint) maskOps hb_mk := by
    rw [hchild_key]
    exact opsToItsAt_of_all_absorb (some kJoint) child.counter maskOps hb_mk hmask_all_abs
  rw [ht_mask_its] at ht_mask_cs
  have ht_mask_kc := runOps_absorb_key_ctr (liftH G) maskOps child hmask_all_abs
  have ht_mask_key : t_mask_ops.key = some kJoint := by rw [ht_mask_eq, ht_mask_kc.1, hchild_key]
  have ht_mask_ctr : t_mask_ops.counter = 0 := by rw [ht_mask_eq, ht_mask_kc.2, hchild_ctr]
  have ht_mask_st : t_mask_ops.state =
      (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
        (opsToIts (some kJoint) maskOps hb_mk)).2 := by
    rw [ht_mask_eq, ht_mask_cs.2.1, hchild_st]
  have hdr1 := LaterExec.drawField_eq (H := liftH G) t_mask_ops true eps t1 hdf
  have hdeps_log := jcDrawFieldOC_chainSeg C G hC_link (by omega : 48 ≤ L) t_mask_ops true
  have hdeps_link := link_squeezeIt_eq C hC_link (by omega : 48 ≤ L) G t_mask_ops
  rw [ht_mask_key, ht_mask_ctr, ht_mask_st] at hdeps_link hdeps_log
  let sq0 := squeezeIt (by omega : 48 ≤ L) (some kJoint) 0
  have h_t1_eq : t1 = { state := G (C.link t_mask_ops.state sq0), counter := 1, key := some kJoint } := by
    rw [hdr1.2]
    have hs1 : (Tr.squeeze (liftH G) t_mask_ops).2.state = G (C.link t_mask_ops.state sq0) := by
      rw [ht_mask_st]; exact hdeps_link.2.symm
    have hs2 : (Tr.squeeze (liftH G) t_mask_ops).2.counter = 1 := by
      show t_mask_ops.counter + 1 = 1; rw [ht_mask_ctr]; rfl
    have hs3 : (Tr.squeeze (liftH G) t_mask_ops).2.key = some kJoint := by
      show t_mask_ops.key = some kJoint; exact ht_mask_key
    exact tr_eq_of hs1 hs2 hs3
  rw [ht_mask_st] at h_t1_eq
  have h_sq_st : (Tr.squeeze (liftH G) t_mask_ops).1 = t1.state := by
    rw [hdr1.2]; rfl
  have heps_val : eps = challengeFp2Of (G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (opsToIts (some kJoint) maskOps hb_mk)).2 sq0)) := by
    rw [hdr1.1, h_sq_st, h_t1_eq]
  have hfl_cs := jcFoldRoundsOC_chainSeg C G hC_link (by omega : 101 ≤ L)
    fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c' hfl
  have hptg_c : ptarget.Canon := foldRounds_canon_tgt (liftH G)
    fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c'
    (Fp2.canon_add _ _) hfl
  have hc'_nil : c' = [] := by
    have aux : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tg0 : Fp2) (t0 : Tr) (c0 pt' : List Fp2)
        (tg' : Fp2) (t' : Tr) (c'' : List Fp2),
        c0 = [] → ZK60.B6b.TowerExec.foldRounds (liftH G) ms pt tg0 t0 c0 = some (pt', tg', t', c'') →
        c'' = [] := by
      intro ms
      induction ms with
      | nil =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hc0 h
        simp only [ZK60.B6b.TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.2.2, hc0]
      | cons m ms ihm =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hc0 h
        rw [ZK60.B6b.TowerExec.foldRounds] at h
        cases ha : advance (liftH G) m tg0 t0 with
        | none => rw [ha] at h; cases h
        | some r =>
          rw [ha] at h
          exact ihm _ _ _ (shrink c0 r.1) _ _ _ _ (by rw [hc0]; rfl) h
    exact aux _ _ _ _ _ _ _ _ _ rfl hfl
  have hpt_len : point.length = 5 ∧ ∀ x ∈ point, x.Canon := by
    have aux : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tg0 : Fp2) (t0 : Tr) (c0 pt' : List Fp2)
        (tg' : Fp2) (t' : Tr) (c'' : List Fp2),
        (∀ x ∈ pt, x.Canon) →
        ZK60.B6b.TowerExec.foldRounds (liftH G) ms pt tg0 t0 c0 = some (pt', tg', t', c'') →
        pt'.length = pt.length + ms.length ∧ ∀ x ∈ pt', x.Canon := by
      intro ms
      induction ms with
      | nil =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hpt h
        simp only [ZK60.B6b.TowerExec.foldRounds, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _, _⟩
        exact ⟨by simp, hpt⟩
      | cons m ms ihm =>
        intro pt tg0 t0 c0 pt' tg' t' c'' hpt h
        rw [ZK60.B6b.TowerExec.foldRounds] at h
        cases ha : advance (liftH G) m tg0 t0 with
        | none => rw [ha] at h; cases h
        | some r =>
          rw [ha] at h
          have hr1_c : r.1.Canon := by
            unfold advance at ha
            by_cases hm1 : (canon m.1 && canon m.2) = true
            · simp only [hm1, ite_true] at ha
              by_cases hm2 : canon (Tr.challengeFp2 (liftH G) (Tr.absorbFp2 (liftH G) t0 (ascii "b6b-source-fold-round") [m.1, m.2])).1 = true
              · simp only [hm2, ite_true, Option.some.injEq] at ha
                rw [← ha]; exact (canon_iff _).mp hm2
              · simp [hm2] at ha
            · simp [hm1] at ha
          have hres := ihm (pt ++ [r.1]) r.2.1 r.2.2 (shrink c0 r.1) pt' tg' t' c''
            (fun x hx => by
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hpt x hx1
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx2
                rw [hx2]; exact hr1_c) h
          refine ⟨?_, hres.2⟩
          rw [hres.1, List.length_append, List.length_cons, List.length_nil, List.length_cons]
          omega
    have h0 := aux fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t1 [] point ptarget t2 c'
      (fun _ hx => by cases hx) hfl
    rw [hrd5, List.length_nil, Nat.zero_add] at h0
    exact h0
  have hb_w2 := w2RootOp_bounds hL384 fr.nextRoot
  have ht3_cs := jcAbOC_chainSeg C G hC_link t2 (ascii "joint-classifier-w2-root-before-source-columns")
    fr.nextRoot.toList (hb_w2 _ List.mem_cons_self)
  have hw2_all_abs : ∀ o ∈ [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList],
      ∃ l x, o = Op.absorb l x := fun o ho => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho; exact ⟨_, _, rfl⟩
  have ht3_jops := jOpsOC_chainSeg C G hC_link
    [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] t2 hb_w2
  have ht3_its : opsToItsAt t2.key t2.counter
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2 =
      opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2 := by
    rw [hfl_cs.2.2.2.1, h_t1_eq]
    exact opsToItsAt_of_all_absorb _ _ _ hb_w2 hw2_all_abs
  rw [ht3_its] at ht3_jops
  set t3 := t2.absorb (liftH G) (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
  have ht3_key : t3.key = some kJoint := by change t2.key = _; rw [hfl_cs.2.2.2.1, h_t1_eq]
  have ht3_ctr : t3.counter = 6 := by
    change t2.counter = 6
    rw [hfl_cs.2.2.2.2.1, hrd5, h_t1_eq]
    rfl
  have hch_cs := jcChIdxOC_chainSeg C G hC_link (by omega : 48 ≤ L) t3 sJ.checks sJ.domain
    pos t3' (by decide +kernel : sJ.domain = 2 ^ 20) hch
  have hch_cnt : idxCnt sJ.checks sJ.checks = 69 := by
    rw [hsJ_checks]; exact idxCnt_275_275
  rw [hch_cnt, ht3_key, ht3_ctr] at hch_cs
  have hpos_275 : pos.length = 275 := by rw [hch_cs.2.2.2.2, hsJ_checks]
  have hcols_275 : fr.cols.length = 275 := by rw [← hpos, hpos_275]
  have hcol : fr.cols.length ≤ sJ.checks := by rw [hcols_275, hsJ_checks]
  have hsc_c := srcCols_canon (liftH G) tags root point pos fr.cols gens hsc
  have hgl : gens.length ≤ sJ.checks := by
    unfold srcCols at hsc
    have := (jcSrcColsOC_chain G (by omega : 64 ≤ L) tags root point (pos.zip fr.cols) gens hsc).1
    rw [List.length_zip, hpos, Nat.min_self, hcols_275] at this
    rw [this, hsJ_checks]
  have hgens_275 : gens.length = 275 := by
    have := (jcSrcColsOC_chain G (by omega : 64 ≤ L) tags root point (pos.zip fr.cols) gens hsc).1
    rw [List.length_zip, hpos, Nat.min_self, hcols_275] at this
    exact this
  have hfb := firstBatchW_eq (liftH G) nttLog sJ sJ.maskWords s2J
    (jointT3 (liftH G) t3' ptarget gens) (ascii "joint-classifier-w2-bat-weights")
    eps ptarget point ts gens true b2 hfirst'
  rcases hfb with ⟨sc, tg, ps, t5, w, hdraws, hgw, hb2_eq⟩
  have hb_t3 := jointT3Ops_bounds hL384 ptarget gens
  have hb_t3all := t3AllOps_bounds hL384 ptarget gens
  have ht4_cs := jOpsOC_chainSeg C G hC_link (jointT3Ops ptarget gens) t3' hb_t3
  have ht4_its : opsToItsAt t3'.key t3'.counter (jointT3Ops ptarget gens) hb_t3 =
      opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 := by
    rw [hch_cs.2.2.1]
    exact opsToItsAt_of_all_absorb _ _ _ hb_t3 (jointT3Ops_all_absorb ptarget gens)
  rw [ht4_its] at ht4_cs
  have ht4_kc := runOps_absorb_key_ctr (liftH G) (jointT3Ops ptarget gens) t3'
    (jointT3Ops_all_absorb ptarget gens)
  have ht4_eq : jointT3 (liftH G) t3' ptarget gens = runOps (liftH G) t3' (jointT3Ops ptarget gens) :=
    jointT3_ops (liftH G) t3' ptarget gens
  have ht4_key : (jointT3 (liftH G) t3' ptarget gens).key = some kJoint := by
    rw [ht4_eq, ht4_kc.1, hch_cs.2.2.1]
  have ht4_ctr : (jointT3 (liftH G) t3' ptarget gens).counter = 75 := by
    rw [ht4_eq, ht4_kc.2, hch_cs.2.2.2.1]
    rfl
  have hdraws_cs := jcDrawsOC_chainSeg C G hC_link (by
    have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
    have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
    omega) (by omega : 48 ≤ L) (jointT3 (liftH G) t3' ptarget gens) ptarget gens sc tg ps t5 hdraws
  have h12_gens : 1 + 2 * gens.length = 551 := by rw [hgens_275]
  have hsc_chain := jcSrcColsOC_chain G (by omega : 64 ≤ L) tags root point (pos.zip fr.cols) gens hsc
  let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some kJoint)
    (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
    ⟨⟨by decide +kernel, by decide +kernel⟩, by
      have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
      have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
      simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  let d_ch' := (chainSeg C G [] (G (C.start i0))
    (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
  let d_mask' := (chainSeg C G [] d_ch' (opsToIts (some kJoint) maskOps hb_mk)).2
  let d_eps' := G (C.link d_mask' sq0)
  let d_fold' := (chainSeg C G [] d_eps' (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).2
  let d_w2' := (chainSeg C G [] d_fold' (opsToIts (some kJoint)
    [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2
  let d_chIdx' := (chainSeg C G [] d_w2' (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69)).2
  let d_t3' := (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2
  let d_bat0' := G (C.link d_t3' abBatIt)
  let srcLog := (OC.runLog G (jcSrcColsOC tags root point (pos.zip fr.cols))).2
  refine ⟨hb_sites, hb_ch, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, t5, w,
    it0, tail, ws_digs, hb_mk, hb_w2, hb_t3, hb_t3all, srcLog,
    hcb, htgt_c, hrd5, hms, hfl_cs.1, hptg_c, hpt_len.1, hpt_len.2,
    hpos_275, hcols_275, hgens_275, hsc_c, hsc, ?_, hsc_chain.2.1, ?_, ?_, ?_,
    heps_val, ?_, hgw, hb2_eq, hws_digs_len, hws_eq,
    habs_cons, h0_root, htail_f, h0_mem.1, h0_mem.2, hbind_log, ?_, htb_bind_abs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hchild_st.symm, hchild_key, hchild_ctr, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  -- 1. openQs membership in srcLog
  · intro h64_loc o ho hc v hv
    have ho_zip : o ∈ (pos.zip fr.cols).map Prod.snd := by
      rw [List.map_snd_zip (le_of_eq hpos.symm)]; exact ho
    exact hsc_chain.2.2 o ho_zip hc v hv
  -- 2. foldDigsL.length = 5
  · have hl_fg : ∀ (ms : List (Fp2 × Fp2)) (tr : Tr),
        (ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) ms tr).length = ms.length := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; simp [ZK60.Lib.SegmentRun.JTower.foldDigs, ih]
    have hdigs_eq : ((chainSeg C G [] (G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
        (opsToIts (some kJoint) maskOps hb_mk)).2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0)))
        (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).1.filter
        (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd =
        ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
          { state := G (C.link (chainSeg C G [] (chainSeg C G [] (G (C.start i0))
              (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
              (opsToIts (some kJoint) maskOps hb_mk)).2 (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0)),
            counter := 1, key := some kJoint } := by
      have hs := hfl_cs.2.2.2.2.2
      rw [h_t1_eq] at hs
      exact sqDigsOf_eq_some _ _ hs
    rw [hdigs_eq, hl_fg, hrd5]
  -- 3. chIdxDigs.length = 69
  · rw [List.length_map]
    exact (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 69 (some kJoint) 6 d_w2').1
  -- 4. batDigs.length = 551
  · rw [List.length_map]
    exact (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 551 (some kJoint) 75 d_bat0').1
  -- 5. draws at { state := d_t3, ... }
  · have hs_w2 : t3.state = d_w2' := by
      change (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = d_w2'
      rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
    have h_tr_eq : ({ state := d_t3', counter := (75 : UInt64), key := some kJoint } : Tr) =
        jointT3 (liftH G) t3' ptarget gens := by
      have hs1 : d_t3' = (jointT3 (liftH G) t3' ptarget gens).state := by
        rw [ht4_eq, ht4_cs.2.1, hch_cs.2.1, hs_w2]
      exact tr_eq_of hs1 ht4_ctr.symm ht4_key.symm
    rw [h_tr_eq]; exact hdraws
  -- 6. firstJointOC runLog
  · unfold firstJointOC
    rw [jcOGuard_pos _ hcol, jcOGuard_pos _ hne, hcb]
    dsimp only
    rw [jcOGuard_pos _ hrd, jcOGuard_pos _ hms]
    rw [OC.runLog_bind, ht_mask_cs.1, jOpsOC_run, ← ht_mask_eq]
    dsimp only [jcOBind]
    rw [OC.runLog_bind, hdeps_log.1, jcDrawFieldOC_run, hdf]
    dsimp only
    rw [OC.runLog_bind, hfl_cs.2.1, jcFoldRoundsOC_run, hfl]
    dsimp only
    rw [OC.runLog_bind, ht3_cs.1, ht3_cs.2.1]
    have ht2_key : t2.key = some kJoint := by rw [hfl_cs.2.2.2.1, h_t1_eq]
    rw [OC.runLog_bind, hch_cs.1, jcChIdxOC_run, hch]
    dsimp only
    rw [jcOGuard_pos _ hpos, OC.runLog_bind]
    have hsc_run : OC.run G (jcSrcColsOC tags root point (pos.zip fr.cols)) = some gens := by
      rw [jcSrcColsOC_run]; exact hsc
    rw [hsc_run]
    dsimp only
    rw [jcOGuard_pos _ hgl]
    rw [OC.runLog_bind, ht4_cs.1, jOpsOC_run, ← ht4_eq]
    rw [OC.runLog_bind, hdraws_cs.1]
    have h_dr_run : OC.run G (jcDrawsOC (jointT3 (liftH G) t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true) = some (sc, tg, ps, t5) := by
      rw [jcDrawsOC_run]; exact hdraws
    rw [h_dr_run]
    dsimp only
    simp only [OC.runLog, List.append_nil, List.append_assoc]
    have h_dmask : t_mask_ops.state = d_mask' := ht_mask_st
    have h_dfold : t2.state = d_fold' := by rw [hfl_cs.2.2.1, h_t1_eq]
    have h_dw2 : t3.state = d_w2' := by
      change (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = d_w2'
      rw [ht3_jops.2.1, h_dfold]
    have h_dchIdx : t3'.state = d_chIdx' := by rw [hch_cs.2.1, h_dw2]
    have h_dt3 : (jointT3 (liftH G) t3' ptarget gens).state = d_t3' := by rw [ht4_eq, ht4_cs.2.1, h_dchIdx]
    have h_dbat : (Tr.absorb (liftH G) (jointT3 (liftH G) t3' ptarget gens)
        (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state = d_bat0' := by
      have h_ab := jOpsOC_chainSeg C G hC_link
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
        (jointT3 (liftH G) t3' ptarget gens) (fun o ho => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho
          exact hb_t3all _ (List.mem_append_right _ List.mem_cons_self))
      have h_ab_st : (Tr.absorb (liftH G) (jointT3 (liftH G) t3' ptarget gens)
          (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state =
          (chainSeg C G [] (jointT3 (liftH G) t3' ptarget gens).state [abBatIt]).2 := by
        simpa [runOps, opsToItsAt, ht4_key] using h_ab.2.1
      rw [h_ab_st, h_dt3]; rfl
    have ht1_st : t1.state = d_eps' := by rw [h_t1_eq]
    have ht1_key : t1.key = some kJoint := by rw [h_t1_eq]
    have ht1_ctr : t1.counter = 1 := by rw [h_t1_eq]
    have ht2_key : t2.key = some kJoint := by rw [hfl_cs.2.2.2.1, h_t1_eq]
    rw [hchild_st, ht1_st, ht1_key, ht1_ctr, ht2_key, h_dfold, h_dw2, h_dchIdx, h_dt3, h_dbat, ht4_key, ht4_ctr, h12_gens]
    simp only [chainLogSeg, List.nil_append, List.cons_append]
    rfl
  -- 7. traceFirstFromSq at c = 0
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub
    let childIts' := opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch
    let d_ch' := (chainSeg C G [] (G (C.start i0)) childIts').2
    let maskIts' := opsToIts (some kJoint) maskOps hb_mk
    have htb_mk := traceBackStep_chain C G hP hnc d_ch' maskIts' hmk_sub
    have hlen_mk : maskIts'.length = 2 := rfl
    rw [hlen_mk] at htb_mk
    have habs_mk := absPairsOf_chainSeg_opsToIts C G (some kJoint) maskOps hb_mk hmask_all_abs d_ch'
    have htb_ch := traceBackStep_chain C G hP hnc (G (C.start i0)) childIts'
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
    have hlen_ch : childIts'.length = 8 := rfl
    rw [hlen_ch] at htb_ch
    have habs_ch := absPairsOf_chainSeg_opsToIts C G (some kJoint)
      (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch
      (by intro o ho; simp only [jointChildOps, List.mem_cons, List.mem_nil_iff, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)
      (G (C.start i0))
    have hdc := decChildOps_ops kJoint key root ⟨oAnc, oCnt, some key⟩
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [C.ldec_link]; dsimp only [squeezeIt, guard]
    simp only [ite_true, Pure.pure]
    rw [htb_mk]; dsimp only
    rw [habs_mk]; dsimp only
    simp only [maskOps, opsToPairs]
    rw [decMaskOps_ops tgt fr.fold.maskSum]; dsimp only
    rw [htb_ch]; dsimp only
    rw [habs_ch]; dsimp only
    rw [hdc]; dsimp only
    rw [htb_bind_anchor P hP hnc habs_sub hsq_sub]; dsimp only
    exact congrArg some (by rw [← htrial_ctr])
  -- 8. traceFirstFromSq at c = 1..5
  · intro P j hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub pre d_pre curPr abCur sqCur d_mid hpre_sub h_abCur_mem
    have hj_lt : j.1 < fr.fold.rounds.length := by omega
    have hcur_eq : fr.fold.rounds[j.1]'hj_lt = curPr := by
      simp [curPr, List.getD_eq_getElem?_getD, hj_lt]
    have hpre_len : pre.length = j.1 := by simp [pre, hj_lt.le]
    have hc_nz : UInt64.ofNat (j.1 + 1) ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      simp at this
      omega
    have hc_rng : 1 ≤ (UInt64.ofNat (j.1 + 1)).toNat ∧ (UInt64.ofNat (j.1 + 1)).toNat ≤ 5 := by
      have hj5 : j.1 < 5 := j.2
      simp [UInt64.toNat_ofNat']; omega
    have hc_m1 : (UInt64.ofNat (j.1 + 1)).toNat - 1 = j.1 := by
      have hj5 : j.1 < 5 := j.2
      simp [UInt64.toNat_ofNat']; omega
    have hpre_c : ∀ m ∈ pre, m.1.Canon ∧ m.2.Canon := fun m hm =>
      hfl_cs.1 m (List.mem_of_mem_take hm)
    have hcur_c : curPr.1.Canon ∧ curPr.2.Canon := by
      rw [← hcur_eq]; exact hfl_cs.1 _ (List.getElem_mem hj_lt)
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_itc : (squeezeIt (by omega : 48 ≤ L) (some kJoint) (UInt64.ofNat (j.1 + 1))).1.1 =
        .std (some kJoint) (.squeeze (UInt64.ofNat (j.1 + 1))) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_itc]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc_nz),
      ite_eq_left_of_eq_true _ _ (eq_true hc_rng)]
    have htb_1 := traceBackStep_chain C G hP hnc d_pre [abCur]
      (fun q hq => by
        simp only [chainSegQs, List.mem_cons, List.mem_nil_iff, or_false] at hq
        subst hq; exact h_abCur_mem)
    change traceBackStep C P 1 (G (C.link d_pre abCur)) = _ at htb_1
    rw [htb_1]; dsimp only
    simp only [absPairsOf, chainSeg, List.nil_append, abCur, Option.map_some]
    rw [decOneFoldOp_ops curPr.1 curPr.2 hcur_c.1 hcur_c.2]
    dsimp only
    rw [hc_m1, ← hpre_len]
    have htb_pre := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      pre 1 _ hpre_c hpre_sub
    rw [htb_pre]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr])
  -- 9. traceFirstFromSq at c = 6
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub hfold_sub hw2_sub
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_it6 : (squeezeIt (by omega : 48 ≤ L) (some kJoint) 6).1.1 = .std (some kJoint) (.squeeze 6) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_it6]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (6 : UInt64) ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (1 ≤ (6 : UInt64).toNat ∧ (6 : UInt64).toNat ≤ 5)))]
    have htb_w2 := traceBackStep_chain C G hP hnc _
      (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)
      hw2_sub
    have h_w2_len : (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2).length = 1 :=
      opsToIts_length _ _ _
    rw [h_w2_len] at htb_w2
    rw [htb_w2]; dsimp only
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint)
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      hw2_all_abs _]
    dsimp only [opsToPairs]
    rw [decW2RootOp_ops fr.nextRoot]; dsimp only
    have htb_fold := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      fr.fold.rounds 1 _ hfl_cs.1 hfold_sub
    rw [hrd5] at htb_fold
    rw [htb_fold]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr])
  -- 10. traceFirstFromSq at c = 75
  · intro P hP hnc habs_sub hsq_sub hch_sub hmk_sub heps_sub hfold_sub hw2_sub hchIdx_sub ht3_sub
    unfold traceFirstFromSq
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    have h_it75 : (squeezeIt (by omega : 48 ≤ L) (some kJoint) 75).1.1 = .std (some kJoint) (.squeeze 75) := rfl
    rw [C.ldec_link]; dsimp only; rw [h_it75]; dsimp only [guard]
    simp only [ite_true, Pure.pure]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (75 : UInt64) ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (1 ≤ (75 : UInt64).toNat ∧ (75 : UInt64).toNat ≤ 5))),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide : (75 : UInt64) ≠ 6))]
    let t3AllOps := jointT3Ops ptarget gens ++
      [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
    have ht3all_len : t3AllOps.length = 552 := by
      simp only [t3AllOps, List.length_append, jointT3Ops_length, hgens_275, List.length_cons, List.length_nil]
    have ht3_split : opsToIts (some kJoint) t3AllOps hb_t3all =
        opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 ++ [abBatIt] := by
      have aux : ∀ (ops : List Op) (hb1 : ∀ o ∈ ops, _) (hb2 : ∀ o ∈ ops ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")], _),
          opsToIts (some kJoint) (ops ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb2 =
            opsToIts (some kJoint) ops hb1 ++ [abBatIt] := by
        intro ops
        induction ops with
        | nil => intro _ _; rfl
        | cons o os iho =>
          intro hb1 hb2
          cases o <;> (simp only [List.cons_append, opsToIts]; exact congrArg (_ :: ·) (iho _ _))
      exact aux (jointT3Ops ptarget gens) hb_t3 hb_t3all
    have ht3_seg_eq : (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) t3AllOps hb_t3all)).2 =
        G (C.link (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2 abBatIt) := by
      rw [ht3_split, chainSeg_append]; rfl
    have htb_t3 := traceBackStep_chain C G hP hnc d_chIdx' (opsToIts (some kJoint) t3AllOps hb_t3all) ht3_sub
    rw [opsToIts_length, ht3all_len] at htb_t3
    rw [← ht3_seg_eq, htb_t3]; dsimp only
    have ht3_all_abs : ∀ o ∈ t3AllOps, ∃ l x, o = Op.absorb l x := by
      intro o ho
      rcases List.mem_append.mp ho with h1 | h2
      · exact jointT3Ops_all_absorb ptarget gens o h1
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2; subst h2; exact ⟨_, _, rfl⟩
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint) t3AllOps hb_t3all ht3_all_abs _]
    dsimp only
    have hops_pairs : opsToPairs t3AllOps =
        (ascii "joint-classifier-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
        (gens.flatMap fun g =>
          [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
           (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
        [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")] := by
      have aux : ∀ (gs : List (ℕ × Fp2 × Fp2)),
          opsToPairs ((gs.flatMap fun g =>
            [Op.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
             Op.absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
            [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) =
          (gs.flatMap fun g =>
            [(ascii "joint-classifier-sampled-source-index", le64 (UInt64.ofNat g.1)),
             (ascii "joint-classifier-authenticated-source-and-u", [g.2.1, g.2.2].flatMap Fp2.toBytes)]) ++
          [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u")] := by
        intro gs
        rw [opsToPairs_append, opsToPairs_flatMap]
        rfl
      simp only [t3AllOps, jointT3Ops, List.cons_append, opsToPairs, aux]
    rw [hops_pairs]
    rw [decJointT3DrawsOps_of_pairs ptarget hptg_c gens hgens_275
      (decJointT3Pairs_of_gens 275 gens hgens_275 hsc_c)]
    dsimp only
    have htb_chIdx := traceBackStep_chain C G hP hnc _
      (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69) hchIdx_sub
    have hchIdx_rlen : (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69).length = 69 := by
      simp [sqRangeIts]
    rw [hchIdx_rlen] at htb_chIdx
    rw [htb_chIdx]; dsimp only
    have hchIdx_digs := (chainSeg_sqRangeIts C G (by omega : 48 ≤ L) 69 (some kJoint) 6 d_w2').2
    rw [hchIdx_digs]; dsimp only
    have htb_w2 := traceBackStep_chain C G hP hnc _
      (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)
      hw2_sub
    have h_w2_len : (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2).length = 1 :=
      opsToIts_length _ _ _
    rw [h_w2_len] at htb_w2
    rw [htb_w2]; dsimp only
    rw [absPairsOf_chainSeg_opsToIts C G (some kJoint)
      [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
      hw2_all_abs _]
    dsimp only [opsToPairs]
    rw [decW2RootOp_ops fr.nextRoot]; dsimp only
    have htb_fold := traceFoldPairsBack_fds_of_chain C G hP hnc (some kJoint) (by omega : 101 ≤ L)
      fr.fold.rounds 1 _ hfl_cs.1 hfold_sub
    rw [hrd5] at htb_fold
    rw [htb_fold]; dsimp only
    have htb_eps := traceFromAfterEps_of_chain C G P hP hnc kJoint key root oAnc oCnt
      wc ws_digs tgt fr.fold.maskSum (G (C.start i0))
      (chainSeg C G [] (G (C.start i0))
        (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch)).2
      (chainSeg C G [] _ (opsToIts (some kJoint) maskOps hb_mk)).2
      (opsToIts (some kJoint) (jointChildOps kJoint key shield3bOutJointGeo root ⟨oAnc, oCnt, some key⟩) hb_ch) rfl rfl
      (fun q hq => hch_sub q (List.mem_cons_of_mem _ hq))
      (opsToIts (some kJoint) maskOps hb_mk) rfl rfl hmk_sub
      (squeezeIt (by omega : 48 ≤ L) (some kJoint) 0) rfl heps_sub
      (htb_bind_anchor P hP hnc habs_sub hsq_sub)
    unfold traceFromAfterEps at htb_eps ⊢
    rw [htb_eps]
    exact congrArg some (by rw [← htrial_ctr])
  -- 11. opsToIts t3All = t3Its ++ [abBatIt]
  · have aux : ∀ (ops : List Op) (hb1 : ∀ o ∈ ops, _) (hb2 : ∀ o ∈ ops ++
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")], _),
      opsToIts (some kJoint) (ops ++
        [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb2 =
        opsToIts (some kJoint) ops hb1 ++ [abBatIt] := by
      intro ops
      induction ops with
      | nil => intro _ _; rfl
      | cons o os iho =>
        intro hb1 hb2
        cases o <;> (simp only [List.cons_append, opsToIts]; exact congrArg (_ :: ·) (iho _ _))
    exact aux (jointT3Ops ptarget gens) hb_t3 hb_t3all
  -- 12. sqDs 551 = batDigs
  · rw [← h12_gens]
    let tr_bat0 : Tr := { state := d_bat0', counter := 75, key := some kJoint }
    exact (chainSeg_sqRangeIts_sqDs C G hC_link (by omega : 48 ≤ L) (1 + 2 * gens.length) tr_bat0).symm
  -- 13. Tr.absorb ... (scalar,ordered-source-and-u)
  · let tr_w2r : Tr := { state := (chainSeg C G [] d_chIdx' (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2, counter := 75, key := some kJoint }
    have h_ab := jOpsOC_chainSeg C G hC_link
      [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]
      tr_w2r
      (fun o ho => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho; subst ho
        exact hb_t3all _ (List.mem_append_right _ List.mem_cons_self))
    have hs1 : (Tr.absorb (liftH G) tr_w2r
        (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")).state =
        G (C.link d_t3' abBatIt) := by
      have h1 : (runOps (liftH G) tr_w2r
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]).state =
          (chainSeg C G [] tr_w2r.state _).2 := h_ab.2.1
      dsimp only [runOps, opsToItsAt, opsToIts, chainSeg] at h1
      rw [h1]
    exact tr_eq_of hs1.symm rfl rfl
  -- 14. runOps t3' (jointT3Ops ptarget gens)
  · let tr_chIdx : Tr := { state := (chainSeg C G [] d_w2' (sqRangeIts (by omega) (some kJoint) 6 69)).2, counter := 75, key := some kJoint }
    have hs_eq : (runOps (liftH G) tr_chIdx (jointT3Ops ptarget gens)).state =
        (chainSeg C G [] (chainSeg C G [] d_w2' (sqRangeIts (by omega) (some kJoint) 6 69)).2
          (opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3)).2 := by
      have h2 := jOpsOC_chainSeg C G hC_link (jointT3Ops ptarget gens) tr_chIdx hb_t3
      have h3 : opsToItsAt (some kJoint) (75 : UInt64) (jointT3Ops ptarget gens) hb_t3 =
          opsToIts (some kJoint) (jointT3Ops ptarget gens) hb_t3 :=
        opsToItsAt_of_all_absorb _ _ _ hb_t3 (jointT3Ops_all_absorb ptarget gens)
      rw [h3] at h2
      exact h2.2.1
    have hkc := runOps_absorb_key_ctr (liftH G) (jointT3Ops ptarget gens)
      tr_chIdx (jointT3Ops_all_absorb ptarget gens)
    exact tr_eq_of hs_eq.symm hkc.2.symm hkc.1.symm
  -- 15. foldRounds
  · let tr_fold : Tr := { state := (chainSeg C G [] d_eps' (foldRoundPairIts (some kJoint) 1 (by omega : 101 ≤ L) fr.fold.rounds)).2, counter := 6, key := some kJoint }
    have h_t2_eq : tr_fold = t2 := by
      refine tr_eq_of ?_ ?_ ?_
      · rw [hfl_cs.2.2.1, h_t1_eq]
      · rw [hfl_cs.2.2.2.2.1, hrd5, h_t1_eq]; rfl
      · rw [hfl_cs.2.2.2.1, h_t1_eq]
    change ZK60.B6b.TowerExec.foldRounds (liftH G) fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt))
      { state := d_eps', counter := 1, key := some kJoint } [] = some (point, ptarget, tr_fold, [])
    conv_rhs => rw [← hc'_nil]
    rw [h_t2_eq, ← h_t1_eq]; exact hfl
  -- 16. challengeIndices
  · let tr_w2 : Tr := { state := (chainSeg C G [] d_fold' (opsToIts (some kJoint) [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2, counter := 6, key := some kJoint }
    have h_t3_eq : tr_w2 = t3 := by
      refine tr_eq_of ?_ ht3_ctr.symm ht3_key.symm
      change _ = (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state
      rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
    let tr_chIdx2 : Tr := { state := (chainSeg C G [] d_w2' (sqRangeIts (by omega : 48 ≤ L) (some kJoint) 6 69)).2, counter := 75, key := some kJoint }
    have h_t3'_eq : tr_chIdx2 = t3' := by
      refine tr_eq_of ?_ hch_cs.2.2.2.1.symm hch_cs.2.2.1.symm
      rw [hch_cs.2.1]
      change (chainSeg C G [] (chainSeg C G [] d_fold' (opsToIts (some kJoint)
        [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2 _).2 =
        (chainSeg C G [] t3.state _).2
      have hs : t3.state = (chainSeg C G [] d_fold' (opsToIts (some kJoint)
          [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2)).2 := by
        show (runOps (liftH G) t2 [Op.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList]).state = _
        rw [ht3_jops.2.1, hfl_cs.2.2.1, h_t1_eq]
      rw [hs]
    change Tr.challengeIndices (liftH G) tr_w2 sJ.checks sJ.domain = some (pos, tr_chIdx2)
    rw [h_t3_eq, h_t3'_eq]; exact hch
  -- 17. foldDigsL = foldDigs ...
  · have hs := hfl_cs.2.2.2.2.2
    rw [h_t1_eq] at hs
    exact sqDigsOf_eq_some _ _ hs
  -- 18. chIdxDigs = sqDs 69
  · rw [show (69 : ℕ) = pos.length / 4 + 1 from by rw [hpos_275]]
    have h18 := chainSeg_sqRangeIts_sqDs C G hC_link (by omega : 48 ≤ L) (pos.length / 4 + 1)
      { state := d_w2', counter := 6, key := some kJoint }
    simpa only [d_w2', d_fold', d_eps', d_mask', d_ch', maskOps, sq0] using h18
  -- 19. t_m and t_m.squeeze
  · dsimp only
    have h_ch_eq : ({ state := d_ch', counter := (0 : UInt64), key := some kJoint } : Tr) = child :=
      tr_eq_of hchild_st.symm hchild_ctr.symm hchild_key.symm
    rw [h_ch_eq]
    let tr_tm : Tr := { state := d_mask', counter := 0, key := some kJoint }
    have h_tm_eq : Tr.absorbFp2 (liftH G) (Tr.absorbFp2 (liftH G) child
        (ascii "joint-classifier-fold-target") [tgt])
        (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum] = tr_tm :=
      tr_eq_of ht_mask_st ht_mask_ctr ht_mask_key
    refine ⟨h_tm_eq, ?_⟩
    change Tr.squeeze (liftH G) t_mask_ops = _
    apply Prod.ext
    · change (Tr.squeeze (liftH G) t_mask_ops).1 = _
      rw [h_t1_eq] at hdr1
      exact (congrArg Tr.state hdr1.2).symm
    · rw [← h_t1_eq]
      exact hdr1.2.symm

end JointCover

/-! ## 4. Top-level instantiation `hFirstJ_inst` and non-vacuity -/

section Instantiation

open scoped ENNReal

private theorem psOf_canon :
    ∀ (gens : List (ℕ × Fp2 × Fp2)) (ds : List Dig),
      ∀ p ∈ ZK60.Lib.SegmentRun.JTower.psOf gens ds, p.2.1.Canon ∧ p.2.2.Canon
  | [], _, _, hp => by cases hp
  | _ :: _, [], _, hp => by cases hp
  | _ :: _, [_], _, hp => by cases hp
  | _ :: gs, a :: u :: ds, p, hp => by
    rw [ZK60.Lib.SegmentRun.JTower.psOf_cons2, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨canon_challengeFp2Of a, canon_challengeFp2Of u⟩
    · exact psOf_canon gs ds p hp'

private theorem jointSrcFlat_agree {K : Type} [Field K] [Algebra GF K] (U : K)
    (V : (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) :
    ∀ row < sJ.rows, ∀ col (hcol : col < sJ.width),
      jointSrcFlat U V (row * sJ.width + col) =
        ZK60.Sound.decodeRows (encJ U) eJ V (rowBits sJ.rowVars row)
          ⟨col, Nat.lt_of_lt_of_le hcol (Nat.le_add_right _ _)⟩ := by
  intro row hrow col hcol
  have hdiv : (row * sJ.width + col) / sJ.width = row := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hnJ, Nat.div_eq_of_lt hcol, zero_add]
  have hmod : (row * sJ.width + col) % sJ.width = col := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
  have hlt : (row * sJ.width + col) / sJ.width < 2 ^ sJ.rowVars := by
    rw [hdiv]; exact lt_of_lt_of_le hrow hrowsJ
  unfold jointSrcFlat
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [hdiv, hmod]

private theorem mem_map_fst_of_chainLogSeg {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig)
    {Ls xs : List (QB L × Dig)} {d0 : Dig} {its : List (ItF R_J Ks_J L)}
    (hsub : ∀ e ∈ xs, e ∈ Ls) (hxs : xs = chainLogSeg C G d0 its) :
    ∀ q ∈ chainSegQs C G d0 its, q ∈ Ls.map Prod.fst := by
  intro q hq
  rw [← chainLogSeg_fst C G d0 its, ← hxs, List.mem_map] at hq
  rcases hq with ⟨e, he, rfl⟩
  exact List.mem_map.mpr ⟨e, hsub e he, rfl⟩

private theorem foldl_fents_congr {K M1 M2 Msg : Type} [Field K]
    (gR1 : M1 → Msg) (gR2 : M2 → Msg) (rp : Msg → K → Polynomial K)
    (ch1 : List Sound.Dg → K) (ch2 : List Sound.Dg → K)
    (hch : ∀ ds, ch1 ds = ch2 ds) :
    ∀ (xs : List (M1 × List Sound.Dg)) (ys : List (M2 × List Sound.Dg)) (acc : K)
      (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length), gR1 xs[i].1 = gR2 (ys[i]'(hlen ▸ hi)).1 ∧ xs[i].2 = (ys[i]'(hlen ▸ hi)).2) →
      xs.foldl (fun s e => (rp (gR1 e.1) s).eval (ch1 e.2)) acc =
        ys.foldl (fun s e => (rp (gR2 e.1) s).eval (ch2 e.2)) acc
  | [], [], acc, _, _ => rfl
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, acc, hlen, hpair => by
    have h0 := hpair 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    have htl : xs.length = ys.length := by simpa using hlen
    simp only [List.foldl_cons, h0.1, h0.2]
    rw [hch y.2]
    exact foldl_fents_congr gR1 gR2 rp ch1 ch2 hch xs ys _ htl
      (fun i hi => hpair (i + 1) (Nat.succ_lt_succ hi))

private theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

private theorem sqRangeIts_widePts_vals {L : ℕ} {ι : Type} (hL48 : 48 ≤ L)
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (S : Steps (ItF R_J Ks_J L))
    (G : QB L → Dig) (k : Option Dig) (c0 : UInt64) (N : ℕ) (hN : N < 2 ^ 64)
    (hwd : S.wd (squeezeIt hL48 k c0) = N)
    (hcont : ∀ m, S.cont (squeezeIt hL48 k c0) m = squeezeIt hL48 k (c0 + UInt64.ofNat (m + 1)))
    (d0 : Dig) :
    let its := sqRangeIts hL48 k c0 N
    let it0 := squeezeIt hL48 k c0
    let y0 := C.link d0 it0
    (∀ j : Fin (S.wd it0),
      widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) j =
        C.link (chainSeg C G [] d0 (its.take j.1)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat j.1))) ∧
    List.ofFn (wideVals G y0 (C.nxF S y0) (S.wd it0)) = (chainSeg C G [] d0 its).1.map Prod.snd := by
  intro its it0 y0
  have aux : ∀ m (hm : m < S.wd it0),
      wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨m, hm⟩ =
        G (widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro hm; simp [wideVals, wideValsN, widePts_zero y0 (C.nxF S y0) _ hm]
    | succ r ihr =>
      intro hr
      have hwsucc := widePts_succ y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) r hr
      rw [hwsucc]
      rfl
  have hstep_pts : ∀ m (hm : m < S.wd it0),
      widePts y0 (C.nxF S y0) (wideVals G y0 (C.nxF S y0) (S.wd it0)) ⟨m, hm⟩ =
        C.link (chainSeg C G [] d0 (its.take m)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat m)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [widePts_zero]
      simp [y0, it0, chainSeg]
    | succ r ihr =>
      intro hr
      have hr0 : r < S.wd it0 := Nat.lt_of_succ_lt hr
      have hrN : r + 1 ≤ N := hwd ▸ hr.le
      rw [widePts_succ]
      have hnx : C.nxF S y0 r (wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨r, hr0⟩) =
          C.link (wideVals G y0 (C.nxF S y0) (S.wd it0) ⟨r, hr0⟩) (S.cont it0 r) := by
        dsimp only [ChainEncF.nxF]
        rw [C.ldec_link]
        rfl
      rw [hnx, aux r hr0, ihr hr0, hcont r]
      have htake : its.take (r + 1) = its.take r ++ [squeezeIt hL48 k (c0 + UInt64.ofNat r)] := by
        simp only [its, sqRangeIts, ← List.map_take, List.take_range]
        rw [Nat.min_eq_left hrN, Nat.min_eq_left (Nat.le_of_succ_le hrN), List.range_succ,
          List.map_append, List.map_singleton]
      rw [htake, chainSeg_snoc]
  refine ⟨fun j => hstep_pts j.1 j.isLt, ?_⟩
  apply List.ext_getElem
  · rw [List.length_map, chainSeg_fst_length, List.length_nil, Nat.zero_add]
    simp [it0, hwd, its, sqRangeIts]
  · intro i hi1 hi2
    have hi_wd : i < S.wd it0 := by simpa using hi1
    have hiN : i < N := hwd ▸ hi_wd
    rw [List.getElem_ofFn, aux i hi_wd, hstep_pts i hi_wd]
    have hi_len : i < its.length := by simp [its, sqRangeIts, hiN]
    have hget : its[i]'hi_len = squeezeIt hL48 k (c0 + UInt64.ofNat i) := by
      simp [its, sqRangeIts]
    have hsplit : its = its.take i ++ squeezeIt hL48 k (c0 + UInt64.ofNat i) :: its.drop (i + 1) := by
      conv_lhs => rw [list_split_at its hi_len, hget]
    have hseg1 : (chainSeg C G [] d0 its).1 =
        (chainSeg C G [] d0 (its.take i)).1 ++
          [(squeezeIt hL48 k (c0 + UInt64.ofNat i),
            G (C.link (chainSeg C G [] d0 (its.take i)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat i))))] ++
          (chainSeg C G [] (G (C.link (chainSeg C G [] d0 (its.take i)).2
            (squeezeIt hL48 k (c0 + UInt64.ofNat i)))) (its.drop (i + 1))).1 := by
      conv_lhs => rw [hsplit, chainSeg_append]
      rw [chainSeg, chainSeg_acc_eq]
    have hlen_t : (chainSeg C G [] d0 (its.take i)).1.length = i := by
      rw [chainSeg_fst_length, List.length_nil, Nat.zero_add, List.length_take]; simp [its, sqRangeIts]; omega
    have hidx : ((chainSeg C G [] d0 (its.take i)).1 ++
        [(squeezeIt hL48 k (c0 + UInt64.ofNat i),
          G (C.link (chainSeg C G [] d0 (its.take i)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat i))))] ++
        (chainSeg C G [] (G (C.link (chainSeg C G [] d0 (its.take i)).2
          (squeezeIt hL48 k (c0 + UInt64.ofNat i)))) (its.drop (i + 1))).1)[i]'(by simp [hlen_t]) =
        (squeezeIt hL48 k (c0 + UInt64.ofNat i),
          G (C.link (chainSeg C G [] d0 (its.take i)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat i)))) := by
      have hlen_lt : i < ((chainSeg C G [] d0 (its.take i)).1 ++
          [(squeezeIt hL48 k (c0 + UInt64.ofNat i),
            G (C.link (chainSeg C G [] d0 (its.take i)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat i))))]).length := by
        simp [hlen_t]
      have hlen_le : (chainSeg C G [] d0 (its.take i)).1.length ≤ i := hlen_t.le
      rw [List.getElem_append_left hlen_lt, List.getElem_append_right hlen_le]
      simp [hlen_t]
    have h_el : (chainSeg C G [] d0 its).1[i]'(by rw [chainSeg_fst_length, List.length_nil, Nat.zero_add]; exact hi_len) =
        (squeezeIt hL48 k (c0 + UInt64.ofNat i),
          G (C.link (chainSeg C G [] d0 (its.take i)).2 (squeezeIt hL48 k (c0 + UInt64.ofNat i)))) := by
      simpa only [hseg1] using hidx
    rw [List.getElem_map, h_el]

private theorem list_take_zip {α β : Type} :
    ∀ (k : ℕ) (xs : List α) (ys : List β), (xs.zip ys).take k = (xs.take k).zip (ys.take k)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _, [] => by simp
  | k + 1, x :: xs, y :: ys => congrArg ((x, y) :: ·) (list_take_zip k xs ys)

private theorem sqRangeIts_length {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (N : ℕ) :
    (sqRangeIts hL48 k c0 N).length = N := by
  simp only [sqRangeIts, List.length_map, List.length_range]

private theorem sqRangeIts_getElem {L : ℕ} (hL48 : 48 ≤ L) (k : Option Dig) (c0 : UInt64) (N i : ℕ)
    (hi : i < (sqRangeIts hL48 k c0 N).length) :
    (sqRangeIts hL48 k c0 N)[i]'hi = squeezeIt hL48 k (c0 + UInt64.ofNat i) := by
  simp only [sqRangeIts, List.getElem_map, List.getElem_range]

private theorem sqRangeIts_mem_chainSegQs {L : ℕ} {ι : Type} (hL48 : 48 ≤ L)
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (G : QB L → Dig) (k : Option Dig)
    (c0 : UInt64) (N : ℕ) (d0 : Dig) (j : ℕ) (hj : j < N) :
    C.link (chainSeg C G [] d0 ((sqRangeIts hL48 k c0 N).take j)).2
      (squeezeIt hL48 k (c0 + UInt64.ofNat j)) ∈
      chainSegQs C G d0 (sqRangeIts hL48 k c0 N) := by
  have hj_len : j < (sqRangeIts hL48 k c0 N).length := by
    rw [sqRangeIts_length]; exact hj
  have hget := sqRangeIts_getElem hL48 k c0 N j hj_len
  have hsplit : sqRangeIts hL48 k c0 N = (sqRangeIts hL48 k c0 N).take j ++
      squeezeIt hL48 k (c0 + UInt64.ofNat j) :: (sqRangeIts hL48 k c0 N).drop (j + 1) := by
    conv_lhs => rw [list_split_at _ hj_len, hget]
  have h_rhs : chainSegQs C G d0 (sqRangeIts hL48 k c0 N) =
      chainSegQs C G d0 ((sqRangeIts hL48 k c0 N).take j) ++
      chainSegQs C G (chainSeg C G [] d0 ((sqRangeIts hL48 k c0 N).take j)).2
        (squeezeIt hL48 k (c0 + UInt64.ofNat j) :: (sqRangeIts hL48 k c0 N).drop (j + 1)) := by
    conv_lhs => rw [hsplit, chainSegQs_append]
  rw [h_rhs]
  exact List.mem_append_right _ List.mem_cons_self

set_option maxHeartbeats 4800000 in
/-- **Joint first-rung cover inclusion**: `JointFirstBad` on the extracted `jointSrcFlat` table implies
`Ev_joint`. -/
theorem jointFirstBad_sub_ev_joint {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L)
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)
    (e2J : ℕ) {ι : Type} [Nonempty ι] (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    (i0 : ι) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (hC_start : C.start i0 = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩))
    (G : QB L → Dig) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcV V.tags L (by omega) U
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    JointFirstBad U (by omega) key domain V base hw s Ic Adv e2J jcsEv X G →
      Ev_joint U hbij (by omega) (by omega) V.tags V.jointKey e2J V.nttLog C Adv PreOC G := by
  intro A_xev r_xev X hbad
  by_contra hnev
  unfold Ev_joint at hnev
  dsimp only at hnev
  push Not at hnev
  rcases hnev with ⟨hnBind, hnFirst, hnColl, hnFresh, hnXEv⟩
  set Ls := (jfCheckOC Adv PreOC V.tags V.jointKey V.nttLog).runLog G |>.2
  have hL : ∀ e ∈ Ls, e.2 = G e.1 := mem_runLog_snd G _
  have hnc : NoCollL Ls := noCollL_of_not_coll _ G (fun ⟨a, ha, b, hb, hne, heq⟩ => hnColl a ha b hb hne heq)
  have hng_tgt : ¬ FreshHitQ C.tgtF Ls := fun h => hnFresh (tgtF_sub_F_joint C Ls h)
  rcases hbad with ⟨T, fr, tail, trial, child, ws, b2, terminal, hdec, hbind, hfirst, _, _, _, _, hbg, hnw⟩
  have hpre_run : (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr) :=
    hPre_match G T fr tail hdec
  have hAxev_run : A_xev.run G = some (T.tr2, T.root, T.wc, fr) := by
    simp only [A_xev, OC.run_bind, hpre_run]
  have hr_eq : r_xev (A_xev.run G) = T.root := by
    rw [hAxev_run]
  have hkey_ex : ∃ outerKey, T.tr2.key = some outerKey := by
    cases hk : T.tr2.key with
    | none =>
      exfalso
      unfold bindJoint at hbind
      rw [hk] at hbind
      cases hbind
    | some outerKey => exact ⟨outerKey, rfl⟩
  obtain ⟨outerKey, houterKey⟩ := hkey_ex
  have heval : WideExec.projectWide T.c = some T.wc := T.heval
  obtain ⟨hwc_len, hwc_props⟩ := projectWide_site_props heval
  have hbind_props : 54 = 54 ∧ T.wc.length = 54 ∧ ∀ c ∈ T.wc, c.terms.length ≤ 3 :=
    ⟨rfl, hwc_len, fun c hc => by
      obtain ⟨i, hi⟩ := exists_mem_zipIdx_of_mem T.wc 0 c hc
      exact (hwc_props (c, i) hi).2.2.2.1⟩
  have hbindOC_run : (bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).run G =
      some (trial, child, ws) := by
    rw [bindJointOC_run G V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc hbind_props]
    exact hbind
  have hLs_eq : Ls = (A_xev.runLog G).2 ++
      ((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
      ((firstJointOC (L := L) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2 := by
    change ((A_xev.bind (jfCheckV V.tags V.jointKey V.nttLog)).runLog G).2 = _
    rw [OC.runLog_bind G A_xev, hAxev_run]
    dsimp only [jfCheckV]
    rw [OC.runLog_bind G (bindJointOC V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc),
      hbindOC_run, List.append_assoc]
  obtain ⟨hb_sites, hb_ch, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, t5, w,
    it0, tail_its, ws_digs, hb_mk, hb_w2, hb_t3, hb_t3all, srcLog,
    hcb, htgt_c, hrd5, hms, hfold_c, hptg_c, hpt_len, hpt_c, hpos_275, hcols_275, hgens_275, hgens_c,
    hsc, hsrc_openQs, hsrc_log, hfold_len, hchIdx_len, hbat_len, heps_val, hdraws, hgw, hb2_eq,
    hws_digs_len, hws_eq, habs_cons, h0_root, htail_f, hit0_key, hit0_root,
    hbind_log, hfirst_log, htb_bind_abs, htb_0, htb_15, htb_6, htb_75, ht3all_its, hsq_bat, hbat0_eq,
    hd_ch_eq, hch_key, hch_ctr, h_t3_eq, hfl_tr, hch_tr, hfoldDigs_eq, hchIdxDigs_eq, h_tm_eq⟩ :=
    firstJointOC_chain C G hC_link hL384 hLJ i0 V.jointKey hC_start V.tags V.nttLog
      T.c T.wc heval T.tr2 outerKey houterKey T.root trial child ws hbind fr b2 hfirst
  let absIts := opsToIts (some outerKey) (bindSitesOps T.wc T.root) hb_sites
  let sqIts := sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 54
  let d_abs := (chainSeg C G [] T.tr2.state absIts).2
  let d_ch0 := G (C.start i0)
  let childIts := opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch
  let d_ch := (chainSeg C G [] d_ch0 childIts).2
  let maskIts := opsToIts (some V.jointKey)
    [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
     .absorb (ascii "joint-classifier-fold-mask-sum") ([fr.fold.maskSum].flatMap Fp2.toBytes)] hb_mk
  let d_mask := (chainSeg C G [] d_ch maskIts).2
  let epsIt := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 0
  let d_eps := G (C.link d_mask epsIt)
  let foldIts := foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) fr.fold.rounds
  let d_fold := (chainSeg C G [] d_eps foldIts).2
  let w2Its := opsToIts (some V.jointKey)
    [.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList] hb_w2
  let d_w2 := (chainSeg C G [] d_fold w2Its).2
  let chIdxIts := sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) 6 69
  let d_chIdx := (chainSeg C G [] d_w2 chIdxIts).2
  let t3Its := opsToIts (some V.jointKey) (jointT3Ops ptarget gens) hb_t3
  let d_t3 := (chainSeg C G [] d_chIdx t3Its).2
  let abBatIt : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
    (.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")),
    ⟨⟨by decide +kernel, by decide +kernel⟩, by
      have h1 : (ascii "joint-classifier-w2-bat-weights").length = 31 := by decide +kernel
      have h2 : (ascii "scalar,ordered-source-and-u").length = 27 := by decide +kernel
      simp only [TItem.len]; omega,
      by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
  let d_bat0 := G (C.link d_t3 abBatIt)
  let batIts := sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) 75 551
  let foldDigsL := ((chainSeg C G [] d_eps foldIts).1.filter
    (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd
  let chIdxDigs := (chainSeg C G [] d_w2 chIdxIts).1.map Prod.snd
  let batDigs := (chainSeg C G [] d_bat0 batIts).1.map Prod.snd
  have hmem_bind : ∀ e ∈ ((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2, e ∈ Ls :=
    fun e he => by rw [hLs_eq]; exact List.mem_append_left _ (List.mem_append_right _ he)
  have hmem_first : ∀ e ∈ ((firstJointOC (L := L) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2, e ∈ Ls :=
    fun e he => by rw [hLs_eq]; exact List.mem_append_right _ he
  have habs_Ls : ∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))) rfl
  have hsq_Ls : ∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))) rfl
  have hstart_Ls : C.start i0 ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.start i0, d_ch0), hmem_bind _ ?_, rfl⟩
    rw [hbind_log]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hch_Ls : ∀ q ∈ chainSegQs C G d_ch0 childIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_bind e (by rw [hbind_log]; exact List.mem_append_right _ he)) rfl
  have hmk_Ls : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))))))) rfl
  have heps_Ls : C.link d_mask epsIt ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.link d_mask epsIt, d_eps), hmem_first _ ?_, rfl⟩
    rw [hfirst_log]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))))
  have hfold_Ls : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))))))) rfl
  have hw2_Ls : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))))) rfl
  have hchIdx_Ls : ∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))))) rfl
  have hsrc_Ls : ∀ e ∈ srcLog, e ∈ Ls :=
    fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))
  have ht3_Ls : ∀ q ∈ chainSegQs C G d_chIdx t3Its, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))) rfl
  have hbat0_Ls : C.link d_t3 abBatIt ∈ Ls.map Prod.fst := by
    refine List.mem_map.mpr ⟨(C.link d_t3 abBatIt, d_bat0), hmem_first _ ?_, rfl⟩
    rw [hfirst_log]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hbat_Ls : ∀ q ∈ chainSegQs C G d_bat0 batIts, q ∈ Ls.map Prod.fst :=
    mem_map_fst_of_chainLogSeg C G (fun e he => hmem_first e (by rw [hfirst_log]; exact List.mem_append_right _ he)) rfl
  let V_mat := jointSrcV V.tags L (by omega) U (cutAt absAny T.root (A_xev.runLog G).2) T.root
  let u_mat := jointSrcU V.tags L (by omega) U (cutAt absAny T.root (A_xev.runLog G).2) T.root
  have hV_mat_eq : V_mat = jointSrcV V.tags L (by omega) U
      (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2) (r_xev (A_xev.run G)) := by
    rw [hr_eq]
  have hnsf : ¬ FirstSrcGood (encJ U) eJ (padC (jointSiteC U T.wc) 54) (jointSiteV U T.wc) V_mat := by
    intro hfg
    apply hnw
    have hfg' : FirstSrcGood (encJ U) eJ (jointSiteC U T.wc) (jointSiteV U T.wc) V_mat :=
      ⟨hfg.1, fun q => by simpa [padC] using hfg.2 q⟩
    have hwt := wideTrue_of_firstSrcGood U hU T.c T.wc heval V_mat (X G)
      (fun row hrow col hcol => by
        show jointSrcFlat U (jointSrcV V.tags L (by omega) U
          (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2) (r_xev (A_xev.run G))) (row * sJ.width + col) = _
        rw [← hV_mat_eq]
        exact jointSrcFlat_agree U V_mat row hrow col hcol)
      hfg'
    exact hwt
  let θ : Fin 54 → K := fun q => (challengeFp2Of (ws_digs.getD q.1 zeroDig)).toK U
  have hθ_ws : ∀ q : Fin 54, θ q = (ws.getD q.1 Fp2.zero).toK U := by
    intro q
    have hq_lt : q.1 < ws_digs.length := by omega
    dsimp only [θ]
    rw [hws_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hq_lt, Option.map_some, Option.getD_some]
    rfl
  by_cases hfg_good : (firstRung (encJ U) eJ 5 (padC (jointSiteC U T.wc) 54) θ
      (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
      (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).Good V_mat (firstTarget (jointSiteV U T.wc) θ)
  · apply hnBind
    let it_sq0 := squeezeIt (by omega : 48 ≤ L) (some outerKey) T.tr2.counter
    let y0 := C.link d_abs it_sq0
    obtain ⟨hbind_pts, hbind_vals⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_bind (by omega : 48 ≤ L))
      G (some outerKey) T.tr2.counter 54 (by decide) rfl (fun _ => rfl) d_abs
    have hy0_mem : y0 ∈ Ls.map Prod.fst := hsq_Ls y0 (by
      have hsq_succ : sqIts = it_sq0 :: sqRangeIts (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + 1) 53 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53
      change y0 ∈ chainSegQs C G d_abs sqIts
      rw [hsq_succ]
      exact List.mem_cons_self)
    refine wideHit_of_chainSeg_squeeze C (S_bind (by omega : 48 ≤ L)) G Ls hL hng_tgt
      (BadBind U (by omega) V.tags C A_xev) y0 d_abs it_sq0 (C.ldec_link d_abs it_sq0) hy0_mem ?_ ?_
    · intro j
      have hj_lt : j.1 < 54 := j.isLt
      rw [hbind_pts j]
      apply hsq_Ls
      have hj_len : j.1 < sqIts.length := by simp [sqIts, sqRangeIts, hj_lt]
      have hget : sqIts[j.1]'hj_len =
          squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) := by
        simp [sqIts, sqRangeIts]
      have hsplit : sqIts = sqIts.take j.1 ++
          squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) ::
            (sqIts.drop (j.1 + 1)) := by
        conv_lhs => rw [list_split_at sqIts hj_len, hget]
      have h_rhs : chainSegQs C G d_abs sqIts = chainSegQs C G d_abs (sqIts.take j.1) ++
          chainSegQs C G (chainSeg C G [] d_abs (sqIts.take j.1)).2
            (squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat j.1) ::
              (sqIts.drop (j.1 + 1))) := by
        conv_lhs => rw [hsplit, chainSegQs_append]
      rw [h_rhs]
      exact List.mem_append_right _ List.mem_cons_self
    · intro t0 ht0 hfirst0
      have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
      have habs_sub0 : ∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst :=
        chainSeg_ordered C G hL hng_tgt T.tr2.state absIts habs_Ls it_sq0 ht0 rfl
      have htb_abs0 : traceBindAbs C (Ls.take t0) y0 = some (T.root, T.wc) :=
        htb_bind_abs (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_sub0
      have h_it0_mem : C.link T.tr2.state it0 ∈ (Ls.take t0).map Prod.fst := by
        apply habs_sub0
        change C.link T.tr2.state it0 ∈ chainSegQs C G T.tr2.state absIts
        dsimp only [absIts]; rw [habs_cons]
        exact List.mem_cons_self
      have hcut_eq : cutAt absAny T.root (proverLog A_xev (Ls.take t0)) =
          cutAt absAny T.root (A_xev.runLog G).2 := by
        refine proverLog_cutAt_eq A_xev G absAny T.root (by rw [hLs_eq, List.append_assoc]) t0 ?_
        rcases List.mem_map.mp h_it0_mem with ⟨e, he, heq⟩
        refine ⟨e, he, ?_⟩
        unfold isAbsAt
        rw [heq, hit0_root]
        simp
      obtain ⟨hb_sites', _, _, _, ws_digs', _, _, _, _, _, _, _, hws_d'_eq, hws_d'_len, hws_d'_map, _⟩ :=
        bindJointOC_chain C G hC_link hL384 hLJ i0 V.jointKey hC_start T.c T.wc heval
          T.tr2 outerKey houterKey T.root trial child ws hbind
      have hb_ws' : List.ofFn (wideVals G y0 (C.nxF (S_bind (by omega : 48 ≤ L)) y0)
          ((S_bind (by omega : 48 ≤ L)).wd it_sq0)) = ws_digs' := by
        rw [hbind_vals, hws_d'_eq]
      have hθ_b : (fun q : Fin 54 => (challengeFp2Of ((List.ofFn (wideVals G y0 (C.nxF (S_bind (by omega : 48 ≤ L)) y0)
          ((S_bind (by omega : 48 ≤ L)).wd it_sq0))).getD q.1 zeroDig)).toK U) = θ := by
        funext q
        rw [hb_ws']
        have hq_lt : q.1 < ws_digs'.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some, hθ_ws q]
        rw [hws_d'_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hq_lt, Option.map_some, Option.getD_some]
      refine ⟨hnc0, hfirst0, T.root, T.wc, htb_abs0, hwc_len, ?_, ?_, ?_⟩
      · rw [hcut_eq]; exact hnsf
      · rw [hb_ws']; exact hws_d'_len
      · rw [hθ_b, hcut_eq]
        exact hfg_good
  · let : NeZero gP := neZero_gP
    let eF : ZMod gP × ZMod gP ≃ K := Equiv.ofBijective _ hbij
    let Rd := rungRdCode gP eF 20 5 275 69 (by decide) (gM_first (K := K)) (gR_first (K := K)) (gY_first (K := K))
    let G_rung : Unit → LaterRung K (Fin (2 ^ 20)) (Fin (sJ.width + sJ.pads)) ℕ (Fin 5 → Bool) (K × K) :=
      fun _ => firstRung (encJ U) eJ 5 (padC (jointSiteC U T.wc) 54) θ
        (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
        (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
    let dat : Unit → RungData K (Fin (2 ^ 20)) (Fin 5 → Bool) :=
      fun _ => ⟨V_mat, u_mat, firstTarget (jointSiteV U T.wc) θ⟩
    let w2Y_full : ℕ → K := ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
      (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
        (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows))
      (A_xev.runLog G).2 fr.nextRoot.toList
    let m0 : FirstMsg K := (fr.fold.maskSum.toK U, (0, 0), fun _ => 0)
    let mFold (pr : Fp2 × Fp2) : FirstMsg K := (0, (pr.1.toK U, pr.2.toK U), fun _ => 0)
    let mCol : FirstMsg K := (0, (0, 0), w2Y_full)
    let mBat : FirstMsg K := (0, (0, 0), fun _ => 0)
    let epsEnt : FirstMsg K × List Sound.Dg := (m0, [halvesEquiv d_eps])
    let foldEnts : List (FirstMsg K × List Sound.Dg) :=
      (fr.fold.rounds.zip foldDigsL).map fun (pr, d) => (mFold pr, [halvesEquiv d])
    let colEnt : FirstMsg K × List Sound.Dg := (mCol, chIdxDigs.map halvesEquiv)
    let batEnt : FirstMsg K × List Sound.Dg := (mBat, batDigs.map halvesEquiv)
    let fullTau : List (FirstMsg K × List Sound.Dg) := [epsEnt] ++ foldEnts ++ [colEnt, batEnt]
    have hP0 : ¬ rungSt Rd G_rung dat () (fullTau.take 0) := by
      rw [List.take_zero, rungSt_nil]
      exact hfg_good
    have hP8 : rungSt Rd G_rung dat () (fullTau.take 8) := by
      have hfl_len' : foldDigsL.length = 5 := hfold_len
      have hlen_full : fullTau.length = 8 := by
        dsimp only [fullTau, foldEnts]
        rw [List.length_append, List.length_append, List.length_singleton, List.length_map,
          List.length_zip, hrd5, hfl_len']
        rfl
      rw [List.take_of_length_le hlen_full.le]
      have hms_c : fr.fold.maskSum.Canon := (canon_iff _).mp hms
      have hcb_match := jointClaims_match_batch U hU T.wc hwc_len ws tgt ts hcb θ hθ_ws
      have hT_tgt : firstTarget (jointSiteV U T.wc) θ = tgt.toK U := hcb_match.2.symm
      have hC_tab : (firstBatch (padC (jointSiteC U T.wc) 54) θ :
          (Fin 5 → Bool) → Fin (sJ.width + sJ.pads) → K) =
          termWt U 5 sJ.width (ljCol sJ.width sJ.pads hnJ) ts :=
        hcb_match.1
      obtain ⟨hsc_eq, hps_d, _⟩ := ZK60.Lib.SegmentRun.JTower.draws_rd (liftH G)
        { state := d_t3, counter := 75, key := some V.jointKey }
        (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
      have hsc_c : sc.Canon := by rw [hsc_eq]; exact canon_challengeFp2Of _
      have hps_c : ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon := by
        rw [hps_d]
        exact psOf_canon _ _
      have hgw_len := (dotK_generatorWeights (U := U) V.nttLog sJ sJ.maskWords s2J ps w hgw hps_c).1
      have hfw_len : (firstW sJ w ts sc eps point).length = s2J.rows * s2J.width := by
        rw [FirstW.firstW_length sJ w ts sc eps point (by rw [hgw_len, hpt_len, ← hsJ_rowVars]; exact hfitJ), hgw_len]
      have hbg' : BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows (A_xev.runLog G).2 fr.nextRoot) := by
        rw [hPre_w2 G T fr tail hdec]
        exact hbg
      have hrecv : dotK U (firstW sJ w ts sc eps point) w2Y_full = tg.toK U := by
        have hrr := firstJoint_w2_recv U V.tags (by omega) A_xev G
          (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
           ((firstJointOC (L := L) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
          fr.nextRoot e2J w ts sc eps point tg b2
          (by rw [hb2_eq]) (by rw [hb2_eq]) (by rw [hb2_eq])
          (by rw [hb2_eq]; exact hfw_len) hbg'
        simpa [w2Y_full, proverLog_runLog] using hrr
      have hsq_m : ({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G) =
          (d_eps, { state := d_eps, counter := 1, key := some V.jointKey }) := by
        rw [← h_tm_eq.1]
        exact h_tm_eq.2
      have heps_ch : Tr.challengeFp2 (liftH G) { state := d_mask, counter := 0, key := some V.jointKey } =
          (eps, { state := d_eps, counter := 1, key := some V.jointKey }) := by
        unfold Tr.challengeFp2
        rw [hsq_m, heps_val]
      have hd_rd := ZK60.Lib.SegmentRun.JTower.rd_acc U hU hbij 20 5 275 69 (by decide)
        (fun _ => w2Y_full) (liftH G)
        { state := d_mask, counter := 0, key := some V.jointKey }
        fr.fold.maskSum hms fr.fold.rounds hrd5 tgt eps
        { state := d_eps, counter := 1, key := some V.jointKey }
        heps_ch point ptarget
        { state := d_fold, counter := 6, key := some V.jointKey }
        [] hfl_tr fr.nextRoot.toList
        { state := d_w2, counter := 6, key := some V.jointKey }
        (2 ^ 20) 275 pos
        { state := d_chIdx, counter := 75, key := some V.jointKey }
        hch_tr (by decide) rfl rfl rfl
        { state := d_t3, counter := 75, key := some V.jointKey }
        (ascii "joint-classifier-w2-bat-weights") [] gens true sc tg ps t5 hdraws hgens_275
      let τ_acc := ZK60.Lib.SegmentRun.JTower.dRd id
        ((ZK60.Lib.SegmentRun.JTower.hdRd (ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum])
          (({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G)).1
          fr.fold.rounds (ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
            { state := d_eps, counter := 1, key := some V.jointKey })
          fr.nextRoot.toList (ZK60.Exec.Link.sqDs (liftH G)
            { state := d_w2, counter := 6, key := some V.jointKey } 69)) ++
          [([], ZK60.Exec.Link.sqDs (liftH G)
            (({ state := d_t3, counter := 75, key := some V.jointKey } : Tr).absorb (liftH G)
              (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"))
            (1 + 2 * gens.length))])
      let Rd_acc := rungRdCode gP eF 20 5 275 69 (by decide)
        (ZK60.Lib.SegmentRun.JTower.gMJ U) (ZK60.Lib.SegmentRun.JTower.gRJ U) (fun _ => w2Y_full)
      have hRd_k : Rd.k = 5 := rfl
      have hRd_acc_k : Rd_acc.k = 5 := rfl
      have hfl_len' : foldDigsL.length = 5 := hfold_len
      have hfoldEnts_len : foldEnts.length = 5 := by
        simp [foldEnts, hrd5, hfl_len']
      have hfe_full : Rd.fents fullTau = foldEnts := by
        unfold RungRd.fents
        rw [hRd_k]
        change (foldEnts ++ [colEnt, batEnt]).take 5 = foldEnts
        rw [List.take_append_of_le_length hfoldEnts_len.ge, List.take_of_length_le hfoldEnts_len.le]
      let accFoldEnts := (fr.fold.rounds.zip foldDigsL).map
        (fun p => (ZK60.Lib.SegmentRun.JTower.fpB [p.1.1, p.1.2], [halves p.2]))
      have haccFold_len : accFoldEnts.length = 5 := by
        simp [accFoldEnts, hrd5, hfl_len']
      have hτ_acc_eq : τ_acc =
          (ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) ::
            (accFoldEnts ++ [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)]) := by
        have hsq_m' : (({ state := d_mask, counter := 0, key := some V.jointKey } : Tr).squeeze (liftH G)).1 = d_eps :=
          congrArg Prod.fst hsq_m
        have hfd_eq' : ZK60.Lib.SegmentRun.JTower.foldDigs (liftH G) fr.fold.rounds
            { state := d_eps, counter := 1, key := some V.jointKey } = foldDigsL := hfoldDigs_eq.symm
        have hch_eq' : ZK60.Exec.Link.sqDs (liftH G) { state := d_w2, counter := 6, key := some V.jointKey } 69 = chIdxDigs :=
          hchIdxDigs_eq.symm
        have hbat_eq' : ZK60.Exec.Link.sqDs (liftH G)
            (Tr.absorb (liftH G) { state := d_t3, counter := 75, key := some V.jointKey }
              (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"))
            (1 + 2 * gens.length) = batDigs := by
          rw [hgens_275, ← hbat0_eq, hsq_bat]
        dsimp only [τ_acc, accFoldEnts]
        rw [hsq_m', hfd_eq', hch_eq', hbat_eq']
        dsimp only [ZK60.Lib.SegmentRun.JTower.dRd, ZK60.Lib.SegmentRun.JTower.hdRd,
          ZK60.Lib.SegmentRun.JTower.fRd]
        rw [List.cons_append, List.map_cons, List.map_append, List.map_append, List.map_map,
          List.append_assoc]
        simp only [Function.comp_def, List.map_cons, List.map_nil, List.singleton_append, id_eq]
      have hfe_acc : Rd_acc.fents τ_acc = accFoldEnts := by
        unfold RungRd.fents
        rw [hRd_acc_k, hτ_acc_eq]
        change (accFoldEnts ++ [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)]).take 5 = accFoldEnts
        rw [List.take_append_of_le_length haccFold_len.ge, List.take_of_length_le haccFold_len.le]
      have hp1 : fullTau[6]? = some colEnt := by
        have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
        have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by simp [hfoldEnts_len]
        rw [h1, List.getElem?_append_right hlen6.le, hlen6, Nat.sub_self]
        rfl
      have hb1 : fullTau[7]? = some batEnt := by
        have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
        have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by simp [hfoldEnts_len]
        rw [h1, List.getElem?_append_right (by omega), hlen6]
        rfl
      have heps_rd : Rd.eps fullTau = Rd_acc.eps τ_acc := by
        unfold RungRd.eps
        rw [hτ_acc_eq]
        dsimp only [Rd, Rd_acc, rungRdCode, fullTau, epsEnt]
        rw [halvesEquiv_apply]
        rfl
      have hrho_rd : ∀ j < 5, Rd.rho fullTau j = Rd_acc.rho τ_acc j := by
        intro j hj
        have h1 : (Rd.fents fullTau)[j]? =
            some (mFold (fr.fold.rounds[j]'(by omega)), [halvesEquiv (foldDigsL[j]'(by omega))]) := by
          rw [hfe_full]
          simp [foldEnts, List.getElem?_eq_getElem (show j < (fr.fold.rounds.zip foldDigsL).length by
            simp [hrd5, hfl_len', hj])]
        have h2 : (Rd_acc.fents τ_acc)[j]? =
            some (ZK60.Lib.SegmentRun.JTower.fpB [(fr.fold.rounds[j]'(by omega)).1, (fr.fold.rounds[j]'(by omega)).2],
              [halves (foldDigsL[j]'(by omega))]) := by
          rw [hfe_acc]
          simp [accFoldEnts, List.getElem?_eq_getElem (show j < (fr.fold.rounds.zip foldDigsL).length by
            simp [hrd5, hfl_len', hj])]
        unfold RungRd.rho
        rw [h1, h2]
        rfl
      have hpos_rd : Rd.pos fullTau = Rd_acc.pos τ_acc := by
        have hp2 : τ_acc[6]? = some (fr.nextRoot.toList, chIdxDigs.map halves) := by
          rw [hτ_acc_eq]
          change (((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts) ++
            [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)])[6]? = _
          have hlen6 : ((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts).length = 6 := by
            simp [haccFold_len]
          rw [List.getElem?_append_right hlen6.le, hlen6, Nat.sub_self]
          rfl
        unfold RungRd.pos
        rw [hRd_k, hRd_acc_k, hp1, hp2]
        rfl
      have hbeta_rd : Rd.beta fullTau = Rd_acc.beta τ_acc := by
        have hb2 : τ_acc[7]? = some ([], batDigs.map halves) := by
          rw [hτ_acc_eq]
          change (((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts) ++
            [(fr.nextRoot.toList, chIdxDigs.map halves), ([], batDigs.map halves)])[7]? = _
          have hlen6 : ((ZK60.Lib.SegmentRun.JTower.fpB [fr.fold.maskSum], [halves d_eps]) :: accFoldEnts).length = 6 := by
            simp [haccFold_len]
          rw [List.getElem?_append_right (by omega), hlen6]
          rfl
        unfold RungRd.beta
        rw [hRd_k, hRd_acc_k, hb1, hb2]
        rfl
      have hgY_rd : Rd.y fullTau = w2Y_full := by
        unfold RungRd.y
        rw [hRd_k, hp1]
        rfl
      have htgt_rd : Rd.tgt (G_rung ()).rp (dat ()).T fullTau = ptarget.toK U := by
        have hm_eq : Rd.mask fullTau = Rd_acc.mask τ_acc := by
          unfold RungRd.mask
          rw [hτ_acc_eq]
          dsimp only [Rd, Rd_acc, rungRdCode, fullTau]
          exact (ZK60.Lib.SegmentRun.JTower.gMJ_fpB U fr.fold.maskSum hms_c).symm
        have hlen_fe : (Rd.fents fullTau).length = (Rd_acc.fents τ_acc).length := by
          rw [hfe_full, hfe_acc, hfoldEnts_len, haccFold_len]
        have hf_fold : Rd.tgt (G_rung ()).rp (dat ()).T fullTau = Rd_acc.tgt quadRound (tgt.toK U) τ_acc := by
          unfold RungRd.tgt
          dsimp only [G_rung, dat, firstRung, binLaterRung]
          rw [hT_tgt, ← hm_eq, ← heps_rd]
          refine foldl_fents_congr (gR_first (K := K)) (ZK60.Lib.SegmentRun.JTower.gRJ U) quadRound
            (Rd.chR ∘ vecOf Rd.d₀ Rd.wR) (Rd_acc.chR ∘ vecOf Rd_acc.d₀ Rd_acc.wR)
            (fun _ => rfl) (Rd.fents fullTau) (Rd_acc.fents τ_acc) (Rd.mask fullTau + Rd.eps fullTau * tgt.toK U)
            hlen_fe ?_
          intro i hi
          have hi5 : i < 5 := by rw [hfe_full, hfoldEnts_len] at hi; exact hi
          have hf1 : (Rd.fents fullTau)[i] =
              (mFold (fr.fold.rounds[i]'(by omega)), [halvesEquiv (foldDigsL[i]'(by omega))]) := by
            simp only [hfe_full, foldEnts, List.getElem_map, List.getElem_zip]
          have hf2 : (Rd_acc.fents τ_acc)[i]'(hlen_fe ▸ hi) =
              (ZK60.Lib.SegmentRun.JTower.fpB [(fr.fold.rounds[i]'(by omega)).1, (fr.fold.rounds[i]'(by omega)).2],
               [halves (foldDigsL[i]'(by omega))]) := by
            simp only [hfe_acc, accFoldEnts, List.getElem_map, List.getElem_zip]
          rw [hf1, hf2]
          have hri := hfold_c (fr.fold.rounds[i]'(by omega)) (List.getElem_mem (by omega))
          refine ⟨(ZK60.Lib.SegmentRun.JTower.gRJ_fpB U _ _ hri.1 hri.2).symm, rfl⟩
        rw [hf_fold]
        exact hd_rd.2.2.2.1
      refine ZK60.Lib.SegmentRun.JTower.fin_of_recv Rd G_rung dat () fullTau (by rw [hRd_k, hlen_full])
        (fun X' => dotK U (firstW sJ w ts sc eps point) X') id w2Y_full (tg.toK U) ?_ hgY_rd hrecv ?_
      · intro X'
        show dotK U (firstW sJ w ts sc eps point) X' =
          (ZK60.B6b.binLaterRung (encJ U) eJ 5 (firstBatch (padC (jointSiteC U T.wc) 54) θ)
            (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
            (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)).nextVal (Rd.eps fullTau) (Rd.rho fullTau) X' (Rd.pos fullTau) (Rd.beta fullTau)
        rw [hC_tab]
        have hpos_get : ∀ q : Fin 275, (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by
          intro q; rw [hpos_rd]; exact hd_rd.2.2.1 q
        have hbeta_eq : ∀ o, (ZK60.Lib.SegmentRun.JTower.betaX 275 sc ps o).toK U = Rd.beta fullTau o := by
          intro o; rw [hbeta_rd]; exact (hd_rd.2.2.2.2 o).symm
        have hps_get : ∀ q : Fin 275,
            ((ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1,
             (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1,
             (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2) =
            ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0 := fun _ => rfl
        obtain ⟨_, hps_d, _⟩ := ZK60.Lib.SegmentRun.JTower.draws_rd (liftH G)
          { state := d_t3, counter := 75, key := some V.jointKey }
          (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
        have hdl : ((ZK60.Exec.Link.sqDs (liftH G) (({ state := d_t3, counter := 75, key := some V.jointKey } : Tr).absorb (liftH G)
            (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).drop 1).length = 2 * gens.length := by
          rw [List.length_drop, ZK60.Exec.Link.sqDs_length]; omega
        have hpl : ps.length = 275 := by
          rw [hps_d, ZK60.Lib.SegmentRun.JTower.psOf_length gens _ hdl, hgens_275]
        have hgw' : generatorWeights V.nttLog sJ sJ.maskWords s2J
            (List.ofFn fun q : Fin 275 =>
              ((ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1,
               (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1,
               (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2)) = some w := by
          rw [show (List.ofFn fun q : Fin 275 => _) = ps from BatFinJ.ofFn_getDL ZK60.Lib.SegmentRun.JTower.gd0 ps 275 hpl]
          exact hgw
        have hpos_ps : ∀ q : Fin 275, (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1 = pos.getD q.1 0 := by
          intro q
          have hq : q.1 < gens.length := by omega
          have hps_elem := ZK60.Lib.SegmentRun.JTower.psOf_getElem gens _ hdl q.1 hq
          have hsc_elem := LaterXCol.mapM_getD _ (0, (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero)
            (pos.zip fr.cols) gens hsc
          have hg1 := hsc_elem.2 q.1 (by omega)
          have hz : (pos.zip fr.cols).getD q.1 (0, ⟨0, ⟨[], zeroDig, []⟩⟩) =
              (pos.getD q.1 0, fr.cols.getD q.1 ⟨0, ⟨[], zeroDig, []⟩⟩) := by
            simp [List.getD_eq_getElem?_getD, hpos_275, hcols_275, q.isLt]
          rw [hz] at hg1
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
            Option.some.injEq] at hg1
          rcases hg1 with ⟨_, _, fu, _, hfu_eq⟩
          have hgens1 : (gens[q.1]'hq).1 = pos.getD q.1 0 := by
            have := congrArg Prod.fst hfu_eq
            simpa [List.getD_eq_getElem?_getD, hq] using this.symm
          rw [List.getD_eq_getElem?_getD, hps_d, hps_elem, Option.getD_some, hgens1]
        have hfit5 : sJ.width + sJ.pads + (1 + 2 * 5) ≤ s2J.rows * s2J.width := by
          rw [← hsJ_rowVars]; exact hfitJ
        exact nextVal_first U hU (encJ U) eJ 5 (ljCol sJ.width sJ.pads hnJ)
          (jfUw sJ.width sJ.pads sJ.maskWords) (LaterJ.ljSrc sJ.width sJ.pads)
          (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords) V.nttLog sJ.maskWords sJ s2J
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).1)
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1)
          (fun q => (ps.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2)
          w point ts sc eps hgw' hpt_len hpt_c hfit5
          (fun q => hps_c _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _))
          hsc_c X' X' (Rd.pos fullTau)
          (Rd.beta fullTau) (Rd.eps fullTau) (Rd.rho fullTau)
          (fun j hj => by rw [hrho_rd j hj]; exact (hd_rd.2.1 j hj).symm)
          (hbeta_eq none) (by rw [heps_rd]; exact hd_rd.1.symm)
          (fun q => hbeta_eq (some (q, false))) (fun q => hbeta_eq (some (q, true)))
          (fun i hi => LaterJ.ljSrc_col sJ.width sJ.pads hnJ X' i hi)
          (fun j hj => FirstJ.jfUw_up sJ.width sJ.pads sJ.maskWords hmwJ X' j
            (by have := hu2J; rw [hsJ_rowVars] at this; omega))
          (fun q => by
            dsimp only [encJ]
            rw [LaterJ.ljEnc_src sJ.codeLog sJ.width sJ.pads hnJ h64J X' (Rd.pos fullTau q), hpos_get q, ← hpos_ps q])
          (fun q => by
            dsimp only [encJ]
            rw [LaterJ.ljEnc_up sJ.codeLog sJ.width sJ.pads sJ.maskWords hnJ h64J hmwJ X' (Rd.pos fullTau q),
              hpos_get q, ← hpos_ps q])
      · rw [htgt_rd, show Rd.beta fullTau = fun o => (ZK60.Lib.SegmentRun.JTower.betaX 275 sc ps o).toK U from funext fun o => by rw [hbeta_rd]; exact hd_rd.2.2.2.2 o]
        have hF_col : ∀ q : Fin 275,
            (G_rung ()).folded (Rd.rho fullTau) V_mat (Rd.pos fullTau q) =
              (gens.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.1.toK U := by
          intro q
          have hL_eq : (G_rung ()).L (Rd.rho fullTau) =
              (G_rung ()).L (fun n => (point.getD n Fp2.zero).toK U) :=
            BatFinJ.binL_congr _ _ 5 _ _ _ _ _ _ fun j hj => by rw [hrho_rd j hj]; exact hd_rd.2.1 j hj
          unfold ZK60.B6b.LaterRung.folded
          rw [hL_eq]
          have hq_pos : (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by rw [hpos_rd]; exact hd_rd.2.2.1 q
          have hq_open : ∀ o ∈ fr.cols, ∀ hc : 8 * o.col.words.length ≤ L,
              ∀ v ∈ (merkleEncV (V.tags sJ.role) L (by omega)).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
                v ∈ OC.queries G (A_xev.bind (jfCheckV (L := L) V.tags V.jointKey V.nttLog)) := by
            intro o ho hc v hv
            have hmem_src := hsrc_openQs (by omega) o ho hc v hv
            rcases List.mem_map.mp hmem_src with ⟨e, he, rfl⟩
            exact List.mem_map.mpr ⟨e, hsrc_Ls e he, rfl⟩
          have hpt_len_s : point.length = sJ.rowVars := by rw [hpt_len, hsJ_rowVars]
          have hlink := (srcCols_link U hU V.tags (by omega) A_xev r_xev
            (jfCheckV (L := L) V.tags V.jointKey V.nttLog) G hnXEv
            (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
             ((firstJointOC (L := L) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
            (by rw [hsJ_lanes]; omega) point pos fr.cols gens (by omega) (by rw [hr_eq]; exact hsc) hq_open
            hpt_c hpt_len_s (encJ U) eJ (fun _ _ => 0) (jfUw sJ.width sJ.pads sJ.maskWords)
            (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
            q.1 (by omega) (Rd.pos fullTau q) hq_pos).1
          unfold ZK60.B6b.LaterRung.folded at hlink
          simp only [ZK60.B6b.binLaterRung, firstRung, G_rung, hsJ_rowVars, V_mat,
            proverLog_runLog, hr_eq, ZK60.Lib.SegmentRun.JTower.gd0] at hlink ⊢
          exact hlink
        have hUu_col : ∀ q : Fin 275,
            u_mat (Rd.pos fullTau q) = (gens.getD q.1 ZK60.Lib.SegmentRun.JTower.gd0).2.2.toK U := by
          intro q
          have hq_pos : (Rd.pos fullTau q : ℕ) = pos.getD q.1 0 := by rw [hpos_rd]; exact hd_rd.2.2.1 q
          have hq_open : ∀ o ∈ fr.cols, ∀ hc : 8 * o.col.words.length ≤ L,
              ∀ v ∈ (merkleEncV (V.tags sJ.role) L (by omega)).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
                v ∈ OC.queries G (A_xev.bind (jfCheckV (L := L) V.tags V.jointKey V.nttLog)) := by
            intro o ho hc v hv
            have hmem_src := hsrc_openQs (by omega) o ho hc v hv
            rcases List.mem_map.mp hmem_src with ⟨e, he, rfl⟩
            exact List.mem_map.mpr ⟨e, hsrc_Ls e he, rfl⟩
          have hpt_len_s : point.length = sJ.rowVars := by rw [hpt_len, hsJ_rowVars]
          have hlink := (srcCols_link U hU V.tags (by omega) A_xev r_xev
            (jfCheckV (L := L) V.tags V.jointKey V.nttLog) G hnXEv
            (((bindJointOC (L := L) V.jointKey shield3bOutJointGeo 54 T.tr2 T.root T.wc).runLog G).2 ++
             ((firstJointOC (L := L) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr).runLog G).2)
            (by rw [hsJ_lanes]; omega) point pos fr.cols gens (by omega) (by rw [hr_eq]; exact hsc) hq_open
            hpt_c hpt_len_s (encJ U) eJ (fun _ _ => 0) (jfUw sJ.width sJ.pads sJ.maskWords)
            (LaterJ.ljSrc sJ.width sJ.pads) (LaterJ.ljUp sJ.width sJ.pads sJ.maskWords)
            q.1 (by omega) (Rd.pos fullTau q) hq_pos).2
          simpa [V_mat, proverLog_runLog, hr_eq, ZK60.Lib.SegmentRun.JTower.gd0] using hlink
        exact ZK60.Lib.SegmentRun.JTower.tgt_next U hU (G_rung ()) (liftH G)
          { state := d_t3, counter := 75, key := some V.jointKey }
          (ascii "joint-classifier-w2-bat-weights") ptarget gens true sc tg ps t5 hdraws
          275 hgens_275 V_mat u_mat (Rd.rho fullTau) (Rd.pos fullTau) hF_col hUu_col
    obtain ⟨j_tel, hPj0, hPj1⟩ := fin8_telescope (fun k => rungSt Rd G_rung dat () (fullTau.take k)) hP0 hP8
    -- Helper: given `t0` where a query of `firstJointOC` links after `childIts` is logged,
    -- all queries of `absIts`, `sqIts`, and `C.start i0 :: childIts` lie in `Ls.take t0`.
    have hpre_ordered : ∀ (seg : List (ItF R_J Ks_J L))
        (hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst)
        {t0 : ℕ} {e0 : QB L × Dig} (it_next : ItF R_J Ks_J L)
        (ht0 : Ls[t0]? = some e0) (he0 : e0.1 = C.link (chainSeg C G [] d_ch0 seg).2 it_next)
        (hchild_pfx : childIts <+: seg),
        (∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst) ∧
        (∀ q ∈ chainSegQs C G d_abs sqIts, q ∈ (Ls.take t0).map Prod.fst) ∧
        (∀ q ∈ C.start i0 :: chainSegQs C G d_ch0 childIts, q ∈ (Ls.take t0).map Prod.fst) := by
      intro seg hseg_Ls t0 e0 it_next ht0 he0 hchild_pfx
      have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls it_next ht0 he0
      obtain ⟨seg_rest, rfl⟩ := hchild_pfx
      have hch_t0 : ∀ q ∈ chainSegQs C G d_ch0 childIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
        hseg_t0 q (by rw [chainSegQs_append]; exact List.mem_append_left _ hq)
      have hstart_t0 : C.start i0 ∈ (Ls.take t0).map Prod.fst := by
        let ch0_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
          (.absorb (ascii "joint-classifier-outer-key") outerKey.toList),
          ⟨⟨(hb_ch _ List.mem_cons_self).1, (hb_ch _ List.mem_cons_self).2.1⟩,
            by simp only [TItem.len]; exact (hb_ch _ List.mem_cons_self).2.2,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        have hq0_mem : C.link d_ch0 ch0_it ∈ (Ls.take t0).map Prod.fst := by
          apply hch_t0
          show C.link d_ch0 ch0_it ∈ chainSegQs C G d_ch0
            (opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch)
          exact List.mem_cons_self
        rcases List.mem_map.mp hq0_mem with ⟨e_ch0, he_ch0, he_ch0_q⟩
        rcases List.mem_take_iff_getElem.mp he_ch0 with ⟨t_ch0, ht_ch0, ht_ch0_eq⟩
        have h_get_ch0 : Ls[t_ch0]? = some e_ch0 :=
          List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_ch0).2, ht_ch0_eq⟩
        have hstart_before := (C.toEnc i0).inorder_step G hL hng_tgt hstart_Ls h_get_ch0 (it := ch0_it)
          (by rw [he_ch0_q]; exact (C.toEnc i0).ldec_link d_ch0 ch0_it)
        exact mem_take_mono hstart_before (Nat.lt_min.mp ht_ch0).1.le
      -- Outer anchor is `childIts[1]`, absorbing `trial.state.toList` under `"joint-classifier-outer-anchor"`
      let ch0_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
        (.absorb (ascii "joint-classifier-outer-key") outerKey.toList),
        ⟨⟨(hb_ch _ List.mem_cons_self).1, (hb_ch _ List.mem_cons_self).2.1⟩,
          by simp only [TItem.len]; exact (hb_ch _ List.mem_cons_self).2.2,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let it_anc : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
        (.absorb (ascii "joint-classifier-outer-anchor") trial.state.toList),
        ⟨⟨(hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).1,
          (hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1⟩,
          by simp only [TItem.len]; exact (hb_ch _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let d_anc := G (C.link d_ch0 ch0_it)
      have hq_anc_mem : C.link d_anc it_anc ∈ chainSegQs C G d_ch0 childIts := by
        show C.link d_anc it_anc ∈ chainSegQs C G d_ch0
          (opsToIts (some V.jointKey) (jointChildOps V.jointKey outerKey shield3bOutJointGeo T.root trial) hb_ch)
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hit_anc : it_anc.1.1 = .std (some V.jointKey) (.absorb (ascii "joint-classifier-outer-anchor") trial.state.toList) := rfl
      have hanc_t0 := hch_t0 _ hq_anc_mem
      rcases List.mem_map.mp hanc_t0 with ⟨e_anc, he_anc, he_anc_q⟩
      rcases List.mem_take_iff_getElem.mp he_anc with ⟨t_anc, ht_anc, ht_anc_eq⟩
      have h_get_anc : Ls[t_anc]? = some e_anc :=
        List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_anc).2, ht_anc_eq⟩
      have hsq_split : sqIts = sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53 ++
          [squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat 53)] := by
        simp only [sqIts, sqRangeIts, List.range_succ, List.map_append, List.map_singleton]
      let it_last := squeezeIt (by omega : 48 ≤ L) (some outerKey) (T.tr2.counter + UInt64.ofNat 53)
      let d_pre53 := (chainSeg C G [] d_abs (sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)).2
      let q_last := C.link d_pre53 it_last
      have hq_last_mem : q_last ∈ Ls.map Prod.fst := by
        apply hsq_Ls
        change q_last ∈ chainSegQs C G d_abs sqIts
        rw [hsq_split, chainSegQs_snoc]
        exact List.mem_append_right _ List.mem_cons_self
      have hG_last : G q_last = trial.state := by
        obtain ⟨hb_sites', _, _, _, _, _, _, _, _, htrial_st', _⟩ :=
          bindJointOC_chain C G hC_link hL384 hLJ i0 V.jointKey hC_start T.c T.wc heval
            T.tr2 outerKey houterKey T.root trial child ws hbind
        have h_abs_eq : opsToIts (some outerKey) (bindSitesOps T.wc T.root) hb_sites' = absIts := rfl
        dsimp only [sqIts] at hsq_split
        rw [htrial_st', h_abs_eq, hsq_split, chainSeg_snoc]
      have hne_anc : e_anc.1 ≠ q_last := by
        intro heq_ql
        have h1 := C.ldec_link d_pre53 it_last
        have hld_anc : C.ldec e_anc.1 = some (d_anc, it_anc) := by
          rw [he_anc_q]; exact C.ldec_link d_anc it_anc
        rw [heq_ql, h1, Option.some.injEq] at hld_anc
        have hitem := congrArg (fun p : Dig × ItF R_J Ks_J L => p.2.1.1) hld_anc
        dsimp only at hitem
        rw [hit_anc] at hitem
        simp [it_last, squeezeIt] at hitem
      have hanc_item_G : it_anc.1.1 = .std (some V.jointKey)
          (.absorb (ascii "joint-classifier-outer-anchor") (G q_last).toList) := by
        rw [hG_last]
      have hq_last_before : q_last ∈ (Ls.take t_anc).map Prod.fst :=
        anchor_before_child C G Ls hL hnFresh q_last hq_last_mem t_anc e_anc h_get_anc hne_anc
          it_anc d_anc (some V.jointKey) (by rw [he_anc_q]; exact C.ldec_link d_anc it_anc) hanc_item_G
      rcases List.mem_map.mp hq_last_before with ⟨e_last, he_last, he_last_q⟩
      rcases List.mem_take_iff_getElem.mp he_last with ⟨t_last, ht_last, ht_last_eq⟩
      have h_get_last : Ls[t_last]? = some e_last :=
        List.getElem?_eq_some_iff.mpr ⟨(Nat.lt_min.mp ht_last).2, ht_last_eq⟩
      have ht_last_lt_t0 : t_last < t0 := lt_trans (Nat.lt_min.mp ht_last).1 (Nat.lt_min.mp ht_anc).1
      have hcomb_Ls : ∀ q ∈ chainSegQs C G T.tr2.state
          (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53),
          q ∈ Ls.map Prod.fst := by
        intro q hq
        rw [chainSegQs_append] at hq
        rcases List.mem_append.mp hq with hq_abs | hq_sq
        · exact habs_Ls q hq_abs
        · apply hsq_Ls
          change q ∈ chainSegQs C G d_abs sqIts
          rw [hsq_split, chainSegQs_append]
          exact List.mem_append_left _ hq_sq
      have he_last_link : e_last.1 = C.link
          (chainSeg C G [] T.tr2.state (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)).2
          it_last := by
        dsimp only [q_last, d_pre53, d_abs] at he_last_q
        rw [he_last_q, chainSeg_snd_append]
      have hcomb_sub := chainSeg_ordered C G hL hng_tgt T.tr2.state
        (absIts ++ sqRangeIts (by omega : 48 ≤ L) (some outerKey) T.tr2.counter 53)
        hcomb_Ls it_last h_get_last he_last_link
      rw [chainSegQs_append] at hcomb_sub
      refine ⟨fun q hq => mem_take_mono (hcomb_sub q (List.mem_append_left _ hq)) ht_last_lt_t0.le, ?_, ?_⟩
      · intro q hq
        change q ∈ chainSegQs C G d_abs sqIts at hq
        rw [hsq_split, chainSegQs_snoc, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq53 | rfl
        · exact mem_take_mono (hcomb_sub q (List.mem_append_right _ hq53)) ht_last_lt_t0.le
        · exact List.mem_map.mpr ⟨e_last, List.mem_take_iff_getElem.mpr
            ⟨t_last, Nat.lt_min.mpr ⟨ht_last_lt_t0, (Nat.lt_min.mp ht_last).2⟩, ht_last_eq⟩, he_last_q⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hstart_t0
        · exact hch_t0 q hq'
    have hw2_log_eq : ∀ t0,
        (∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst) →
        ZK60.B6b.gYlog (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) digOf?
          (xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
            (ljCol s2J.width s2J.pads hn2J) s2J.width (Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows))
          (proverLog A_xev (Ls.take t0)) fr.nextRoot.toList = w2Y_full := by
      intro t0 hw2_t0
      have h_w2_mem : ∃ e ∈ Ls.take t0,
          isAbsAt (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) fr.nextRoot e = true := by
        let w2_it : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey)
          (.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList),
          ⟨⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩,
            by simp only [TItem.len]; exact (hb_w2 _ List.mem_cons_self).2.2,
            by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
        have hw2_cons : w2Its = [w2_it] := rfl
        have hq_mem : C.link d_fold w2_it ∈ (Ls.take t0).map Prod.fst :=
          hw2_t0 _ (by rw [hw2_cons]; exact List.mem_cons_self)
        rcases List.mem_map.mp hq_mem with ⟨e, he, heq⟩
        refine ⟨e, he, ?_⟩
        unfold isAbsAt
        have habs : absLbl (ascii "joint-classifier-w2-root-before-source-columns") e.1 = some fr.nextRoot := by
          rw [heq]
          unfold absLbl
          have hlk := (hC_link d_fold w2_it).2
          have hld : decodeLink (C.link d_fold w2_it).2.1 =
              some (d_fold, ⟨.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList,
                ⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩⟩) := by
            rw [hlk]
            exact decodeLink_msg d_fold ⟨.absorb (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList,
              ⟨(hb_w2 _ List.mem_cons_self).1, (hb_w2 _ List.mem_cons_self).2.1⟩⟩
          rw [hld]
          simp [digOf?_toList]
        rw [habs]
        simp
      have hcut := proverLog_cutAt_eq A_xev G
        (absLbl (ascii "joint-classifier-w2-root-before-source-columns")) fr.nextRoot
        (by rw [hLs_eq, List.append_assoc]) t0 h_w2_mem
      dsimp only [w2Y_full, ZK60.B6b.gYlog]
      rw [digOf?_toList]
      exact congrArg (fun cut => xW2D (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
        (ljCol s2J.width s2J.pads hn2J) s2J.width
        (Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows) cut fr.nextRoot) hcut
    have hsrc_cut_eq : ∀ t0,
        (∀ q ∈ chainSegQs C G T.tr2.state absIts, q ∈ (Ls.take t0).map Prod.fst) →
        cutAt absAny T.root (proverLog A_xev (Ls.take t0)) =
          cutAt absAny T.root (A_xev.runLog G).2 := by
      intro t0 habs_t0
      have h_it0_mem : C.link T.tr2.state it0 ∈ (Ls.take t0).map Prod.fst := by
        apply habs_t0
        change C.link T.tr2.state it0 ∈ chainSegQs C G T.tr2.state absIts
        dsimp only [absIts]; rw [habs_cons]
        exact List.mem_cons_self
      refine proverLog_cutAt_eq A_xev G absAny T.root (by rw [hLs_eq, List.append_assoc]) t0 ?_
      rcases List.mem_map.mp h_it0_mem with ⟨e, he, heq⟩
      refine ⟨e, he, ?_⟩
      unfold isAbsAt
      rw [heq, hit0_root]
      simp
    have hms_c : fr.fold.maskSum.Canon := (canon_iff _).mp hms
    have hm_mask : (decFp2Exact ([fr.fold.maskSum].flatMap Fp2.toBytes)).getD Fp2.zero = fr.fold.maskSum := by
      rw [decFp2Exact_toBytes fr.fold.maskSum hms_c]; rfl
    have hfl_len' : foldDigsL.length = 5 := hfold_len
    have hfoldEnts_len : foldEnts.length = 5 := by simp [foldEnts, hrd5, hfl_len']
    have hfull_len : fullTau.length = 8 := by simp [fullTau, hfoldEnts_len]
    apply hnFirst
    rcases j_tel with ⟨j_val, hj_lt⟩
    rcases (by omega : j_val = 0 ∨ (1 ≤ j_val ∧ j_val ≤ 5) ∨ j_val = 6 ∨ j_val = 7) with
      rfl | ⟨hj1, hj5⟩ | rfl | rfl
    · -- Case 1: `j_tel = 0` (`epsIt`)
      let y0 := C.link d_mask epsIt
      have hy0_mem : y0 ∈ Ls.map Prod.fst := heps_Ls
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirst U hbij (by omega) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_mask epsIt (C.ldec_link d_mask epsIt) hy0_mem ?_ ?_
      · intro j
        have hj0 : j.1 = 0 := by simpa [S_first, epsIt, squeezeIt] using j.isLt
        have hj_eq : j = ⟨0, hj0 ▸ j.isLt⟩ := Fin.ext hj0
        rw [hj_eq, widePts_zero]
        exact hy0_mem
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 (childIts ++ maskIts), q ∈ Ls.map Prod.fst := by
          intro q hq
          rw [chainSegQs_append] at hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact hch_Ls q hq1
          · exact hmk_Ls q hq2
        have h0_link : Ls[t0]? = some (y0, G y0) →
            (y0, G y0).1 = C.link (chainSeg C G [] d_ch0 (childIts ++ maskIts)).2 epsIt := fun _ => by
          dsimp only [y0, d_mask, d_ch]
          rw [chainSeg_snd_append]
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 (childIts ++ maskIts) hseg_Ls epsIt ht0 (h0_link ht0)
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (by rw [chainSegQs_append]; exact List.mem_append_right _ hq)
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered (childIts ++ maskIts) hseg_Ls epsIt ht0
          (h0_link ht0) (List.prefix_append _ _)
        have htb := htb_0 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0
        have hwd_1 : (S_first (by omega : 48 ≤ L)).wd epsIt = 1 := rfl
        have hb_eq : List.ofFn (wideVals G y0 (C.nxF (S_first (by omega : 48 ≤ L)) y0)
            ((S_first (by omega : 48 ≤ L)).wd epsIt)) = [d_eps] := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, hwd_1, List.length_singleton]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp only [List.length_ofFn, hwd_1] at hi1; omega
            subst hi0
            simp only [List.getElem_ofFn, wideVals, wideValsN, List.getElem_cons_zero]
            rfl
        have htm : firstTauM U (by omega) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              none, [], [], none, none, [], none, []⟩ 0 = (fullTau.take 0, m0) := by
          unfold firstTauM
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hm_mask, List.take_zero]
        refine ⟨hnc0, hfirst0, _, 0, htb, by simp only [y0, C.ldec_link, epsIt, squeezeIt, Option.map_some],
          Or.inl rfl, hws_digs_len, hwc_len, fun h => by simp at h,
          fun h => False.elim ((by decide : (0 : UInt64) ≠ 6) h),
          fun h => False.elim ((by decide : (0 : UInt64) ≠ 75) h),
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link]; rfl, ?_⟩
        dsimp only
        rw [htm, hb_eq, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat () [(m0, [halvesEquiv d_eps])] := hPj1
        exact hPj1'
    · -- Case 2: `1 ≤ j_val ≤ 5` (fold round `r = j_val - 1`)
      let r : Fin 5 := ⟨j_val - 1, by omega⟩
      let pre := fr.fold.rounds.take r.1
      let d_pre := (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).2
      let curPr := fr.fold.rounds.getD r.1 (Fp2.zero, Fp2.zero)
      let abCur : ItF R_J Ks_J L := ⟨⟨.std (some V.jointKey) (.absorb (ascii "b6b-source-fold-round")
        ([curPr.1, curPr.2].flatMap Fp2.toBytes)),
        ⟨⟨by decide +kernel, by rw [flatMap_fp2_toBytes_length]; show 16 * 2 < 2 ^ 64; omega⟩, by
          have h1 : (ascii "b6b-source-fold-round").length = 21 := by decide +kernel
          have h2 : ([curPr.1, curPr.2].flatMap Fp2.toBytes).length = 32 := by rw [flatMap_fp2_toBytes_length]; rfl
          simp only [TItem.len]; omega,
          by simp [rekeyShaped, R_J]⟩⟩, trivial⟩
      let sqCur := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (UInt64.ofNat (r.1 + 1))
      let d_mid := G (C.link d_pre abCur)
      let y0 := C.link d_mid sqCur
      have hr_lt : r.1 < fr.fold.rounds.length := by omega
      have hpre_len : pre.length = r.1 := by simp [pre, hr_lt.le]
      have hcur_eq : fr.fold.rounds[r.1]'hr_lt = curPr := by
        simp [curPr, List.getD_eq_getElem?_getD, hr_lt]
      have htake_rnd : fr.fold.rounds.take (r.1 + 1) = pre ++ [curPr] := by
        rw [← hcur_eq]; exact List.take_succ_eq_append_getElem hr_lt
      have hrnd_split : fr.fold.rounds = (pre ++ [curPr]) ++ fr.fold.rounds.drop (r.1 + 1) := by
        rw [← htake_rnd, List.take_append_drop]
      have hfold_split : foldIts =
          foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre ++
            [abCur, sqCur] ++
            foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
              (fr.fold.rounds.drop (r.1 + 1)) := by
        have h1 : foldIts = foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L)
            ((pre ++ [curPr]) ++ fr.fold.rounds.drop (r.1 + 1)) := by
          dsimp only [foldIts]; conv_lhs => rw [hrnd_split]
        rw [h1, foldRoundPairIts_append, foldRoundPairIts_append]
        have hlast : foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat pre.length) (by omega : 101 ≤ L) [curPr] =
            [abCur, sqCur] := by
          have hu_eq : (1 : UInt64) + UInt64.ofNat pre.length = UInt64.ofNat (r.1 + 1) := by
            rw [hpre_len]
            apply UInt64.ext
            simp [UInt64.toNat_add, UInt64.toNat_ofNat']
            have : r.1 < 5 := r.isLt
            omega
          rw [hu_eq]
          rfl
        rw [hlast]
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hfold_Ls
        change y0 ∈ chainSegQs C G d_eps foldIts
        rw [hfold_split, chainSegQs_append]
        refine List.mem_append_left _ ?_
        rw [chainSegQs_append]
        refine List.mem_append_right _ ?_
        change y0 ∈ chainSegQs C G d_pre [abCur, sqCur]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hwd_1 : (S_first (by omega : 48 ≤ L)).wd sqCur = 1 := by
        have h6 : UInt64.ofNat (r.1 + 1) ≠ 6 := by
          intro h; have := congrArg UInt64.toNat h; simp [UInt64.toNat_ofNat'] at this; omega
        have h75 : UInt64.ofNat (r.1 + 1) ≠ 75 := by
          intro h; have := congrArg UInt64.toNat h; simp [UInt64.toNat_ofNat'] at this; omega
        dsimp only [S_first, sqCur, squeezeIt]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h6), ite_eq_right_of_eq_false _ _ (eq_false h75)]
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirst U hbij (by omega) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_mid sqCur (C.ldec_link d_mid sqCur) hy0_mem ?_ ?_
      · intro j
        have hj_lt1 : j.1 < 1 := hwd_1 ▸ j.isLt
        have hj0 : j.1 = 0 := by omega
        have hj_eq : j = ⟨0, hj0 ▸ j.isLt⟩ := Fin.ext hj0
        rw [hj_eq, widePts_zero]
        exact hy0_mem
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let seg := childIts ++ maskIts ++ [epsIt] ++
          foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre ++ [abCur]
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_mid := by
          dsimp only [seg]
          rw [chainSeg_snoc]; dsimp only
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append]
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_pre_ab
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · apply hfold_Ls
            change q ∈ chainSegQs C G d_eps foldIts
            rw [hfold_split, chainSegQs_append]
            refine List.mem_append_left _ ?_
            rw [chainSegQs_append]
            rcases hq_pre_ab with hq_pre | hq_ab
            · exact List.mem_append_left _ hq_pre
            · exact List.mem_append_right _ (by
                change q ∈ chainSegQs C G d_pre [abCur, sqCur]
                simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ab ⊢
                exact Or.inl hq_ab)
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sqCur ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sqCur ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hpre_t0 : ∀ q ∈ chainSegQs C G d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre),
            q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have habCur_t0 : C.link d_pre abCur ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ List.mem_cons_self))))
        have htb := htb_15 (Ls.take t0) r (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hpre_t0 habCur_t0
        let foldDigsPre := ((chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1.filter
          (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd
        have hfd_pre_len : foldDigsPre.length = r.1 := by
          have hfl_gen : ∀ (c0 : UInt64) (ms : List (Fp2 × Fp2)) (d0 : Dig),
              ((chainSeg C G [] d0 (foldRoundPairIts (some V.jointKey) c0 (by omega : 101 ≤ L) ms)).1.filter
                (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).length = ms.length := by
            intro c0 ms
            induction ms generalizing c0 with
            | nil => intro d0; rfl
            | cons m ms ih =>
              intro d0
              rw [foldRoundPairIts]
              simp only [chainSeg_fst_append, List.filter_append, List.length_append, List.length_cons, ih (c0 + 1) _]
              rw [chainSeg_filter_sq_pair C G d0 _ _ rfl rfl]
              omega
          rw [List.length_map, hfl_gen 1 pre d_eps, hpre_len]
        have hfd_pre_eq : foldDigsPre = foldDigsL.take r.1 := by
          have hfold_seg1 : (chainSeg C G [] d_eps foldIts).1 =
              (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1 ++
              (chainSeg C G [] d_pre ([abCur, sqCur] ++
                foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1 := by
            conv_lhs => rw [hfold_split, List.append_assoc, chainSeg_fst_append]
          have hfd_split : foldDigsL = foldDigsPre ++
              ((chainSeg C G [] d_pre ([abCur, sqCur] ++
                foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1.filter
                (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd := by
            dsimp only [foldDigsL, foldDigsPre]
            rw [hfold_seg1, List.filter_append, List.map_append]
          rw [hfd_split, List.take_left' hfd_pre_len]
        have hfd_get : foldDigsL[r.1]'(by rw [hfl_len']; exact r.isLt) = G y0 := by
          have h1 : foldDigsL = foldDigsPre ++ (G y0 ::
              ((chainSeg C G [] (G y0)
                (foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                  (fr.fold.rounds.drop (r.1 + 1)))).1.filter
                (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd) := by
            have hfold_seg2 : (chainSeg C G [] d_eps foldIts).1 =
                (chainSeg C G [] d_eps (foldRoundPairIts (some V.jointKey) 1 (by omega : 101 ≤ L) pre)).1 ++
                [(abCur, d_mid), (sqCur, G y0)] ++
                (chainSeg C G [] (G y0)
                  (foldRoundPairIts (some V.jointKey) (1 + UInt64.ofNat (pre ++ [curPr]).length) (by omega : 101 ≤ L)
                    (fr.fold.rounds.drop (r.1 + 1)))).1 := by
              conv_lhs => rw [hfold_split, List.append_assoc, chainSeg_fst_append, chainSeg_fst_append]
              rw [← List.append_assoc]
              rfl
            dsimp only [foldDigsL, foldDigsPre]
            rw [hfold_seg2, List.filter_append, List.filter_append, List.map_append, List.map_append]
            have hmid : ([(abCur, d_mid), (sqCur, G y0)].filter
                (fun e => match e.1.1.1 with | .std _ (.squeeze _) => true | _ => false)).map Prod.snd = [G y0] := rfl
            rw [List.append_assoc, hmid, List.singleton_append]
          have hlen_p : foldDigsPre.length = r.1 := hfd_pre_len
          simp only [h1, List.getElem_append_right (by omega : foldDigsPre.length ≤ r.1),
            hlen_p, Nat.sub_self, List.getElem_cons_zero]
        have hc_nz : UInt64.ofNat (r.1 + 1) ≠ 0 := by
          intro h; have := congrArg UInt64.toNat h; simp at this; omega
        have hc_rng : 1 ≤ (UInt64.ofNat (r.1 + 1)).toNat ∧ (UInt64.ofNat (r.1 + 1)).toNat ≤ 5 := by
          have hr5 : r.1 < 5 := r.isLt
          simp [UInt64.toNat_ofNat']; omega
        have hc_m1 : (UInt64.ofNat (r.1 + 1)).toNat - 1 = r.1 := by
          have hr5 : r.1 < 5 := r.isLt
          simp [UInt64.toNat_ofNat']; omega
        have hfull_take : fullTau.take (r.1 + 1) = epsEnt :: foldEnts.take r.1 := by
          change (epsEnt :: (foldEnts ++ [colEnt, batEnt])).take (r.1 + 1) = epsEnt :: foldEnts.take r.1
          rw [List.take_succ_cons, List.take_append_of_le_length (by rw [hfoldEnts_len]; exact r.isLt.le)]
        have hfoldEnts_take : foldEnts.take r.1 =
            (pre.zip foldDigsPre).map fun (pr, d) => (mFold pr, [halvesEquiv d]) := by
          dsimp only [foldEnts]
          rw [← List.map_take, list_take_zip, ← hfd_pre_eq]
        have hrj : r.1 + 1 = j_val := by dsimp only [r]; omega
        have hfull_succ : fullTau.take (j_val + 1) =
            fullTau.take j_val ++ [(mFold curPr, [halvesEquiv (G y0)])] := by
          rw [← hrj]
          have hlt : r.1 + 1 < fullTau.length := by rw [hfull_len]; omega
          rw [List.take_succ_eq_append_getElem hlt]
          have hget_fold : foldEnts[r.1]'(by rw [hfoldEnts_len]; exact r.isLt) =
              (mFold curPr, [halvesEquiv (G y0)]) := by
            simp only [foldEnts, List.getElem_map, List.getElem_zip, hcur_eq, hfd_get]
          have hfull_get : fullTau[r.1 + 1]'hlt = foldEnts[r.1]'(by rw [hfoldEnts_len]; exact r.isLt) := by
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[r.1 + 1]'hlt = foldEnts[r.1]'_
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton, hfoldEnts_len]; omega)]
            rfl
          rw [hfull_get, hget_fold]
        have hb_eq : List.ofFn (wideVals G y0 (C.nxF (S_first (by omega : 48 ≤ L)) y0)
            ((S_first (by omega : 48 ≤ L)).wd sqCur)) = [G y0] := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, hwd_1, List.length_singleton]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp only [List.length_ofFn, hwd_1] at hi1; omega
            subst hi0
            simp only [List.getElem_ofFn, wideVals, wideValsN, List.getElem_cons_zero]
        have htm : firstTauM U (by omega) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              some d_eps, pre, foldDigsPre, some curPr, none, [], none, []⟩
            (UInt64.ofNat (r.1 + 1)) = (fullTau.take (r.1 + 1), mFold curPr) := by
          unfold firstTauM
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc_nz),
            ite_eq_left_of_eq_true _ _ (eq_true hc_rng),
            hm_mask, hfull_take, hfoldEnts_take]
          rfl
        refine ⟨hnc0, hfirst0, _, UInt64.ofNat (r.1 + 1), htb,
          by simp only [y0, C.ldec_link, sqCur, squeezeIt, Option.map_some],
          Or.inr (Or.inl hc_rng), hws_digs_len, hwc_len,
          fun _ => by rw [hc_m1, hpre_len, hfd_pre_len]; exact ⟨rfl, rfl⟩,
          fun h => by rw [h] at hc_rng; simp at hc_rng,
          fun h => by rw [h] at hc_rng; simp at hc_rng,
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        dsimp only
        rw [htm, hb_eq, hsrc_cut_eq t0 habs_t0, hrj]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take j_val ++ [(mFold curPr, [halvesEquiv (G y0)])]) := hfull_succ ▸ hPj1
        exact hPj1'
    · -- Case 3: `j_tel = 6` (`chIdxIts`, starting at counter `6`)
      let sq6 := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 6
      let y0 := C.link d_w2 sq6
      have hwd69 : (S_first (by omega : 48 ≤ L)).wd sq6 = 69 := rfl
      obtain ⟨hpts69, hvals69⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_first (by omega : 48 ≤ L))
        G (some V.jointKey) 6 69 (by decide) rfl (fun _ => rfl) d_w2
      have hch_first : chIdxIts = sq6 :: sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) (6 + 1) 68 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some V.jointKey) 6 68
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hchIdx_Ls
        change y0 ∈ chainSegQs C G d_w2 chIdxIts
        rw [hch_first]
        exact List.mem_cons_self
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirst U hbij (by omega) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_w2 sq6 (C.ldec_link d_w2 sq6) hy0_mem ?_ ?_
      · intro j
        rw [hpts69 j]
        apply hchIdx_Ls
        have hj_lt : j.1 < 69 := hwd69 ▸ j.isLt
        have hj_len : j.1 < chIdxIts.length := by
          rw [sqRangeIts_length]; exact hj_lt
        have hget : chIdxIts[j.1]'hj_len =
            squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) :=
          sqRangeIts_getElem (by omega : 48 ≤ L) (some V.jointKey) 6 69 j.1 hj_len
        have hsplit : chIdxIts = chIdxIts.take j.1 ++
            squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) ::
              chIdxIts.drop (j.1 + 1) := by
          conv_lhs => rw [list_split_at chIdxIts hj_len, hget]
        have h_rhs : chainSegQs C G d_w2 chIdxIts = chainSegQs C G d_w2 (chIdxIts.take j.1) ++
            chainSegQs C G (chainSeg C G [] d_w2 (chIdxIts.take j.1)).2
              (squeezeIt (by omega : 48 ≤ L) (some V.jointKey) (6 + UInt64.ofNat j.1) ::
                chIdxIts.drop (j.1 + 1)) := by
          conv_lhs => rw [hsplit, chainSegQs_append]
        rw [h_rhs]
        exact List.mem_append_right _ List.mem_cons_self
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let seg := childIts ++ maskIts ++ [epsIt] ++ foldIts ++ w2Its
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_w2 := by
          dsimp only [seg]
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append]
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_fl | hq_w2
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · exact hfold_Ls q hq_fl
          · exact hw2_Ls q hq_w2
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sq6 ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sq6 ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hfold_t0 : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have hw2_t0 : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hq))))
        have htb := htb_6 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hfold_t0 hw2_t0
        have hfull_take : fullTau.take 6 = epsEnt :: foldEnts := by
          have hfull_6 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
          have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
            simp only [List.length_append, List.length_singleton, hfoldEnts_len]
          rw [hfull_6, List.take_append_of_le_length hlen6.ge, List.take_of_length_le hlen6.le]
          rfl
        have hfull_succ : fullTau.take 7 = fullTau.take 6 ++ [(mCol, chIdxDigs.map halvesEquiv)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          have hcol_get : fullTau[6]'(by omega) = colEnt := by
            have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
            have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
              simp only [List.length_append, List.length_singleton, hfoldEnts_len]
            have hle : ([epsEnt] ++ foldEnts).length ≤ 6 := hlen6.le
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[6]'_ = colEnt
            rw [List.getElem_append_right hle]
            simp only [hlen6, Nat.sub_self, List.getElem_cons_zero]
          rw [hcol_get]
        have hc6_rng : ¬ (1 ≤ (6 : UInt64).toNat ∧ (6 : UInt64).toNat ≤ 5) := by decide
        have hc6_nz : (6 : UInt64) ≠ 0 := by decide
        have htm : firstTauM U (by omega) V.tags e2J A_xev (Ls.take t0)
            ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
              [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
              some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, [], none, []⟩ 6 =
            (fullTau.take 6, mCol) := by
          unfold firstTauM
          dsimp only
          simp only [Option.getD_some]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc6_nz),
            ite_eq_right_of_eq_false _ _ (eq_false hc6_rng),
            ite_eq_left_of_eq_true _ _ (eq_true trivial),
            hm_mask, hw2_log_eq t0 hw2_t0, hfull_take]
        refine ⟨hnc0, hfirst0, _, 6, htb, by simp only [y0, C.ldec_link, sq6, squeezeIt, Option.map_some],
          Or.inr (Or.inr (Or.inl rfl)), hws_digs_len, hwc_len,
          fun h => False.elim (hc6_rng h), fun _ => ⟨hrd5, hfl_len'⟩,
          fun h => False.elim ((by decide : (6 : UInt64) ≠ 75) h),
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        rw [htm, hvals69, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take 6 ++ [(mCol, chIdxDigs.map halvesEquiv)]) := hfull_succ ▸ hPj1
        exact hPj1'
    · -- Case 4: `j_tel = 7` (`batIts`, starting at counter `75`)
      let sq75 := squeezeIt (by omega : 48 ≤ L) (some V.jointKey) 75
      let y0 := C.link d_bat0 sq75
      have hwd551 : (S_first (by omega : 48 ≤ L)).wd sq75 = 551 := rfl
      obtain ⟨hpts551, hvals551⟩ := sqRangeIts_widePts_vals (by omega : 48 ≤ L) C (S_first (by omega : 48 ≤ L))
        G (some V.jointKey) 75 551 (by decide) rfl (fun _ => rfl) d_bat0
      have hbat_first : batIts = sq75 :: sqRangeIts (by omega : 48 ≤ L) (some V.jointKey) (75 + 1) 550 :=
        sqRangeIts_succ (by omega : 48 ≤ L) (some V.jointKey) 75 550
      have hy0_mem : y0 ∈ Ls.map Prod.fst := by
        apply hbat_Ls
        change y0 ∈ chainSegQs C G d_bat0 batIts
        rw [hbat_first]
        exact List.mem_cons_self
      refine wideHit_of_chainSeg_squeeze C (S_first (by omega : 48 ≤ L)) G Ls hL hng_tgt
        (BadFirst U hbij (by omega) (by omega) V.tags V.jointKey e2J C A_xev)
        y0 d_bat0 sq75 (C.ldec_link d_bat0 sq75) hy0_mem ?_ ?_
      · intro j
        rw [hpts551 j]
        apply hbat_Ls
        exact sqRangeIts_mem_chainSegQs (by omega : 48 ≤ L) C G (some V.jointKey) 75 551 d_bat0 j.1 (hwd551 ▸ j.isLt)
      · intro t0 ht0 hfirst0
        have hnc0 : noCollB (Ls.take t0) = true := (noCollB_iff _).mpr (noCollL_take Ls t0 hnc)
        let t3allIts := opsToIts (some V.jointKey) (jointT3Ops ptarget gens ++
          [Op.absorb (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")]) hb_t3all
        let seg := childIts ++ maskIts ++ [epsIt] ++ foldIts ++ w2Its ++ chIdxIts ++ t3allIts
        have hseg_eq : (chainSeg C G [] d_ch0 seg).2 = d_bat0 := by
          dsimp only [seg, t3allIts]
          rw [chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append, chainSeg_snd_append,
            chainSeg_snd_append, chainSeg_snd_append, ht3all_its, chainSeg_snoc]; dsimp only
          rfl
        have hseg_Ls : ∀ q ∈ chainSegQs C G d_ch0 seg, q ∈ Ls.map Prod.fst := by
          intro q hq
          simp only [seg, List.append_assoc, chainSegQs_append, List.mem_append] at hq
          rcases hq with hq_ch | hq_mk | hq_ep | hq_fl | hq_w2 | hq_ci | hq_t3a
          · exact hch_Ls q hq_ch
          · exact hmk_Ls q hq_mk
          · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_ep
            subst hq_ep; exact heps_Ls
          · exact hfold_Ls q hq_fl
          · exact hw2_Ls q hq_w2
          · exact hchIdx_Ls q hq_ci
          · rw [show t3allIts = t3Its ++ [abBatIt] from ht3all_its, chainSegQs_append] at hq_t3a
            rcases List.mem_append.mp hq_t3a with hq_t3 | hq_bat0
            · exact ht3_Ls q hq_t3
            · simp only [chainSegQs, List.mem_cons, List.not_mem_nil, or_false] at hq_bat0
              subst hq_bat0; exact hbat0_Ls
        have hseg_t0 := chainSeg_ordered C G hL hng_tgt d_ch0 seg hseg_Ls sq75 ht0 (by rw [hseg_eq])
        have hseg_pfx : childIts <+: seg := by
          simp only [seg, List.append_assoc]; exact List.prefix_append _ _
        obtain ⟨habs_t0, hsq_t0, hstart_ch_t0⟩ := hpre_ordered seg hseg_Ls sq75 ht0 (by rw [hseg_eq]) hseg_pfx
        simp only [seg, List.append_assoc, chainSegQs_append] at hseg_t0
        have hmk_t0 : ∀ q ∈ chainSegQs C G d_ch maskIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_left _ hq))
        have heps_t0 : C.link d_mask epsIt ∈ (Ls.take t0).map Prod.fst :=
          hseg_t0 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))
        have hfold_t0 : ∀ q ∈ chainSegQs C G d_eps foldIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_left _ hq))))
        have hw2_t0 : ∀ q ∈ chainSegQs C G d_fold w2Its, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hq)))))
        have hchIdx_t0 : ∀ q ∈ chainSegQs C G d_w2 chIdxIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hq))))))
        have ht3all_t0 : ∀ q ∈ chainSegQs C G d_chIdx t3allIts, q ∈ (Ls.take t0).map Prod.fst := fun q hq =>
          hseg_t0 q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq))))))
        have htb := htb_75 (Ls.take t0) (fun e he => hL e (List.mem_of_mem_take he))
          (noCollL_take Ls t0 hnc) habs_t0 hsq_t0 hstart_ch_t0 hmk_t0 heps_t0 hfold_t0 hw2_t0 hchIdx_t0 ht3all_t0
        have hfull_take : fullTau.take 7 = epsEnt :: foldEnts ++ [colEnt] := by
          have hfull_7 : fullTau = ([epsEnt] ++ foldEnts ++ [colEnt]) ++ [batEnt] :=
            (List.append_assoc ([epsEnt] ++ foldEnts) [colEnt] [batEnt]).symm
          have hlen7 : ([epsEnt] ++ foldEnts ++ [colEnt]).length = 7 := by
            simp only [List.length_append, List.length_singleton, hfoldEnts_len]
          rw [hfull_7, List.take_append_of_le_length hlen7.ge, List.take_of_length_le hlen7.le]
          rfl
        have hfull_succ : fullTau.take 8 = fullTau.take 7 ++ [(mBat, batDigs.map halvesEquiv)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          have hbat_get : fullTau[7]'(by omega) = batEnt := by
            have h1 : fullTau = ([epsEnt] ++ foldEnts) ++ [colEnt, batEnt] := rfl
            have hlen6 : ([epsEnt] ++ foldEnts).length = 6 := by
              simp only [List.length_append, List.length_singleton, hfoldEnts_len]
            have hle : ([epsEnt] ++ foldEnts).length ≤ 7 := by omega
            change (([epsEnt] ++ foldEnts) ++ [colEnt, batEnt])[7]'_ = batEnt
            rw [List.getElem_append_right hle]
            simp only [hlen6]
            rfl
          rw [hbat_get]
        have hc75_nz : (75 : UInt64) ≠ 0 := by decide
        have hc75_rng : ¬ (1 ≤ (75 : UInt64).toNat ∧ (75 : UInt64).toNat ≤ 5) := by decide
        have hc75_ne6 : (75 : UInt64) ≠ 6 := by decide
        let sd75 : FirstSqData :=
          ⟨outerKey, trial.state, T.tr2.counter + 54, T.root, ws_digs, T.wc,
            [tgt].flatMap Fp2.toBytes, [fr.fold.maskSum].flatMap Fp2.toBytes,
            some d_eps, fr.fold.rounds, foldDigsL, none, some fr.nextRoot, chIdxDigs,
            some ptarget, gens⟩
        have htb75_loc : traceFirstFromSq V.jointKey C (Ls.take t0) y0 = some sd75 := htb
        have hchIdx_len_loc : sd75.chIdxDigs.length = 69 := by
          dsimp only [sd75, chIdxDigs, chIdxIts]
          simp only [List.length_map, chainSeg_fst_length, List.length_nil, Nat.zero_add]
          exact sqRangeIts_length _ _ _ _
        have htm : firstTauM U (by omega) V.tags e2J A_xev (Ls.take t0) sd75 75 = (fullTau.take 7, mBat) := by
          unfold firstTauM
          dsimp only [sd75]
          simp only [Option.getD_some]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc75_nz),
            ite_eq_right_of_eq_false _ _ (eq_false hc75_rng),
            ite_eq_right_of_eq_false _ _ (eq_false hc75_ne6),
            hm_mask, hw2_log_eq t0 hw2_t0, hfull_take]
        refine ⟨hnc0, hfirst0, sd75, 75, htb75_loc,
          by simp only [y0, C.ldec_link, sq75, squeezeIt, Option.map_some],
          Or.inr (Or.inr (Or.inr rfl)), hws_digs_len, hwc_len,
          fun h => False.elim (hc75_rng h),
          fun h => False.elim (hc75_ne6 h),
          fun _ => ⟨hrd5, hfl_len', hchIdx_len_loc⟩,
          by dsimp only [ChainEncF.wdF, y0]; rw [C.ldec_link, List.length_ofFn]; rfl, ?_⟩
        rw [htm, hvals551, hsrc_cut_eq t0 habs_t0]
        refine ⟨hPj0, ?_⟩
        have hPj1' : rungSt Rd G_rung dat ()
            (fullTau.take 7 ++ [(mBat, batDigs.map halvesEquiv)]) := hfull_succ ▸ hPj1
        exact hPj1'

/-- **Concrete instantiation of `FirstJointJ.hFirstJ_of_cover`**: any adversary making at most `qa ≤ 2^64` queries and
`PreOC` making at most `qPre ≤ 2^25` queries (without forged joint traces) fails `FirstJoint` on any false wide site with
probability at most `qa * 2^-100 + 2^-95` (D105 floor). -/
theorem hFirstJ_inst {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (hcardK : Fintype.card K = gP ^ 2)
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL384 : 384 ≤ L)
    (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa) (hqa : qa ≤ 2 ^ 64)
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (hqPre : qPre ≤ 2 ^ 25)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq V.jointKey (forestJ1 (L := L) V.jointKey hLJ) (P ++ ((PreOC segs).runLog G).2.take t)
        ((PreOC segs).runLog G).2[t].1 = none)
    (hPre_match : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOC (Adv.run G)).run G = some (T.tr2, T.root, T.wc, fr))
    (hPre_w2 : ∀ G
      (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
        (iBT V G) (iJT V G) blocks (Adv.run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows ((Adv.bind PreOC).runLog G).2 fr.nextRoot =
        Vw2A V.tags L (by omega) U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)
    (e2J : ℕ) :
    let A_xev := Adv.bind PreOC
    let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
      fun res => match res with | some (_, root, _, _) => root | none => zeroDig
    let X : (QB L → Dig) → ℕ → K := fun G =>
      jointSrcFlat U (jointSrcV V.tags L (by omega) U
        (cutAt absAny (r_xev (A_xev.run G)) (A_xev.runLog G).2)
        (r_xev (A_xev.run G)))
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G
      ∧ W2GoodJ U (by omega) key domain V base hw s Ic Adv e2J G
      ∧ ¬ ∀ T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
            (iBT V G) (iJT V G) blocks (Adv.run G), WideTrue U jcsEv (X G) T.wc) ≤
      (qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 := by
  intro A_xev r_xev X
  let C := forestJ1 (L := L) V.jointKey hLJ
  have hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q := fun _ => rfl
  have hC_link : ∀ d (it : ItF R_J Ks_J L), (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1 :=
    fun _ _ => ⟨rfl, rfl⟩
  have hC_start : C.start () = (some V.jointKey, ⟨startMsg (ascii jointOpening), hLJ⟩) := rfl
  exact hFirstJ_of_cover U (by omega) key domain V base hw s Ic Adv e2J jcsEv X
    (Ev_joint U hbij (by omega) (by omega) V.tags V.jointKey e2J V.nttLog C Adv PreOC)
    ((qa : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95)
    (fun G => jointFirstBad_sub_ev_joint U hU hbij hL384 key domain V base hw s Ic Adv PreOC hPre_match hPre_w2 e2J
      C hC_link () hLJ hC_start G)
    (le_trans
      (ev_joint_prob_le U hbij (by omega) (by omega) (by omega) V.tags V.jointKey e2J V.nttLog C hC hC_link
        Adv qa hAdv PreOC qPre hPre hPre_no_trace)
      (jointFirst_d105_le K hcardK qa qPre hqa hqPre))

/-- Discriminating non-vacuity spec for `FirstJointJCov`: empty trace logs are rejected by both
`traceBindAbs` and `traceFirstFromSq`, while valid chain logs satisfy both trace decoders, `2 * eJ < dJ`,
and the concrete D105 floor bound `< 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    let C := forestJ1 (L := 512) zeroDig jointOpening_start_len
    let y0 := C.link zeroDig (squeezeIt (L := 512) (by decide) (some zeroDig) 0)
    traceBindAbs C [] y0 = none ∧ traceFirstFromSq zeroDig C [] y0 = none
  honestAccepts _ :=
    let key := some zeroDig
    let dom := ascii "joint-witness-domain"
    let hdom : dom ≠ ascii jointOpening := by decide +kernel
    let hs : decodeLink (startMsg dom) = none := by decide +kernel
    let hL : (startMsg dom).length ≤ 512 := by decide +kernel
    let C := forestJJ (L := 512) key dom hs hL zeroDig jointOpening_start_len hdom
    2 * eJ < dJ ∧
    ((0 : ℕ) : ENNReal) * (2⁻¹ : ENNReal) ^ 100 + (2⁻¹ : ENNReal) ^ 95 < 1 ∧
    (∃ P y, traceBindAbs C P y = some (zeroDig, fxGoodSites)) ∧
    (∃ P y, (traceFirstFromSq zeroDig C P y).isSome = true)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ⟨?_, ?_⟩, h_radJ, jointFirst_bound_lt_one 0 (Nat.zero_le _), ⟨_, _, traceBindAbs_witness⟩, ⟨_, _, traceFirstFromSq_witness⟩⟩
  · rw [traceBindAbs, ChainEncF.ldec_link]
    dsimp only [Bind.bind, Option.bind]
    have hsq_val : (squeezeIt (by decide : 48 ≤ 512) (some zeroDig) 0).1.1 = .std (some zeroDig) (.squeeze 0) := rfl
    rw [hsq_val]
    rw [traceBackUntil.eq_def]
    simp [findPre]
  · rw [traceFirstFromSq, ChainEncF.ldec_link]
    dsimp only [Bind.bind, Option.bind]
    have hsq_val : (squeezeIt (by decide : 48 ≤ 512) (some zeroDig) 0).1.1 = .std (some zeroDig) (.squeeze 0) := rfl
    rw [hsq_val]
    simp only [guard, ite_true, Pure.pure]
    rw [traceBackStep.eq_def]
    simp [findPre]

end Instantiation

end ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov
