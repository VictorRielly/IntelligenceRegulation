/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 3:
**the first rung's named links at the generic extractor: the tables, the target, the opened columns and the W2
message**.

v1's BAT member reads the first rung at its installed tables `BatFinJ.jfI` (v1's two-query leaf through
`FirstData.datLog`). Here, at `BatRJ.jfJLG` (the generic column extractor `cxr`):

* **`jfIG`**: `jfI`'s twin (`jfJLG` at the coefficient tables `jcCoefJ` and the tower claims of `jPk`; the claims
  list reads the block parameters only through the balance claim, `BatSP`);
* **`jfJLG_C`** (`FirstJ.jfJL_C`'s twin), **`jfJLG_lsc`** (two parameter sets with the same balance claim give the same
  first rung; at S `jPkR lr` and `jPk`, `BatSP.jPkR_lsc`);
* **`hTt_JG`** (`TgtValJ.hTt_J` at `jfIG`, every extractor);
* **`hFU_authS`** (`ColAuthJ.hFU_auth` at S's extractor `BatRX.cxSR` and the leaf-rule column loop `oldColsR lrV2`):
  outside `BatRE.EvFirstAHS` (the salted side event; v1's constant), every opened position's folded value and U value
  of the child's table are the opened columns' values, by `BatRX.vxSR_folded_of_auth`;
* **`gYP_w2AS`**, **`hrecv_goodAS`** (`LaterRecvA.gYP_w2A` / `hrecv_goodA` at S's W2 reader `CenSrcSJ.Vw2AS`).

Every statement is its v1 original with the extractor and the W2 reader replaced; no premise carries a conclusion;
no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatRJ`'s (S's extractor returns a logged column, failure control on the
empty log; both cases of the generic bind data reached).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSV
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.TgtValJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRecvA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp Role WTerm Batch absLbl claimBatch Col OldCol FirstGeo srcCol eqW BlockSrc)
open ZK60.J.Blk (towerClaims towerC towerV)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (dotK)
open ZK60.Lib.SegmentRun.JTowerSound.TgtValJ (claimBatch_tg firstTarget_padV towerV_batch bal_value_J)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRecvA (cutAt_any_lbl)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (datLogG uLogG vxLogG uxLogG cxSR vxSR_folded_of_auth)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (oldColsR_at)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. The first rung at the installed tables, every extractor -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (cxr : Role → ColEx L) (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA nH dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

/-- **J's first rung at its installed tables, at the generic extractor** (`BatFinJ.jfI`'s twin): `jfJLG cxr` with the
closure lane's coefficient tables read through the extended layouts, at the claims of `jPk .. k`. -/
noncomputable abbrev jfIG : JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxJ (QB L) :=
  jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2

/-- The bind's claims at a statement are the padded tower tables (`FirstJ.jfJL_C`'s twin). -/
theorem jfJLG_C (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P : BlockParams)
    (Pl : List (QB L × Dig)) (x : SxJ) :
    ((jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows coef P xW2).datB Pl x).C
      = padC (towerC coef P x.2.2) wT := by
  show (datLogG cxr A absOf nA nH dA dH posT rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Pl x).C = _
  unfold datLogG
  split <;> rfl

/-- **Two parameter sets with the same balance claim give the same first rung.** -/
theorem jfJLG_lsc (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P P' : BlockParams)
    (h : P.logupSumClaim = P'.logupSumClaim) :
    jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows coef P xW2
      = jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows coef P' xW2 := by
  unfold jfJLG
  rw [BatSP.CfJ_lsc coef P P' h, BatSP.vfJ_lsc U P P' h]

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`hTt` at the installed tables, every extractor** (twin of `TgtValJ.hTt_J`). -/
theorem hTt_JG (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hnw : (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tgt : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tgt, ts))
    (hθ : ∀ q : Fin (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc) :
    ZK60.B6b.firstTarget ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A
      absOf nA nH dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U := by
  have hv : ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA
      dH posT rows xW2 rA rH Q hle k).datB Pl x).v
      = padV (towerV U (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT := by
    show (datLogG cxr A absOf nA nH dA dH posT rows (CfJ _ (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) wT)
      (vfJ U (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) wT) aRJ hRJ Pl x).v = _
    rw [← hx]
    unfold datLogG
    split <;> rfl
  rw [hv, firstTarget_padV hnw, claimBatch_tg U hU hcb,
    ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ.batchCl_length _ acc hsrc]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length := mem_range.mp hi
  rw [dite_eq_left_of_eq_true (eq_true hi'), hθ ⟨i, hi'⟩,
    towerV_batch U _ acc hsrc (bal_value_J tag ioIn ioOut checkOpening Rp k) ⟨i, hi'⟩]

end Inst

/-! ## 2. `hF` and `hUu` at S's extractor, outside the salted side event -/

section Links

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (Gf : FirstGeo) (hn : 0 < Gf.a.width) (hnQ : Gf.a.checks ≤ idxCnt Gf.a.checks Gf.a.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (Gf.a.width + Gf.a.pads) → K) (Pb : BlockParams)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- S's first rung at the block prover `A`, the chain reader, the code positions `Fin.val`, J's geometry and S's
extractor. -/
local notation "jCS" A => jfJLG U hbij (cxSR tags L h64) Gf.a hn hnQ mw e kr B wT W a₁ a₂ kk xOf A
  (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.h.lanes Gf.a.codeLog Gf.h.codeLog (fun j => (j : ℕ))
  (Gf.a.rows + Gf.h.rows) coef Pb xW2

include hU in
/-- **`hF` and `hUu` outside S's salted A/H extraction event** (twin of `ColAuthJ.hFU_auth`): on the log
`(A.runLog G).2 ++ R`, at a statement naming the prover's roots, at the leaf-rule column loop `oldColsR lrV2` at those
roots, every opened position's folded value and U value of the child's table are the opened columns' values. -/
theorem hFU_authS {α β : Type} (A : OC (QB L) Dig (α × Core)) (V : α × Core → OC (QB L) Dig β) (G : QB L → Dig)
    (hLa : 32 + 8 * Gf.a.lanes ≤ L) (hLh : 32 + 8 * Gf.h.lanes ≤ L)
    (hX : ¬ EvFirstAHS tags L h64 (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.h.lanes hLa hLh A
      (fun o => o.2.aRoot) (fun o => o.2.hRoot) V G)
    (hra : Gf.a.role = .a) (hrh : Gf.h.role = .h)
    (R : List (QB L × Dig)) (x : SxJ) (hxa : aRJ x = some (A.run G).2.aRoot) (hxh : hRJ x = some (A.run G).2.hRoot)
    (point : List Fp2) (hkp : point.length = kr) (hp : ∀ y ∈ point, y.Canon)
    (hrows : Gf.a.rows + Gf.h.rows ≤ 2 ^ kr)
    (posE : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldColsR lrV2 (liftH G) tags Gf (A.run G).2.aRoot (A.run G).2.hRoot point posE cols = some gens)
    (t : ℕ) (hgl : gens.length = t)
    (hqA : ∀ y ∈ List.zip posE cols, ∀ hc : y.2.a.words.length = Gf.a.lanes,
      ∀ v ∈ (encS tags L h64 .a Gf.a.lanes hLa).openQs G y.1 ⟨⟨y.2.a.words, hc⟩, y.2.a.salt, y.2.a.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ y ∈ List.zip posE cols, ∀ hc : y.2.h.words.length = Gf.h.lanes,
      ∀ v ∈ (encS tags L h64 .h Gf.h.lanes hLh).openQs G y.1 ⟨⟨y.2.h.words, hc⟩, y.2.h.salt, y.2.h.path⟩,
        v ∈ OC.queries G (A.bind V))
    (θ : Fin wT → K) :
    (∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jCS A).childG ((A.runLog G).2 ++ R) (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jCS A).datB ((A.runLog G).2 ++ R) x).V j = (gens.getD q gd0).2.1.toK U)
    ∧ (∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jCS A).uB ((A.runLog G).2 ++ R) x j = (gens.getD q gd0).2.2.toK U) := by
  have hV : ((jCS A).datB ((A.runLog G).2 ++ R) x).V
      = vxLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.h.lanes Gf.a.codeLog
          Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ)) kr (Gf.a.rows + Gf.h.rows) ((A.runLog G).2 ++ R)
          (A.run G).2.aRoot (A.run G).2.hRoot := by
    show (datLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.h.lanes Gf.a.codeLog
      Gf.h.codeLog (fun j => (j : ℕ)) (Gf.a.rows + Gf.h.rows) (CfJ coef Pb wT) (vfJ U Pb wT) aRJ hRJ
      ((A.runLog G).2 ++ R) x).V = _
    simp only [datLogG, hxa, hxh]
  have hUr : (jCS A).uB ((A.runLog G).2 ++ R) x
      = uxLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) U Gf.a.lanes Gf.h.lanes Gf.a.codeLog
          Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ)) (Gf.a.rows + Gf.h.rows) ((A.runLog G).2 ++ R)
          (A.run G).2.aRoot (A.run G).2.hRoot := by
    show uLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) U Gf.a.lanes Gf.h.lanes Gf.a.codeLog
      Gf.h.codeLog (fun j => (j : ℕ)) (Gf.a.rows + Gf.h.rows) aRJ hRJ ((A.runLog G).2 ++ R) x = _
    simp only [uLogG, hxa, hxh]
  set J := (jCS A) with hJ
  subst hkp
  have hXA : ¬ ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE.XEvR tags L h64 (absDigC (chainEncB key domain hs L hL))
      .a Gf.a.lanes hLa A (fun o => o.2.aRoot) V G := fun h => hX (Or.inl h)
  have hXH : ¬ ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE.XEvR tags L h64 (absDigC (chainEncB key domain hs L hL))
      .h Gf.h.lanes hLh A (fun o => o.2.hRoot) V G := fun h => hX (Or.inr h)
  have hcol : ∀ (q : Fin t) (j : Fin (2 ^ Gf.a.codeLog)), (j : ℕ) = posE.getD q 0 →
      (gens.getD q gd0).2.1.toK U = (ZK60.B6b.binLaterRung J.enc J.e point.length
          (ZK60.B6b.firstBatch (J.datB ((A.runLog G).2 ++ R) x).C θ) J.uw J.src
          J.upart).folded (fun n => (point.getD n Fp2.zero).toK U)
          (vxLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) Gf.a.lanes Gf.h.lanes Gf.a.codeLog
            Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ)) point.length (Gf.a.rows + Gf.h.rows)
            ((A.runLog G).2 ++ R) (A.run G).2.aRoot (A.run G).2.hRoot) j
        ∧ (gens.getD q gd0).2.2.toK U = uxLogG (cxSR tags L h64) A (absDigC (chainEncB key domain hs L hL)) U
          Gf.a.lanes Gf.h.lanes Gf.a.codeLog Gf.h.codeLog (fun j : Fin (2 ^ Gf.a.codeLog) => (j : ℕ))
          (Gf.a.rows + Gf.h.rows) ((A.runLog G).2 ++ R) (A.run G).2.aRoot (A.run G).2.hRoot j := by
    intro q j hj
    obtain ⟨y, hy, hy1, hauA, hauH, hsc⟩ :=
      oldColsR_at lrV2 (liftH G) tags Gf _ _ point posE cols gens hold q (by omega)
    rw [hy1, ← hj] at hauA hauH
    have hqA' := hqA y hy
    have hqH' := hqH y hy
    rw [hy1, ← hj] at hqA' hqH'
    exact vxSR_folded_of_auth tags L h64 U hU point J.enc J.e
      (ZK60.B6b.firstBatch (J.datB ((A.runLog G).2 ++ R) x).C θ) J.uw J.src J.upart hp
      (Gf.a.rows + Gf.h.rows) hrows (absDigC (chainEncB key domain hs L hL)) A (fun o => o.2.aRoot)
      (fun o => o.2.hRoot) V G Gf.a Gf.h hra hrh hLa hLh hXA hXH R (fun j => (j : ℕ)) j y.2.a y.2.h hauA hauH
      hqA' hqH' _ _ hsc
  refine ⟨fun q j hj => ?_, fun q j hj => ?_⟩
  · rw [hV]
    exact ((hcol q j hj).1).symm
  · rw [hUr]
    exact ((hcol q j hj).2).symm

end Links

/-! ## 3. The W2 message at S's W2 reader, and `hrecv` -/

section Recv

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} {μ : Type}
variable (cxr : Role → ColEx L) (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tags : Role → MTag) (h64 : 64 ≤ L) (absOf : QB L → Option Dig) (nA nH dA dH : ℕ)
  (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (Pb : BlockParams)
  (ro : Role) (dep kv rw2 nw : ℕ) (hr : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (wd : ℕ)

/-- The first rung at the generic extractor with the W2 message reader `xW2D .. (Vw2AS ..)` (S's salted table). -/
local notation "jRWS" A => jfJLG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows coef
  Pb (xW2D enc eW rowOf colOf wd (Vw2AS tags L h64 U ro dep kv rw2 nw hr))

/-- **The W2 message the first rung reads on the run's log is the decoded `Vw2AS` table** (twin of
`LaterRecvA.gYP_w2A`). -/
theorem gYP_w2AS {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig) :
    (jRWS A).gYP ((A.runLog G).2 ++ R) r.toList
      = fun n => decodeRows enc eW (Vw2AS tags L h64 U ro dep kv rw2 nw hr (A.runLog G).2 r)
          (rowOf (n / wd)) (colOf (n % wd)) := by
  show ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf?
    (xW2D enc eW rowOf colOf wd (Vw2AS tags L h64 U ro dep kv rw2 nw hr)) (proverLog A ((A.runLog G).2 ++ R))
      r.toList = _
  rw [proverLog_runLog]
  unfold ZK60.B6b.gYlog
  rw [digOf?_toList]
  show (fun n => decodeRows enc eW
      (Vw2AS tags L h64 U ro dep kv rw2 nw hr
        (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2) r)
      (rowOf (n / wd)) (colOf (n % wd))) = _
  have hc : Vw2AS tags L h64 U ro dep kv rw2 nw hr
      (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2) r
      = Vw2AS tags L h64 U ro dep kv rw2 nw hr (A.runLog G).2 r := by
    show ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.xLatS tags L h64 U ro dep kv rw2 nw hr
        (cutAt absAny r (cutAt (absLbl (ascii "b6b-bind-w2-before-old-positions")) r (A.runLog G).2)) r
      = ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ.xLatS tags L h64 U ro dep kv rw2 nw hr
        (cutAt absAny r (A.runLog G).2) r
    rw [cutAt_any_lbl]
  rw [hc]

/-- **`hrecv` from the W2 batch's `BatchGood` at `Vw2AS`** (twin of `LaterRecvA.hrecv_goodA`). -/
theorem hrecv_goodAS {γ : Type} (A : OC (QB L) Dig γ) (G : QB L → Dig) (R : List (QB L × Dig)) (r : Dig)
    (wg : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) (tg : Fp2) (b2 : Batch)
    (hwt : b2.weights = firstW s wg ts sc eps point) (htg : b2.target = tg) (hwd : b2.width = wd)
    (hl : b2.weights.length = b2.rows * b2.width)
    (hbg : BatchGood U enc eW rowOf colOf b2 (Vw2AS tags L h64 U ro dep kv rw2 nw hr (A.runLog G).2 r)) :
    dotK U (firstW s wg ts sc eps point) ((jRWS A).gYP ((A.runLog G).2 ++ R) r.toList) = tg.toK U := by
  rw [gYP_w2AS U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 absOf nA nH dA dH posT rows coef Pb ro dep kv
    rw2 nw hr enc eW rowOf colOf wd A G R r, ← hwt, ← htg, ← hwd]
  refine Eq.trans ?_ hbg.2
  rw [ZK60.Lib.SegmentRun.JTowerSound.LaterNext.batchClaim_dotK U b2 _ hl]

end Recv

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatRJ`'s (S's extractor returns a logged column, failure control
on the empty log; both cases of the generic bind data reached). No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatRJ.nonVacuitySpec.Fixture
  premises x := BatRJ.nonVacuitySpec.premises x
  honestAccepts x := BatRJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatRJ.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC
