/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen3 (the coordinator's ruling): **the later-rungs schedule
with the first rung's claim terms read from the prover log** (piece 2 of the log-read W2 statement; generic in the
reader, shared by the census and the block towers).

The first rung's bind statement is the bind window's header itself (`J0.xOf₁` reads the header; at the census and the
blocks `xOf₁ := id`); the LOG is read by the claim-terms function `tsL P` (`tsOf` at the log `P`). `LaterFamJ.ljCsF`
reads `tsOf` only through W2's incoming batch `w2BIn` (a `ljSixCs` parameter), so every comparison stays inside ONE
first-rung record (two records that differ in one field meet in no definitional check).

* `nextT_eq`, `nextDat_eq`, `nextWt_eq`, `baseDat_eq`, `baseH_eq`, `nextX_fst` (generic congruences of a later rung's
  hand-off data in the claim weights);
* **`ljSix_b`**: the six members of `LaterSixJ.ljSixCs` pairwise `LMemEq2` at every reading of a family closed under
  `take`, for two incoming-batch functions that agree at the W2 statement of every reading of the family;
* `w2Wts_eq`, **`w2BIn_ts`** (W2's incoming batch at two claim-terms functions agrees at the statement of a header
  where they agree at the bind statements); **`ljCsF_ts`**;
* **`TsFrozen`** (the reader's premise: once the chain's first `a₁` entries are logged, the claim terms at the bind
  statement of every prefix of a step-family reading do not move when the log grows); **`tsFrozen_of_xR`** (from
  `SBLr.XRFrozen` when `xOf₁` is the identity and the terms are any function of the reader's value);
* `ljCsFL` (the schedule at the log `P`: `ljCsF` at `tsL P` with the cut readers at `P`); **`ljFamJL`** (`hfam` of
  `ljCsFL` at the entry start `a2 − 1`), **`ljStabJL`** (RunFS's `hstab`), **`ljCsF_rbrL`** (round facts),
  `ljSkL` (one skeleton for every log), **`winOK_ljL`** (`CBTw.winOK_lj`'s twin).

Named premises (none carrying a conclusion): `hts : TsFrozen .. a₁ tsL` (met by a cut reader at a header absorb before
`a₁`: `SBLr.xRFrozen_oRd`, `tsFrozen_of_xR`), `ha1 : a₁ ≤ a2 − 1`, and `ljFamJ`'s `ha2`, `hM0`. No probability bound;
no constant change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): two claim-terms functions that agree at every prefix of a header and
differ off it (the prefix test is a real check: a two-element extension is not a prefix, failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLr
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_lK2)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_stabF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (LMemEq2 lf_handL_congr2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterMem (lm_head lm_bat lm_baseHd lm_baseTl)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix (sixCs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (w2X w2BIn w2B w2Wts w2Dat fL fL_nextX SxW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF ljFamJ cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljSix_and ljSix_eps ljSix_sk ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (outB)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr (XRFrozen)
open ZK60.Circuit (GF gP)

/-! ## 1. A later rung's hand-off data in the claim weights -/

section Rung

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] (L : LRungP F μ ν M Sx)
  (gY : M → ν → F) (Wt Wt' : Sx → (Fin L.k → Bool) → μ → F)
  (dat dat' : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))

/-- The next target reads the claim weights and the data at the statement only. -/
theorem nextT_eq (x : Sx) (r : List (List UInt8 × List Dig)) (hW : Wt x = Wt' x) (hd : dat x = dat' x) :
    L.nextT gY Wt dat x r = L.nextT gY Wt' dat' x r := by
  unfold LRungP.nextT
  rw [lG_wt L Wt Wt' x hW, hd]

/-- **The next rung's data at a statement** reads the next target only. -/
theorem nextDat_eq {h' k' : ℕ} (Vn : M → (Fin k' → Bool) → Fin (2 ^ h') → F) (un : M → Fin (2 ^ h') → F)
    (o : Option (Sx × List (List UInt8 × List Dig)))
    (h : ∀ x r, o = some (x, r) → L.nextT gY Wt dat x r = L.nextT gY Wt' dat' x r) :
    L.nextDat gY Wt dat Vn un o = L.nextDat gY Wt' dat' Vn un o := by
  rcases o with _ | ⟨x, r⟩
  · rfl
  · show (⟨Vn (L.msgY r), un (L.msgY r), L.nextT gY Wt dat x r⟩ : RungData F (Fin (2 ^ h')) (Fin k' → Bool))
      = ⟨Vn (L.msgY r), un (L.msgY r), L.nextT gY Wt' dat' x r⟩
    rw [h x r rfl]

/-- **BASE's data at a statement** reads the next target only. -/
theorem baseDat_eq {ιB Z : Type} (Dn : M → ιB → F) (Mn : Z → ιB → F)
    (o : Option (Sx × List (List UInt8 × List Dig))) (z : Z)
    (h : ∀ x r, o = some (x, r) → L.nextT gY Wt dat x r = L.nextT gY Wt' dat' x r) :
    L.baseDat gY Wt dat Dn Mn (o, z) = L.baseDat gY Wt' dat' Dn Mn (o, z) := by
  rcases o with _ | ⟨x, r⟩
  · rfl
  · show (⟨Dn (L.msgY r), Mn z, L.nextT gY Wt dat x r⟩ : LBaseData F ιB) = ⟨Dn (L.msgY r), Mn z, L.nextT gY Wt' dat' x r⟩
    rw [h x r rfl]

/-- The head's and the BAT tail's skeletons read none of the rung's readers. -/
theorem head_sk2 (gY' : M → ν → F) : (L.head gY Wt dat).sk = (L.head gY' Wt' dat').sk := rfl

theorem bat_sk2 (gY' : M → ν → F) : (L.bat gY Wt dat).sk = (L.bat gY' Wt' dat').sk := rfl

/-- A statement `nextX` names carries the rung's statement at its head window. -/
theorem nextX_fst (X : List (TItem × Dig)) {x : Sx} {r : List (List UInt8 × List Dig)}
    (h : L.nextX X = some (x, r)) : x = L.xOf (X.take L.a) := by
  unfold LRungP.nextX at h
  obtain ⟨r', -, hr⟩ := Option.map_eq_some_iff.mp h
  exact (Prod.mk.inj hr).1.symm

end Rung

section Recv

variable {F : Type} [Field F] {μ' Sx : Type} {k' : ℕ}

/-- The next rung's claim weights at a statement. -/
theorem nextWt_eq (Wt Wt' : Sx × List (List UInt8 × List Dig) → (Fin k' → Bool) → μ' → F)
    (o : Option (Sx × List (List UInt8 × List Dig))) (h : ∀ xr, o = some xr → Wt xr = Wt' xr) :
    LRungP.nextWt Wt o = LRungP.nextWt Wt' o := by
  rcases o with _ | xr
  · rfl
  · exact h xr rfl

/-- BASE's statement at a statement. -/
theorem baseH_eq {ιB μB Z : Type} (encB : (μB → F) →ₗ[F] (ιB → F)) (eB : ℕ)
    (cB cB' : Sx × List (List UInt8 × List Dig) → (μB → F) →ₗ[F] F) (o : Option (Sx × List (List UInt8 × List Dig)))
    (z : Z) (h : ∀ xr, o = some xr → cB xr = cB' xr) :
    LRungP.baseH encB eB cB (o, z) = LRungP.baseH encB eB cB' (o, z) := by
  rcases o with _ | xr
  · rfl
  · show (⟨encB, eB, cB xr⟩ : BaseRung F ιB μB) = ⟨encB, eB, cB' xr⟩
    rw [h xr rfl]

end Recv

section BaseSk

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {μ M Sx : Type} [Fintype μ]
  (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F)
  (H H' : Sx → BaseRung F (Fin (2 ^ h)) μ) (dat dat' : Sx → LBaseData F (Fin (2 ^ h))) (A e a : ℕ)
  (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf xOf' : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
  (rel : List (TItem × Dig) → Prop)

/-- BASE's `λ` window's skeleton reads neither its statement nor its data. -/
theorem lbase_hsk :
    (headSub (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel) 1).sk
      = (headSub (lbaseCSub p eF h t m2 hnQ gMt gR H' dat' A e a hasMsg lab xOf' dec rel) 1).sk := rfl

/-- BASE's positions window's skeleton reads neither its statement nor its data. -/
theorem lbase_tsk (W : UInt64 → ℕ) (aP : ℕ) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (ext : List (TItem × Dig) → List UInt8 → List UInt8) :
    (tailSubE W (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel) 1 aP hmP labP ext).sk
      = (tailSubE W (lbaseCSub p eF h t m2 hnQ gMt gR H' dat' A e a hasMsg lab xOf' dec rel) 1 aP hmP labP ext).sk :=
  rfl

end BaseSk

/-! ## 2. J's six members under a change of W2's incoming batch -/

section Six

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {U : K}
  {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)}
variable {Sx : Type} {s2 s3 sB : Shp} {hn2 : 0 < s2.width} {hn3 : 0 < s3.width} {hnB : 0 < sB.width}
  {hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4} {hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4}
  {e2 e3 B2 B3 : ℕ} {W : UInt64 → ℕ} {a2 b2 a3 b3 : ℕ} {kk : Option Dig} {xOf : List (TItem × Dig) → Sx}
  {nttLog : ℕ} {Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K} {eB : ℕ}
  {Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K}
  {Z : Type} {hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4}
  {dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)} {un : List UInt8 → Fin (2 ^ s3.codeLog) → K}
  {Mn : Z → Fin (2 ^ sB.codeLog) → K} {A eA aB : ℕ} {hasMsgB : ℕ → Bool} {labB : ℕ → List UInt8}
  {zOf : List (TItem × Dig) → Z} {relB : List (TItem × Dig) → Prop} {aP : ℕ}
  {hmP : ℕ → Bool} {labP : ℕ → List UInt8} {ext : List (TItem × Dig) → List UInt8 → List UInt8}

/-- W2's statement reader and window (one-sided, `rfl`). -/
theorem ljW2_xOf (xOf : List (TItem × Dig) → Sx) : (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).xOf = xOf := rfl

theorem ljW2_a (xOf : List (TItem × Dig) → Sx) : (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).a = a2 := rfl

/-- W3's statement reader and window (one-sided, `rfl`). -/
theorem ljW3_xOf (xOf : List (TItem × Dig) → Sx) :
    (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).xOf
      = (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX := rfl

theorem ljW3_a (xOf : List (TItem × Dig) → Sx) :
    (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).a = a3 := rfl

/-- **THE SIX MEMBERS UNDER A CHANGE OF W2'S INCOMING BATCH**: at every reading of a family closed under `take`, two
incoming-batch functions that agree at the W2 statement of every reading of the family give pairwise `LMemEq2`
members (every reader the same). -/
theorem ljSix_b (Fam : List (TItem × Dig) → Prop) (hFt : ∀ X n, Fam X → Fam (X.take n)) (bIn bIn' : Sx → Batch)
    (hb : ∀ X, Fam X → bIn (xOf X) = bIn' (xOf X)) (Lr : List (TItem × Dig)) (hLr : Fam Lr) :
    List.Forall₂ (LMemEq2 W Lr)
      (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A
        eA aB hasMsgB labB zOf relB aP hmP labP ext)
      (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn' eB Dn hqB dat un Mn
        A eA aB hasMsgB labB zOf relB aP hmP labP ext) := by
  have hT1 : ∀ n, Fam (Lr.take n) := fun n => hFt Lr n hLr
  have hT2 : ∀ n n', Fam ((Lr.take n).take n') := fun n n' => hFt _ n' (hT1 n)
  have hT3 : ∀ n n' n'', Fam (((Lr.take n).take n').take n'') := fun n n' n'' => hFt _ n'' (hT2 n n')
  -- W2's claim weights and binary rung at the statement of a family reading
  have hG2 : ∀ X, Fam X →
      (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).lG (ljWt2 U s2 hn2 bIn) (xOf X)
        = (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).lG (ljWt2 U s2 hn2 bIn') (xOf X) := by
    intro X hX
    refine lG_wt _ _ _ _ ?_
    unfold ljWt2
    rw [hb X hX]
  -- W3's data (W2's next data) at W2's next statement
  have hND : ∀ X, Fam X →
      (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
          (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat Vn un
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X)
        = (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
          (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn') dat Vn un
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X) := by
    intro X hX
    refine nextDat_eq _ _ _ _ _ _ _ _ _ (fun x r hxr => ?_)
    have hx := nextX_fst _ X hxr
    subst hx
    refine nextT_eq _ _ _ _ _ _ _ r ?_ rfl
    unfold ljWt2
    rw [ljW2_xOf, ljW2_a, hb _ (hFt X _ hX)]
  -- W3's claim weights at W2's next statement
  have hW3 : ∀ X, Fam X →
      LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn)
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X)
        = LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn')
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X) := by
    intro X hX
    refine nextWt_eq _ _ _ (fun xr hxr => ?_)
    obtain ⟨x, r⟩ := xr
    have hx := nextX_fst _ X hxr
    subst hx
    unfold ljWt3
    dsimp only
    rw [ljW2_xOf, ljW2_a, hb _ (hFt X _ hX)]
  have hG3 : ∀ X, Fam X →
      (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).lG
          (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn))
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X)
        = (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).lG
          (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn'))
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X) :=
    fun X hX => lG_wt _ _ _ _ (hW3 X hX)
  -- BASE's claim and data at W3's next statement
  have hBI : ∀ X, Fam X →
      ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X)
        = ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn'
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X) := by
    intro X hX
    rcases ho : (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X with _ | ⟨x, r⟩
    · rfl
    · have hx := nextX_fst _ X ho
      subst hx
      show outB U hbij _ _ nttLog s2 s3 (bIn _) r = outB U hbij _ _ nttLog s2 s3 (bIn' _) r
      rw [ljW2_xOf, ljW2_a, hb _ (hFt X _ hX)]
  have hBD : ∀ X, Fam X → ∀ z : Z,
      (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).baseDat (ljGY3 sB hnB eB Dn)
          (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn))
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
            (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat Vn un)
          Dn Mn ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX X, z)
        = (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).baseDat (ljGY3 sB hnB eB Dn)
          (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn'))
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
            (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn') dat Vn un)
          Dn Mn ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX X, z) := by
    intro X hX z
    refine baseDat_eq _ _ _ _ _ _ _ _ _ z (fun x r hxr => ?_)
    have hx := nextX_fst _ X hxr
    subst hx
    exact nextT_eq _ _ _ _ _ _ _ r (hW3 _ (hFt X _ hX)) (hND _ (hFt X _ hX))
  have hBH : ∀ X, Fam X → ∀ z : Z,
      LRungP.baseH (ljEncB sB hnB) eB
          (ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn)
          ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX X, z)
        = LRungP.baseH (ljEncB sB hnB) eB
          (ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn' eB Dn)
          ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX X, z) := by
    intro X hX z
    refine baseH_eq _ _ _ _ _ z (fun xr hxr => ?_)
    obtain ⟨o, r⟩ := xr
    have hx := nextX_fst _ X hxr
    subst hx
    unfold ljClaimB
    dsimp only
    rw [ljW3_xOf, ljW3_a, hBI _ (hFt X _ hX)]
  unfold ljSixCs ljCB sixCs
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  · -- W2h
    exact lm_head W Lr (hG2 _ (hT1 _)) rfl (fun _ _ _ _ _ _ _ => rfl)
  · -- W2b
    exact lm_bat W Lr (hG2 _ (hT2 _ _)) rfl (fun _ _ _ _ _ _ _ _ => rfl)
  · -- W3h
    exact lm_head W Lr (hG3 _ (hT1 _)) (hND _ (hT1 _)) (fun _ _ _ _ _ _ _ => rfl)
  · -- W3b
    exact lm_bat W Lr (hG3 _ (hT2 _ _)) (hND _ (hT2 _ _)) (fun _ _ _ _ _ _ _ _ => rfl)
  · -- BL
    have hd := hBD _ (hT1 aB) (zOf (Lr.take aB))
    exact lm_baseHd W Lr (hBH _ (hT1 aB) _) (congrArg (fun d => d.d₀) hd) (congrArg (fun d => d.T) hd)
      (fun _ _ _ _ _ => congrArg (fun d => d.m) hd)
  · -- BP
    have hd := hBD _ (hT2 aP aB) (zOf ((Lr.take aP).take aB))
    exact lm_baseTl W W aP hmP labP ext Lr (hBH _ (hT2 aP aB) _) (congrArg (fun d => d.d₀) hd)
      (congrArg (fun d => d.T) hd) (fun _ _ _ _ _ => congrArg (fun d => d.m) hd)

/-- **The skeleton reads neither W2's incoming batch nor the log readers.** -/
theorem ljSix_skb (bIn bIn' : Sx → Batch) (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn Dn' : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat dat' : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool))
    (un un' : List UInt8 → Fin (2 ^ s3.codeLog) → K) (Mn Mn' : Z → Fin (2 ^ sB.codeLog) → K) :
    (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A
        eA aB hasMsgB labB zOf relB aP hmP labP ext).map CSub.sk
      = (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn' eB Dn' hqB dat'
        un' Mn' A eA aB hasMsgB labB zOf relB aP hmP labP ext).map CSub.sk := by
  unfold ljSixCs ljCB sixCs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨by apply head_sk2, by apply bat_sk2, by apply head_sk2, by apply bat_sk2, by apply lbase_hsk,
    by apply lbase_tsk⟩

end Six

/-! ## 3. W2's incoming batch at two claim-terms functions -/

section Batch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)

/-- W2's weights at two claim-terms functions agree where the terms agree. -/
theorem w2Wts_eq (tsOf tsOf' : SxF × (Qc → K) → List WTerm)
    (o : Option (Option (SxF × (Qc → K)) × List (List UInt8 × List Dig)))
    (h : ∀ xθ r, o = some (some xθ, r) → tsOf xθ = tsOf' xθ) :
    w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf o = w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf' o := by
  rcases o with _ | ⟨_ | xθ, r⟩
  · rfl
  · rfl
  · simp only [w2Wts]
    rw [h xθ r rfl]

/-- **W2's incoming batch at two claim-terms functions** agrees at the statement of a header `X` where the terms
agree at the bind statement of `X`'s first-rung prefix (`J0.xOf₁ ((X.take J0.a₂).take J0.a₁)`) for every draw. -/
theorem w2BIn_ts (tsOf tsOf' : SxF × (Qc → K) → List WTerm) (a2 : ℕ) (X : List (TItem × Dig))
    (h : ∀ θ, tsOf (J0.xOf₁ ((X.take J0.a₂).take J0.a₁), θ) = tsOf' (J0.xOf₁ ((X.take J0.a₂).take J0.a₁), θ)) :
    w2BIn U hbij J0 a₃F labF nttLog s nxt mw tsOf (w2X J0 a₃F labF a2 X)
      = w2BIn U hbij J0 a₃F labF nttLog s nxt mw tsOf' (w2X J0 a₃F labF a2 X) := by
  have hw : w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf (w2X J0 a₃F labF a2 X).1
      = w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf' (w2X J0 a₃F labF a2 X).1 := by
    refine w2Wts_eq U hbij J0 a₃F labF nttLog s nxt mw tsOf tsOf' _ (fun xθ r hx => ?_)
    have hx' : (fL J0 a₃F labF).nextX X = some (some xθ, r) := hx
    rw [fL_nextX] at hx'
    obtain ⟨r', -, hr⟩ := Option.map_eq_some_iff.mp hx'
    have hc : J0.childX (X.take J0.a₂) = some xθ := (Prod.mk.inj hr).1
    unfold JFirst.childX at hc
    obtain ⟨θ, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact h θ
  unfold w2BIn w2B
  rw [hw]

end Batch

/-! ## 4. The schedule with log-read claim terms -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable {L : ℕ} (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsL : List (QB L × Dig) → SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

/-- **J's later-rungs schedule with log-read claim terms**: `ljCsF` at the claim terms `tsL P` with the cut readers
at the same log `P`. -/
noncomputable def ljCsFL (P : List (QB L × Dig)) : List (CSub Dig) :=
  ljCsF U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
    eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P

/-- **The schedule at the readers of one log `Q` under two logs' claim terms** agrees member-wise at a reading `Lr`
where the two claim-terms functions agree at the bind statement of every prefix of `Lr`. -/
theorem ljCsF_ts (P P' Q : List (QB L × Dig)) (Lr : List (TItem × Dig))
    (hx : ∀ n θ, tsL P (J0.xOf₁ (Lr.take n), θ) = tsL P' (J0.xOf₁ (Lr.take n), θ)) :
    List.Forall₂ (LMemEq2 Wf Lr)
      (ljCsF U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn Q)
      (ljCsF U hbij J0 a₃F labF nttLog s mw (tsL P') s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn Q) := by
  unfold ljCsF
  refine ljSix_b (fun X => X <+: Lr) (fun X n hX => (List.take_prefix n X).trans hX) _ _ (fun X hX => ?_) Lr
    (List.prefix_refl Lr)
  refine w2BIn_ts U hbij J0 a₃F labF nttLog s s2 mw (tsL P) (tsL P') a2 X (fun θ => ?_)
  have hp : (X.take J0.a₂).take J0.a₁ <+: Lr := (List.take_prefix _ _).trans ((List.take_prefix _ _).trans hX)
  rw [List.prefix_iff_eq_take.mp hp]
  exact hx _ θ

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The claim terms are frozen on the step family**: when the chain (queries logged in `P`) has at least `a₁`
entries, at the bind statement of every prefix of a step-family reading the terms at any extension `P'` of `P` are the
terms at `P`. -/
def TsFrozen (a₁ : ℕ) : Prop :=
  ∀ (c : ι) (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
    ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
    ∀ Lr : List (TItem × Dig), JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr → a₁ ≤ τ.length →
      ∀ n θ, tsL P' (J0.xOf₁ (Lr.take n), θ) = tsL P (J0.xOf₁ (Lr.take n), θ)

/-- **`hfam` AT THE LOG-READ SCHEDULE** (`LaterFamJ.ljFamJ`'s twin): the combined state of `ljCsFL` is frozen on the
step family at the entry start `a2 − 1`, for every forest root `c`. Premises: the terms' freezing `hts`, the bind
window before the entry start `ha1`, and `ljFamJ`'s `ha2`, `hM0`. -/
theorem ljFamJL (a₁ : ℕ) (hts : TsFrozen J0 tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (c : ι)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) (a2 - 1)
      (fun P X => allSt Wf (handL Wf (ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3
        B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn
          dDn xMn dMn P)) X) := by
  intro H P P' τ qs hc hs hq hpre hans Lr hLr
  have h1 := ljFamJ U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2
    b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R
    Ks off st hinj hst hW hW64 c ha2 hM0 H P P' τ qs hc hs hq hpre hans Lr hLr
  refine h1.trans (propext (lf_handL_congr2 Wf Lr ?_))
  exact ljCsF_ts U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
    eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P P' P' Lr
    (fun n θ => (hts c H P P' τ qs hc hq hpre Lr hLr (by omega) n θ).symm)

/-- **RunFS's `hstab` at the log-read schedule** (`LaterFamJ.ljStabJ`'s twin). -/
theorem ljStabJL {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
    {w : W} (a₁ : ℕ) (hts : TsFrozen J0 tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (ha2 : 2 ≤ a2)
    (hM0 : hasMsgB 0 = true)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      sk εmax sHd (a2 - 1) Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ljFamJL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
    b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st
      hinj hst hW hW64 a₁ hts ha1 (Wd.root w) ha2 hM0)

/-- **One skeleton for every log** (the skeleton reads no reader and no claim term). -/
theorem ljSkL (P : List (QB L × Dig)) :
    (ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
        eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P).map CSub.sk
      = (ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
        hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map
          CSub.sk := by
  unfold ljCsFL ljCsF
  apply ljSix_skb
/-- **Round facts of the log-read schedule** (pointwise `LaterRbrJ.ljCsF_rbr` at `tsL P`). -/
theorem ljCsF_rbrL (hh2 : s2.codeLog ≤ 64) {d2 : ℕ}
    (henc2 : Function.Injective (ljEncB (K := K) s2 hn2))
    (hd2 : Code.MinDist (LinearMap.range (ljEncB (K := K) s2 hn2)) d2) (h22 : 2 * e2 < d2)
    (hmca2 : Code.MCA (LinearMap.range (ljEncB (K := K) s2 hn2)) e2 B2)
    (hh3 : s3.codeLog ≤ 64) {d3 : ℕ}
    (henc3 : Function.Injective (ljEncB (K := K) s3 hn3))
    (hd3 : Code.MinDist (LinearMap.range (ljEncB (K := K) s3 hn3)) d3) (h23 : 2 * e3 < d3)
    (hmca3 : Code.MCA (LinearMap.range (ljEncB (K := K) s3 hn3)) e3 B3)
    (hhB : sB.codeLog ≤ 64) {dB : ℕ} (hA : 1 ≤ A)
    (hcaB : Code.CAOn Unit (LinearMap.range (ljEncB (K := K) sB hnB)) eB A)
    (hencB : Function.Injective (ljEncB (K := K) sB hnB))
    (hdB : Code.MinDist (LinearMap.range (ljEncB (K := K) sB hnB)) dB) (h2B : 2 * eB < dB) (heBA : eB = eA)
    (P : List (QB L × Dig)) :
    ∀ c ∈ ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
      A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε :=
  ljCsF_rbr U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
    hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn hh2 henc2 hd2 h22
    hmca2 hh3 henc3 hd3 h23 hmca3 hhB hA hcaB hencB hdB h2B heBA P

/-- **THE LOG-READ LATER-RUNGS WINDOW IS `WinOK`** (`CBTw.winOK_lj`'s twin at `ljCsFL`, skeleton the schedule's at
the empty log): `ljSkL`, `LaterPlug.ljSix_and` / `ljSix_eps`, `ljFamJL`. The members' round facts `hRl` are named
(source: `ljCsF_rbrL`). -/
theorem winOK_ljL {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
    (hRl : ∀ P, ∀ c ∈ ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
      b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (a₁ : ℕ)
    (hts : TsFrozen J0 tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (ha2 : 2 ≤ a2)
    (hM0 : hasMsgB 0 = true) (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      ((ljCsFL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
        A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  refine winOK_lK2 hinj hst hW hW64 (fun P => ljSkL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3
    e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun
      xDn dDn xMn dMn P) (fun P => ?_) hRl (fun P c hc => le_trans ?_ hcap)
    (ljFamJL U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW
        hW64 a₁ hts ha1 (Wd.root w) ha2 hM0)
    hs0 hsh n hhb hw
  · unfold ljCsFL ljCsF
    apply ljSix_and <;> assumption
  · unfold ljCsFL ljCsF at hc
    revert c
    apply ljSix_eps

/-- **The terms' freezing from the reader's** (`SBLr.XRFrozen`): when the bind statement is the header itself and
the claim terms are any function `f` of the reader's value and the draws, `TsFrozen` holds. -/
theorem tsFrozen_of_xR {β : Type} (J1 : JFirst K μ ν Qc M₁ M₂ (List (TItem × Dig)) Q) (hid : ∀ h, J1.xOf₁ h = h)
    (xR : List (QB L × Dig) → List (TItem × Dig) → β) (f : β × (Qc → K) → List WTerm) (a₁ : ℕ)
    (hxR : XRFrozen R Ks off st hinj hst Wf hW hW64 a₁ xR) :
    TsFrozen J1 (fun P xθ => f (xR P xθ.1, xθ.2)) Wf R Ks off st hinj hst hW hW64 a₁ := by
  intro c H P P' τ qs hc hq hpre Lr hLr hlen n θ
  show f (xR P' (J1.xOf₁ (Lr.take n)), θ) = f (xR P (J1.xOf₁ (Lr.take n)), θ)
  rw [hid, hxR c H P P' τ qs hc hq hpre Lr hLr hlen n]

end Inst

/-! ## Non-vacuity -/

/-- **The prefix family is a real restriction**: every cut of the fixture header is a prefix of it (`ljSix_b`'s family
at `ljCsF_ts`), while its doubled header is not (failure control: two claim-terms functions may differ there). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n ≤ 2
  honestAccepts n := SBLr.sblHdr.take n <+: SBLr.sblHdr ∧ ¬ (SBLr.sblHdr ++ SBLr.sblHdr) <+: SBLr.sblHdr

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), (by decide : (1 : ℕ) ≤ 2), List.take_prefix _ _, fun h => by
    have h2 := h.length_le
    rw [List.length_append] at h2
    exact absurd h2 (by decide)⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj
