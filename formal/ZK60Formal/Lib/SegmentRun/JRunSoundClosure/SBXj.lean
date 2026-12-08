/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): `SBLj`'s log-read
schedule at a first-rung statement reader `xF` in place of `JFirst.childX`: **`ljCsFLG`**, `w2BIn_tsG`, `ljCsF_tsG`,
**`TsFrozenG`** (the claim terms frozen at every statement `xF` returns on a prefix of a step-family reading),
`ljFamJLG`, `ljStabJLG`, `ljSkLG`, `ljCsF_rbrLG`, **`winOK_ljLG`**.

No premise carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBLj`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXi
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXe
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXi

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

end Rung

section Recv

variable {F : Type} [Field F] {μ' Sx : Type} {k' : ℕ}

end Recv

section BaseSk

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {μ M Sx : Type} [Fintype μ]
  (p : ℕ) (eF : ZMod p × ZMod p ≃ F) (h t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gMt : M → F) (gR : M → μ → F)
  (H H' : Sx → BaseRung F (Fin (2 ^ h)) μ) (dat dat' : Sx → LBaseData F (Fin (2 ^ h))) (A e a : ℕ)
  (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf xOf' : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
  (rel : List (TItem × Dig) → Prop)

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

end Six

/-! ## 3. W2's incoming batch at two claim-terms functions -/

section Batch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)

/-- **W2's incoming batch at two claim-terms functions** agrees at the statement of a header `X` where the terms
agree at the first rung's statement `xF (X.take J0.a₂)` when it is `some`. -/
theorem w2BIn_tsG (tsOf tsOf' : SxF × (Qc → K) → List WTerm) (a2 : ℕ) (X : List (TItem × Dig))
    (h : ∀ xθ, xF (X.take J0.a₂) = some xθ → tsOf xθ = tsOf' xθ) :
    w2BIn U hbij J0 a₃F labF nttLog s nxt mw tsOf (w2XG (xF := xF) J0 a₃F labF a2 X)
      = w2BIn U hbij J0 a₃F labF nttLog s nxt mw tsOf' (w2XG (xF := xF) J0 a₃F labF a2 X) := by
  have hw : w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf (w2XG (xF := xF) J0 a₃F labF a2 X).1
      = w2Wts U hbij J0 a₃F labF nttLog s nxt mw tsOf' (w2XG (xF := xF) J0 a₃F labF a2 X).1 := by
    refine w2Wts_eq U hbij J0 a₃F labF nttLog s nxt mw tsOf tsOf' _ (fun xθ r hx => ?_)
    have hx' : ((fL J0 a₃F labF).readAll X).map (fun r => (xF (X.take J0.a₂), r)) = some (some xθ, r) := hx
    obtain ⟨r', -, hr⟩ := Option.map_eq_some_iff.mp hx'
    have hc : xF (X.take J0.a₂) = some xθ := (Prod.mk.inj hr).1
    exact h xθ hc
  unfold w2BIn w2B
  rw [hw]

end Batch

/-! ## 4. The schedule with log-read claim terms -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable {L : ℕ} (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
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
noncomputable def ljCsFLG (P : List (QB L × Dig)) : List (CSub Dig) :=
  ljCsFG (xF := xF) U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
    eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P

/-- **The schedule at the readers of one log `Q` under two logs' claim terms** agrees member-wise at a reading `Lr`
where the two claim-terms functions agree at every statement `xF` returns on a prefix of `Lr`. -/
theorem ljCsF_tsG (P P' Q : List (QB L × Dig)) (Lr : List (TItem × Dig))
    (hx : ∀ X xθ, X <+: Lr → xF X = some xθ → tsL P xθ = tsL P' xθ) :
    List.Forall₂ (LMemEq2 Wf Lr)
      (ljCsFG (xF := xF) U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn Q)
      (ljCsFG (xF := xF) U hbij J0 a₃F labF nttLog s mw (tsL P') s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn Q) := by
  unfold ljCsFG
  refine ljSix_b (fun X => X <+: Lr) (fun X n hX => (List.take_prefix n X).trans hX) _ _ (fun X hX => ?_) Lr
    (List.prefix_refl Lr)
  exact w2BIn_tsG (xF := xF) U hbij J0 a₃F labF nttLog s s2 mw (tsL P) (tsL P') a2 X
    (fun xθ hc => hx _ xθ ((List.take_prefix _ _).trans hX) hc)

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The claim terms are frozen on the step family**: when the chain (queries logged in `P`) has at least `a₁`
entries, at every statement `xF` returns on a prefix of a step-family reading the terms at any extension `P'` of `P`
are the terms at `P`. -/
def TsFrozenG (a₁ : ℕ) : Prop :=
  ∀ (c : ι) (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
    ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
    ∀ Lr : List (TItem × Dig), JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr → a₁ ≤ τ.length →
      ∀ X xθ, X <+: Lr → xF X = some xθ → tsL P' xθ = tsL P xθ

/-- **`hfam` AT THE LOG-READ SCHEDULE** (`LaterFamJ.ljFamJ`'s twin): the combined state of `ljCsFLG` is frozen on the
step family at the entry start `a2 − 1`, for every forest root `c`. Premises: the terms' freezing `hts`, the bind
window before the entry start `ha1`, and `ljFamJG`'s `ha2`, `hM0`. -/
theorem ljFamJLG (a₁ : ℕ) (hts : TsFrozenG (xF := xF) tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (c : ι)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) (a2 - 1)
      (fun P X => allSt Wf (handL Wf (ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3
        B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn
          dDn xMn dMn P)) X) := by
  intro H P P' τ qs hc hs hq hpre hans Lr hLr
  have h1 := ljFamJG (xF := xF) U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2
    b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R
    Ks off st hinj hst hW hW64 c ha2 hM0 H P P' τ qs hc hs hq hpre hans Lr hLr
  refine h1.trans (propext (lf_handL_congr2 Wf Lr ?_))
  exact ljCsF_tsG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
    eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P P' P' Lr
    (fun X xθ hX hx => (hts c H P P' τ qs hc hq hpre Lr hLr (by omega) X xθ hX hx).symm)

/-- **RunFS's `hstab` at the log-read schedule** (`LaterFamJ.ljStabJ`'s twin). -/
theorem ljStabJLG {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
    {w : W} (a₁ : ℕ) (hts : TsFrozenG (xF := xF) tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (ha2 : 2 ≤ a2)
    (hM0 : hasMsgB 0 = true)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      sk εmax sHd (a2 - 1) Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ljFamJLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
    b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st
      hinj hst hW hW64 a₁ hts ha1 (Wd.root w) ha2 hM0)

/-- **One skeleton for every log** (the skeleton reads no reader and no claim term). -/
theorem ljSkLG (P : List (QB L × Dig)) :
    (ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
        eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P).map CSub.sk
      = (ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
        hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map
          CSub.sk := by
  unfold ljCsFLG ljCsFG
  apply ljSix_skb
/-- **Round facts of the log-read schedule** (pointwise `LaterRbrJ.ljCsF_rbr` at `tsL P`). -/
theorem ljCsF_rbrLG (hh2 : s2.codeLog ≤ 64) {d2 : ℕ}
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
    ∀ c ∈ ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
      A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε :=
  ljCsF_rbrG (xF := xF) U hbij J0 a₃F labF nttLog s mw (tsL P) s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
    hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn hh2 henc2 hd2 h22
    hmca2 hh3 henc3 hd3 h23 hmca3 hhB hA hcaB hencB hdB h2B heBA P

/-- **THE LOG-READ LATER-RUNGS WINDOW IS `WinOK`** (`CBTw.winOK_lj`'s twin at `ljCsFLG`, skeleton the schedule's at
the empty log): `ljSkLG`, `LaterPlug.ljSix_and` / `ljSix_eps`, `ljFamJLG`. The members' round facts `hRl` are named
(source: `ljCsF_rbrLG`). -/
theorem winOK_ljLG {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
    (hRl : ∀ P, ∀ c ∈ ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
      b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (a₁ : ℕ)
    (hts : TsFrozenG (xF := xF) tsL Wf R Ks off st hinj hst hW hW64 a₁) (ha1 : a₁ ≤ a2 - 1) (ha2 : 2 ≤ a2)
    (hM0 : hasMsgB 0 = true) (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      ((ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
        A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  refine winOK_lK2 hinj hst hW hW64 (fun P => ljSkLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3
    e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun
      xDn dDn xMn dMn P) (fun P => ?_) hRl (fun P c hc => le_trans ?_ hcap)
    (ljFamJLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW
        hW64 a₁ hts ha1 (Wd.root w) ha2 hM0)
    hs0 hsh n hhb hw
  · unfold ljCsFLG ljCsFG
    apply ljSix_and <;> assumption
  · unfold ljCsFLG ljCsFG at hc
    revert c
    apply ljSix_eps

end Inst

/-! ## Non-vacuity -/

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.SBLj.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj
