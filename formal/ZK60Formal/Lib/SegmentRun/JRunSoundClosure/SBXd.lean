/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `LaterFamJ.ljCsF` / `ljFamJ` / `ljStabJ`: **`ljCsFG`** (J's later schedule with W2's statement `w2XG xF`), `ljFamJG`, `ljStabJG`.

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXc
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_stabF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd (lf_fam_msg lf_fam_take)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged lf_fam2 lf_fam_rd_lt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (w2X w2BIn w2Dat SxW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterMem (ljSix_mem)
open ZK60.Circuit (GF gP)

/-! ## 1. The label-free cut reader -/

section Cut

variable {L : ℕ} {γ β : Type} (A : OC (QB L) Dig γ)

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

end Cut

/-! ## 2. `hfam` and `hstab` at J's later-rungs window -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

/-- **J's later-rungs schedule at the log `P`**: `LaterSixJ.ljSixCs` at J's reader instance (`ljSix_pos`'s: W2's
statement `w2X`, incoming batch `w2BIn`, data `w2Dat`, BASE's message extension `extB`) with the cut readers: `Vn`,
`un`, `Dn` at the messages, W2's `Vr`, `ur` at the W2 root, `Mn` at BASE's mask root (`zOf hdr := absAt hdr (aB − 1)`).
-/
noncomputable def ljCsFG (P : List (QB L × Dig)) : List (CSub Dig) :=
  ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2) nttLog
    (cutRdD Adv xVn dVn P) (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB (cutRdD Adv xDn dDn P) hqB
    (w2Dat U (oRd Adv xVr dVr P) (oRd Adv xur dur P)) (cutRdD Adv xun dun P) (oRd Adv xMn dMn P) A eA aB hasMsgB
    labB (fun hdr => Block.absAt hdr (aB - 1)) relB aP hmP labP LaterBaseRd.extB

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **`hfam` AT J'S LATER-RUNGS WINDOW**: the combined state of J's schedule with the cut readers is frozen on the
step family at the entry start `a2 − 1` (ruling (a')), for every forest root `c`. Premises: `ha2` (W2's window past
its two header absorbs), `hM0` (BASE's round 0 has a message). -/
theorem ljFamJG (c : ι) (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) (a2 - 1)
      (fun P X => allSt Wf (handL Wf (ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3
        Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn
          dMn P)) X) := by
  refine lf_fam2 Wf _ _ _ (a2 - 1) _ (fun H P P' τ qs hc hs hq hpre _ Lr hLr => ?_)
  have hp2 : a2 - 2 < τ.length := by omega
  refine ljSix_mem (JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ) (fun X n hX => jfam_take _ _ τ X n hX)
    _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ hM0 Lr hLr
  · -- W2's data at the W2 root
    intro X hX
    have h1 := oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xVr dVr H c hc P P' hq hpre X hX (a2 - 2) hp2
    have h2 := oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xur dur H c hc P P' hq hpre X hX (a2 - 2) hp2
    simp only [w2Dat, w2XG, h1, h2]
  · -- `Vn`, `un` at W2's round-`k + 1` message
    intro X ptr pm ds m ds' hX hcr hm
    exact ⟨(cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xVn dVn H c hc P P' hq hpre X hX _ Wf a2 hcr
        (s2.rowVars + 1) m ds' hm rfl).symm,
      (cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xun dun H c hc P P' hq hpre X hX _ Wf a2 hcr
        (s2.rowVars + 1) m ds' hm rfl).symm⟩
  · -- `Dn` at W3's round-`k + 1` message
    intro X ptr pm ds m ds' hX hcr hm
    exact (cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xDn dDn H c hc P P' hq hpre X hX _ Wf a3 hcr
      (s3.rowVars + 1) m ds' hm rfl).symm
  · -- `Mn` at BASE's mask root, once BASE has read its round-0 message
    intro X ptr pm ds m ds' Rr hX hcr hm h0 X' hX'
    have hlt := lf_fam_rd_lt R Ks off Wf hW hW64 X hX Rr Wf aB hcr 0 m ds' hm h0
    exact (oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xMn dMn H c hc P P' hq hpre X' hX' (aB - 1) (by omega)).symm

/-- **RunFS's `hstab` at J's later-rungs window**: at a two-start window (`IsLWinK2`) whose schedule is `ljCsF` and
whose entry start is `a2 − 1`, the window's state is frozen (`LaterKWin2.lK2_stabF` with `ljFamJG`). -/
theorem ljStabJG {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
    {w : W} (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
        hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      sk εmax sHd (a2 - 1) Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ljFamJG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
    hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW
      hW64 (Wd.root w) ha2 hM0)

end Inst

/-! ## 3. Fixtures -/

section NonVac

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd
