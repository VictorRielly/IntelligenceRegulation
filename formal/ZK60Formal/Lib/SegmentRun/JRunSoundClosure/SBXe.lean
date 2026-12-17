/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `LaterRbrJ.ljCsF_rbr` (`ljCsF_rbrG`).

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXd
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXe

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd

open ZK60 ZK60.Sound ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterBase
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (w2X w2BIn w2Dat)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ

section Rbr

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **Round-by-round soundness of `LaterFamJ.ljCsF`** (`CBTw.winOK_lj`'s `hRl` premise): for every log `P`, every
member `c ∈ ljCsFG ... P` satisfies `RbrWide c.R.n c.R.w c.St c.ε`. -/
theorem ljCsF_rbrG {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
    (tsOf : SxF × (Qc → K) → List WTerm)
    (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
    (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
    (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
    (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
    (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
    (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
    (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
    (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
    (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
    (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)
    (hh2 : s2.codeLog ≤ 64) {d2 : ℕ}
    (henc2 : Function.Injective (ljEncB (K := K) s2 hn2))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2 hn2)) d2)
    (h22 : 2 * e2 < d2)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2 hn2)) e2 B2)
    (hh3 : s3.codeLog ≤ 64) {d3 : ℕ}
    (henc3 : Function.Injective (ljEncB (K := K) s3 hn3))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3 hn3)) d3)
    (h23 : 2 * e3 < d3)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3 hn3)) e3 B3)
    (hhB : sB.codeLog ≤ 64) {dB : ℕ}
    (hA : 1 ≤ A)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sB hnB)) eB A)
    (hencB : Function.Injective (ljEncB (K := K) sB hnB))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sB hnB)) dB)
    (h2B : 2 * eB < dB) (heBA : eB = eA)
    (P : List (QB L × Dig)) :
    ∀ c ∈ ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
      eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε :=
  ljSixCs_rbr U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2) nttLog
    (cutRdD Adv xVn dVn P) (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB (cutRdD Adv xDn dDn P) hqB
    (w2Dat U (oRd Adv xVr dVr P) (oRd Adv xur dur P)) (cutRdD Adv xun dun P) (oRd Adv xMn dMn P) A eA aB hasMsgB
    labB (fun hdr => Block.absAt hdr (aB - 1)) relB aP hmP labP LaterBaseRd.extB
    hh2 henc2 hd2 h22 hmca2 hh3 henc3 hd3 h23 hmca3 hhB hA hcaB hencB hdB h2B heBA

end Rbr

/-! ## Non-vacuity and negative control -/

section NonVac

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXe
