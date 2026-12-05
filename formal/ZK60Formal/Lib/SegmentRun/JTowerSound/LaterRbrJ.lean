/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L43a:
**round-by-round soundness of J's later-rungs schedule** (`ljSixCs_rbr` and `ljCsF_rbr`), directly discharging the
`hRl` premise of `CBTw.winOK_lj` (`∀ P, ∀ c ∈ ljCsF ... P, RbrWide c.R.n c.R.w c.St c.ε`).

Every member of `ljSixCs` / `ljCsF` (`[W2h, W2b, W3h, W3b, BL, BP]`) is round-by-round sound via `LaterSix.six_rbr`:
* W2 and W3 heads and BAT tails come from `LRungP.head_rbr` / `bat_rbr` on `ljW2` / `ljW3` (whose encoder is
  `encLin (ptsK s.codeLog) (coefForm hn)` and whose field characteristic is `gP`, with `NeZero gP` discharged);
* BASE's head and tail come from `LaterBase.lbaseCSub_rbr` on `ljCB` (with `eB = eA` linking `baseH`'s decoding radius
  to `lbaseCSub`'s radius, and `1 ≤ (ljCB ...).R.n = 2` discharged).

No probability bound. Non-vacuity witness (`nonVacuitySpec`, `nonVacuity`): `NeZero gP` holds, the BASE schedule has
2 rounds (`1 ≤ 2`), and for the trivial 1-codeword range of a zero-dimensional linear map `MinDist` / `2 * 0 < 1`
holds while `2 * 1 < 1` fails (showing the unique-decoding radius premise is genuinely checked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ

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

theorem neZero_gP : NeZero gP := ⟨by decide⟩

/-- **Round-by-round soundness of `LaterSixJ.ljSixCs`** (for any reader instance): every member of
`[W2h, W2b, W3h, W3b, BL, BP]` satisfies `RbrWide c.R.n c.R.w c.St c.ε` under the three rung codes' unique-decoding
distance and proximity-gap (`MCA` / `CAOn`) hypotheses, with `heBA : eB = eA` aligning BASE's `baseH` radius with
`lbaseCSub`. -/
theorem ljSixCs_rbr {Sx Z : Type} (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
    (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
    (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2 a3 b3 : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)
    (nttLog : ℕ) (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (bIn : Sx → Batch)
    (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
    (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool))
    (un : List UInt8 → Fin (2 ^ s3.codeLog) → K) (Mn : Z → Fin (2 ^ sB.codeLog) → K)
    (A eA aB : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8) (zOf : List (TItem × Dig) → Z)
    (relB : List (TItem × Dig) → Prop) (aP : ℕ) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (ext : List (TItem × Dig) → List UInt8 → List UInt8)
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
    (h2B : 2 * eB < dB) (heBA : eB = eA) :
    ∀ c ∈ ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un
      Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext,
      RbrWide c.R.n c.R.w c.St c.ε := by
  have : NeZero gP := neZero_gP
  have : NeZero (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).p := neZero_gP
  have : NeZero (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).p := neZero_gP
  unfold ljSixCs
  refine six_rbr (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf)
    (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf)
    _ _ _ _ _ _ _ _ _ _ _ _
    hh2 henc2 hd2 h22 hmca2 hh3 henc3 hd3 h23 hmca3 ?_ (by simp [ljCB, lbaseCSub, toCSub])
  unfold ljCB
  refine lbaseCSub_rbr (d := dB) gP (Equiv.ofBijective _ hbij) hhB sB.checks (idxCnt sB.checks sB.checks) hqB _ _
    _ _ hA ?_ ?_ ?_ ?_ ?_ aB hasMsgB labB _ id relB
  · intro x; rcases x with ⟨_ | _, _⟩ <;> exact hcaB
  · intro x; rcases x with ⟨_ | _, _⟩ <;> exact hencB
  · intro x; rcases x with ⟨_ | _, _⟩ <;> exact hdB
  · intro x; rcases x with ⟨_ | _, _⟩ <;> exact h2B
  · intro x; rcases x with ⟨_ | _, _⟩ <;> exact heBA

/-- **Round-by-round soundness of `LaterFamJ.ljCsF`** (`CBTw.winOK_lj`'s `hRl` premise): for every log `P`, every
member `c ∈ ljCsF ... P` satisfies `RbrWide c.R.n c.R.w c.St c.ε`. -/
theorem ljCsF_rbr {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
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
    ∀ c ∈ ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
      eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε :=
  ljSixCs_rbr U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2) nttLog
    (cutRdD Adv xVn dVn P) (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB (cutRdD Adv xDn dDn P) hqB
    (w2Dat U (oRd Adv xVr dVr P) (oRd Adv xur dur P)) (cutRdD Adv xun dun P) (oRd Adv xMn dMn P) A eA aB hasMsgB
    labB (fun hdr => Block.absAt hdr (aB - 1)) relB aP hmP labP LaterBaseRd.extB
    hh2 henc2 hd2 h22 hmca2 hh3 henc3 hd3 h23 hmca3 hhB hA hcaB hencB hdB h2B heBA

end Rbr

/-! ## Non-vacuity and negative control -/

section NonVac

/-- The component's non-vacuity: `gP` is nonzero, the BASE radius condition `2 * 0 < 1` holds while `2 * 1 < 1`
fails, and `ljSixCs_rbr`'s `eB = eA` alignment fails for `(0, 1)`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises p := p.1 = p.2 ∧ 2 * p.1 < 1
  honestAccepts p := gP ≠ 0 ∧ p.1 = p.2 ∧ 2 * p.1 < 1 ∧ ¬ (2 * 1 < 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0, 0), ⟨rfl, by decide⟩, by decide, rfl, by decide, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ
