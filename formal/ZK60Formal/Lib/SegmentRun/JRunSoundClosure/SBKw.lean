/-
Profile J v2 (D109), lane J7b, the block side of the later-window work at the SUV seal, item 2 (`hTl`): **block `k`'s
`.later` window `BatGTL.wLS` is `WinOK` at `capB .later · uJ` with heads bound `SolLatHeadsS.itemCap`**, for every
log-read later-rungs schedule `SBXj.ljCsFLG` at the block tower's later shapes (`JBlockInst.laterV2`: W2, W3, BASE at
their unique-decoding radii `ljRad`, `B = A = N`), at S's step rule (the PIN `kr = 7`, `m2 = 69`, `wB = 551`,
`lat = rsLat laterV2`), whose claim terms are frozen (`SBXj.TsFrozenG`, at the labelled reader by
`SBLb.tsFrozenG_oRdL`).

* **`WfL`**: S's step rule at the PIN;
* **`csB`**: the block schedule (`ljCsFLG` at `laterV2`'s shapes and radii, `WfL`, entry `a2 = 1203`), generic in the
  first-rung reader, the claim terms, the offsets, BASE's labels and the cut readers;
* **`hTl_G`**: for any state `csL` and skeleton `skL` with `csL k = csB ..` and `skL k = (csB .. []).map CSub.sk`, the
  window `wLS csL skL k` is `WinOK (fSF ..) (stpSF ..) _ (capB .later · uJ) itemCap ()`: `SBXj.winOK_ljLG` with the
  round facts `SBXj.ljCsF_rbrLG` at the block codes `TwOkJ.ljCodeV`, the cap `WdTwJ.ljCapL_blk_le`, the head shape
  `SolLatHeadsS.laterHeads_shape`, the heads bound `HpfxTJ.rungHdG_bnd`, the tower root `ForestJT.stT_tower`.

Premises (public facts of the schedule, none carrying a conclusion): the offsets' order `1203 ≤ b2a ≤ a3 ≤ b3a ≤ aB ≤
aP`, BASE's first round a message (`hasMsgB 0`), the terms' freezing `hts` at a header length `a₁ ≤ 1202`, `|K| = p²`.

No probability bound; the cap is `ConstJ.capB .later`, the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the entry position and head count meet the window premises (`2 ≤ a2`,
`0 < sHd`, `9 ≤ a2 - 1`); failure control: the entry `a2 = 1` would fail `2 ≤ a2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGTL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOkS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwOkJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBKw

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst towerDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWDry3 (hW_S hW64_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (capB uJ budB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad col_u uJ_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJT (small_u fp2Bias_eq)
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is w2V w3V bV ljCapL_blk_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ (hn2V hn3V hnBV hq2V hq3V hqBV hh2V hh3V hhBV ljCodeV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (ljCsFLG TsFrozenG winOK_ljLG ljCsF_rbrLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (hs_of_domS hL_of_domS)
open scoped ENNReal

/-- **S's step rule at the PIN** (`kr = 7`, `m2 = 69`, `wB = 551`, `lat = rsLat laterV2`). -/
noncomputable abbrev WfL {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) : UInt64 → ℕ :=
  WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)

/-! ## 1. The members' errors at the block codes -/

section Err

variable (K : Type) [Fintype K]

/-- W2's rung error at the block code (`ljCapL`'s first component). -/
noncomputable abbrev r2E : ℝ≥0∞ :=
  rungErr K (Fin (2 ^ w2V.codeLog)) (2 ^ w2V.codeLog) 2 (ljRad w2V) w2V.checks (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
    (fp2Bias gP ^ (2 * (1 + 2 * w2V.checks)))

/-- W3's rung error at the block code. -/
noncomputable abbrev r3E : ℝ≥0∞ :=
  rungErr K (Fin (2 ^ w3V.codeLog)) (2 ^ w3V.codeLog) 2 (ljRad w3V) w3V.checks (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
    (fp2Bias gP ^ (2 * (1 + 2 * w3V.checks)))

/-- BASE's error at the block code. -/
noncomputable abbrev bE : ℝ≥0∞ := lbaseErr K (Fin (2 ^ bV.codeLog)) (2 ^ bV.codeLog) (ljRad bV) bV.checks (fp2Bias gP ^ 2) 1

/-- A fold line `N/p²` times the bias squared, in units of any cap `c` that dominates it. -/
theorem foldV_c {F : Type} [Fintype F] (hF : Fintype.card F = gP ^ 2) {N c : ℕ}
    (h : max N 2 * (2 ^ 128 + gP) ^ 2 * 2 ^ 128 ≤ c * (gP ^ 2 * (2 ^ 128) ^ 2)) :
    ((max N 2 : ℕ) : ℝ≥0∞) / Fintype.card F * fp2Bias gP ^ 2 ≤ ((c : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 128 := by
  rw [fp2Bias_eq, natCast_div_pow, hF, natCast_div_mul_div, inv_two_pow_eq, Nat.cast_one, mul_one_div]
  exact natCast_div_le_div (by norm_num [gP]) (by norm_num) h

theorem r2E_le (hK : Fintype.card K = gP ^ 2) : r2E K ≤ ((2 ^ 18 + 1 : ℕ) : ℝ≥0∞) * uJ :=
  le_trans (le_max_of_le_left (le_max_left _ _)) (ljCapL_blk_le K hK)

set_option exponentiation.threshold 300 in
theorem r3E_le (hK : Fintype.card K = gP ^ 2) : r3E K ≤ ((2 ^ 15 + 1 : ℕ) : ℝ≥0∞) * uJ := by
  rw [uJ_eq]
  unfold r3E rungErr
  refine max_le (small_u hK (by norm_num [gP]) (by norm_num))
    (max_le (foldV_c hK (by decide)) (max_le ?_ ?_))
  · refine col_u _ _ _ _ (by positivity) ?_
    rw [WdTwJ.ljRad_w3V]
    show (2 ^ 15 - (15812 + 1)) ^ 120 * 2 ^ 128 ≤ (2 ^ 15 + 1) * (2 ^ 15) ^ 120
    norm_num
  · have h := small_u hK (a := 1) (j := 2 * (1 + 2 * w3V.checks)) (c := 2 ^ 15 + 1) (by norm_num [gP]) (by decide)
    rwa [Nat.cast_one] at h

set_option exponentiation.threshold 300 in
theorem bE_le (hK : Fintype.card K = gP ^ 2) : bE K ≤ ((2 ^ 16 + 1 : ℕ) : ℝ≥0∞) * uJ := by
  rw [uJ_eq]
  unfold bE lbaseErr
  refine max_le ?_ ?_
  · have h := foldV_c hK (N := 2 ^ bV.codeLog) (c := 2 ^ 16 + 1) (by decide)
    rwa [show max (2 ^ bV.codeLog) 2 = 2 ^ bV.codeLog by decide] at h
  · refine col_u _ _ _ _ (by positivity) ?_
    rw [WdTwJ.ljRad_bV]
    show (2 ^ 16 - (31684 + 1)) ^ 120 * 2 ^ 128 ≤ (2 ^ 16 + 1) * (2 ^ 16) ^ 120
    norm_num

end Err

/-! ## 2. Rung skeletons do not read the rung's statement reader -/

section RungSk

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ]

/-- A rung head's skeleton is its position, rounds and error. -/
theorem head_sk_of (L L' : LRungP F μ ν M Sx) (ha : L.a = L'.a) (hR : L.RH = L'.RH) (he : L.err = L'.err)
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (gY' : M → ν → F) (Wt' : Sx → (Fin L'.k → Bool) → μ → F)
    (dat' : Sx → RungData F (Fin (2 ^ L'.h)) (Fin L'.k → Bool)) :
    (L.head gY Wt dat).sk = (L'.head gY' Wt' dat').sk := by
  rw [LRungP.lhead_sk, LRungP.lhead_sk, ha, hR, he]

/-- A rung BAT tail's skeleton is its position, rounds and error. -/
theorem bat_sk_of (L L' : LRungP F μ ν M Sx) (ha : L.a₃ = L'.a₃) (hR : L.RB = L'.RB) (he : L.err = L'.err)
    (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F) (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (gY' : M → ν → F) (Wt' : Sx → (Fin L'.k → Bool) → μ → F)
    (dat' : Sx → RungData F (Fin (2 ^ L'.h)) (Fin L'.k → Bool)) :
    (L.bat gY Wt dat).sk = (L'.bat gY' Wt' dat').sk := by
  rw [LRungP.lbat_sk, LRungP.lbat_sk, ha, hR, he]

end RungSk

section LjSk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {Sx : Type} (s : Shp) (hn : 0 < s.width)
  (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4) (e B : ℕ) (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig)
  (xOf xOf' : List (TItem × Dig) → Sx)

theorem ljRung_a : (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf).a
    = (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf').a := rfl

theorem ljRung_a₃ : (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf).a₃
    = (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf').a₃ := rfl

theorem ljRung_RH : (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf).RH
    = (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf').RH := rfl

theorem ljRung_RB : (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf).RB
    = (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf').RB := rfl

theorem ljRung_err : (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf).err
    = (LaterJ.ljRung U hbij s hn hnQ e B W a a₃ kk xOf').err := rfl

end LjSk

section Sched

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable {L : ℕ} (xF : List (TItem × Dig) → Option (SxF × (Qc → K))) (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ)
  (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ) (tsL : List (QB L × Dig) → SxF × (Qc → K) → List WTerm)
  (Wf : UInt64 → ℕ) (b2a a3 b3a : ℕ) (kk : Option Dig) (aB aP : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (dVr : (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ w2V.codeLog) → K) (dur : Fin (2 ^ w2V.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (dVn : (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ w3V.codeLog) → K) (dun : Fin (2 ^ w3V.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dDn : Fin (2 ^ bV.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dMn : Fin (2 ^ bV.codeLog) → K)

/-- **The block later-rungs schedule** at `laterV2`'s shapes and radii, entry `a2 = 1203`, at the log `P`. -/
noncomputable def csB (P : List (QB L × Dig)) : List (CSub Dig) :=
  ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V) (ljRad w3V)
    (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf SolLatHeadsS.a2 b2a a3 b3a kk (ljRad bV) hqBV (2 ^ bV.codeLog) (ljRad bV)
    aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P

/-- **Every member of the block schedule is round-by-round sound** (`ljCsF_rbrLG` at the block codes `ljCodeV`). -/
theorem csB_rbr (P : List (QB L × Dig)) :
    ∀ c ∈ csB U hbij xF J0 a₃F labF nttLog s mw tsL Wf b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur
      dur xVn dVn xun dun xDn dDn xMn dMn P, RbrWide c.R.n c.R.w c.St c.ε := by
  obtain ⟨⟨henc2, hd2, h22, hmca2⟩, ⟨henc3, hd3, h23, hmca3⟩, ⟨hA, hcaB, hencB, hdB, h2B⟩⟩ := ljCodeV (K := K)
  exact ljCsF_rbrLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V)
    (ljRad w3V) (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf SolLatHeadsS.a2 b2a a3 b3a kk (ljRad bV) hqBV (2 ^ bV.codeLog)
    (ljRad bV) aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn hh2V henc2 hd2 h22
    hmca2 hh3V henc3 hd3 h23 hmca3 hhBV hA hcaB hencB hdB h2B rfl P

set_option maxHeartbeats 400000 in
/-- **One skeleton for every reader, every claim-terms map and every log** (`hskL`'s core): the schedule's skeleton
reads neither the first-rung reader and its rung, nor the claim terms, the prover, the cut readers or the log. -/
theorem csB_sk (xF' : List (TItem × Dig) → Option (SxF × (Qc → K))) (J0' : JFirst K μ ν Qc M₁ M₂ SxF Q)
    (a₃F' : ℕ) (labF' : List UInt8) (nttLog' : ℕ) (s' : Shp) (mw' : ℕ)
    (tsL' : List (QB L × Dig) → SxF × (Qc → K) → List WTerm) (Adv' : OC (QB L) Dig γ)
    (xVr' : List (QB L × Dig) → Dig → (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
    (dVr' : (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
    (xur' : List (QB L × Dig) → Dig → Fin (2 ^ w2V.codeLog) → K) (dur' : Fin (2 ^ w2V.codeLog) → K)
    (xVn' : List (QB L × Dig) → Dig → (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
    (dVn' : (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
    (xun' : List (QB L × Dig) → Dig → Fin (2 ^ w3V.codeLog) → K) (dun' : Fin (2 ^ w3V.codeLog) → K)
    (xDn' : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dDn' : Fin (2 ^ bV.codeLog) → K)
    (xMn' : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dMn' : Fin (2 ^ bV.codeLog) → K)
    (P P' : List (QB L × Dig)) :
    (csB U hbij xF J0 a₃F labF nttLog s mw tsL Wf b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur
        xVn dVn xun dun xDn dDn xMn dMn P).map CSub.sk
      = (csB U hbij xF' J0' a₃F' labF' nttLog' s' mw' tsL' Wf b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv' xVr'
        dVr' xur' dur' xVn' dVn' xun' dun' xDn' dDn' xMn' dMn' P').map CSub.sk := by
  unfold csB ljCsFLG SBXd.ljCsFG
  simp only [LaterSixJ.ljSixCs, LaterSix.sixCs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact head_sk_of _ _ (ljRung_a ..) (ljRung_RH ..) (ljRung_err ..) _ _ _ _ _ _
  · exact bat_sk_of _ _ (ljRung_a₃ ..) (ljRung_RB ..) (ljRung_err ..) _ _ _ _ _ _
  · exact head_sk_of _ _ (ljRung_a ..) (ljRung_RH ..) (ljRung_err ..) _ _ _ _ _ _
  · exact bat_sk_of _ _ (ljRung_a₃ ..) (ljRung_RB ..) (ljRung_err ..) _ _ _ _ _ _
  · apply SBLj.lbase_hsk
  · apply SBLj.lbase_tsk

/-- **The members' weighted errors**: W2's head and BAT at W2's rung error, W3's at W3's, BASE's two at BASE's. -/
theorem csB_pots (P : List (QB L × Dig)) :
    ((csB U hbij xF J0 a₃F labF nttLog s mw tsL Wf b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur
        xVn dVn xun dun xDn dDn xMn dMn P).map CSub.sk).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)
      = [((w2V.rowVars + 2 : ℕ) : ℝ≥0∞) * r2E K, (((w2V.rowVars + 3) - (w2V.rowVars + 2) : ℕ) : ℝ≥0∞) * r2E K,
        ((w3V.rowVars + 2 : ℕ) : ℝ≥0∞) * r3E K, (((w3V.rowVars + 3) - (w3V.rowVars + 2) : ℕ) : ℝ≥0∞) * r3E K,
        ((1 : ℕ) : ℝ≥0∞) * bE K, ((2 - 1 : ℕ) : ℝ≥0∞) * bE K] := by
  unfold csB ljCsFLG SBXd.ljCsFG
  rfl

/-- **The schedule's potential is within `budB .later · uJ`** (`hpotL`'s core), at every log: `9` W2 rounds at
`(2^18 + 1)·uJ`, `9` W3 rounds at `(2^15 + 1)·uJ`, `2` BASE rounds at `(2^16 + 1)·uJ`. -/
theorem csB_pot (hK : Fintype.card K = gP ^ 2) (P : List (QB L × Dig)) :
    (((csB U hbij xF J0 a₃F labF nttLog s mw tsL Wf b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur
        dur xVn dVn xun dun xDn dDn xMn dMn P).map CSub.sk).map (fun c => (c.R.n : ℝ≥0∞) * c.ε)).sum
      ≤ (budB .later : ℝ≥0∞) * uJ := by
  have hterm : ∀ (n c : ℕ) (x : ℝ≥0∞), x ≤ (c : ℝ≥0∞) * uJ → (n : ℝ≥0∞) * x ≤ ((n * c : ℕ) : ℝ≥0∞) * uJ := by
    intro n c x h
    calc (n : ℝ≥0∞) * x ≤ n * (c * uJ) := by gcongr
      _ = ((n * c : ℕ) : ℝ≥0∞) * uJ := by push_cast; ring
  rw [csB_pots]
  simp only [List.sum_cons, List.sum_nil, add_zero]
  refine le_trans (add_le_add (hterm _ _ _ (r2E_le K hK)) (add_le_add (hterm _ _ _ (r2E_le K hK))
    (add_le_add (hterm _ _ _ (r3E_le K hK)) (add_le_add (hterm _ _ _ (r3E_le K hK))
      (add_le_add (hterm _ _ _ (bE_le K hK)) (hterm _ _ _ (bE_le K hK))))))) ?_
  simp only [← add_mul, ← Nat.cast_add]
  gcongr
  decide

end Sched

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hdom : cfg.domain = ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
  (sJ0 : ClsStmt Hdr) (o0 : JOut)
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
  (xF : List (TItem × Dig) → Option (SxF × (Qc → K))) (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ)
  (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ) (tsL : List (QB Lq × Dig) → SxF × (Qc → K) → List WTerm)
  (b2a a3 b3a : ℕ) (kk : Option Dig) (aB aP : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {γ : Type} (Adv : OC (QB Lq) Dig γ)
  (xVr : List (QB Lq × Dig) → Dig → (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (dVr : (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (xur : List (QB Lq × Dig) → Dig → Fin (2 ^ w2V.codeLog) → K) (dur : Fin (2 ^ w2V.codeLog) → K)
  (xVn : List (QB Lq × Dig) → Dig → (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (dVn : (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (xun : List (QB Lq × Dig) → Dig → Fin (2 ^ w3V.codeLog) → K) (dun : Fin (2 ^ w3V.codeLog) → K)
  (xDn : List (QB Lq × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dDn : Fin (2 ^ bV.codeLog) → K)
  (xMn : List (QB Lq × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dMn : Fin (2 ^ bV.codeLog) → K)

include hK in
/-- **`hTl` AT ONE BLOCK** (module header). -/
theorem hTl_G (csL : Fin blocks → List (QB Lq × Dig) → List (CSub Dig)) (skL : Fin blocks → List CSk)
    (k : Fin blocks)
    (hcs : csL k = fun P => csB U hbij xF J0 a₃F labF nttLog s mw tsL (WfL cfg) b2a a3 b3a kk aB aP hasMsgB labB relB
      hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
    (hsk : skL k = (csB U hbij xF J0 a₃F labF nttLog s mw tsL (WfL cfg) b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP
      Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map CSub.sk)
    (ho0 : SolLatHeadsS.a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hM0 : hasMsgB 0 = true) (a₁ : ℕ)
    (hts : TsFrozenG (xF := xF) tsL (WfL cfg) (fun _ => false) (KsT cfg.key cfg.P₀.blockKey)
      (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg)) (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
      (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
      (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
      (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg)) a₁)
    (ha1 : a₁ ≤ SolLatHeadsS.a2 - 1) :
    WinOK (BatOkS.fSF Lq hL20 R cfg hdom h64 sJ0) (BatOkS.stpSF Lq R cfg)
      (BatGTL.wLS Lq R cfg sJ0 o0 csL skL k) ((ConstJ.capB .later : ℝ≥0∞) * uJ) SolLatHeadsS.itemCap () := by
  have hLT : (startMsg towerDom).length ≤ Lq := by rw [ForestJT.towerDom_len]; omega
  unfold BatGTL.wLS
  rw [hcs, hsk]
  exact winOK_ljLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V)
    (ljRad w3V) (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) (WfL cfg) SolLatHeadsS.a2 b2a a3 b3a kk (ljRad bV) hqBV
    (2 ^ bV.codeLog) (ljRad bV) aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn
    (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) (offS cfg.P₀.blockKey (cInS cfg) (gOS cfg))
    (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64)
    (stT_inj cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (BatWX.hkeyS cfg sJ0))
    (stT_hst cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64 (hs_of_domS hdom))
    (hW_S (cInS cfg) (gOS cfg)) (hW64_S (cInS cfg) (gOS cfg))
    (csB_rbr U hbij xF J0 a₃F labF nttLog s mw tsL (WfL cfg) b2a a3 b3a kk aB aP hasMsgB labB relB hmP labP Adv xVr
      dVr xur dur xVn dVn xun dun xDn dDn xMn dMn)
    ho0 ho1 ho2 ho3 ho4 (ljCapL_blk_le K hK) a₁ hts ha1 (by decide) hM0 (by decide)
    (SolLatHeadsS.laterHeads_shape Lq cfg sJ0 o0 k) SolLatHeadsS.itemCap
    (fun a => by apply HpfxTJ.rungHdG_bnd)
    (wK2_is JRootT.tower (some cfg.P₀.blockKey) _ _ _ _ _ _ _ _
      (stT cfg.key cfg.domain (hL_of_domS hdom hL20) cfg.P₀.blockKey h64) towerDom hLT
      (ForestJT.stT_tower _ _ _ _ _ hLT))

end AtS

/-! ## Non-vacuity -/

/-- The window premises at the block entry (`2 ≤ a2`, `0 < sHd`, `9 ≤ a2 − 1`); failure control: `a2 = 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = SolLatHeadsS.a2
  honestAccepts n := 2 ≤ n ∧ 0 < SolLatHeadsS.sHd ∧ 9 ≤ n - 1 ∧ ¬ (2 ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨SolLatHeadsS.a2, rfl, show 2 ≤ SolLatHeadsS.a2 ∧ 0 < SolLatHeadsS.sHd ∧ 9 ≤ SolLatHeadsS.a2 - 1 ∧ ¬ (2 ≤ 1)
    from by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBKw
