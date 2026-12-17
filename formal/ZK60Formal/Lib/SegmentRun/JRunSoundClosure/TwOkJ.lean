/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 7: **the tower kinds' `WinOK` at
J's block tower, with every code premise and every cap discharged**.

* `twoAdicRoot16_toGF` (with the existing `FourCut.D4RX.twoAdicRoot21_toGF`): the evaluation points of the block BASE
  rung (`2^16`) and of the block first rung (`2^21`) are distinct in any `K ⊇ GF` (`LaterCodeJ.ptsK_inj_of`);
* `ljCodeV`: the block later rungs' code facts (`JBlockInst.laterV2`: W2 `2^18`, W3 `2^15`, BASE `2^16`) at their
  unique-decoding radii, `B = N` and BASE's `A = N` (`LaterCodeJ.ljCode_facts`, `B6bFirstSound.firstCode_facts`);
* **`winOK_ctJ`**: the block first-rung window on the tower root (`WdTwJ.wK2` with `FirstCtSub.csT` at J's first rung
  `jfJL` on a source shape of code `2^21` and `275` checks, radius `ljRad`) is `WinOK` at `εJ (.inr (k, .first))`:
  `CBTw.winOK_ct` with the code facts (`henc`, `hdm`, `h2`, `hmca`, `h ≤ 64`), the cap (`CapFbJ.errR_jfJL_le`) and
  the W2 reader's stability `hgy` (`FirstCtStab.gyF_fam` at `jfJL`'s log reader, label and message facts) discharged;
* **`winOK_bindV`**: the bind window (`BindWin.bindCs` at `jfJL`) is `WinOK` at `εJ (.inr (k, .bind))`
  (`CBTw.winOK_bindJ`, the cap `CapFbJ.errB_jfJL_le`);
* **`winOK_ljV`**: the block later-rungs window (`LaterFamJ.ljCsF` at `laterV2`'s shapes) is `WinOK` at
  `εJ (.inr (k, .later))` (`CBTw.winOK_lj` with `hRl` from `LaterRbrJ.ljCsF_rbr` at `ljCodeV`, the cap
  `WdTwJ.ljCapL_blk_le`);
* `jfShp_A`, `jfShp_H`: J's two source shapes meet the first rung's shape premises.

Premises left (window-level public facts, none carrying a conclusion): the root start of each window, the head shape
(`HdShape`), the heads bound, `0 < sHd`, `1 ≤ sEnt`, the positions' order (`aT ≤ a₃`, `ho0 … ho4`, `2 ≤ a2`), the
bind's root readers' positions (`haR`, `hhR`, `sEnt ≤ a₁`), BASE's first round a message (`hM0`), `wT ≤ 2^60`,
`|K| = p²`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): W3's block radius is unique-decoding (`2·ljRad < d`) and the failure
fixture `fxRad_fail`: one more breaks it, so the radius is the largest admissible. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CapFbJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ptsK_inj_of ljCode_facts twoAdicRoot18_toGF
  twoAdicRoot15_toGF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is w2V w3V bV ljCapL_blk_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CapFbJ (errR_jfJL_le errB_jfJL_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_ct winOK_bindJ winOK_lj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL jfLab digOf_toList)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (gyF_fam)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ (ljEncB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open scoped ENNReal

/-! ## 1. Distinct evaluation points at `2^16` (`2^21`: `FourCut.D4RX.twoAdicRoot21_toGF`) -/

theorem twoAdicRoot16_toGF : (twoAdicRoot 16).toGF = rootGF 16 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 16))).toNat = 65536 := by decide
  have h3 : (gP - 1) / 2 ^ 16 = 4294967295 * 65536 := by
    rw [gP_div_two_pow (by norm_num : 16 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

/-! ## 2. The block later rungs' shapes and codes -/

theorem hn2V : 0 < w2V.width := by decide
theorem hn3V : 0 < w3V.width := by decide
theorem hnBV : 0 < bV.width := by decide
theorem hq2V : w2V.checks ≤ idxCnt w2V.checks w2V.checks * 4 := by decide
theorem hq3V : w3V.checks ≤ idxCnt w3V.checks w3V.checks * 4 := by decide
theorem hqBV : bV.checks ≤ idxCnt bV.checks bV.checks * 4 := by decide
theorem hh2V : w2V.codeLog ≤ 64 := by decide
theorem hh3V : w3V.codeLog ≤ 64 := by decide
theorem hhBV : bV.codeLog ≤ 64 := by decide

section Code

variable {K : Type} [Field K] [Fintype K] [Algebra GF K]

theorem pts2V : Function.Injective (ptsK (K := K) w2V.codeLog) :=
  ptsK_inj_of (k := 18) (by norm_num) twoAdicRoot18_toGF

theorem pts3V : Function.Injective (ptsK (K := K) w3V.codeLog) :=
  ptsK_inj_of (k := 15) (by norm_num) twoAdicRoot15_toGF

theorem ptsBV : Function.Injective (ptsK (K := K) bV.codeLog) :=
  ptsK_inj_of (k := 16) (by norm_num) twoAdicRoot16_toGF

/-- **The block later rungs' code facts at J** (W2, W3 at `B = N`; BASE with `A = N` and its correlated agreement). -/
theorem ljCodeV :
    (Function.Injective (ljEncB (K := K) w2V hn2V)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) w2V hn2V)) (2 ^ w2V.codeLog - (w2V.width + w2V.pads - 1))
      ∧ 2 * ljRad w2V < 2 ^ w2V.codeLog - (w2V.width + w2V.pads - 1)
      ∧ MCA (LinearMap.range (ljEncB (K := K) w2V hn2V)) (ljRad w2V) (2 ^ w2V.codeLog))
    ∧ (Function.Injective (ljEncB (K := K) w3V hn3V)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) w3V hn3V)) (2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1))
      ∧ 2 * ljRad w3V < 2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1)
      ∧ MCA (LinearMap.range (ljEncB (K := K) w3V hn3V)) (ljRad w3V) (2 ^ w3V.codeLog))
    ∧ (1 ≤ 2 ^ bV.codeLog
      ∧ CAOn Unit (LinearMap.range (ljEncB (K := K) bV hnBV)) (ljRad bV) (2 ^ bV.codeLog)
      ∧ Function.Injective (ljEncB (K := K) bV hnBV)
      ∧ MinDist (LinearMap.range (ljEncB (K := K) bV hnBV)) (2 ^ bV.codeLog - (bV.width + bV.pads - 1))
      ∧ 2 * ljRad bV < 2 ^ bV.codeLog - (bV.width + bV.pads - 1)) := by
  have fB := ljCode_facts bV hnBV (by decide) (ptsBV (K := K))
  exact ⟨ljCode_facts w2V hn2V (by decide) pts2V, ljCode_facts w3V hn3V (by decide) pts3V,
    Nat.one_le_two_pow, Code.MCAOn.caOn (fB.2.2.2 Unit), fB.1, fB.2.1, fB.2.2.1⟩

end Code

/-- **J's two block source shapes** meet the first rung's shape premises (code `2^21`, `275` checks, fit, radius). -/
theorem jfShp_A : ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ZK60.J.Blk.shpAV2.width + ZK60.J.Blk.shpAV2.pads ≤ 2 ^ ZK60.J.Blk.shpAV2.codeLog
    ∧ 524150 ≤ ljRad ZK60.J.Blk.shpAV2 := by decide

theorem jfShp_H : ZK60.J.Blk.shpHV2.codeLog = 21 ∧ ZK60.J.Blk.shpHV2.checks = 275
    ∧ ZK60.J.Blk.shpHV2.width + ZK60.J.Blk.shpHV2.pads ≤ 2 ^ ZK60.J.Blk.shpHV2.codeLog
    ∧ 524150 ≤ ljRad ZK60.J.Blk.shpHV2 := by decide

/-! ## 3. The first-rung and bind windows at J's block first rung -/

section First

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw kr wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (nA dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's block first rung at source shape `sh`: radius `ljRad sh`, `B = 2^codeLog`, on the block's log. -/
local notation "jB" => jfJL U hbij sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf tags h64 A
  (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2

/-- The W2-message round's label at `jfJL`. -/
theorem jfLab_w2 : jfLab kk kr (kr + 1) = keyBytes kk ++ ascii "b6b-bind-w2-before-old-positions" := by
  unfold jfLab
  rw [if_neg (Nat.succ_ne_zero kr), if_neg (Nat.not_succ_le_self kr), if_pos rfl]

variable {α : Type} (sHd sEnt n : ℕ) (hd : α → List (ItF R Ks L))

/-- **THE BLOCK FIRST-RUNG WINDOW ON THE TOWER ROOT IS `WinOK` AT `εJ`**: the code facts, the cap and the W2 reader's
stability discharged at J. -/
theorem winOK_ctJ (hK : Fintype.card K = gP ^ 2) (hc21 : sh.codeLog = 21) (ht : sh.checks = 275)
    (hfit : sh.width + sh.pads ≤ 2 ^ sh.codeLog) (hrad : 524150 ≤ ljRad sh) (k : Fin ZK60.J.blocks)
    (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8) (ha : aT ≤ a₃)
    (cT : ι) (kT : Option Dig) (domT : List UInt8) (hLT : (startMsg domT).length ≤ L)
    (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩)) (hs1 : 1 ≤ sEnt) (h0 : 0 < sHd)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cT kT off Wf (csT (jB) R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT (jB) aT a₃ labB)
        (εJ (.inr (k, .first))) sHd sEnt hd)
      (εJ (.inr (k, .first))) n () := by
  have hpts : Function.Injective (ptsK (K := K) sh.codeLog) := by
    rw [hc21]
    exact ptsK_inj_of (by norm_num) FourCut.D4RX.twoAdicRoot21_toGF
  obtain ⟨henc, hdm, h2, hmca⟩ := ljCode_facts sh hn hfit hpts
  have : NeZero (jB).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  have hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc cT) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd (jB).R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[(jB).kr + 1]?).map (fun r => (jB).gYP P ((jB).dec₂ r.1)))) := fun WR =>
    gyF_fam R Ks off st hinj hst Wf hW hW64 (jB).R₂h WR aT (kr + 1) kk
      (ascii "b6b-bind-w2-before-old-positions") (jfLab_w2 kr kk) rfl A (M := List UInt8) id digOf?
      (fun x r h => digOf_toList x r h) xW2 cT sEnt
  exact winOK_ct (jB) R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 henc hdm h2 hmca
    (by show sh.codeLog ≤ 64; omega) ha
    (errR_jfJL_le U hbij sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf tags h64 A
      (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2 hK hc21 ht (by rw [hc21]) hrad k)
    hs1 hgy h0 hsh n hhb (wK2_is cT kT off Wf _ _ _ sHd sEnt hd st domT hLT hcT)

/-- **THE BLOCK BIND WINDOW IS `WinOK` AT `εJ`** (`wT ≤ 2^60`). -/
theorem winOK_bindV (hK : Fintype.card K = gP ^ 2) (hw60 : wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks)
    (cB : ι) (kB : Option Dig) (domB : List UInt8) (hLB : (startMsg domB).length ≤ L)
    (hcB : st cB = (kB, ⟨startMsg domB, hLB⟩)) (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cB kB off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] (εJ (.inr (k, .bind))) sHd sEnt hd)
      (εJ (.inr (k, .bind))) n () :=
  winOK_bindJ U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT
    a₁ a₂ kk xOf tags h64 A nA dA dH pos rows coef Pb xW2
    (errB_jfJL_le U hbij sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf tags h64 A
      (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2 hK hw60 k)
    hsa labA labH haR hhR h0 hsh n hhb (wK2_is cB kB off Wf _ _ _ sHd sEnt hd st domB hLB hcB)

end First

/-! ## 4. The later-rungs window at J's block tower -/

section Lj

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig) (aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (dVr : (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ w2V.codeLog) → K) (dur : Fin (2 ^ w2V.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (dVn : (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ w3V.codeLog) → K) (dun : Fin (2 ^ w3V.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dDn : Fin (2 ^ bV.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ bV.codeLog) → K) (dMn : Fin (2 ^ bV.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- J's block later-rungs schedule (`ljCsF` at `laterV2`'s shapes, radii `ljRad`, `B = A = N`). -/
local notation "ljV" => ljCsF U hbij J a₃F labF nttLog s mw tsOf w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V)
  (ljRad w3V) (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf a2 b2a a3 b3a kk (ljRad bV) hqBV (2 ^ bV.codeLog) (ljRad bV) aB aP
  hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn

/-- **THE BLOCK LATER-RUNGS WINDOW IS `WinOK` AT `εJ`**: every member's round-by-round soundness from the block
codes (`ljCodeV`), the cap `ljCapL_blk_le`. -/
theorem winOK_ljV {α : Type} (hK : Fintype.card K = gP ^ 2) (k : Fin ZK60.J.blocks) (c : ι) (kB : Option Dig)
    (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (hc : st c = (kB, ⟨startMsg domain, hL⟩))
    (sHd n : ℕ) (hd : α → List (ItF R Ks L))
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) (hs0 : 0 < sHd)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 c kB off Wf (fun P => ljV P) ((ljV []).map CSub.sk) (εJ (.inr (k, .later))) sHd (a2 - 1) hd)
      (εJ (.inr (k, .later))) n () := by
  obtain ⟨⟨henc2, hd2, h22, hmca2⟩, ⟨henc3, hd3, h23, hmca3⟩, ⟨hA, hcaB, hencB, hdB, h2B⟩⟩ := ljCodeV (K := K)
  exact winOK_lj U hbij J a₃F labF nttLog s mw tsOf w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V) (ljRad w3V)
    (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf a2 b2a a3 b3a kk (ljRad bV) hqBV (2 ^ bV.codeLog) (ljRad bV) aB aP hasMsgB
    labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW hW64
    (fun P => ljCsF_rbr U hbij J a₃F labF nttLog s mw tsOf w2V w3V bV hn2V hn3V hnBV hq2V hq3V (ljRad w2V)
      (ljRad w3V) (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf a2 b2a a3 b3a kk (ljRad bV) hqBV (2 ^ bV.codeLog) (ljRad bV)
      aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn
      hh2V henc2 hd2 h22 hmca2 hh3V henc3 hd3 h23 hmca3 hhBV hA hcaB hencB hdB h2B rfl P)
    ho0 ho1 ho2 ho3 ho4 (ljCapL_blk_le K hK) ha2 hM0 hs0 hsh n hhb
    (wK2_is c kB off Wf _ _ _ sHd (a2 - 1) hd st domain hL hc)

end Lj

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: one more than W3's block radius breaks unique decoding. -/
theorem fxRad_fail : ¬ (2 * (ljRad w3V + 1) < 2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1)) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 2 * ljRad w3V < 2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1)
  honestAccepts _ := ¬ (2 * (ljRad w3V + 1) < 2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show 2 * ljRad w3V < 2 ^ w3V.codeLog - (w3V.width + w3V.pads - 1); decide, fxRad_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ
