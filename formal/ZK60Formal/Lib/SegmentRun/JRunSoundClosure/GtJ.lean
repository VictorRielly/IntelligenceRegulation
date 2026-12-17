/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 13: **the tower windows `gT` at J's
block tower**.

* **`winOK_ctJR`**: `TwOkJ.winOK_ctJ` with the first-rung window's reader oracle `A'` separate from the rung's own
  oracle `A` (as `FinJ4F.hcFirst_of_bat_jB` instantiates them: the rung `jfI` reads the block prover `(b4 k).A`, the
  window `csT` reads the whole run `runF … chs`); the proof is `winOK_ctJ`'s, with `A'` in `csT`;
* **`gTJ`**: block `k`'s tower windows at J's block tower: the first-rung window on the tower root (`wK2` with
  `FirstCtSub.csT` at `jfJL` with radius `ljRad`, `B = 2^codeLog`, the BAT label `jfBatLab kk`), the bind window on the
  run root (`BindWin.bindCs` at the same rung, entry start `a₁ k − 1`, as `hcFirst_of_bat_jB`'s `hwB`), the later-rungs
  window on the tower root (`LaterFamJ.ljCsF` at `JBlockInst.laterV2`'s shapes `w2V`, `w3V`, `bV` at their radii, the
  block prover's log `A k`, the column extractors `xLat`, `xLatU`, `xPair0` as `hcLater_of_facts_jB`'s `hwin`
  instantiates them);
* **`gTJ_first_ok`**, **`gTJ_bind_ok`**, **`gTJ_later_ok`**: the three tower kinds `WinOK` at `WdOkJ.εTJ` (the `hTf`,
  `hTb`, `hTl` premises of `WdOkJ.wdBJ_ok`), from `winOK_ctJR`, `TwOkJ.winOK_bindV`, `TwOkJ.winOK_ljV`;
* **`gTJ_root_first`**, **`gTJ_root_bind`**, **`gTJ_root_later`** (`WdOkJ.wdBJ_root`'s premises), **`gTJ_bind_rg`**
  (the bind window's entries start at `a₁ k − 1`: `WdHdisJ.wdBJ_hdis`'s `hgb` once `loJ k ≤ a₁ k − 1`).

Premises left (public position facts and the heads' shape, none carrying a conclusion): per block, the heads' shape
(`HdShape`), the heads bounds, `0 < sHd`, `1 ≤ sEnt`, the positions' order (`aT ≤ a₃`, the later rungs' `a2 ≤ b2a ≤ a3 ≤
b3a ≤ aB ≤ aP`, `2 ≤ a2`), the bind's root readers (`haR`, `hhR`), BASE's first round a message, `wT ≤ 2^60`, the
source shape's facts (`TwOkJ.jfShp_A` at J), `|K| = p²`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): J's source shape meets the shape premises (`fxShpT`); failure fixture
`fxShpT_fail`: the W2 shape's radius is below `524150`, so the radius premise is load-bearing. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdOkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwOkJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXCol
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatAliveJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.GtJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open scoped ENNReal

/-! ## 1. The first-rung window with a separate reader oracle -/

section Ct

open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ptsK_inj_of ljCode_facts)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CapFbJ (errR_jfJL_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_ct)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL digOf_toList)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (gyF_fam)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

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
variable {γ' : Type} (A' : OC (QB L) Dig γ')

/-- J's block first rung at source shape `sh` (as in `TwOkJ`). -/
local notation "jB" => jfJL U hbij sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf tags h64 A
  (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2

variable {α : Type} (sHd sEnt n : ℕ) (hd : α → List (ItF R Ks L))

/-- **THE BLOCK FIRST-RUNG WINDOW ON THE TOWER ROOT IS `WinOK` AT `εJ`, its window reading any oracle `A'`**:
`TwOkJ.winOK_ctJ` with the reader of `csT` separate from the rung's. -/
theorem winOK_ctJR (hK : Fintype.card K = gP ^ 2) (hc21 : sh.codeLog = 21) (ht : sh.checks = 275)
    (hfit : sh.width + sh.pads ≤ 2 ^ sh.codeLog) (hrad : 524150 ≤ ljRad sh) (k : Fin ZK60.J.blocks)
    (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8) (ha : aT ≤ a₃)
    (cT : ι) (kT : Option Dig) (domT : List UInt8) (hLT : (startMsg domT).length ≤ L)
    (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩)) (hs1 : 1 ≤ sEnt) (h0 : 0 < sHd)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cT kT off Wf (csT (jB) R Ks off st hinj hst A' iP iA f lbl aT a₃ labB) (skT (jB) aT a₃ labB)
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
      (ascii "b6b-bind-w2-before-old-positions") (TwOkJ.jfLab_w2 kr kk) rfl A (M := List UInt8) id digOf?
      (fun x r h => digOf_toList x r h) xW2 cT sEnt
  exact winOK_ct (jB) R Ks off st hinj hst A' iP iA f lbl aT a₃ labB Wf hW hW64 henc hdm h2 hmca
    (by show sh.codeLog ≤ 64; omega) ha
    (errR_jfJL_le U hbij sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf tags h64 A
      (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2 hK hc21 ht (by rw [hc21]) hrad k)
    hs1 hgy h0 hsh n hhb (wK2_is cT kT off Wf _ _ _ sHd sEnt hd st domT hLT hcT)

end Ct

/-! ## 2. The tower windows at J's block tower -/

section Gt

open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 w2V w3V bV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ (hn2V hn3V hnBV hq2V hq3V hqBV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (fJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (εTJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (xLat xLatU xPair0)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (Rm : List UInt8 → Bool) {L : ℕ} (h64 : 64 ≤ L)
variable (key : Option Dig) (kO : Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (hkey : key ≠ some kO)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (sA : Shp) (hn : 0 < sA.width) (hnQ : sA.checks ≤ idxCnt sA.checks sA.checks * 4)
  (mw kr wT : ℕ) (a₁ a₂ : Fin blocks → ℕ) (kk : Option Dig) (xOf : Fin blocks → List (TItem × Dig) → SxJ)
  (tags : Role → MTag) {γ : Type} (A : Fin blocks → OC (QB L) Dig γ) (nA dA dH : ℕ)
  (posT : Fin (2 ^ sA.codeLog) → ℕ) (rows : ℕ)
  (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sA.width + sA.pads) → K) (Pb : Fin blocks → BlockParams)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)
variable {γ' : Type} (A' : OC (QB L) Dig γ') (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : Fin blocks → ℕ)
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc] (Jl : Fin blocks → JFirst K μ ν Qc M₁ M₂ SxF Q)
  (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (sL : Shp) (mwL : ℕ) (tsOf : SxF × (Qc → K) → List WTerm)
  (a2 b2a a3 b3a aB aP : Fin blocks → ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
  (dVr : (Fin w2V.rowVars → Bool) → Fin (2 ^ w2V.codeLog) → K) (dur : Fin (2 ^ w2V.codeLog) → K)
  (dVn : (Fin w3V.rowVars → Bool) → Fin (2 ^ w3V.codeLog) → K) (dun : Fin (2 ^ w3V.codeLog) → K)
  (dDn : Fin (2 ^ bV.codeLog) → K) (dMn : Fin (2 ^ bV.codeLog) → K)
variable {α : Type} (sHdF sEntF sHdB sHdL : Fin blocks → ℕ)
  (hdF hdB hdL : Fin blocks → α → List (ItF Rm (KsT key kO) L))

/-- Block `k`'s first rung at J (`jfJL` at radius `ljRad sA`, `B = 2^codeLog`, on the block prover's log `A k`). -/
local notation "jBk " k:max => jfJL U hbij sA hn hnQ mw (ljRad sA) kr (2 ^ sA.codeLog) wT Wf (a₁ k) (a₂ k) kk (xOf k)
  tags h64 (A k) (absDigC (chainEncB key domain hs L hL)) nA dA dH posT rows coef (Pb k) xW2

/-- Block `k`'s later rungs at J (`ljCsF` at `laterV2`'s shapes, radii `ljRad`, `B = A = N`, the block prover's log). -/
local notation "ljVk " k:max P:max => ljCsF U hbij (Jl k) a₃F labF nttLog sL mwL tsOf w2V w3V bV hn2V hn3V hnBV hq2V hq3V
  (ljRad w2V) (ljRad w3V) (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) Wf (a2 k) (b2a k) (a3 k) (b3a k) kk (ljRad bV) hqBV
  (2 ^ bV.codeLog) (ljRad bV) (aB k) (aP k) hasMsgB labB relB hmP labP (A k)
  (xLat tags L h64 U w2V.role w2V.codeLog w2V.rowVars w2V.rows) dVr (xLatU tags L h64 U w2V.role w2V.codeLog w2V.rows)
  dur (xLat tags L h64 U w3V.role w3V.codeLog w3V.rowVars w3V.rows) dVn
  (xLatU tags L h64 U w3V.role w3V.codeLog w3V.rows) dun (xPair0 tags L h64 U bV.role bV.codeLog) dDn
  (xPair0 tags L h64 U Role.baseMask bV.codeLog) dMn P

/-- Block `k`'s first-rung window on the tower root. -/
noncomputable def wFstJ (k : Fin blocks) : Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α :=
  wK2 JRootT.tower (some kO) off Wf
    (csT (jBk k) Rm (KsT key kO) off (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
      (stT_hst key domain hL kO h64 hs) A' iP iA f lbl (aT k) (a₃ k) (jfBatLab kk))
    (skT (jBk k) (aT k) (a₃ k) (jfBatLab kk)) (εJ (.inr (k, .first))) (sHdF k) (sEntF k) (hdF k)

/-- **Block `k`'s tower windows at J**: the first rung on the tower root, the bind on the run root, the later rungs
on the tower root (the run-root kinds are `WdJ.gBJ`'s own; `gTJ` fills them with the first-rung window, never read). -/
noncomputable def gTJ (k : Fin blocks) : JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α
  | .bind => wK2 JRootT.run key off Wf (bindCs (jBk k)) [⟨a₁ k, (jBk k).R₁, (jBk k).errB⟩] (εJ (.inr (k, .bind)))
      (sHdB k) (a₁ k - 1) (hdB k)
  | .later => wK2 JRootT.tower (some kO) off Wf (fun P => ljVk k P) ((ljVk k []).map CSub.sk)
      (εJ (.inr (k, .later))) (sHdL k) (a2 k - 1) (hdL k)
  | .first | .m | .sc | .rel | .lk | .io =>
      wFstJ U hbij Rm h64 key kO domain hs hL hkey off Wf sA hn hnQ mw kr wT a₁ a₂ kk xOf tags A nA dA dH posT rows
        coef Pb xW2 A' iP iA f lbl aT a₃ sHdF sEntF hdF k

/-- J's tower windows, fully applied. -/
local notation "gTc" => gTJ U hbij Rm h64 key kO domain hs hL hkey off Wf sA hn hnQ mw kr wT a₁ a₂ kk xOf tags A nA dA
  dH posT rows coef Pb xW2 A' iP iA f lbl aT a₃ Jl a₃F labF nttLog sL mwL tsOf a2 b2a a3 b3a aB aP hasMsgB labB relB
  hmP labP dVr dur dVn dun dDn dMn sHdF sEntF sHdB sHdL hdF hdB hdL

/-- **The tower kinds' roots** (`WdOkJ.wdBJ_root`'s `hTfr`, `hTbr`, `hTlr`). -/
theorem gTJ_root_first : ∀ k, (gTc k .first).root () = JRootT.tower := fun _ => rfl

theorem gTJ_root_bind : ∀ k, (gTc k .bind).root () = JRootT.run := fun _ => rfl

theorem gTJ_root_later : ∀ k, (gTc k .later).root () = JRootT.tower := fun _ => rfl

/-- **The bind window's entries start at `a₁ k − 1`** (`HdisJ.wdB_hdis`'s `hgb` once `loJ k ≤ a₁ k − 1`). -/
theorem gTJ_bind_rg : ∀ (k : Fin blocks) (its : List (ItF Rm (KsT key kO) L)), (gTc k .bind).inW () its →
    a₁ k - 1 ≤ its.length := fun _ _ h => h

variable (nT : Fin blocks → JBW8 → ℕ)

/-- **`hTf`**: every block's first-rung window is `WinOK` at `εTJ` (`winOK_ctJR` at J's source shape). -/
theorem gTJ_first_ok (hK : Fintype.card K = gP ^ 2) (hc21 : sA.codeLog = 21) (ht : sA.checks = 275)
    (hfit : sA.width + sA.pads ≤ 2 ^ sA.codeLog) (hrad : 524150 ≤ ljRad sA)
    (ha : ∀ k, aT k ≤ a₃ k) (hs1 : ∀ k, 1 ≤ sEntF k) (h0 : ∀ k, 0 < sHdF k)
    (hsh : ∀ k, HdShape (hdF k) (stepsF Rm (KsT key kO) L off Wf hW hW64) (sHdF k) (sEntF k))
    (hhb : ∀ k a, ((hdF k a).flatMap (stepsF Rm (KsT key kO) L off Wf hW hW64).items).length ≤ nT k .first) :
    ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gTc k .first)
      (εTJ k .first) (nT k .first) () := fun k =>
  winOK_ctJR U hbij Rm (KsT key kO) (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
    (stT_hst key domain hL kO h64 hs) off key domain hs hL Wf hW hW64 sA hn hnQ mw kr wT (a₁ k) (a₂ k) kk (xOf k)
    tags h64 (A k) nA dA dH posT rows coef (Pb k) xW2 A' (sHdF k) (sEntF k) (nT k .first) (hdF k) hK hc21 ht hfit
    hrad k iP iA f lbl (aT k) (a₃ k) (jfBatLab kk) (ha k) JRootT.tower (some kO) _ _ rfl (hs1 k) (h0 k) (hsh k)
    (hhb k)

/-- **`hTb`**: every block's bind window is `WinOK` at `εTJ` (`TwOkJ.winOK_bindV`, entry start `a₁ k − 1`). -/
theorem gTJ_bind_ok (hK : Fintype.card K = gP ^ 2) (hw60 : wT ≤ 2 ^ 60) (labA labH : List UInt8)
    (haR : ∀ k hdr a, aRJ (xOf k hdr) = some a →
      ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take (a₁ k - 1))
    (hhR : ∀ k hdr r, hRJ (xOf k hdr) = some r →
      ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take (a₁ k - 1))
    (h0 : ∀ k, 0 < sHdB k) (hsh : ∀ k, HdShape (hdB k) (stepsF Rm (KsT key kO) L off Wf hW hW64) (sHdB k) (a₁ k - 1))
    (hhb : ∀ k a, ((hdB k a).flatMap (stepsF Rm (KsT key kO) L off Wf hW hW64).items).length ≤ nT k .bind) :
    ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gTc k .bind)
      (εTJ k .bind) (nT k .bind) () := fun k =>
  TwOkJ.winOK_bindV U hbij Rm (KsT key kO) (stT key domain hL kO h64) (stT_inj key domain hL kO h64 hkey)
    (stT_hst key domain hL kO h64 hs) off key domain hs hL Wf hW hW64 sA hn hnQ mw kr wT (a₁ k) (a₂ k) kk (xOf k)
    tags h64 (A k) nA dA dH posT rows coef (Pb k) xW2 (sHdB k) (a₁ k - 1) (nT k .bind) (hdB k) hK hw60 k JRootT.run
    key domain hL rfl (Nat.sub_le _ _) labA labH (haR k) (hhR k) (h0 k) (hsh k) (hhb k)

/-- **`hTl`**: every block's later-rungs window is `WinOK` at `εTJ` (`TwOkJ.winOK_ljV` at `laterV2`'s shapes). -/
theorem gTJ_later_ok (hK : Fintype.card K = gP ^ 2) (ho0 : ∀ k, a2 k ≤ b2a k) (ho1 : ∀ k, b2a k ≤ a3 k)
    (ho2 : ∀ k, a3 k ≤ b3a k) (ho3 : ∀ k, b3a k ≤ aB k) (ho4 : ∀ k, aB k ≤ aP k) (ha2 : ∀ k, 2 ≤ a2 k)
    (hM0 : hasMsgB 0 = true) (hs0 : ∀ k, 0 < sHdL k)
    (hsh : ∀ k, HdShape (hdL k) (stepsF Rm (KsT key kO) L off Wf hW hW64) (sHdL k) (a2 k - 1))
    (hhb : ∀ k a, ((hdL k a).flatMap (stepsF Rm (KsT key kO) L off Wf hW hW64).items).length ≤ nT k .later) :
    ∀ k, WinOK (fJ Rm h64 key kO domain hs hL hkey) (stepsF Rm (KsT key kO) L off Wf hW hW64) (gTc k .later)
      (εTJ k .later) (nT k .later) () := fun k =>
  TwOkJ.winOK_ljV U hbij (Jl k) a₃F labF nttLog sL mwL tsOf Wf (a2 k) (b2a k) (a3 k) (b3a k) kk (aB k) (aP k) hasMsgB
    labB relB hmP labP (A k) (xLat tags L h64 U w2V.role w2V.codeLog w2V.rowVars w2V.rows) dVr
    (xLatU tags L h64 U w2V.role w2V.codeLog w2V.rows) dur (xLat tags L h64 U w3V.role w3V.codeLog w3V.rowVars w3V.rows)
    dVn (xLatU tags L h64 U w3V.role w3V.codeLog w3V.rows) dun (xPair0 tags L h64 U bV.role bV.codeLog) dDn
    (xPair0 tags L h64 U .baseMask bV.codeLog) dMn Rm (KsT key kO) off (stT key domain hL kO h64)
    (stT_inj key domain hL kO h64 hkey) (stT_hst key domain hL kO h64 hs) hW hW64 hK k JRootT.tower (some kO) _ _ rfl
    (sHdL k) (nT k .later) (hdL k) (ho0 k) (ho1 k) (ho2 k) (ho3 k) (ho4 k) (ha2 k) hM0 (hs0 k) (hsh k) (hhb k)

end Gt

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V)

/-- **Fixture**: J's block source shape meets `gTJ_first_ok`'s shape premises (code `2^21`, `275` checks, fit,
radius at least `524150`). -/
theorem fxShpT : ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ZK60.J.Blk.shpAV2.width + ZK60.J.Blk.shpAV2.pads ≤ 2 ^ ZK60.J.Blk.shpAV2.codeLog
    ∧ 524150 ≤ ljRad ZK60.J.Blk.shpAV2 := TwOkJ.jfShp_A

/-- **Failure fixture**: the block W2 shape's radius is below `524150`, so the radius premise is load-bearing (the
first-rung cap needs the source shape's radius). -/
theorem fxShpT_fail : ¬ (524150 ≤ ljRad w2V) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ZK60.J.Blk.shpAV2.width + ZK60.J.Blk.shpAV2.pads ≤ 2 ^ ZK60.J.Blk.shpAV2.codeLog
    ∧ 524150 ≤ ljRad ZK60.J.Blk.shpAV2
  honestAccepts _ := ¬ (524150 ≤ ljRad w2V)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxShpT, fxShpT_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.GtJ
