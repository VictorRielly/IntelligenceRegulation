/-
Profile J v2 (D109), lane J7, the window system at S (part 1): **the block tower kinds' first-rung and bind windows
are `WinOK` at S's first rung** (`BatRJ.jfJLG` at a per-role extractor, S's at `BatRX.cxSR`), the twins of
`TwOkJ.winOK_ctJ` / `TwOkJ.winOK_bindV` and of `CBTw.winOK_bindJ` / `BindWin.bindW_fam` / `bindW_stab`.

* **`bindW_famS`**: the bind window's `hfam` at `jfJLG` (`BindWin.bind_famL` with `BatRJ.hdat_forestG`, the bind data
  read through the generic extractor);
* **`winOK_bindJS`**, **`bindW_stabS`**: the bind window is `WinOK` (cap `εmax`) and RunFS's `hstab` holds at it;
* **`errR_jfJLG_le`**, **`errB_jfJLG_le`**: the first rung's and the bind's caps at `jfJLG` are within `εJ` (the
  generic `CapFbJ.errR_le_first` / `errB_le_bind`: the caps read only the code numbers, not the readers);
* **`winOK_ctJS`**: the first-rung window on the tower root at `jfJLG` is `WinOK` at `εJ (.inr (k, .first))` (code
  facts `LaterCodeJ.ljCode_facts`, the W2 reader's stability `FirstCtStab.gyF_fam`: `jfJLG`'s W2 message reader is
  `jfJL`'s);
* **`winOK_bindVS`**: the bind window at `jfJLG` is `WinOK` at `εJ (.inr (k, .bind))`.

The round and cap lemmas of a bind window (`BindWin.bindW_round`, `bindW_e`) and of a first-rung window
(`CBTw.winOK_ct`) are generic in the first rung, so they apply at `jfJLG` unchanged; only the family facts read the
bind data and are twinned here.

Premises left (window-level public facts, none carrying a conclusion): as `TwOkJ`'s (the root start of each window,
the head shape, the heads bound, `0 < sHd`, `1 ≤ sEnt`, `aT ≤ a₃`, the bind's root readers' positions, `wT ≤ 2^60`,
`|K| = p²`, the code shape `codeLog = 21`, `275` checks, `width + pads ≤ 2^codeLog`, `524150 ≤ ljRad sh`). No new
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `TwOkJ`'s (W3's block radius is unique-decoding; one more breaks it),
and S's first-rung A shape meets the code premises (`codeLog = 21`, `275` checks, `width + pads ≤ 2^21`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwOkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSW

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JRunSoundClosure.LaterCodeJ (ptsK_inj_of ljCode_facts)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CapFbJ (errR_le_first errB_le_bind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_ct winOK_lK2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwOkJ (jfLab_w2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfLab digOf_toList)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (gyF_fam)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs bindCs_sk bindCs_and bindCs_rbr bindCs_eps bind_famL)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_stabF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG hdat_forestG)
open scoped ENNReal

section First

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (cxr : Role → ColEx L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  {γ : Type} (A : OC (QB L) Dig γ) (nA nH dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- S's first rung on the block's log at the generic extractor `cxr` (the run's reader `absDigC (chainEncB key ..)`). -/
local notation "jG" => jfJLG U hbij cxr sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf A
  (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2

/-- **The bind window's `hfam` at `jfJLG`** (module header). -/
theorem bindW_famS (sEnt : ℕ) (hsa : sEnt ≤ a₁) (c : ι) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
      (fun P X => allSt Wf (handL Wf (bindCs (jG) P)) X) :=
  bind_famL (jG) ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
    (hdat_forestG R Ks L st hinj hst off key domain hs hL cxr A U nA nH dA dH pos rows _ _ aRJ hRJ
      (stepsF R Ks L off Wf hW hW64) sEnt a₁ hsa c xOf labA labH haR hhR)

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kB : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **THE BIND WINDOW AT `jfJLG` IS `WinOK`** (cap `εmax`, at most `n` items; twin of `CBTw.winOK_bindJ`). -/
theorem winOK_bindJS (hε : (jG).errB ≤ εmax) (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jG)) [⟨a₁, (jG).R₁, (jG).errB⟩] εmax sHd sEnt Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  have : NeZero (jG).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  exact winOK_lK2 hinj hst hW hW64 (fun P => bindCs_sk (jG) P) (fun P => bindCs_and (jG) P)
    (fun P => bindCs_rbr (jG) P) (fun P => bindCs_eps (jG) εmax hε P)
    (bindW_famS U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 cxr sh hn hnQ mw e kr B wT a₁ a₂ kk xOf A
      nA nH dA dH pos rows coef Pb xW2 sEnt hsa (Wd.root w) labA labH haR hhR)
    h0 hsh n hhb hw

/-- **RunFS's `hstab` at a bind window at `jfJLG`** (twin of `BindWin.bindW_stab`). -/
theorem bindW_stabS (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jG)) [⟨a₁, (jG).R₁, (jG).errB⟩] εmax sHd sEnt Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (bindW_famS U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 cxr sh hn hnQ mw e kr B wT a₁ a₂ kk
    xOf A nA nH dA dH pos rows coef Pb xW2 sEnt hsa (Wd.root w) labA labH haR hhR)

/-- **The first rung's cap at `jfJLG`** (`CapFbJ.errR_le_first`). -/
theorem errR_jfJLG_le (hK : Fintype.card K = gP ^ 2) (hc : sh.codeLog = 21) (ht : sh.checks = 275)
    (hB : B ≤ 2 ^ 21) (he : 524150 ≤ e) (k : Fin ZK60.J.blocks) :
    (jG).errR ≤ εJ (.inr (k, .first)) :=
  errR_le_first _ rfl hK hc ht hB he k

/-- **The bind's cap at `jfJLG`** for `wT ≤ 2^60` (`CapFbJ.errB_le_bind`). -/
theorem errB_jfJLG_le (hK : Fintype.card K = gP ^ 2) (hw : wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks) :
    (jG).errB ≤ εJ (.inr (k, .bind)) :=
  errB_le_bind _ rfl hK hw k

end First

/-! ## 2. The two windows at `εJ` (radius `ljRad sh`, `B = 2^codeLog`) -/

section AtJ

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (cxr : Role → ColEx L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw kr wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  {γ : Type} (A : OC (QB L) Dig γ) (nA nH dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- S's block first rung at source shape `sh`: radius `ljRad sh`, `B = 2^codeLog`. -/
local notation "jG" => jfJLG U hbij cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT Wf a₁ a₂ kk xOf A
  (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos rows coef Pb xW2

variable {α : Type} (sHd sEnt n : ℕ) (hd : α → List (ItF R Ks L))

/-- **THE BLOCK FIRST-RUNG WINDOW AT S'S FIRST RUNG IS `WinOK` AT `εJ`** (twin of `TwOkJ.winOK_ctJ`). -/
theorem winOK_ctJS (hK : Fintype.card K = gP ^ 2) (hc21 : sh.codeLog = 21) (ht : sh.checks = 275)
    (hfit : sh.width + sh.pads ≤ 2 ^ sh.codeLog) (hrad : 524150 ≤ ljRad sh) (k : Fin ZK60.J.blocks)
    (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8) (ha : aT ≤ a₃)
    (cT : ι) (kT : Option Dig) (domT : List UInt8) (hLT : (startMsg domT).length ≤ L)
    (hcT : st cT = (kT, ⟨startMsg domT, hLT⟩)) (hs1 : 1 ≤ sEnt) (h0 : 0 < sHd)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cT kT off Wf (csT (jG) R Ks off st hinj hst A iP iA f lbl aT a₃ labB) (skT (jG) aT a₃ labB)
        (εJ (.inr (k, .first))) sHd sEnt hd)
      (εJ (.inr (k, .first))) n () := by
  have hpts : Function.Injective (ptsK (K := K) sh.codeLog) := by
    rw [hc21]
    exact ptsK_inj_of (by norm_num) ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.twoAdicRoot21_toGF
  obtain ⟨henc, hdm, h2, hmca⟩ := ljCode_facts sh hn hfit hpts
  have : NeZero (jG).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  have hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc cT) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd (jG).R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[(jG).kr + 1]?).map (fun r => (jG).gYP P ((jG).dec₂ r.1)))) := fun WR =>
    gyF_fam R Ks off st hinj hst Wf hW hW64 (jG).R₂h WR aT (kr + 1) kk
      (ascii "b6b-bind-w2-before-old-positions") (jfLab_w2 kr kk) rfl A (M := List UInt8) id digOf?
      (fun x r h => digOf_toList x r h) xW2 cT sEnt
  exact winOK_ct (jG) R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 henc hdm h2 hmca
    (by show sh.codeLog ≤ 64; omega) ha
    (errR_jfJLG_le U hbij key domain hs hL Wf cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT a₁ a₂ kk xOf A
      nA nH dA dH pos rows coef Pb xW2 hK hc21 ht (by rw [hc21]) hrad k)
    hs1 hgy h0 hsh n hhb (wK2_is cT kT off Wf _ _ _ sHd sEnt hd st domT hLT hcT)

/-- **THE BLOCK BIND WINDOW AT S'S FIRST RUNG IS `WinOK` AT `εJ`** (`wT ≤ 2^60`; twin of `TwOkJ.winOK_bindV`). -/
theorem winOK_bindVS (hK : Fintype.card K = gP ^ 2) (hw60 : wT ≤ 2 ^ 60) (k : Fin ZK60.J.blocks)
    (cB : ι) (kB : Option Dig) (domB : List UInt8) (hLB : (startMsg domB).length ≤ L)
    (hcB : st cB = (kB, ⟨startMsg domB, hLB⟩)) (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wK2 cB kB off Wf (bindCs (jG)) [⟨a₁, (jG).R₁, (jG).errB⟩] (εJ (.inr (k, .bind))) sHd sEnt hd)
      (εJ (.inr (k, .bind))) n () :=
  winOK_bindJS U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 cxr sh hn hnQ mw (ljRad sh) kr
    (2 ^ sh.codeLog) wT a₁ a₂ kk xOf A nA nH dA dH pos rows coef Pb xW2
    (errB_jfJLG_le U hbij key domain hs hL Wf cxr sh hn hnQ mw (ljRad sh) kr (2 ^ sh.codeLog) wT a₁ a₂ kk xOf A
      nA nH dA dH pos rows coef Pb xW2 hK hw60 k)
    hsa labA labH haR hhR h0 hsh n hhb (wK2_is cB kB off Wf _ _ _ sHd sEnt hd st domB hLB hcB)

end AtJ

/-! ## Non-vacuity -/

section NonVac

/-- S's first-rung A shape meets `winOK_ctJS`'s code premises. -/
theorem shpA_code : ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
    ∧ ZK60.J.Blk.shpAV2.width + ZK60.J.Blk.shpAV2.pads ≤ 2 ^ ZK60.J.Blk.shpAV2.codeLog := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- The component's non-vacuity (gate convention): `TwOkJ`'s (W3's block radius is unique-decoding; failure fixture:
one more breaks it), and S's first-rung A shape meets the code premises. No new probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := TwOkJ.nonVacuitySpec.Fixture
  premises x := TwOkJ.nonVacuitySpec.premises x
  honestAccepts x := TwOkJ.nonVacuitySpec.honestAccepts x
    ∧ (ZK60.J.Blk.shpAV2.codeLog = 21 ∧ ZK60.J.Blk.shpAV2.checks = 275
      ∧ ZK60.J.Blk.shpAV2.width + ZK60.J.Blk.shpAV2.pads ≤ 2 ^ ZK60.J.Blk.shpAV2.codeLog)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := TwOkJ.nonVacuity
  exact ⟨x, h1, h2, shpA_code⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSW
