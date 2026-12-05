/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (4): **the slot phase's acceptance in
the form J's acceptance gives**.

`BatChainJ.batChain_J` (and `BatAliveJ.batAlive_J`, `BatFinJ.batFin_J`, `FirstJ.jfJL_hW`, `FirstJ.jfJ_tabJ`,
`FirstTabJ.firstTab_J` below them) take the slot phase's acceptance as `blockSlots H (jPk ..) core t = .ok ..`, the
slot loop on W16R2's header. J's acceptance (`JAccW`) runs the same slot loop on J's header (`absorb_source`: six
absorbs per root, `JBlockFS.blockSlotsJ`), so no `blockSlots` acceptance of the same accumulator is available on J's
run. Every one of those lemmas uses the acceptance only for the alignment of the tower's claims
(`AlJ.jPk_tower_al`, then `ClaimHC.towerC_terms`), and that alignment holds for EVERY accepting slot loop at
`jPk .. k`, whatever its challenges and transcript. Here:

* **`jPk_tower_alS`**: an accepting slot loop at `jPk .. k` (any `β`, `γ`, `α`, any transcript) leaves the tower's
  claims aligned (`AlJ.slotsLoop_al`, `AlJ.towerClaims_al`, as `AlJ.jPk_tower_al`);
* **`hal_blockSlotsJ`**, `hal_blockSlots`: J's slot phase (`blockSlotsJ`, what `JBlockFS.blockSlotsJ_of` gives from
  `JAccW`) and W16R2's (`blockSlots`) both give it;
* `firstTab_JA`, `jfJ_tabJA`, `jfJL_hWA`, `batFin_JA`, `batAlive_JA`, **`batChain_JA`**: the six lemmas with the
  acceptance premise replaced by the alignment `hal` (strictly weaker: `hal_blockSlots`), proofs unchanged otherwise.

No probability bound. Witness `nonVacuity`: a part at offset `0` of log size `14` is aligned to rows of `2^14` words;
failure fixture: at offset `1` it is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatChainJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.HalJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.DefW16
open ZK60.B6b (firstBatch)
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights evalPt absLbl keyBytes Role ptsK BlockSrc claimBatch draws
  foldRounds canon NIt NItB nestEncB firstT0 firstStartT firstOpeningProfile oldCols drawFields blockT3 BlockCfg
  firstBlock firstBlockReplay firstBatchW towerVerify context decodeTower FirstRungP TermJ)
open ZK60.J.Blk (towerC towerClaims)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt termWt_nil termWt_cons nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (batchCl firstBatch_termWt)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (colJ)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimHC (towerC_terms jPk_bal_wide)
open ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ (batchCl_length)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JTowerSound.OldPosJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (firstBatchW_gw win_execX bdTh)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (ClaimAlJ PartAlJ AccAl slotsLoop_al towerClaims_al logupSumW16_al
  defineS_al progW16_al accAl_empty jPk_tower_al)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ jcCoefOf)
open ZK60.Circuit (GF gP)

/-! ## 1. The alignment from any accepting slot loop at `jPk` -/

section Al

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **An accepting slot loop at J's installed block parameters leaves the tower's claims aligned**, at any LogUp
challenges and any transcript (`AlJ.jPk_tower_al`'s proof on the loop itself). -/
theorem jPk_tower_alS (H : HIn → Dig) (k : ℕ) (b g a : Fp2) (sl : List SlotProof) (t : Tr) (rs : List SlotRec)
    (acc : Acc) (t' : Tr)
    (h : slotsLoop H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) b g a [] 0 sl {} t = .ok (rs, acc, t')) :
    ∀ y ∈ towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2 := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e] at h ⊢
  refine towerClaims_al _ acc ?_ (logupSumW16_al Ly.cnA Ly.cnM)
  exact slotsLoop_al H _ rfl b g a (fun j hist dr df hdf => defineS_al (progW16_al Ly.cnA Ly.cnM ioIn ioOut) hdf) sl
    [] 0 {} t rs acc t' h accAl_empty

/-- **J's slot phase gives the alignment** (`blockSlotsJ`, J's header; `JBlockFS.blockSlotsJ_of` from `JAccW`). -/
theorem hal_blockSlotsJ (H : HIn → Dig) (k : ℕ) (sA sH : ZK60.J.Blk.SrcShape) (core : Core) (t : Tr)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr)
    (h : ZK60.J.Blk.blockSlotsJ H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) sA sH core t
      = .ok (bga, rs, acc, t')) :
    ∀ y ∈ towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2 := by
  rw [ZK60.J.Blk.blockSlotsJ_eq] at h
  split at h
  · rename_i r hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact jPk_tower_alS tag ioIn ioOut checkOpening Rp H k _ _ _ core.slots _ rs acc t' hr
  · cases h

/-- W16R2's slot phase gives it too (`AlJ.jPk_tower_al`): the alignment premise is weaker than the acceptance. -/
theorem hal_blockSlots (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t' : Tr)
    (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t')) :
    ∀ y ∈ towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2 :=
  jPk_tower_al tag ioIn ioOut checkOpening Rp H k core t bga rs acc t' h

end Al

/-! ## 2. The lemmas on the alignment -/

section TabA

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`FirstTabJ.firstTab_J` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem firstTab_JA (k : ℕ) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    (kr rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr) {wT : ℕ}
    (hn : (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT) (θ : Fin wT → K)
    {kk width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hn⟩ = (ws.getD q.1 Fp2.zero).toK U) :
    firstBatch (padC (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT) θ
      = termWt U kr shieldA.width (colJ shieldA) ts :=
  firstBatch_termWt U hU kr shieldA.width (colJ shieldA) hn _ θ hcb (batchCl_length _ acc hsrc) hθ
    (towerC_terms U hU kr rA rH Q _ acc hsrc (fun y hy => hal y hy) (jPk_bal_wide tag ioIn ioOut checkOpening Rp k)
      hrA hrH hkr)

end TabA

section HWA

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)


variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

include hU in
/-- **`FirstJ.jfJ_tabJ` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem jfJ_tabJA (hsw : s.width = shieldA.width) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    (rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U) :
    firstBatch (padC (towerC (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT) θ
      = termWt U kr s.width (ljCol s.width s.pads hn) ts := by
  have e1 : towerC (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
      (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc
      = fun q => cExt (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc q) :=
    funext fun q => jcCoefJ_layX U rA rH 14 Q hle (jcLayA kr Q) (jcLayH kr Q) _ _
  have e2 := firstTab_JA tag ioIn ioOut checkOpening Rp U hU k acc hal kr rA rH Q hsrc hrA hrH hkr hnw θ
    hcb hθ
  have hwA : shieldA.width = 2 ^ 20 := rfl
  have e3 := termWt_cExt (kr := kr) U shieldA.width (le_of_eq hwA) (colJ shieldA) (ljCol s.width s.pads hn)
    (fun j hj => Nat.mod_eq_of_lt hj) (fun j hj => Nat.mod_eq_of_lt (by omega)) ts
  have e4 : termWt U kr s.width (ljCol s.width s.pads hn) ts = termWt U kr shieldA.width (ljCol s.width s.pads hn) ts :=
    congrArg (fun w => termWt U kr w (ljCol s.width s.pads hn) ts) hsw
  rw [e1, show padC (fun q => cExt (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
      (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc q)) wT
      = fun q => cExt (padC (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT q) from funext (padC_cExt _ wT),
    firstBatch_cExt, e4, e3]
  exact congrArg cExt e2

include hU in
/-- **`FirstJ.jfJL_hW` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem jfJL_hWA (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) (hsw : s.width = shieldA.width) (hle : 2 ^ 20 ≤ s.width + s.pads)
    (k : ℕ) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    (rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (hmw : mw ≤ s.width) (hu2 : 1 + 2 * kr ≤ mw + s.pads) (h64 : s.width < 2 ^ 64)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc)
    (nttLog : ℕ) (nxt : Shp) (pos : Fin s.checks → ℕ) (aq uq : Fin s.checks → Fp2) (w point : List Fp2)
    (sc eps : Fp2) (hgw : generatorWeights nttLog s mw nxt (List.ofFn fun q => (pos q, aq q, uq q)) = some w)
    (hk : point.length = kr) (hp : ∀ x ∈ point, x.Canon)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width) (hac : ∀ q, (aq q).Canon ∧ (uq q).Canon)
    (hscC : sc.Canon) (Y : ℕ → K) (Jq : Fin s.checks → Fin (2 ^ s.codeLog)) (hJ : ∀ q, (Jq q : ℕ) = pos q)
    (β : Option (Fin s.checks × Bool) → K) (ε : K) (ρ : ℕ → K)
    (hρ : ∀ j < kr, (point.getD j Fp2.zero).toK U = ρ j) (hsc : sc.toK U = β none) (heps : eps.toK U = ε)
    (ha : ∀ q, (aq q).toK U = β (some (q, false))) (hu : ∀ q, (uq q).toK U = β (some (q, true))) :
    dotK U (firstW s w ts sc eps point) Y
      = ((jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64L A absOf nA dA dH posT rows
          (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
          (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2).childG Pl (some (x, θ))).nextVal ε ρ Y Jq β := by
  have hC := jfJL_C U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64L A absOf nA dA dH posT rows
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2 Pl x
  rw [hx] at hC
  have hT := (congrArg (fun C => firstBatch C θ) hC).trans
    (jfJ_tabJA U hU s hn kr wT tag ioIn ioOut checkOpening Rp hsw hle k acc hal rA rH Q hsrc hrA hrH
      hkr hnw θ hcb hθ)
  exact jfJ_hW U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf _ _ _ hmw hu2 h64 Pl x θ ts hT nttLog nxt pos aq uq w
    point sc eps hgw hk hp hfit hac hscC Y Jq hJ β ε ρ hρ hsc heps ha hu

end HWA

section FinA

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

include hU in
/-- **`BatFinJ.batFin_J` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem batFin_JA (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tgt : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tgt, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (hmw : mw ≤ s.width) (hu2 : 1 + 2 * kr ≤ mw + s.pads) (h64 : s.width < 2 ^ 64)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc)
    (T : Tr) (maskSum : Fp2) (hm0 : canon maskSum = true) (rounds : List (Fp2 × Fp2)) (hkrr : rounds.length = kr)
    (eps : Fp2) (t1 : Tr) (heps : T.challengeFp2 H = (eps, t1)) (point : List Fp2) (ptarget : Fp2) (t2 : Tr)
    (c' : List Fp2) (hfr : foldRounds H rounds [] (maskSum.add (eps.mul tgt)) t1 [] = some (point, ptarget, t2, c'))
    (w2 : List UInt8) (tw : Tr) (posE : List ℕ) (t3 : Tr)
    (hpos : tw.challengeIndices H s.checks (2 ^ s.codeLog) = some (posE, t3)) (hch : 0 < s.checks)
    (t5 : Tr) (label mb : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t6 : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t6))
    (hgl : gens.length = s.checks) (nttLog : ℕ) (nxt : Shp) (wg : List Fp2)
    (hgw : generatorWeights nttLog s mw nxt ps = some wg)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width)
    (hgp : ∀ q : Fin s.checks, (gens.getD q gd0).1 = posE.getD q 0)
    (hTt : ZK60.B6b.firstTarget ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags
      h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U)
    (hF : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
        posT rows xW2 rA rH Q hle k).childG Pl (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
          posT rows xW2 rA rH Q hle k).datB Pl x).V j = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
        posT rows xW2 rA rH Q hle k).uB Pl x j = (gens.getD q gd0).2.2.toK U)
    (hrecv : dotK U (firstW s wg ts sc eps point) ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut
      checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k).gYP Pl w2) = tg.toK U)
    (hdr : List (TItem × Dig))
    (hcx : (jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
      posT rows xW2 rA rH Q hle k).childX hdr = some (x, θ)) :
    ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT
      rows xW2 rA rH Q hle k).childSub Pl).St hdr
      (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw (idxCnt s.checks s.checks))
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
  obtain ⟨hε, hρ, hpq, htg, hβ⟩ := rd_acc U hU hbij s.codeLog kr s.checks (idxCnt s.checks s.checks) hnQ
    ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT
      rows xW2 rA rH Q hle k).gYP Pl) H T maskSum hm0 rounds hkrr tgt eps t1 heps point ptarget t2 c' hfr w2 tw
    (2 ^ s.codeLog) s.checks posE t3 hpos hch rfl rfl rfl t5 label mb gens z sc tg ps t6 hbt hgl
  have hds : (foldDigs H rounds t1).length = kr := by rw [foldDigs_length, hkrr]
  have hgY := y_rd U hbij s.codeLog kr s.checks (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U)
    ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT
      rows xW2 rA rH Q hle k).gYP Pl) id (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2
    (Link.sqDs H tw (idxCnt s.checks s.checks)) mb
    (Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)) hkrr hds
  -- the BAT draws' pairs
  obtain ⟨hsc, hps, -⟩ := draws_rd H t5 label ptarget gens z sc tg ps t6 hbt
  have hdl : ((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)).drop
      1).length = 2 * gens.length := by
    rw [List.length_drop, Link.sqDs_length]
    omega
  have hpl : ps.length = s.checks := by rw [hps, psOf_length gens _ hdl, hgl]
  have hpsq : ∀ q : Fin s.checks, ps.getD q gd0 = ((gens.getD q gd0).1,
      challengeFp2Of (((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1).getD (2 * q) zeroDig),
      challengeFp2Of (((Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1).getD (2 * q + 1) zeroDig)) := by
    intro q
    have hq : (q : ℕ) < gens.length := by omega
    rw [List.getD_eq_getElem?_getD, hps, psOf_getElem gens _ hdl q hq, Option.getD_some]
    congr 1
    simp [List.getD_eq_getElem?_getD, hq]
  -- the fold point
  have hrd : foldRd rounds (foldDigs H rounds t1) [] (maskSum.add (eps.mul tgt)) = some (point, ptarget) := by
    rw [← foldRounds_digs H rounds [] _ t1 [], hfr]
    rfl
  have hpt := foldRd_point rounds _ [] point _ ptarget hrd
  have hk : point.length = kr := by
    rw [hpt, List.nil_append, List.length_map, List.length_take, hds, hkrr, Nat.min_self]
  have hp : ∀ y ∈ point, y.Canon := by
    intro y hy
    rw [hpt, List.nil_append, List.mem_map] at hy
    obtain ⟨d, -, rfl⟩ := hy
    exact canon_challengeFp2Of d
  have hgw' : generatorWeights nttLog s mw nxt (List.ofFn fun q : Fin s.checks =>
      ((ps.getD q gd0).1, (ps.getD q gd0).2.1, (ps.getD q gd0).2.2)) = some wg := by
    rw [show (List.ofFn fun q : Fin s.checks => ((ps.getD q gd0).1, (ps.getD q gd0).2.1, (ps.getD q gd0).2.2)) = ps
      from ofFn_getDL gd0 ps s.checks hpl]
    exact hgw
  have hac : ∀ q : Fin s.checks, (ps.getD q gd0).2.1.Canon ∧ (ps.getD q gd0).2.2.Canon := by
    intro q
    rw [hpsq q]
    exact ⟨canon_challengeFp2Of _, canon_challengeFp2Of _⟩
  have hscC : sc.Canon := by
    rw [hsc]
    exact canon_challengeFp2Of _
  set Jf := jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
    posT rows xW2 rA rH Q hle k with hJf
  set τ := dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2
      (Link.sqDs H tw (idxCnt s.checks s.checks))
    ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) with hτ
  set Rd := ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks (idxCnt s.checks s.checks) hnQ
    (gMJ U) (gRJ U) (Jf.gYP Pl) with hRd
  show ZK60.B6b.rungSt Rd (Jf.childG Pl) (Jf.childDat Pl) (Jf.childX hdr) τ
  rw [hcx]
  have hlen : Rd.k + 3 ≤ τ.length := by
    show kr + 3 ≤ _
    simp [hτ, dRd, hdRd, fRd, hds, hkrr]
  refine fin_of_recv Rd (Jf.childG Pl) (Jf.childDat Pl) (some (x, θ)) τ hlen
    (fun X => dotK U (firstW s wg ts sc eps point) X) id (Jf.gYP Pl w2) (tg.toK U) ?_ hgY hrecv ?_
  · intro X
    exact jfJL_hWA U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA
      dA dH posT rows xW2 hsw hle k acc hal rA rH Q hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
      Pl x hx nttLog nxt (fun q => (ps.getD q gd0).1) (fun q => (ps.getD q gd0).2.1) (fun q => (ps.getD q gd0).2.2)
      wg point sc eps hgw' hk hp hfit hac hscC X (Rd.pos τ)
      (fun q => by rw [hpq q, hpsq q]; exact (hgp q).symm) (Rd.beta τ) (Rd.eps τ) (Rd.rho τ)
      (fun j hj => (hρ j hj).symm) (hβ none).symm hε.symm (fun q => (hβ (some (q, false))).symm)
      (fun q => (hβ (some (q, true))).symm)
  · have hT2 : Rd.tgt ((Jf.childG Pl) (some (x, θ))).rp ((Jf.childDat Pl) (some (x, θ))).T τ = ptarget.toK U := by
      show Rd.tgt ZK60.B6b.quadRound (ZK60.B6b.firstTarget (Jf.datB Pl x).v θ) τ = _
      rw [hTt]
      exact htg
    have hF' : ∀ q : Fin s.checks, (Jf.childG Pl (some (x, θ))).folded (Rd.rho τ) (Jf.datB Pl x).V (Rd.pos τ q)
        = (gens.getD q gd0).2.1.toK U := by
      intro q
      have hL : (Jf.childG Pl (some (x, θ))).L (Rd.rho τ)
          = (Jf.childG Pl (some (x, θ))).L (fun n => (point.getD n Fp2.zero).toK U) :=
        binL_congr _ _ kr _ _ _ _ _ _ fun j hj => hρ j hj
      unfold ZK60.B6b.LaterRung.folded
      rw [hL]
      exact hF q _ (hpq q)
    rw [hT2, show Rd.beta τ = fun o => (betaX s.checks sc ps o).toK U from funext hβ]
    exact tgt_next U hU (Jf.childG Pl (some (x, θ))) H t5 label ptarget gens z sc tg ps t6 hbt s.checks hgl
      (Jf.datB Pl x).V (Jf.uB Pl x) (Rd.rho τ) (Rd.pos τ) hF' (fun q => hUu q _ (hpq q))

end FinA

section AliveA

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

include hU in
/-- **`BatAliveJ.batAlive_J` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem batAlive_JA (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tgt : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tgt, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (hmw : mw ≤ s.width) (hu2 : 1 + 2 * kr ≤ mw + s.pads) (h64 : s.width < 2 ^ 64)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc)
    -- the chain and its cut
    (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (hm2P : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr)
    (hd es ins bat : List (TItem × Dig)) (hhd : hd.length = a₂) (ha2 : 1 ≤ a₂) (ht : tRem W hd = some 0)
    (ht₃ : tRem W (hd ++ es ++ ins) = some 0)
    (T1 : Tr) (h0 : T1.counter = 0) (xT : Fp2)
    (hE : (hd ++ es).drop (a₂ - 1) = (opTrace H T1 (Link.stpsOps (s2 P o xT))).map (keyE kk off))
    (hokS : Link.StpOK (fun c => W (c + off kk)) 0 (s2 P o xT))
    (t4 : Tr) (c3 : UInt64) (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hF3 : ins ++ bat = (opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))).map
      (keyE kk off))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) c3 (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))
    (hins : ins.length = 1 + 2 * s.checks)
    -- the executable's first rung (`batFin_J`'s values at this chain)
    (hm0 : canon o.rung.fold.maskSum = true) (eps : Fp2)
    (heps : (Tr.absorb H (Tr.absorb H T1 (ascii "b6b-source-fold-target") (fpB [xT])) (ascii "b6b-source-fold-mask-sum")
      (fpB [o.rung.fold.maskSum])).challengeFp2 H = (eps, ((Tr.absorb H (Tr.absorb H T1 (ascii "b6b-source-fold-target")
        (fpB [xT])) (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2))
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt))
      ((Tr.absorb H (Tr.absorb H T1 (ascii "b6b-source-fold-target") (fpB [xT])) (ascii "b6b-source-fold-mask-sum")
        (fpB [o.rung.fold.maskSum])).squeeze H).2 [] = some (point, ptarget, t2, c'))
    (posE : List ℕ) (t3 : Tr)
    (hpos : ((runOps H ((Tr.absorb H (Tr.absorb H T1 (ascii "b6b-source-fold-target") (fpB [xT]))
        (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2
        (Link.stpsOps (foldStps (foldAb o)))).absorb H (ascii "b6b-bind-w2-before-old-positions")
        o.rung.w2Root.toList).challengeIndices H s.checks (2 ^ s.codeLog) = some (posE, t3))
    (hch : 0 < s.checks) (z : Bool) (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t6 : Tr)
    (hbt : draws H (runOps H t4 (Link.stpsOps (t3Stps pt gens))) (ascii "b6b-w2-bat-weights") ptarget gens z
      = some (sc, tg, ps, t6))
    (hgl : gens.length = s.checks) (nttLog : ℕ) (nxt : Shp) (wg : List Fp2)
    (hgw : generatorWeights nttLog s mw nxt ps = some wg)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width)
    (hgp : ∀ q : Fin s.checks, (gens.getD q gd0).1 = posE.getD q 0)
    (hTt : ZK60.B6b.firstTarget ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags
      h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U)
    (hF : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
        posT rows xW2 rA rH Q hle k).childG Pl (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
          posT rows xW2 rA rH Q hle k).datB Pl x).V j = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
        posT rows xW2 rA rH Q hle k).uB Pl x j = (gens.getD q gd0).2.2.toK U)
    (hrecv : dotK U (firstW s wg ts sc eps point) ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut
      checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k).gYP Pl o.rung.w2Root.toList) = tg.toK U)
    (hcx : (jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
      posT rows xW2 rA rH Q hle k).childX hd = some (x, θ)) :
    rdAlive W ((jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA
      dH posT rows xW2 rA rH Q hle k).batJ (hd ++ es ++ ins).length (jfBatLab kk) Pl) (hd ++ es ++ ins ++ bat) := by
  set Jf := jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH
    posT rows xW2 rA rH Q hle k with hJf
  obtain ⟨hRn, hRm, hRl0, hRlf, hRlW, hRw, hRwJ⟩ := jfJ_rdH U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf Jf.datB Jf.uB
    Jf.gYP
  obtain ⟨hBn, hBm, hBl, hBw⟩ := jfJ_rdB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf Jf.datB Jf.uB Jf.gYP
    (jfBatLab kk)
  -- the head's reading
  have hesd : (hd ++ es ++ []).drop (a₂ - 1 + 1) = es := by
    rw [List.append_nil, show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]
  have hcH := readH H Jf.R₂h W kk off T1 h0 P o xT kr hkrr (hd ++ es) [] (a₂ - 1) hE hokS hRn hRm hRl0 hRlf hRlW
    hRw (hRwJ.trans hm2P.symm)
  rw [hesd, show (hd ++ es).drop (a₂ - 1 + 1) = es by
    rw [show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]] at hcH
  set T1' := T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT]) with hT1'
  have he1 : es = (opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE kk off) := by
    have h1 : es = ((hd ++ es).drop (a₂ - 1)).drop 1 := by
      rw [List.drop_drop, show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]
    rw [h1, hE, s2_rsH, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "b6b-source-fold-target") (fpB [xT]) :: Link.stpsOps (rdStps (rsH P o)))).map
      (keyE kk off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  -- the BAT's reading
  have hab : AbOnly (t3Stps pt gens) := fun s' hs' => abOnly_t3 pt gens s' (List.mem_append_left _ hs')
  have hl3 : (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).length = 1 + 2 * s.checks := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3Stps_length, hgl]
  set t4' := runOps H t4 (Link.stpsOps (t3Stps pt gens)) with ht4'
  have hbat : bat = (opTrace H t4' (Link.stpsOps (rdStps (rsB (1 + 2 * s.checks))))).map (keyE kk off) := by
    have h1 : bat = (ins ++ bat).drop (1 + 2 * s.checks) := by rw [List.drop_left' hins]
    rw [h1, hF3, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStps_rsB]
  have hcB := readB H (Jf.R₃ (jfBatLab kk)) W kk off t4 c3 hc4 pt gens (1 + 2 * s.checks) (by rw [hgl])
    (ins ++ bat) 0 (by rw [List.drop_zero]; exact hF3) hok3 hBn hBm hBl hBw
  rw [Nat.zero_add, show (ins ++ bat).drop (1 + 2 * s.checks) = bat by rw [List.drop_left' hins]] at hcB
  -- the child's state on the two readings
  have hs := batFin_JA U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf
    nA dA dH posT rows xW2 rA rH Q hle k hsw H acc hal hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
    Pl x hx (T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])) o.rung.fold.maskSum hm0
    o.rung.fold.rounds hkrr eps _ heps point ptarget t2 c' hfr o.rung.w2Root.toList _ posE t3 hpos hch t4'
    (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u") gens z sc tg ps t6 hbt hgl nttLog nxt wg hgw
    hfit hgp hTt hF hUu hrecv hd hcx
  have hrd : rdOut (rsH P o) es ++ rdOut (rsB (1 + 2 * s.checks)) bat
      = hdRd (fpB [o.rung.fold.maskSum])
          ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).1
          o.rung.fold.rounds
          (foldDigs H o.rung.fold.rounds
            ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2)
          o.rung.w2Root.toList
          (Link.sqDs H ((runOps H ((T1'.absorb H (ascii "b6b-source-fold-mask-sum")
              (fpB [o.rung.fold.maskSum])).squeeze H).2 (Link.stpsOps (foldStps (foldAb o)))).absorb H
            (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H (t4'.absorb H (ascii "b6b-w2-bat-weights")
            (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))] := by
    conv_lhs => rw [he1, hbat]
    rw [rdH_exec H kk off P o T1', rdB_exec H kk off (1 + 2 * s.checks) t4', hm2P, hgl]
  have hl : (rdOut (rsH P o) es).length = kr + 2 := by rw [rdOut_length, rsH_length, hkrr]
  have hal := split_alive W (Jf.childSub Pl) (kr + 2) (fun _ => true) (fun _ => jfBatLab kk) hd es ins bat hhd ht ht₃
    hcH hl hcB (by rw [hrd]; exact hs)
  exact hal

end AliveA

section ChainA

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
  (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ P.G.a.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

/-- J's first-rung instance at J's windows (`a₁ = i0J`, `a₂ = n1J + 1`, key `K_open`, `kr = G.k`, `wT`, `mw = uWords`). -/
local notation "jJI" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1) (some P.kOpen)
  xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])


include hU in
/-- **`BatChainJ.batChain_J` on the alignment `hal`** (in place of the slot phase's acceptance at W16R2's header). -/
theorem batChain_JA (hsw : P.G.a.width = shieldA.width) (acc : Acc)
    (hal : ∀ y ∈ ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc, ClaimAlJ 14 y.2)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    -- the tower verifier's acceptance (`win_exec`'s premises) and the head count
    (C : BlockCfg) (nttLog : ℕ) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr)
    (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hv : towerVerify (liftH G) tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (point : List Fp2) (ptarget : Fp2) (posE : List ℕ)
      (gens : List (ℕ × Fp2 × Fp2)) (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (wg : List Fp2),
      claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (∃ tb, drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
      ∧ (∃ t2, (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G
          (ctxTr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
            (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2)
        ∧ ∃ t3 c', foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
        ∧ ∃ t4, (t3.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          (liftH G) P.G.a.checks P.G.a.domain = some (posE, t4)
        ∧ oldCols (liftH G) tags P.G o.aRoot o.hRoot point posE o.rung.cols = some gens
        ∧ ∃ t5, draws (liftH G) (blockT3 (liftH G) t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z
          = some (sc, tg, ps, t5))
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg
      ∧ ∀ (Pl : List (QB L × Dig)) (x : SxJ), x.2.2 = acc →
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          ((jJI).childG Pl (some (x, bdTh U P.wT ws))).folded (fun i => (point.getD i Fp2.zero).toK U)
            ((jJI).datB Pl x).V j = (gens.getD q gd0).2.1.toK U) →
        (∀ (q : Fin P.G.a.checks) (j : Fin (2 ^ P.G.a.codeLog)), (j : ℕ) = posE.getD q 0 →
          (jJI).uB Pl x j = (gens.getD q gd0).2.2.toK U) →
        dotK U (firstW P.G.a wg ts sc eps point) ((jJI).gYP Pl o.rung.w2Root.toList) = tg.toK U →
        (jJI).childX ((jXC).take (n1J pr P o + 1)) = some (x, bdTh U P.wT ws) →
        rdAlive W ((jJI).batJ (n1J pr P o + n2J P o + P.wB) (jfBatLab (some P.kOpen)) Pl) (jXC) := by
  obtain ⟨ws, tb, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, hwc, hkrr, hch, hm0, hlen, hgw⟩ := win_execX domain pr R L off W hW hW64 hs hL G tags P o C nttLog
      expand outer bytes t' hkO hGg hzB houter hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx
      hgeo h2ok h2fit h3ok h3fit hv
  refine ⟨ws, tgt, ts, eps, point, ptarget, pos, gens, sc, tg, ps, wg, hcb, ⟨tb, hws⟩,
    ⟨t2, heps, t3, c', hfr, t4, hpos, hold, t5, hbt⟩, hgw, ?_⟩
  intro Pl x hx hF hUu hrecv hcx
  -- counts on acceptance
  have hplen : pos.length = P.G.a.checks := by
    rw [challengeIndices_idxOf (liftH G) _ _ _ pos t4 hch hpos, Link.idxOf_length, Link.sqDs_length]
    have := (idxCnt_bounds P.G.a.checks P.G.a.checks hch (by omega)).1
    omega
  have hgl : gens.length = P.G.a.checks := by
    rw [oldCols_length (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, ← hlen, min_self, hplen]
  have hwB' : P.wB = 1 + 2 * P.G.a.checks := by rw [hwB, ← hlen, hplen]
  -- the positions' transcript (before rewriting `t2`)
  have h4 := exec_seg2 (liftH G) domain pr P o (anchorPre (liftH G) P.kOpen pk)
    (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen) tgt eps t2 heps (point, ptarget, t3, c') hfr pos
    t4 hpos hm2
  have hc4 : t4.counter = UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2) := by
    rw [h4]
    exact seg2Tr_counter (liftH G) domain pr P o _ _ tgt
  -- the chain
  have hok := segOK_J R L pr off W hW hW64 P.key domain hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit
  have hC1 := len_seg1 R L pr off W hW hW64 P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo
  have hC2 := len_seg2 R L off W hW hW64 P o tgt (h2ok tgt) (h2fit tgt)
  have hX : (jXC) = ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
      ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap
          (stepsK R L off W hW hW64).items)).map (toTE (toTK R L off)) := by
    unfold cChain
    rw [adaptHeads_J R L pr off W hW hW64 P.key domain hs hL G P o n hl hok, segHeads_J3,
      tau3_eq domain pr R L off W hW hW64 hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo ws tb hws tgt ts hcb
        (h2ok tgt) (h2fit tgt),
      tgtJ_seg1 R L off W hW hW64 domain hs hL G pr P o h1ok h1fit (n1J pr P o) (by unfold n1J; omega) ws tb hws tgt
        ts hcb,
      List.flatMap_append, List.flatMap_append, ChainEnc.chainFrom_append, ChainEnc.chainFrom_append]
  have hl1 : ((nestEncB R P.key domain hs L hL).chainFrom G []
      ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).length = n1J pr P o := by
    rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add, hC1]
  have hl2 : ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
      ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)).length = n1J pr P o + n2J P o := by
    rw [ChainEnc.chainFrom_length, hl1, hC2]
  obtain ⟨e3, he3, -⟩ := ChainEnc.chainFrom_eq_append (nestEncB R P.key domain hs L hL) G
    ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap (stepsK R L off W hW hW64).items)
    ((nestEncB R P.key domain hs L hL).chainFrom G
      ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
      ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
  have h3a := tRem_a3_acc domain pr R L off W hW hW64 hs hL G tags P o C nttLog expand outer bytes t' hkO hGg hzB houter
    hwT pk hpk hsq hpA hpC hpF hdec hm2 hwB n hl hok h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hv
  have ht := tRem_a2J R L off P.key domain hs hL W hW hW64 pr G P o n hl hok h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2fit
  have hn2 : 3 ≤ n2J P o := by unfold n2J; omega
  -- the cut pieces
  have hsplit1 : (jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      = (jXC).take (n1J pr P o + n2J P o) := by
    have e1 : ((jXC).take (n1J pr P o + n2J P o)).take (n1J pr P o + 1) = (jXC).take (n1J pr P o + 1) := by
      rw [List.take_take]
      congr 1
      omega
    rw [← e1, List.take_append_drop]
  have hsplit2 : (jXC).take (n1J pr P o + n2J P o) ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB
      = (jXC).take (n1J pr P o + n2J P o + P.wB) := List.take_add.symm
  have hhd : ((jXC).take (n1J pr P o + 1)).length = n1J pr P o + 1 := by
    rw [List.length_take]
    omega
  have hins : (((jXC).drop (n1J pr P o + n2J P o)).take P.wB).length = 1 + 2 * P.G.a.checks := by
    rw [List.length_take, List.length_drop]
    omega
  have hidx : ((jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB).length = n1J pr P o + n2J P o + P.wB := by
    rw [hsplit1, hsplit2, List.length_take]
    omega
  have hall : (jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)
      ++ ((jXC).drop (n1J pr P o + n2J P o)).take P.wB ++ ((jXC).drop (n1J pr P o + n2J P o)).drop P.wB = jXC := by
    rw [hsplit1, List.append_assoc, List.take_append_drop, List.take_append_drop]
  -- segment 2's trace
  have hE : ((jXC).take (n1J pr P o + 1) ++ ((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1)).drop
      (n1J pr P o + 1 - 1) = (opTrace (liftH G) (seg1Tr domain pr (liftH G) P o (anchorPre (liftH G) P.kOpen pk)
        (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
        (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (Link.stpsOps (s2 P o tgt))).map
        (keyE (some P.kOpen) off) := by
    have h2s := (seg2_state R L off W hW hW64 domain hs hL G pr P o (anchorPre (liftH G) P.kOpen pk)
      (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen) (anchorPre_key (liftH G) P.kOpen pk) rfl rfl
      (anchorPre_counter (liftH G) P.kOpen pk) rfl rfl hpA hpC hpF h1ok h1fit hfA hfC hfF hcnt hctx hgeo tgt (h2ok tgt)
      (h2fit tgt)).2
    rw [hl1] at h2s
    rw [hsplit1, Nat.add_sub_cancel, hX, ← List.map_take, he3, List.take_left' hl2, ← List.map_drop]
    exact h2s
  -- segment 3's trace
  have hF3 : ((jXC).drop (n1J pr P o + n2J P o)).take P.wB ++ ((jXC).drop (n1J pr P o + n2J P o)).drop P.wB
      = (opTrace (liftH G) t4 (Link.stpsOps (t3Stps ptarget gens ++ batStps (1 + 2 * P.G.a.checks)))).map
        (keyE (some P.kOpen) off) := by
    obtain ⟨-, hw2⟩ := hwc
    rw [hl2, hwB'] at hw2
    rw [List.take_append_drop, hX, ← List.map_drop]
    exact hw2
  -- the executable's values in `batAlive_J`'s forms
  rw [firstStart_seg (liftH G) domain pr P o _ _ tgt] at heps
  have ht2 : t2 = ((Tr.absorb (liftH G) (Tr.absorb (liftH G) (seg1Tr domain pr (liftH G) P o
      (anchorPre (liftH G) P.kOpen pk) (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen)
      (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen)) (ascii "b6b-source-fold-target") (fpB [tgt]))
      (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze (liftH G)).2 :=
    (congrArg Prod.snd heps).symm
  subst ht2
  have hft := foldRounds_tr (liftH G) _ _ _ _ _ _ hfr
  dsimp only at hft
  rw [hft] at hpos
  rw [blockT3_ops] at hbt
  have hcb' : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (36, o.src.h)] ws = some (tgt, ts) := by
    rw [← hrows]
    exact hcb
  have hTt := ZK60.Lib.SegmentRun.JTowerSound.TgtValJ.hTt_J U hU tag ioIn ioOut checkOpening Rp hbij P.G.a hn hnQ
    P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1) (some P.kOpen) xOf tags h64L A absOf nA dA dH posT rows xW2
    rA rH Q hle k acc hsrc hnw (bdTh U P.wT ws) hcb' (fun q => rfl) Pl x hx
  have hbal := batAlive_JA U hU hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
    (some P.kOpen) xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA dA dH posT rows xW2 rA rH Q hle k hsw
    (liftH G) acc hal hsrc hrA hrH hkr hnw (bdTh U P.wT ws) hcb' (fun q => rfl) hmw hu2 h64 Pl x hx off P o
    hm2 hkrr ((jXC).take (n1J pr P o + 1)) (((jXC).take (n1J pr P o + n2J P o)).drop (n1J pr P o + 1))
    (((jXC).drop (n1J pr P o + n2J P o)).take P.wB) (((jXC).drop (n1J pr P o + n2J P o)).drop P.wB) hhd (by omega) ht
    (by rw [hsplit1, hsplit2]; exact h3a.1) _ (seg1Tr_counter domain pr (liftH G) P o _ _ _ rfl) tgt hE (h2ok tgt) t4
    _ hc4 ptarget gens hF3 (by rw [← hwB']; exact h3ok ptarget gens) hins hm0 eps heps point ptarget _ c' hfr pos t4 hpos
    hch P.z sc tg ps t5 hbt hgl nttLog P.G.w2 wg hgw hfit
    (hgp_of_oldCols (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold P.G.a.checks hgl) hTt hF hUu
    hrecv hcx
  rw [hidx, hall] at hbal
  exact hbal

end ChainA

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): a part at offset `0` of log size `14` is aligned
to rows of `2^14` words; failure fixture: at offset `1` it is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (14 : ℕ) ≤ 14
  honestAccepts _ := PartAlJ 14 ({ offset := 0, logSize := 14, coef := Fp2.zero, point := [] } : Block.ZPart)
    ∧ ¬ PartAlJ 14 ({ offset := 1, logSize := 14, coef := Fp2.zero, point := [] } : Block.ZPart)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), le_rfl, by unfold PartAlJ; decide, by unfold PartAlJ; decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.HalJ
