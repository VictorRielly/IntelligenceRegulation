/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 4:
**the first rung's final state and the BAT round alive, on the alignment, at the generic column extractor**
(`HalJ`'s twins at `BatSC.jfIG`).

`HalJ.jfJL_hWA`, `batFin_JA` and `batAlive_JA` read the first rung at `BatFinJ.jfI` (v1's two-query leaf). Their
proofs read the first rung only through its rounds, its child and its tables' `C` component (`FirstJ.jfJL_C`); here
the same statements at `BatSC.jfIG cxr` (every column extractor `cxr`; S: `BatRX.cxSR`), with `BatSC.jfJLG_C` in place
of `jfJL_C`:

* **`jfJLG_hWA`**: the weights premise `hW` at `jfIG`, on the alignment `hal`;
* **`batFin_JAG`**: the child's final state on the head's and the BAT's reading of the executable's accepting first
  rung;
* **`batAlive_JAG`**: the BAT round alive on `hd ++ es ++ ins ++ bat`.

Every statement is word for word its v1 original with `jfI` replaced by `jfIG cxr` (the H lane count `nH` added); no
premise carries a conclusion; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `HalJ`'s (a part at offset `0` of log size `14` is aligned to rows of
`2^14` words; failure fixture: at offset `1` it is not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSH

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
open ZK60.Lib.SegmentRun.JTowerSound.HalJ (jfJ_tabJA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG jfJLG_C)

section HWA

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)


variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

include hU in
/-- **`HalJ.jfJL_hWA` at the generic extractor** (`FirstJ.jfJL_hW` on the alignment `hal`) (in place of the slot phase's acceptance at W16R2's header). -/
theorem jfJLG_hWA (cxr : Role → ColEx L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA nH dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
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
      = ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
          posT rows xW2 rA rH Q hle k).childG Pl (some (x, θ))).nextVal ε ρ Y Jq β := by
  have hC := jfJLG_C U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf A absOf nA nH dA dH posT rows xW2
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) Pl x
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
variable (cxr : Role → ColEx L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA nH dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

include hU in
/-- **`HalJ.batFin_JA` at the generic extractor** (`BatFinJ.batFin_J` on the alignment `hal`) (in place of the slot phase's acceptance at W16R2's header). -/
theorem batFin_JAG (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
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
    (hTt : ZK60.B6b.firstTarget ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U)
    (hF : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
        posT rows xW2 rA rH Q hle k).childG Pl (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
          posT rows xW2 rA rH Q hle k).datB Pl x).V j = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
        posT rows xW2 rA rH Q hle k).uB Pl x j = (gens.getD q gd0).2.2.toK U)
    (hrecv : dotK U (firstW s wg ts sc eps point) ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut
      checkOpening Rp A absOf nA nH dA dH posT rows xW2 rA rH Q hle k).gYP Pl w2) = tg.toK U)
    (hdr : List (TItem × Dig))
    (hcx : (jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
      posT rows xW2 rA rH Q hle k).childX hdr = some (x, θ)) :
    ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH posT
      rows xW2 rA rH Q hle k).childSub Pl).St hdr
      (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw (idxCnt s.checks s.checks))
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
  obtain ⟨hε, hρ, hpq, htg, hβ⟩ := rd_acc U hU hbij s.codeLog kr s.checks (idxCnt s.checks s.checks) hnQ
    ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH posT
      rows xW2 rA rH Q hle k).gYP Pl) H T maskSum hm0 rounds hkrr tgt eps t1 heps point ptarget t2 c' hfr w2 tw
    (2 ^ s.codeLog) s.checks posE t3 hpos hch rfl rfl rfl t5 label mb gens z sc tg ps t6 hbt hgl
  have hds : (foldDigs H rounds t1).length = kr := by rw [foldDigs_length, hkrr]
  have hgY := y_rd U hbij s.codeLog kr s.checks (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U)
    ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH posT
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
  set Jf := jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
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
    exact jfJLG_hWA U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp cxr A absOf nA nH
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
variable (cxr : Role → ColEx L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA nH dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

include hU in
/-- **`HalJ.batAlive_JA` at the generic extractor** (`BatAliveJ.batAlive_J` on the alignment `hal`) (in place of the slot phase's acceptance at W16R2's header). -/
theorem batAlive_JAG (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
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
    (hTt : ZK60.B6b.firstTarget ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH posT rows xW2 rA rH Q hle k).datB Pl x).v θ = tgt.toK U)
    (hF : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
        posT rows xW2 rA rH Q hle k).childG Pl (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
          posT rows xW2 rA rH Q hle k).datB Pl x).V j = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
        posT rows xW2 rA rH Q hle k).uB Pl x j = (gens.getD q gd0).2.2.toK U)
    (hrecv : dotK U (firstW s wg ts sc eps point) ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut
      checkOpening Rp A absOf nA nH dA dH posT rows xW2 rA rH Q hle k).gYP Pl o.rung.w2Root.toList) = tg.toK U)
    (hcx : (jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
      posT rows xW2 rA rH Q hle k).childX hd = some (x, θ)) :
    rdAlive W ((jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA
      dH posT rows xW2 rA rH Q hle k).batJ (hd ++ es ++ ins).length (jfBatLab kk) Pl) (hd ++ es ++ ins ++ bat) := by
  set Jf := jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A absOf nA nH dA dH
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
  have hs := batFin_JAG U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp cxr A absOf
    nA nH dA dH posT rows xW2 rA rH Q hle k hsw H acc hal hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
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
/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `HalJ`'s (a part at offset `0` of log size `14` is aligned to rows
of `2^14` words; failure fixture: at offset `1` it is not). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JTowerSound.HalJ.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JTowerSound.HalJ.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JTowerSound.HalJ.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JTowerSound.HalJ.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSH
