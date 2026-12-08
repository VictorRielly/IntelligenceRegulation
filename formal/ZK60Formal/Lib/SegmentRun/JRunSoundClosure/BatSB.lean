/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, the BAT member at S, part 5:
**the BAT member on the tower root `c_T` alive on a chain cut, at the generic column extractor** (`BatAlCt`'s twin at
`BatSC.jfIG`).

`BatAlCt.batAlive_Ct` reads the first rung at `BatFinJ.jfI` (v1's two-query leaf); its proof reads the first rung
only through its rounds, its child, `batFin_JA` and the statement bridge. Here:

* **`batAlive_CtG`**: `batAlive_Ct` at `BatSC.jfIG cxr` (every column extractor; S: `BatRX.cxSR`), from
  `BatSH.batFin_JAG`; `BatAlCt.childG_agree` and `cRd_app_frozen` are generic and applied unchanged.

The statement is word for word the v1 original with `jfI` replaced by `jfIG cxr` (the H lane count `nH` added); no
premise carries a conclusion; no rekey fit; no probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatAlCt`'s (the frozen reader on a nonempty trailing list; failure
control: the same reader that has read no round is not frozen).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatAlCt
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSB

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (ClaimAlJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL childT batCt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry (childT_St_of)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatAlCt (childG_agree cRd_app_frozen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSH (batFin_JAG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG)

/-! ## The BAT member on `c_T` alive, every extractor -/

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (cxr : Role → ColEx L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA nH dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  {δ : Type} (Ac : OC (QB L) Dig δ) (iP iA f : ℕ) (lbl : List UInt8)

/-- J's first-rung instance at the generic extractor (`BatSC.jfIG`, the twin of `BatAliveJ`'s `jfI`). -/
local notation "jJI" => jfIG U hbij cxr s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp A
  absOf nA nH dA dH posT rows xW2 rA rH Q hle k

include hU in
/-- **THE BAT MEMBER ON `c_T` IS ALIVE** on `hd ++ es ++ ins ++ (bat ++ Z)` (module header): `batAlive_J`'s cut and
executable facts at the head's window `aT`, plus the statement bridge `hm`, `hrun`, `hcx`, `hdc`, `huc`. -/
theorem batAlive_CtG (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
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
    -- the `c_T` chain and its cut
    (P : JSegP) (o : JHd) (hm2P : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr)
    (hd es ins bat Z : List (TItem × Dig)) (aT : ℕ) (hhd : hd.length = aT) (ha2 : 1 ≤ aT)
    (ht : tRem W hd = some 0) (ht₃ : tRem W (hd ++ es ++ ins) = some 0)
    (T1 : Tr) (h0 : T1.counter = 0) (xT : Fp2)
    (hE : (hd ++ es).drop (aT - 1) = (opTrace H T1 (Link.stpsOps (s2 P o xT))).map (keyE kk off))
    (hokS : Link.StpOK (fun c => W (c + off kk)) 0 (s2 P o xT))
    (t4 : Tr) (c3 : UInt64) (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hF3 : ins ++ bat = (opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))).map
      (keyE kk off))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) c3 (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))
    (hins : ins.length = 1 + 2 * s.checks)
    -- the executable's first rung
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
    (hTt : ZK60.B6b.firstTarget ((jJI).datB Pl x).v θ = tgt.toK U)
    (hF : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      ((jJI).childG Pl (some (x, θ))).folded (fun n => (point.getD n Fp2.zero).toK U)
        ((jJI).datB Pl x).V j = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ (q : Fin s.checks) (j : Fin (2 ^ s.codeLog)), (j : ℕ) = posE.getD q 0 →
      (jJI).uB Pl x j = (gens.getD q gd0).2.2.toK U)
    (hrecv : dotK U (firstW s wg ts sc eps point) ((jJI).gYP Pl o.rung.w2Root.toList) = tg.toK U)
    -- the statement bridge along the parent message
    (m : List UInt8) (hm : ctMsg lbl hd = some m) (hN : List (TItem × Dig))
    (hrun : stM (jJI) R Ks off st hinj hst Ac iP iA f lbl Pl m = (jJI).childX hN)
    (hcx : (jJI).childX hN = some (x, θ))
    (hdc : (jJI).datB (cutL Ac lbl Pl m) x = (jJI).datB Pl x)
    (huc : (jJI).uB (cutL Ac lbl Pl m) x = (jJI).uB Pl x) :
    rdAlive W (batCt (jJI) R Ks off st hinj hst Ac iP iA f lbl aT (hd ++ es ++ ins).length (jfBatLab kk) Pl)
      (hd ++ es ++ ins ++ (bat ++ Z)) := by
  set Jf := jJI with hJf
  obtain ⟨hRn, hRm, hRl0, hRlf, hRlW, hRw, hRwJ⟩ := jfJ_rdH U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf Jf.datB Jf.uB
    Jf.gYP
  obtain ⟨hBn, hBm, hBl, hBw⟩ := jfJ_rdB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf Jf.datB Jf.uB Jf.gYP
    (jfBatLab kk)
  -- the head's reading
  have hesd : (hd ++ es ++ []).drop (aT - 1 + 1) = es := by
    rw [List.append_nil, show aT - 1 + 1 = aT by omega, List.drop_left' hhd]
  have hcH := readH H Jf.R₂h W kk off T1 h0 P o xT kr hkrr (hd ++ es) [] (aT - 1) hE hokS hRn hRm hRl0 hRlf hRlW
    hRw (hRwJ.trans hm2P.symm)
  rw [hesd, show (hd ++ es).drop (aT - 1 + 1) = es by
    rw [show aT - 1 + 1 = aT by omega, List.drop_left' hhd]] at hcH
  set T1' := T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT]) with hT1'
  have he1 : es = (opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE kk off) := by
    have h1 : es = ((hd ++ es).drop (aT - 1)).drop 1 := by
      rw [List.drop_drop, show aT - 1 + 1 = aT by omega, List.drop_left' hhd]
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
  have hcBZ := cRd_app_frozen (Jf.R₃ (jfBatLab kk)) W bat Z hcB (by
    rw [rdOut_length]
    show kr + 3 - (kr + 2) ≤ (rsB (1 + 2 * s.checks)).length
    simp [rsB])
  -- the child's state on the bind header `hN`
  have hs := batFin_JAG U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp cxr A absOf
    nA nH dA dH posT rows xW2 rA rH Q hle k hsw H acc hal hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
    Pl x hx (T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])) o.rung.fold.maskSum hm0
    o.rung.fold.rounds hkrr eps _ heps point ptarget t2 c' hfr o.rung.w2Root.toList _ posE t3 hpos hch t4'
    (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u") gens z sc tg ps t6 hbt hgl nttLog nxt wg hgw
    hfit hgp hTt hF hUu hrecv hN hcx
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
  -- the state on `c_T`'s header is the child's on `hN`
  obtain ⟨hG, hD⟩ := childG_agree Jf (cutL Ac lbl Pl m) Pl x θ hdc huc
  have hT := childT_St_of Jf R Ks off st hinj hst Ac iP iA f lbl aT Pl Pl hd hN m
    (rdOut (rsH P o) es ++ rdOut (rsB (1 + 2 * s.checks)) bat) hm hrun (by rw [hcx]; exact hG)
    (by rw [hcx]; exact hD) rfl
  exact split_alive W (childT Jf R Ks off st hinj hst Ac iP iA f lbl aT Pl) (kr + 2) (fun _ => true)
    (fun _ => jfBatLab kk) hd es ins (bat ++ Z) hhd ht ht₃ hcH hl hcBZ (by rw [hT, hrd]; exact hs)

end Alive

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatAlCt`'s (the frozen reader on a nonempty trailing list;
failure control: the same reader that has read no round is not frozen). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatAlCt.nonVacuitySpec.Fixture
  premises x := BatAlCt.nonVacuitySpec.premises x
  honestAccepts x := BatAlCt.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatAlCt.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSB
