/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (1): **the BAT round is alive on J's
accepting chain**, `rdAlive (batJ a₃ labB P)` at J's instance `jfI` (`jfJL` at the closure lane's tables), on a chain
cut as `hd ++ es ++ ins ++ bat`:

* `hd`, the header up to the head's window `a₂` (its last entry `firstStartT`'s target absorb), whole steps (`ht`);
* `es`, the head's `kr + 2` rounds: segment 2's keyed trace after the target absorb (`hE`, from a transcript at counter
  `0`), read by `ReadJ.readH` and written out by `RdExec.rdH_exec`;
* `ins`, `blockT3`'s `wB` absorbs, and `bat`, the BAT label absorb and its `wB` squeezes: segment 3's keyed trace
  (`hF3`), the BAT round read by `ReadJ.readB` and written out by `RdExec.rdB_exec`; the window `a₃ = |hd ++ es ++ ins|`
  is at a step's end (`ht₃`);

then `First3.split_alive` with the child's state from `BatFinJ.batFin_J` (the reading's values are the executable's).

The chain's cut facts (`hhd`, `ht`, `ht₃`, `hins`), the two trace identities (`hE`, `hF3`) and their fits (`hokS`,
`hok3`) are the forms `CutWin.tRem_a2J`, `CutAcc.tRem_a3_acc` and `WinExec.win_exec`'s `WinC` deliver; `hm2P` is the
segment parameters' position count at J's shape; the remaining premises are `batFin_J`'s (named links `hx`, `hgp`,
`hTt`, `hF`, `hUu`, `hrecv`, `hcx`). No premise carries the conclusion.

No probability bound. Witness `nonVacuity`: the BAT label `jfBatLab` starts with the key byte (`0` at no key, `1` at the
key `zeroDig`; failure fixture: the label at another key differs).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatFinJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF gP)

/-- **The BAT round's keyed label.** -/
def jfBatLab (kk : Option Dig) : List UInt8 := keyBytes kk ++ ascii "b6b-w2-bat-weights"

section Alive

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
/-- **The BAT round is alive on J's accepting chain** `hd ++ es ++ ins ++ bat` (module header), at the window
`a₃ = |hd ++ es ++ ins|` and the BAT label `jfBatLab kk`. -/
theorem batAlive_J (hsw : s.width = shieldA.width) (H : HIn → Dig) (core : Core) (t0 : Tr) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (t0' : Tr)
    (hacc : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t0 = .ok (bga, rs, acc, t0'))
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
  have hs := batFin_J U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf
    nA dA dH posT rows xW2 rA rH Q hle k hsw H core t0 bga rs acc t0' hacc hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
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

end Alive

/-- The component's non-vacuity (gate convention): the BAT label at no key starts with the no-key byte `0`, and at the
key `zeroDig` with the key byte `1` (failure fixture: the tail reader's label at another key differs). The module proves
an implication, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := keyBytes none = [0]
  honestAccepts _ := (jfBatLab none).headD 7 = 0 ∧ (jfBatLab (some zeroDig)).headD 7 = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ
