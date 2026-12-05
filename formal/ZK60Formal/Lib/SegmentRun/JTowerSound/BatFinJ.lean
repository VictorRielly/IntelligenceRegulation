/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (1) (the BAT's `rdAlive`, its state
half): **the first rung's final state holds on J's accepting run**, at J's instance `jfJL` with the closure lane's
tables read through the extended layouts (`jfI`).

The BAT tail's state (`First3.tailSub`) is the child's state `rungSt` of the head's reading followed by the BAT's.
On the executable's accepting first rung that reading is `hdRd .. ++ [BAT]` (`ReadJ.readH`/`readB`,
`RdExec.rdH_exec`/`rdB_exec`), and here its `rungSt` is shown, at the statement `some (x, θ)` the child reads off its
header (`hcx`), from `TgtNext.fin_of_recv` with

* `hW` from `FirstJ.jfJL_hW` (the receiver's claim on every next message is the model's `nextVal`), its reading links
  from `RdAcc.rd_acc` (`ε`, the fold points, the positions, the BAT draws are the executable's), its generator list
  the BAT draws' pairs (`ofFn_getDL`), canonical (`canon_challengeFp2Of`), the fold point's length and canonicity
  from `foldRd_point`;
* `hgY` from `RdExec.y_rd` (the reading's next message is the W2 reader `gYP` at the W2 message bytes);
* `hrecv` NAMED: the receiver's claim at that message is the BAT's target (`W2GoodB`'s claim, outside the W2 event);
* `htgt` from `RdAcc.rd_acc` (the running target) and `TgtNext.tgt_next` (the BAT's target is `nextTgt`), with the
  column links `hF`/`hUu` NAMED in the form `Vx.vxJ_folded_of_auth` gives them (at the fold point read in `K`, the
  folded value depends only on the first `kr` points: `binL_congr`), the BAT pairs' positions `hgp` (the opened
  positions) and the bind's target `hTt` (the batched target `firstTarget` of the bind's values at the draws is the
  executable's `claimBatch` target).

Named links (each a value identity of the executable's run or an extraction fact, none the conclusion): `hx`
(`jfJL_hW`'s), `hgp`, `hTt`, `hF`, `hUu`, `hrecv`, `hcx`.

No probability bound. Witness `nonVacuity`: `ofFn_getDL` at a list of length `2` rebuilds it, while at a list of length
`3` read on two indices it does not (failure fixture: the length premise is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.TgtNext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BatFinJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights keyBytes Role claimBatch draws foldRounds BlockSrc canon)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. Two generic facts -/

/-- **A list of length `n` is the list of its first `n` entries.** -/
theorem ofFn_getDL {α : Type} (d : α) (l : List α) (n : ℕ) (hl : l.length = n) :
    List.ofFn (fun q : Fin n => l.getD q d) = l := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD]

/-- **A binary rung's fold weights read only the first `k` points.** -/
theorem binL_congr {E ι μ ν : Type} [Field E] [Fintype μ] (enc : (μ → E) →ₗ[E] (ι → E)) (e k : ℕ)
    (Wt : (Fin k → Bool) → μ → E) (uw : (μ → E) → ℕ → E) (src upart : (ν → E) → μ → E) (ρ ρ' : ℕ → E)
    (h : ∀ j < k, ρ j = ρ' j) :
    (ZK60.B6b.binLaterRung enc e k Wt uw src upart).L ρ = (ZK60.B6b.binLaterRung enc e k Wt uw src upart).L ρ' := by
  funext b
  show ∏ j : Fin k, ZK60.B6b.bitW (ρ j) (b j) = ∏ j : Fin k, ZK60.B6b.bitW (ρ' j) (b j)
  exact Finset.prod_congr rfl fun j _ => by rw [h j j.2]

/-! ## 2. The final state on J's accepting run -/

section Fin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig)
  (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ) (xW2 : List (QB L × Dig) → Dig → ℕ → K)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ s.width + s.pads) (k : ℕ)

/-- **J's first rung at its installed tables**: `jfJL` with the closure lane's coefficient tables read through the
extended layouts, at J's installed block parameters `jPk .. k`. -/
noncomputable abbrev jfI : JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxJ (QB L) :=
  jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64L A absOf nA dA dH posT rows
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2

include hU in
/-- **The first rung's final state on J's accepting run**: on the head's and the BAT's reading of the executable's
accepting first rung (`hdRd .. ++ [BAT]`), at a header from which the child reads the statement `(x, θ)` (`hcx`), the
child's state (`childSub`'s `St`, `rungSt` at the code's reader) holds, given the named links (module header). -/
theorem batFin_J (hsw : s.width = shieldA.width) (H : HIn → Dig) (core : Core) (t0 : Tr) (bga : Fp2 × Fp2 × Fp2)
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
    exact jfJL_hW U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf nA
      dA dH posT rows xW2 hsw hle H k core t0 bga rs acc t0' hacc rA rH Q hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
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

end Fin

end ZK60.Lib.SegmentRun.JTowerSound.BatFinJ

namespace ZK60.Lib.SegmentRun.JTowerSound.BatFinJ

/-- The component's non-vacuity (gate convention): `ofFn_getDL` rebuilds the list `[1, 2]` from its two entries, while
the two entries of `[1, 2, 3]` do not rebuild it (failure fixture: the length premise is needed). The module proves
an implication, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([1, 2] : List ℕ).length = 2
  honestAccepts _ := List.ofFn (fun q : Fin 2 => ([1, 2] : List ℕ).getD q 0) = [1, 2]
    ∧ List.ofFn (fun q : Fin 2 => ([1, 2, 3] : List ℕ).getD q 0) ≠ [1, 2, 3]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, ofFn_getDL 0 [1, 2] 2 rfl, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BatFinJ
