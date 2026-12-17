/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108; the coordinator's ruling on FINDING 23, option (a): `Rm := fun _ =>
false` everywhere in the J bundle), the forest-native `hbat` producer, part 1: **the BAT member on the tower root `c_T`
is alive on a chain cut as `hd ++ es ++ ins ++ (bat ++ Z)`**, its statement read along the parent message.

`BatAliveJ.batAlive_J` proves the BAT member `J.batJ` alive on ONE chain that carries the bind and the first rung (the
nest chain, whose tower part is reached through three rekey hand-offs). Under `Rm := fun _ => false` the first rung is
read on its own fresh chain `c_T` (FINDING 21's design), whose BAT member is `FirstCtSub.batCt`: the child `childT`
reads its statement from the parent message at position `0` (`ctMsg`) and the log (`stM`), not from the chain. Here:

* `childG_agree`: the child's rung and data agree under two logs at `some (x, θ)` when the bind's data and U's row agree
  at `x` (the form of `FirstFS.child_dat_eq` at a statement);
* `cRd_app_frozen`: a reader that has read all its rounds is frozen on any trailing entries;
* **`batAlive_Ct`**: on `hd ++ es ++ ins ++ (bat ++ Z)` with `hd` the `c_T` header up to the head's window `aT` (its last
  entry the target absorb), `es` the head's `kr + 2` rounds (`hE`), `ins ++ bat` segment 3's keyed trace (`hF3`), and
  ANY trailing entries `Z`, the BAT member `batCt … aT a₃ (jfBatLab kk) Pl` at `a₃ = |hd ++ es ++ ins|` is alive, given
  the statement bridge: the parent message `m` of `hd` (`hm`), its statement `stM … Pl m` equal to `J.childX hN` on some
  bind header `hN` (`hrun`), that statement `(x, θ)` (`hcx`), and the bind's data and U's row on the cut `cutL … Pl m`
  equal to the log's at `x` (`hdc`, `huc`). The proof is `batAlive_J`'s on the alignment `hal` (`HalJ.batAlive_JA`), with `HalJ.batFin_JA` at `hN` and the state moved
  from `J.childSub` to `childT` by `FirstCtCarry.childT_St_of`.

No rekey fit is used. Named premises (none carrying a conclusion): `batAlive_J`'s executable facts and named links at
the statement `x`, the chain's cut facts and trace identities (`hhd`, `ht`, `ht₃`, `hE`, `hF3`, `hins`, widths), and
the statement bridge (facts of the forest reading, `FirstCtMsg.hrd_cov` / `FirstCtBat.hru_cov` at J). No probability
bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the frozen reader on a nonempty trailing list (a one-round reader that
has read its round keeps its output over `[squeeze]`); failure control: the same reader that has read no round is
not frozen (it reads the squeeze into a new round).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtBat
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatAlCt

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
open ZK60.Lib.SegmentRun.JTowerSound.HalJ (batFin_JA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (ClaimAlJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL childT batCt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry (childT_St_of)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Circuit (GF gP)

/-! ## 1. Generic -/

section Gen

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The child's rung and data agree under two logs at a statement** where the bind's data and U's row agree. -/
theorem childG_agree (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (P P' : List (Q × Dig)) (x : Sx) (θ : Qc → F)
    (hd : J.datB P x = J.datB P' x) (hu : J.uB P x = J.uB P' x) :
    J.childG P (some (x, θ)) = J.childG P' (some (x, θ))
      ∧ J.childDat P (some (x, θ)) = J.childDat P' (some (x, θ)) :=
  ⟨by simp only [JFirst.childG, hd], by simp only [JFirst.childDat, hd, hu]⟩

variable {D : Type}

/-- **A reader that has read all its rounds is frozen on trailing entries.** -/
theorem cRd_app_frozen (R : Rounds) (W : UInt64 → ℕ) (X Z : List (TItem × D)) {ptr : List (List UInt8 × List D)}
    {pm : Option (List UInt8)} {ds : List D} (h : cRd R W X = some (ptr, pm, ds)) (hn : R.n ≤ ptr.length) :
    cRd R W (X ++ Z) = some (ptr, pm, ds) := by
  unfold cRd at h ⊢
  rw [List.foldl_append, h]
  exact foldl_cRdStep_frozen R W hn Z

end Gen

/-! ## 2. The BAT member on `c_T` alive -/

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
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  {δ : Type} (Ac : OC (QB L) Dig δ) (iP iA f : ℕ) (lbl : List UInt8)

/-- J's first-rung instance (`BatAliveJ`'s `jfI`). -/
local notation "jJI" => jfI U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A
  absOf nA dA dH posT rows xW2 rA rH Q hle k

include hU in
/-- **THE BAT MEMBER ON `c_T` IS ALIVE** on `hd ++ es ++ ins ++ (bat ++ Z)` (module header): `batAlive_J`'s cut and
executable facts at the head's window `aT`, plus the statement bridge `hm`, `hrun`, `hcx`, `hdc`, `huc`. -/
theorem batAlive_Ct (hsw : s.width = shieldA.width) (H : HIn → Dig) (acc : Acc)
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
  have hs := batFin_JA U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tag ioIn ioOut checkOpening Rp tags h64L A absOf
    nA dA dH posT rows xW2 rA rH Q hle k hsw H acc hal hsrc hrA hrH hkr hnw θ hcb hθ hmw hu2 h64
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

/-- The fixture's reader: one message-free round of width `1`. -/
def nvRCt : Rounds := ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩

/-- **Witness**: a one-round reader that has read its round is frozen on the trailing `[squeeze]`. -/
theorem fxFrozen_ok :
    cRd nvRCt (fun _ => 1) ([(TItem.squeeze 0, (5 : ℕ))] ++ [(TItem.squeeze 1, 6)])
      = cRd nvRCt (fun _ => 1) [(TItem.squeeze 0, (5 : ℕ))] := by decide

/-- **Failure control**: the trailing squeeze is not absorbed by an unread reader: on `[squeeze]` alone the reader
reads one round (it is not the empty reading). -/
theorem fxFrozen_fail : cRd nvRCt (fun _ => 1) [(TItem.squeeze 1, (6 : ℕ))] ≠ cRd nvRCt (fun _ => 1) ([] : List (TItem × ℕ))
    := by decide

/-- The component's non-vacuity (gate convention): `fxFrozen_ok` (the trailing entries `Z` of `batAlive_Ct` are
harmless once the BAT round is read); failure control `fxFrozen_fail`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := cRd nvRCt (fun _ => 1) [(TItem.squeeze 1, (6 : ℕ))] ≠ cRd nvRCt (fun _ => 1) ([] : List (TItem × ℕ))
  honestAccepts _ := cRd nvRCt (fun _ => 1) ([(TItem.squeeze 0, (5 : ℕ))] ++ [(TItem.squeeze 1, 6)])
      = cRd nvRCt (fun _ => 1) [(TItem.squeeze 0, (5 : ℕ))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxFrozen_fail, fxFrozen_ok⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatAlCt
