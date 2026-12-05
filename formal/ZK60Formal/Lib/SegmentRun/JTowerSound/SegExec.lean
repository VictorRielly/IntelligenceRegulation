/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (c), session 11:
**the executable's first-rung transcript after segment 1 is the run of segment 2's operations**.

`firstBlockReplay` (`B6bFirstExec.lean`), after `firstT0` and `firstStartT`'s four fold-shape and root absorbs (the
end of segment 1, `seg1Tr` with `cF` the first rung's new transcript), absorbs the batched target and the mask sum,
squeezes `ε`, runs the fold rounds (`advance`: the message, one squeeze), absorbs the W2 root and draws the positions
(`challengeIndices`: `idxCnt checks checks` squeezes). These are exactly segment 2's steps `s2 P o tgt` (`SegJ.lean`)
when `m2 = idxCnt checks checks`:

* `foldStps_cons`, **`foldRounds_tr`** (an accepting `foldRounds` leaves the run of its rounds' steps);
* **`idxLoop_tr`**, `challengeIndices_tr` (the positions' transcript is the run of `idxCnt` squeezes);
* **`firstStart_seg`** (`firstStartT` after `firstT0` IS segment 1's transcript then the target and mask-sum absorbs);
* `ops_s2` (segment 2's operations in four parts);
* **`exec_seg2`**: the executable's transcript after the positions is `runOps` of segment 2's operations from
  `seg1Tr`;
* **`exec_seg2_chain`**: hence (by `seg2_state`) its state is the nest chain's last digest after segment 2's heads, and
  the chain's segment-2 entries are its trace.

No probability bound. Witness `nonVacuity`: `idxCnt 4 4 = 1` and `idxCnt 5 5 = 2` (one squeeze gives four positions,
five need two), and `idxLoop_tr` at the all-zero oracle (`idxLoop 8 1 t 1 []` leaves one squeeze).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegRead

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds advance firstOpeningProfile)

section SegExec

variable (H : HIn → Dig)

/-- One fold round's steps: its absorb, then one squeeze. -/
theorem foldStps_cons (f : List UInt8 × List UInt8) (fs : List (List UInt8 × List UInt8)) :
    Link.stpsOps (foldStps (f :: fs)) = Op.absorb f.1 f.2 :: Op.squeeze :: Link.stpsOps (foldStps fs) := by
  simp only [foldStps, List.flatMap_cons, Link.stpsOps_append]
  rfl

/-- **An accepting `foldRounds` leaves the run of its rounds' steps** (each: the message absorbed under
`b6b-source-fold-round`, one squeeze). -/
theorem foldRounds_tr : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2)
    (r : List Fp2 × Fp2 × Tr × List Fp2), foldRounds H ms pt tgt t c = some r →
    r.2.2.1 = runOps H t (Link.stpsOps (foldStps (ms.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2])))))
  | [], pt, tgt, t, c, r, h => by
    rw [foldRounds] at h
    cases h
    rfl
  | m :: ms, pt, tgt, t, c, r, h => by
    rw [foldRounds] at h
    rcases ha : advance H m tgt t with _ | ⟨x, tgt', t'⟩
    · rw [ha] at h
      cases h
    · rw [ha] at h
      dsimp only at h
      have ht' : t' = ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).2 := by
        unfold advance at ha
        split_ifs at ha with h1
        dsimp only at ha
        split_ifs at ha with h2
        simp only [Option.some.injEq, Prod.mk.injEq] at ha
        exact ha.2.2.symm
      rw [foldRounds_tr ms _ _ _ _ r h, ht', List.map_cons, foldStps_cons]
      rfl

/-- **The positions' transcript is the run of `idxCnt` squeezes.** -/
theorem idxLoop_tr (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    (idxLoop H bound fuel t rem acc).2 = runOps H t (List.replicate (idxCnt fuel rem) Op.squeeze)
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    by_cases h0 : rem = 0
    · have hc : idxCnt (fuel + 1) rem = 0 := by rw [idxCnt]; exact if_pos h0
      rw [hc, idxLoop, if_pos h0]
      rfl
    · by_cases h4 : rem ≤ 4
      · have hc : idxCnt (fuel + 1) rem = 1 := by rw [idxCnt, if_neg h0]; exact if_pos h4
        rw [hc, idxLoop, if_neg h0]
        dsimp only
        rw [if_pos h4]
        rfl
      · have hc : idxCnt (fuel + 1) rem = idxCnt fuel (rem - 4) + 1 := by
          rw [idxCnt, if_neg h0]; exact if_neg h4
        rw [hc, idxLoop, if_neg h0]
        dsimp only
        rw [if_neg h4, idxLoop_tr bound fuel _ (rem - 4) _, List.replicate_succ]
        rfl

/-- `challengeIndices`' transcript, when it accepts. -/
theorem challengeIndices_tr (t : Tr) (n bound : ℕ) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n bound = some (pos, t')) :
    t' = runOps H t (List.replicate (idxCnt n n) Op.squeeze) := by
  unfold Tr.challengeIndices at h
  split_ifs at h
  rw [← idxLoop_tr H bound n t n [], Option.some.inj h]

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **`firstStartT` after `firstT0` is segment 1's transcript then the target and mask-sum absorbs**, with the first
rung's new transcript `Tr.newTagged firstOpeningProfile K_open` as `cF` and the context state as the parent. -/
theorem firstStart_seg (P : JSegP) (o : JHd) (cA cC : Tr) (x : Fp2) :
    firstStartT H P.G (firstT0 H P.kOpen P.G (ctxTr domain pr H P o cA cC).state) o.aRoot o.hRoot x
        o.rung.fold.maskSum
      = runOps H (seg1Tr domain pr H P o cA cC (Tr.newTagged H (ascii firstOpeningProfile) P.kOpen))
          (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [x]),
            .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]) := by
  unfold seg1Tr
  rw [← runOps_append]
  simp only [geoAb, startAb, Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.cons_append,
    List.nil_append, List.append_nil, runOps]
  rfl

/-- Segment 2's operations in four parts: the two absorbs, `ε`'s squeeze, the fold rounds, the W2 root and the
positions. -/
theorem ops_s2 (P : JSegP) (o : JHd) (x : Fp2) :
    Link.stpsOps (s2 P o x)
      = Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [x]),
          .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]
        ++ ([Op.squeeze] ++ (Link.stpsOps (foldStps (foldAb o))
          ++ (Op.absorb (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList
            :: List.replicate P.m2 Op.squeeze))) := by
  unfold s2
  simp only [Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_nil, Link.Stp.ops, List.append_nil,
    List.cons_append, List.nil_append, List.replicate_one]

/-- **Item 3 (c): the executable after segment 1 is the run of segment 2's operations.** In `firstBlockReplay`, from
`firstStartT` after `firstT0` (parent: the context state): `ε`'s squeeze, the accepting fold rounds, the W2 root absorb
and the accepting `challengeIndices` leave the transcript `runOps` of `s2 P o tgt` from `seg1Tr`, when the positions'
squeeze count `m2` is `idxCnt checks checks`. -/
theorem exec_seg2 (P : JSegP) (o : JHd) (cA cC : Tr) (tgt eps : Fp2) (t2 : Tr)
    (heps : (firstStartT H P.G (firstT0 H P.kOpen P.G (ctxTr domain pr H P o cA cC).state) o.aRoot o.hRoot tgt
      o.rung.fold.maskSum).challengeFp2 H = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r)
    (pos : List ℕ) (t4 : Tr)
    (hpos : (r.2.2.1.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices H
      P.G.a.checks P.G.a.domain = some (pos, t4))
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) :
    t4 = runOps H (seg1Tr domain pr H P o cA cC (Tr.newTagged H (ascii firstOpeningProfile) P.kOpen))
      (Link.stpsOps (s2 P o tgt)) := by
  have h2 : t2 = runOps H (firstStartT H P.G (firstT0 H P.kOpen P.G (ctxTr domain pr H P o cA cC).state) o.aRoot
      o.hRoot tgt o.rung.fold.maskSum) [Op.squeeze] := by
    have := congrArg Prod.snd heps
    dsimp only at this
    rw [← this]
    rfl
  rw [challengeIndices_tr H _ _ _ pos t4 hpos, ← hm2, foldRounds_tr H _ _ _ _ _ r hfr, h2,
    firstStart_seg H domain pr P o cA cC tgt, ops_s2, runOps_append, runOps_append, runOps_append]
  rfl

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **The executable's transcript after the positions IS the chain after segment 2** (state: the chain's last digest;
the chain's segment-2 entries, read through `toTK`, are its run's trace read through `keyE`), on the chain of segments
1 and 2 at the executable's target `tgt`, with the anchor's and the context's new transcripts `cA`, `cC` keyed
`K_open` at counter `0` and the three `prev` digests the new transcripts' states. -/
theorem exec_seg2_chain (P : JSegP) (o : JHd) (cA cC : Tr)
    (hkA : cA.key = some P.kOpen) (hkC : cC.key = some P.kOpen) (h0A : cA.counter = 0) (h0C : cC.counter = 0)
    (hpA : cA.state = o.prevA) (hpC : cC.state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (tgt eps : Fp2) (t2 : Tr)
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o tgt)), NIt.Fits R L (.std (some P.kOpen) it))
    (heps : (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G (ctxTr domain pr (liftH G) P o cA cC).state)
      o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r)
    (pos : List ℕ) (t4 : Tr)
    (hpos : (r.2.2.1.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
      (liftH G) P.G.a.checks P.G.a.domain = some (pos, t4))
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) :
    t4.state = (nestEncB R P.key domain hs L hL).lastD G ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
    ∧ (((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
          ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)).drop
          ((nestEncB R P.key domain hs L hL).chainFrom G []
            ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).length).map (toTE (toTK R L off))
      = (opTrace (liftH G) (seg1Tr domain pr (liftH G) P o cA cC (Tr.newTagged (liftH G) (ascii firstOpeningProfile)
          P.kOpen)) (Link.stpsOps (s2 P o tgt))).map (keyE (some P.kOpen) off) := by
  rw [exec_seg2 (liftH G) domain pr P o cA cC tgt eps t2 heps r hfr pos t4 hpos hm2]
  exact seg2_state R L off W hW hW64 domain hs hL G pr P o cA cC _ hkA hkC rfl h0A h0C rfl hpA hpC hpF h1ok h1fit
    hrA hrC hrF hcnt hctx hgeo tgt h2ok h2fit

end SegExec

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegExec

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The fixture's oracle: every query answered by the all-zero digest. -/
def nvH : HIn → Dig := fun _ => ⟨List.replicate 32 0, rfl⟩

/-- The component's non-vacuity (gate convention): the positions' squeeze count `idxCnt` is `1` for four positions
and `2` for five (the premise `m2 = idxCnt checks checks` of `exec_seg2` is met by `m2 = 1` at four checks and FAILS
for `m2 = 1` at five); and `idxLoop_tr` at the all-zero oracle: drawing one position below `8` from the zero
transcript leaves the run of one squeeze. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := idxCnt 4 4 = 1
  honestAccepts _ := idxCnt 5 5 = 2 ∧ (1 : ℕ) ≠ idxCnt 5 5
    ∧ (idxLoop nvH 8 1 (Tr.newKeyed nvH [] none) 1 []).2
      = runOps nvH (Tr.newKeyed nvH [] none) (List.replicate (idxCnt 1 1) Op.squeeze)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by show idxCnt 4 4 = 1; decide), by decide, by decide, idxLoop_tr nvH 8 1 _ 1 []⟩

end ZK60.Lib.SegmentRun.JTowerSound.SegExec
