/-
D102 step 7, lane J7 tower soundness, record item 2 part (i) (session 17): **the first rung's head and BAT readers
on J's accepting chain.**

* **`chain_acc`**: on acceptance (the bind's draws and `claimBatch` accept, the fit and width premises), the event's
  chain (the adaptive heads of J's head program, read through `toTE (toTK ..)`) IS the chain of J's three segments at
  the executable's target, segment 3 at the chain of segments 1 and 2 (`adaptHeads_J`, `segHeads_J3`, `tau3_eq`,
  `tgtJ_seg1`, `chainFrom_append`);
* `rsH`, `rsB`: the head's rounds (the mask sum with `ε`'s squeeze, each fold round's message with one squeeze, the W2
  root with the `m2` position squeezes) and the BAT round (its label message with `wB` squeezes); `s2_rsH` (segment 2
  is the target absorb then `rdStps rsH`), `batStps_rsB`;
* **`readH_acc`**: on acceptance, the head's reader at `a₂ = n1J + 1` reads exactly the head's `kr + 2` rounds
  (`rdOut rsH` of the keyed trace of segment 2 after the target absorb) and is then frozen through `blockT3`'s absorbs
  and the BAT; **`readB_acc`**: the BAT tail's reader at `a₃ = n1J + n2J + wB` reads exactly the BAT round
  (`cRd_rdStps`, `exec_seg2_chain`, `WinC`).

The readers' rounds `R`/`Rb` are parameters with their labels, messages and widths named (`JFirst.R₂h`/`R₃` at J's
instance satisfy them definitionally: `rungRdCode`'s widths `1`, `1`, `m2`, `1 + 2t`; labels keyed by `K_open`).

No probability bound. Witness `nonVacuity`: `rsH` at a rung with no fold round has two rounds (the mask sum and the
W2 root), and `rdStps` of it is segment 2's tail.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdRounds

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds firstOpeningProfile oldCols drawFields
  claimBatch blockT3 draws BlockCfg firstBlock firstBlockReplay firstBatchW towerVerify bindBlock context decodeTower
  FirstRungP Role Shp WTerm keyBytes)

section ChainAcc

variable (domain : List UInt8) {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)
variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- **The event's chain on acceptance is the chain of J's three segments at the executable's target.** -/
theorem chain_acc (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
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
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
    (tgt : Fp2) (ts : List WTerm)
    (hcb : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts))
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o tgt)), NIt.Fits R L (.std (some P.kOpen) it)) :
    cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])
      = ((nestEncB R P.key domain hs L hL).chainFrom G
          ((nestEncB R P.key domain hs L hL).chainFrom G
            ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
            ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))
          ((seg3 R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
            ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
            ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items))).flatMap
              (stepsK R L off W hW hW64).items)).map (toTE (toTK R L off)) := by
  have hk : i0J pr o + P.wT ≤ n1J pr P o := by
    unfold n1J
    omega
  rw [adaptHeads_J R L pr off W hW hW64 P.key domain hs hL G P o n hl hok, segHeads_J3,
    tau3_eq domain pr R L off W hW hW64 hs hL G P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo ws tb hws tgt ts hcb h2ok h2fit,
    tgtJ_seg1 R L off W hW hW64 domain hs hL G pr P o h1ok h1fit (n1J pr P o) hk ws tb hws tgt ts hcb]
  unfold cChain
  rw [List.flatMap_append, List.flatMap_append, ChainEnc.chainFrom_append, ChainEnc.chainFrom_append]

end ChainAcc

section Readers

/-- **The head's rounds**: the mask sum (round 0's message) with `ε`'s squeeze, each fold round's message with one
squeeze, the W2 root with the `m2` position squeezes. -/
def rsH (P : JSegP) (o : JHd) : List (List UInt8 × List UInt8 × ℕ) :=
  (ascii "b6b-source-fold-mask-sum", fpB [o.rung.fold.maskSum], 1)
    :: ((foldAb o).map (fun f => (f.1, f.2, 1)) ++ [(ascii "b6b-bind-w2-before-old-positions", o.rung.w2Root.toList,
      P.m2)])

/-- **The BAT round**: its label message with the `wB` draws. -/
def rsB (wB : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  [(ascii "b6b-w2-bat-weights", ascii "scalar,ordered-source-and-u", wB)]

theorem rdStps_map1 : ∀ fs : List (List UInt8 × List UInt8),
    rdStps (fs.map (fun f => (f.1, f.2, 1))) = foldStps fs
  | [] => rfl
  | f :: fs => by
    rw [List.map_cons, rdStps_cons, rdStps_map1 fs]
    simp [foldStps]

/-- Segment 2 is `firstStartT`'s target absorb, then the head's rounds. -/
theorem s2_rsH (P : JSegP) (o : JHd) (x : Fp2) :
    s2 P o x = .ab (ascii "b6b-source-fold-target") (fpB [x]) :: rdStps (rsH P o) := by
  unfold s2 rsH
  rw [rdStps_cons]
  unfold rdStps
  rw [List.flatMap_append, ← rdStps, rdStps_map1]
  simp

theorem batStps_rsB (wB : ℕ) : batStps wB = rdStps (rsB wB) := by
  simp [batStps, rsB, rdStps]

theorem rsH_length (P : JSegP) (o : JHd) : (rsH P o).length = o.rung.fold.rounds.length + 2 := by
  simp [rsH, foldAb]

variable (H : HIn → Dig)

/-- **The head's reader from `a₂ = n1 + 1`**: on entries `E ++ Z` whose part from `n1` is segment 2's keyed trace (from a
transcript at counter `0`), the reader of rounds `R` (the head's: `kr + 2` rounds, every round a message, labels and
widths those of `rsH`) reads exactly the head's rounds off `E` and is then frozen. -/
theorem readH (R : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (T1 : Tr)
    (h0 : T1.counter = 0) (P : JSegP) (o : JHd) (x : Fp2) (kr : ℕ) (hkr : o.rung.fold.rounds.length = kr)
    (E Z : List (TItem × Dig)) (n1 : ℕ)
    (hE : E.drop n1 = (opTrace H T1 (Link.stpsOps (s2 P o x))).map (keyE k off))
    (hok : Link.StpOK (fun c => W (c + off k)) 0 (s2 P o x))
    (hRn : R.n = kr + 2) (hRm : ∀ i, i < kr + 2 → R.hasMsg i = true)
    (hRl0 : R.lab 0 = keyBytes k ++ ascii "b6b-source-fold-mask-sum")
    (hRlf : ∀ i, 1 ≤ i → i ≤ kr → R.lab i = keyBytes k ++ ascii "b6b-source-fold-round")
    (hRlW : R.lab (kr + 1) = keyBytes k ++ ascii "b6b-bind-w2-before-old-positions")
    (hRw : ∀ i, i ≤ kr → R.w i = 1) (hRwJ : R.w (kr + 1) = P.m2) :
    cRd R W ((E ++ Z).drop (n1 + 1)) = some (rdOut (rsH P o) (E.drop (n1 + 1)), none, []) := by
  set T1' := T1.absorb H (ascii "b6b-source-fold-target") (fpB [x]) with hT1'
  have he1 : E.drop (n1 + 1) = (opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE k off) := by
    rw [← List.drop_drop, hE, s2_rsH, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "b6b-source-fold-target") (fpB [x]) :: Link.stpsOps (rdStps (rsH P o)))).map
      (keyE k off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  have hlen : n1 + 1 ≤ E.length := by
    have h1 : (E.drop n1).length ≠ 0 := by
      rw [hE, s2_rsH, Link.stpsOps_cons, List.length_map, Block.opTrace_length]
      simp [Link.Stp.ops]
    rw [List.length_drop] at h1
    omega
  rw [List.drop_append_of_le_length hlen]
  unfold cRd
  rw [List.foldl_append, he1]
  have hok' : Link.StpOK (fun c => W (c + off k)) T1'.counter (rdStps (rsH P o)) := by
    rw [hT1', absorb_counter, h0]
    rw [s2_rsH] at hok
    exact hok
  have hrd := cRd_rdStps H R W k off (rsH P o) T1' [] (by rw [List.length_nil, rsH_length, hkr, hRn]; omega)
    (by
      intro i hi
      rw [List.length_nil, Nat.zero_add]
      rw [rsH_length, hkr] at hi
      refine ⟨hRm i hi, ?_, ?_⟩
      · rcases i with _ | j
        · simpa [rsH] using hRl0
        · by_cases hj : j < kr
          · have hj' : j < (foldAb o).length := by simp [foldAb, hkr, hj]
            rw [hRlf (j + 1) (by omega) (by omega)]
            simp [rsH, foldAb, List.getElem_append, hkr, hj]
          · have hjk : j = kr := by omega
            subst hjk
            rw [hRlW]
            have hj' : ((foldAb o).map (fun f => (f.1, f.2, (1 : ℕ)))).length = j := by simp [foldAb, hkr]
            simp [rsH, foldAb, List.getElem_append, hkr]
      · rcases i with _ | j
        · rw [hRw 0 (Nat.zero_le _)]
          rfl
        · by_cases hj : j < kr
          · have hj' : j < (foldAb o).length := by simp [foldAb, hkr, hj]
            rw [hRw (j + 1) (by omega)]
            simp [rsH, foldAb, List.getElem_append, hkr, hj]
          · have hjk : j = kr := by omega
            subst hjk
            rw [hRwJ]
            have hj' : ((foldAb o).map (fun f => (f.1, f.2, (1 : ℕ)))).length = j := by simp [foldAb, hkr]
            simp [rsH, foldAb, List.getElem_append, hkr])
    hok'
  unfold cRd at hrd
  rw [hrd, List.nil_append]
  exact foldl_cRdStep_frozen R W (by rw [rdOut_length, rsH_length, hkr, hRn]) Z

/-- **The BAT tail's reader from `a₃ = n2 + wB`**: on entries `F` whose part from `n2` is segment 3's keyed trace
(`blockT3`'s `1 + 2·|gens|` absorbs, then the BAT label absorb and `wB` squeezes), the reader of rounds `Rb` (one
round, a message under the BAT label, width `wB`) reads exactly the BAT round. -/
theorem readB (Rb : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (t4 : Tr) (c3 : UInt64)
    (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) (hwB : wB = 1 + 2 * gens.length)
    (F : List (TItem × Dig)) (n2 : ℕ)
    (hF : F.drop n2 = (opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps wB))).map (keyE k off))
    (hok : Link.StpOK (fun c => W (c + off k)) c3 (t3Stps pt gens ++ batStps wB))
    (hRn : 1 ≤ Rb.n) (hRm : Rb.hasMsg 0 = true) (hRl : Rb.lab 0 = keyBytes k ++ ascii "b6b-w2-bat-weights")
    (hRw : Rb.w 0 = wB) :
    cRd Rb W (F.drop (n2 + wB)) = some (rdOut (rsB wB) (F.drop (n2 + wB)), none, []) := by
  have hab : AbOnly (t3Stps pt gens) := fun s hs' => abOnly_t3 pt gens s (List.mem_append_left _ hs')
  have hl3 : (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).length = wB := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3Stps_length, hwB]
  set t4' := runOps H t4 (Link.stpsOps (t3Stps pt gens)) with ht4'
  have hF' : F.drop (n2 + wB) = (opTrace H t4' (Link.stpsOps (rdStps (rsB wB)))).map (keyE k off) := by
    rw [← List.drop_drop, hF, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStps_rsB]
  have hok' : Link.StpOK (fun c => W (c + off k)) t4'.counter (rdStps (rsB wB)) := by
    have h := stpOK_right _ c3 _ _ hok
    rw [stpsSq_ab _ hab, Link.u64_add_ofNat_zero, batStps_rsB] at h
    rw [ht4', runOps_counter, Link.opsCtr_stpsOps, stpsSq_ab _ hab, Link.u64_add_ofNat_zero, hc4]
    exact h
  rw [hF']
  have hrd := cRd_rdStps H Rb W k off (rsB wB) t4' [] (by simp [rsB]; omega)
    (by
      intro i hi
      have hi0 : i = 0 := by simpa [rsB] using hi
      subst hi0
      exact ⟨hRm, by simpa [rsB] using hRl, by simpa [rsB] using hRw⟩)
    hok'
  unfold cRd
  rw [hrd, List.nil_append]

end Readers

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.ReadJ

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `rsB` at width `3` is one round whose steps are the BAT label absorb
and the three-squeeze run (`batStps_rsB`), and that round's reading off "absorb, three squeezes (digests 1, 2, 3)" is
the label message with the three digests; with width `2` the reading differs. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := batStps 3 = rdStps (rsB 3)
  honestAccepts _ := rdOut (rsB 3) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 1), (TItem.squeeze 1, 2),
      (TItem.squeeze 2, 3)] = [(ascii "scalar,ordered-source-and-u", [1, 2, 3])]
    ∧ rdOut (rsB 2) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 1), (TItem.squeeze 1, 2),
      (TItem.squeeze 2, 3)] ≠ [(ascii "scalar,ordered-source-and-u", [1, 2, 3])]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), batStps_rsB 3, by simp [rdOut, rsB], by simp [rdOut, rsB]⟩

end ZK60.Lib.SegmentRun.JTowerSound.ReadJ
