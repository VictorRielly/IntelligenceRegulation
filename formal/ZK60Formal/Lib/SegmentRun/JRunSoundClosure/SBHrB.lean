/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), part 6: **`hrd` at the block reader**
(`SBXk.LaterChainFactsG`'s complete reading of the first rung, at `SBKr.jfJB`).

`SBKr.jfJB` is the census reader `SBHrC.jfJC` (generic statement type) with the block's keyed head labels
`FirstJ.jfLab`; its head and BAT readers are therefore exactly `FirstJ.jfJ`'s. Twins of the block lemmas at `jfJB`:

* `jfJB_rdH`, `jfJB_rdB` (`FirstJ.jfJ_rdH`, `jfJ_rdB`): the reader premises of `ReadJ.readH`, `ReadJ.readB`;
* **`fL_readAll_JB`** (`LaterHrd.fL_readAll_J`): on the block's accepting chain cut as `hd ++ es ++ ins ++ bat ++ Z`,
  the first rung read as a later-shaped record (BAT window `|hd ++ es ++ ins|`, label `BatAliveJ.jfBatLab kk`) reads
  exactly the executable's head and BAT digests.

The proofs are the block lemmas' proofs, word for word, at `jfJB`. Premises: the chain's cut and step-fit facts (the
same forms as `fL_readAll_J`'s). None carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `LaterHrd`'s (a zero-round reader is frozen; failure control: a one-round
reader has not read its round on no entries).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBKr
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHrd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrB

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm keyBytes)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (fL)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHrd (cRd_frz)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBKr (jfJB)
open ZK60.Circuit (GF gP)

section Hrd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SxF : Type} {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxF)
  (datB : List (QB L × Dig) → SxF →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
  (uB : List (QB L × Dig) → SxF → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)

/-- **`ReadJ.readH`'s reader premises at `jfJB`** (`FirstJ.jfJ_rdH`'s twin). -/
theorem jfJB_rdH :
    (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.n = kr + 2
    ∧ (∀ i, i < kr + 2 → (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.hasMsg i = true)
    ∧ (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab 0
        = keyBytes kk ++ ascii "b6b-source-fold-mask-sum"
    ∧ (∀ i, 1 ≤ i → i ≤ kr → (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab i
        = keyBytes kk ++ ascii "b6b-source-fold-round")
    ∧ (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab (kr + 1)
        = keyBytes kk ++ ascii "b6b-bind-w2-before-old-positions"
    ∧ (∀ i, i ≤ kr → (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w i = 1)
    ∧ (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w (kr + 1)
        = idxCnt s.checks s.checks := by
  refine ⟨rfl, fun _ _ => rfl, rfl, fun i h1 h2 => ?_, ?_, fun i hi => ?_, ?_⟩
  · show jfLab kk kr i = _
    unfold jfLab
    simp only [show ¬ (i = 0) by omega, h2, ↓reduceIte]
  · show jfLab kk kr (kr + 1) = _
    unfold jfLab
    simp only [show ¬ (kr + 1 = 0) by omega, show ¬ (kr + 1 ≤ kr) by omega, ↓reduceIte]
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w i = 1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [ZK60.B6b.RungRd.w_zero]
      rfl
    · rw [ZK60.B6b.RungRd.w_fold _ hi0 hi]
      rfl
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 1) = _
    exact ZK60.B6b.RungRd.w_cols _

/-- **`ReadJ.readB`'s reader premises at `jfJB`** (`FirstJ.jfJ_rdB`'s twin). -/
theorem jfJB_rdB (labB : List UInt8) :
    1 ≤ ((jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).n
    ∧ ((jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).hasMsg 0 = true
    ∧ ((jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).lab 0 = labB
    ∧ ((jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).w 0 = 1 + 2 * s.checks := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · show 1 ≤ kr + 3 - (kr + 2)
    omega
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 2 + 0) = _
    exact ZK60.B6b.RungRd.w_bat _

variable (H : HIn → Dig)

/-- **`hrd` AT THE BLOCK READER `jfJB`** (module header; `LaterHrd.fL_readAll_J`'s twin). -/
theorem fL_readAll_JB (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (hm2P : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr)
    (hd es ins bat Z : List (TItem × Dig)) (hhd : hd.length = a₂) (ha2 : 1 ≤ a₂) (ht : tRem W hd = some 0)
    (ht₃ : tRem W (hd ++ es ++ ins) = some 0)
    (T1 : Tr) (h0 : T1.counter = 0) (xT : Fp2)
    (hE : (hd ++ es).drop (a₂ - 1) = (opTrace H T1 (Link.stpsOps (s2 P o xT))).map (keyE kk off))
    (hokS : Link.StpOK (fun c => W (c + off kk)) 0 (s2 P o xT))
    (t4 : Tr) (c3 : UInt64) (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hF3 : ins ++ bat = (opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))).map
      (keyE kk off))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) c3 (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))
    (hins : ins.length = 1 + 2 * s.checks) (hgl : gens.length = s.checks) :
    (fL (jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP) (hd ++ es ++ ins).length
        (jfBatLab kk)).readAll (hd ++ es ++ ins ++ bat ++ Z)
      = some (hdRd (fpB [o.rung.fold.maskSum])
          (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H (ascii "b6b-source-fold-mask-sum")
            (fpB [o.rung.fold.maskSum])).squeeze H).1
          o.rung.fold.rounds
          (foldDigs H o.rung.fold.rounds
            (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H (ascii "b6b-source-fold-mask-sum")
              (fpB [o.rung.fold.maskSum])).squeeze H).2)
          o.rung.w2Root.toList
          (Link.sqDs H ((runOps H (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H
              (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2
              (Link.stpsOps (foldStps (foldAb o)))).absorb H
            (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H ((runOps H t4 (Link.stpsOps (t3Stps pt gens))).absorb H
            (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
  set Jf := jfJB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP with hJf
  obtain ⟨hRn, hRm, hRl0, hRlf, hRlW, hRw, hRwJ⟩ := jfJB_rdH U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP
  obtain ⟨-, hBm, hBl, hBw⟩ := jfJB_rdB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP (jfBatLab kk)
  -- the head's reading
  have hcH := readH H Jf.R₂h W kk off T1 h0 P o xT kr hkrr (hd ++ es) ins (a₂ - 1) hE hokS hRn hRm hRl0 hRlf hRlW
    hRw (hRwJ.trans hm2P.symm)
  have ha21 : a₂ - 1 + 1 = a₂ := by omega
  rw [ha21, List.drop_left' hhd, show hd ++ es ++ ins = hd ++ (es ++ ins) from List.append_assoc _ _ _,
    List.drop_left' hhd] at hcH
  -- the BAT's reading
  have hcB := readB H (Jf.R₃ (jfBatLab kk)) W kk off t4 c3 hc4 pt gens (1 + 2 * s.checks) (by rw [hgl])
    (ins ++ bat) 0 (by rw [List.drop_zero]; exact hF3) hok3 (by show 1 ≤ kr + 3 - (kr + 2); omega) hBm hBl hBw
  rw [Nat.zero_add, show (ins ++ bat).drop (1 + 2 * s.checks) = bat by rw [List.drop_left' hins]] at hcB
  have hcBZ := cRd_frz (Jf.R₃ (jfBatLab kk)) W bat Z hcB (by
    rw [rdOut_length]
    show kr + 3 - (kr + 2) ≤ _
    simp [rsB])
  -- the executable's digests
  set T1' := T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT]) with hT1'
  have he1 : es = (opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE kk off) := by
    have h1 : es = ((hd ++ es).drop (a₂ - 1)).drop 1 := by
      rw [List.drop_drop, show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]
    rw [h1, hE, s2_rsH, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "b6b-source-fold-target") (fpB [xT]) :: Link.stpsOps (rdStps (rsH P o)))).map
      (keyE kk off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  have hab : AbOnly (t3Stps pt gens) := fun s' hs' => abOnly_t3 pt gens s' (List.mem_append_left _ hs')
  have hl3 : (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).length = 1 + 2 * s.checks := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3Stps_length, hgl]
  set t4' := runOps H t4 (Link.stpsOps (t3Stps pt gens)) with ht4'
  have hbat : bat = (opTrace H t4' (Link.stpsOps (rdStps (rsB (1 + 2 * s.checks))))).map (keyE kk off) := by
    have h1 : bat = (ins ++ bat).drop (1 + 2 * s.checks) := by rw [List.drop_left' hins]
    rw [h1, hF3, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStps_rsB]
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
  rw [← hrd]
  -- the record's reading
  have hta : (hd ++ es ++ ins ++ bat ++ Z).take a₂ = hd := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = hd ++ (es ++ ins ++ bat ++ Z) by simp only [List.append_assoc]]
    exact List.take_left' hhd
  have ht3 : (hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length = hd ++ es ++ ins := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = (hd ++ es ++ ins) ++ (bat ++ Z) by simp only [List.append_assoc]]
    exact List.take_left' rfl
  have hd3 : (hd ++ es ++ ins ++ bat ++ Z).drop (hd ++ es ++ ins).length = bat ++ Z := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = (hd ++ es ++ ins) ++ (bat ++ Z) by simp only [List.append_assoc]]
    exact List.drop_left' rfl
  have hes : (hd ++ es ++ ins).drop a₂ = es ++ ins := by
    rw [List.append_assoc, List.drop_left' hhd]
  have hlH : (rdOut (rsH P o) es).length = kr + 2 := by rw [rdOut_length, rsH_length, hkrr]
  have hlB : (rdOut (rsB (1 + 2 * s.checks)) bat).length = 1 := by rw [rdOut_length]; rfl
  unfold LRungP.readAll
  show (if tRem W ((hd ++ es ++ ins ++ bat ++ Z).take a₂) = some 0
      ∧ tRem W ((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length) = some 0 then
    (rdDone (kr + 2) (cRd Jf.R₂h W (((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length).drop a₂))).bind
      (fun ptr => (rdDone 1 (cRd (Jf.R₃ (jfBatLab kk)) W
        ((hd ++ es ++ ins ++ bat ++ Z).drop (hd ++ es ++ ins).length))).map (fun ρ => ptr ++ ρ))
    else none) = _
  rw [hta, ht3, hd3, hes, hcH, hcBZ]
  simp only [ht, ht₃, and_self, ↓reduceIte, rdDone, hlH, hlB, Option.bind_some, Option.map_some]


end Hrd

/-! ## Non-vacuity -/

/-- `LaterHrd`'s (a zero-round reader is frozen; failure control: a one-round reader has not read its round). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterHrd.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JTowerSound.LaterHrd.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrB
