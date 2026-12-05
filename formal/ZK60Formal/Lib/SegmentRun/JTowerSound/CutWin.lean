/-
D102 step 7, lane J7 tower soundness, record item 6, chain part (b'') (session 17): **the step parse at J's bind and
head windows, at the indices the readers need.**

`first_fs_adapt3`'s readers fix where the windows are. The bind's reader (`JFirst.bindDraws`, `cRd J.R₁ (hdr.drop a₁)`,
one round of `wT` squeezes) reads its draws AFTER `a₁`, so `a₁` is the draws' START `i0J` (the run through `M` and the
bind's four absorbs), not their end. The head's reader (`cRd J.R₂h (· .drop a₂)`) admits ONE message absorb before
round 0's squeeze, and segment 2 opens with two absorbs (`firstStartT`'s target, then the mask sum, round 0's message
`gM`), so `a₂` is `n1J + 1` (the target absorb in the header), the layout recorded in session 8. `CutJ.tRem_a1` (at
`i0J + wT`) and `CutJ.tRem_a2` (at `n1J`) are true step-parse facts at other cuts; the inclusion uses these:

* **`tRem_a1J`**: the step parse at `a₁ = i0J` (split of segment 1's block run after the bind's absorbs:
  `nHeads_append`, `len_nHeads`, `len_ops_bind1`);
* **`tRem_a2J`**: the step parse at `a₂ = n1J + 1` (split of segment 2 after the target absorb: `nHeads_append`,
  `len_seg1`, `len_nHeads_ab`).

Premises: `CutJ.tRem_a1`'s and `tRem_a2`'s (the fit and width premises of `segOK_J`, discharged at the installed
predicate by `FitJ.lean`), and for `tRem_a2J` segment 2's widths and fits at every target (`h2ok`, `h2fit`, as
`tRem_a3`).

No probability bound. Witness `nonVacuity`: the index arithmetic (`i0J ≤ i0J + wT`, the bind's draws after `a₁`;
`n1J + 1 ≤ n1J + n2J`, the head's window inside segment 2) at a concrete count.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutAcc

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB)

section CutWin

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **The step parse at the bind's window `a₁ = i0J`** (the draws' start) on the adaptive heads of J's head program. -/
theorem tRem_a1J (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    tRem W ((cChain (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (i0J pr o)) = some 0 := by
  obtain ⟨r, hr⟩ := heads_seg1 R L off key0 domain hs hL W hW hW64 pr G P o n hl hok
  have e : ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])
      = (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  rw [e] at h1ok h1fit
  have hokL := stpOK_left _ _ _ _ h1ok
  have hfitL : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)),
      NIt.Fits R L (.std P.key it) := by
    intro it hit
    refine h1fit it ?_
    rw [Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  rw [hr, e, nHeads_append R L _ P.key 0 _ _ hokL hfitL, List.append_assoc]
  exact tRem_cut W (toTK R L off) _ (stepsK_ok R L off W hW hW64) _ G _ _ _
    (by rw [len_nHeads R L off W hW hW64 _ 0 _ hokL hfitL, len_ops_bind1])

/-- **The step parse at the head's window `a₂ = n1J + 1`** (after `firstStartT`'s target absorb, AT the mask-sum
absorb, round 0's message) on the adaptive heads. -/
theorem tRem_a2J (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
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
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it)) :
    tRem W ((cChain (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (n1J pr P o + 1)) = some 0 := by
  rw [adaptHeads_J R L pr off W hW hW64 key0 domain hs hL G P o n hl hok, segHeads_J3]
  generalize (tgtJ R L pr P o (((nestEncB R key0 domain hs L hL).chainFrom G []
    ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take (n1J pr P o))) = x
  have e : s2 P o x = [.ab (ascii "b6b-source-fold-target") (fpB [x])]
      ++ (.ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum]) :: .sq 1 ::
        (foldStps (foldAb o) ++ [.ab (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList, .sq P.m2])) :=
    rfl
  have hab : AbOnly [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [x])] :=
    fun s hs' => ⟨_, _, List.mem_singleton.mp hs'⟩
  have hfitT : ∀ it ∈ opItems 0 (Link.stpsOps [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [x])]),
      NIt.Fits R L (.std (some P.kOpen) it) := by
    intro it hit
    refine h2fit x it ?_
    rw [e, Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  have hsplit := nHeads_append R L (fun c => W (c + off (some P.kOpen))) (some P.kOpen) 0
    [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [x])]
    (.ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum]) :: .sq 1 ::
      (foldStps (foldAb o) ++ [.ab (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList, .sq P.m2]))
    (stpOK_abOnly _ 0 _ hab) hfitT
  have h1 := len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo
  have hT := len_nHeads_ab R L off W hW hW64 (some P.kOpen) 0 _ hab hfitT
  unfold seg2
  rw [e, hsplit]
  simp only [List.append_assoc]
  rw [← List.append_assoc (seg1 R L pr P o)]
  refine tRem_cut W (toTK R L off) _ (stepsK_ok R L off W hW hW64) _ G _ _ _ ?_
  rw [List.flatMap_append, List.length_append, h1, hT]
  rfl

end CutWin

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.CutWin

/-- The component's non-vacuity (gate convention): the window order at concrete counts (`i0J = 7`, `wT = 3`,
`n1J = 20`, `n2J = 9`): the bind's window `7` is before its draws' end `10`, the head's window `21` is inside segment 2
(before `29`), and `n1J` itself (the cut `CutJ.tRem_a2` uses) is NOT the head's window. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (7 : ℕ) ≤ 7 + 3 ∧ (20 : ℕ) + 1 ≤ 20 + 9
  honestAccepts _ := (7 : ℕ) + 3 ≤ 20 ∧ (20 : ℕ) ≠ 20 + 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.CutWin
