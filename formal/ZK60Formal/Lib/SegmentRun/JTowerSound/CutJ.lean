/-
D102 step 7, lane J7 tower soundness, record item 6, chain part (b) (session 16): **the step-parse conjuncts of
`first_fs_adapt3`'s event at J's three cuts.**

`first_fs_adapt3`'s event asks `tRem J.W (chain.take a) = some 0` at the three cuts `a₁` (the bind's draws' end),
`a₂` (segment 1's end, after `firstStartT`'s absorbs) and `a₃` (the BAT label absorb), and `a₃ ≤ |chain|`. On a chain of
whole heads, a cut at a head prefix's item count parses as whole steps (`tRem_cut`, from `ExecComposeFS.tRem_steps`):

* `tRem_cut`, `cChain_length`: generic;
* `stpHeads_append`, `nHeads_append`: a run's heads split after a left part whose widths agree and whose heads fit;
* **`tRem_a1`**: at `a₁ = i0J + wT` on the adaptive heads (`heads_seg1`);
* **`tRem_a2`**: at `a₂ = n1J` on J's segment heads (`len_seg1`);
* `segHeads_J3`: J's segment heads written out (segment 2 at the target read off segment 1's chain, segment 3 at
  the chain of segments 1 and 2);
* **`tRem_a3`**: at `a₃ = n1J + n2J + 1 + 2·c` and `a₃ ≤ |chain|`, when the segment-3 pair list read off
  the chain has `c` entries (`hc`; on acceptance `c = |cols|`, a later step).

Fit and width premises are those of `segOK_J` (discharged at the installed predicate by `FitJ.lean`).

No probability bound. Witness `nonVacuity`: `stpHeads_append` (the split `nHeads_append` rests on) at a concrete
absorb-then-squeeze-run list, whose heads are the absorb and the run's first squeeze.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB)

/-! ## 1. Generic cuts -/

section Cut

variable {It' Q D : Type}

/-- **A chain cut at a head prefix's item count parses as whole steps.** -/
theorem tRem_cut (W : UInt64 → ℕ) (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S) (C : ChainEnc It' Q D)
    (H : Q → D) (pre r : List It') (m : ℕ) (hm : (pre.flatMap S.items).length = m) :
    tRem W ((cChain C toT S H (pre ++ r)).take m) = some 0 := by
  subst hm
  unfold cChain
  rw [← List.map_take, chainTake_pre C S H pre r _ le_rfl,
    List.take_of_length_le (by rw [C.chainFrom_length]; simp)]
  have h := tRem_steps W toT S hS pre [] (C.chainFrom H [] (pre.flatMap S.items)) rfl (C.chainFrom_nil_map_fst H _)
  rwa [List.nil_append] at h

/-- The chain of a head list has one entry per item. -/
theorem cChain_length (toT : It' → TItem) (S : Steps It') (C : ChainEnc It' Q D) (H : Q → D) (hs : List It') :
    (cChain C toT S H hs).length = (hs.flatMap S.items).length := by
  unfold cChain
  rw [List.length_map, C.chainFrom_length]
  simp

end Cut

/-! ## 2. Splitting a run's heads -/

section Split

variable (R : List UInt8 → Bool) (L : ℕ)

theorem stpHeads_append : ∀ (c : UInt64) (a b : List Link.Stp),
    Link.stpHeads c (a ++ b) = Link.stpHeads c a ++ Link.stpHeads (c + UInt64.ofNat (Link.stpsSq a)) b
  | c, [], b => by
    rw [show Link.stpsSq [] = 0 from rfl, Link.u64_add_ofNat_zero]
    rfl
  | c, .ab l x :: a, b => by
    rw [List.cons_append, Link.stpHeads, Link.stpHeads, stpHeads_append c a b, Link.stpsSq_cons,
      show (Link.Stp.ab l x).nsq = 0 from rfl, Nat.zero_add, List.cons_append]
  | c, .sq n :: a, b => by
    rw [List.cons_append, Link.stpHeads, Link.stpHeads, stpHeads_append _ a b, Link.stpsSq_cons,
      show (Link.Stp.sq n).nsq = n from rfl, ← Link.u64_ofNat_add, ← UInt64.add_assoc, List.cons_append]

/-- **A run's heads split after a fitting left part.** -/
theorem nHeads_append (W : UInt64 → ℕ) (k : Option Dig) (c : UInt64) (a b : List Link.Stp)
    (hok : Link.StpOK W c a) (hfit : ∀ it ∈ opItems c (Link.stpsOps a), NIt.Fits R L (.std k it)) :
    nHeads R L k c (a ++ b) = nHeads R L k c a ++ nHeads R L k (c + UInt64.ofNat (Link.stpsSq a)) b := by
  unfold nHeads
  rw [stpHeads_append, liftN_append R L k _ _ (fun it hit => hfit it (Link.stpHeads_mem W c a hok it hit))]

end Split

/-! ## 3. J's three cuts -/

section CutsJ

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **The step parse at `a₁ = i0J + wT`** (the bind's draws' end) on the adaptive heads of J's head program. -/
theorem tRem_a1 (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    tRem W ((cChain (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (i0J pr o + P.wT)) = some 0 := by
  obtain ⟨r, hr⟩ := heads_seg1 R L off key0 domain hs hL W hW hW64 pr G P o n hl hok
  rw [hr]
  exact tRem_cut W (toTK R L off) _ (stepsK_ok R L off W hW hW64) _ G _ r _
    (by rw [len_nHeads R L off W hW hW64 _ 0 _ h1ok h1fit, len_ops_bind])

/-- **J's segment heads, written out**: segment 1, segment 2 at the target read off segment 1's chain, segment 3 at
the chain of segments 1 and 2. -/
theorem segHeads_J3 (C : ChainEnc (NItB R L) (QB L) Dig) (S : Steps (NItB R L)) (H : QB L → Dig) (P : JSegP)
    (o : JHd) :
    segHeads C S H (segsJ R L pr P o) []
      = seg1 R L pr P o ++ seg2 R L P o (tgtJ R L pr P o ((C.chainFrom H [] ((seg1 R L pr P o).flatMap S.items)).take
          (n1J pr P o)))
        ++ seg3 R L pr P o ((C.chainFrom H [] ((seg1 R L pr P o ++ seg2 R L P o (tgtJ R L pr P o
          ((C.chainFrom H [] ((seg1 R L pr P o).flatMap S.items)).take (n1J pr P o)))).flatMap S.items)).take
            (n1J pr P o + n2J P o)) := by
  simp only [segHeads, segsJ, List.nil_append]

/-- **The step parse at `a₂ = n1J`** (segment 1's end) on the adaptive heads. -/
theorem tRem_a2 (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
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
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it)) :
    tRem W ((cChain (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (n1J pr P o)) = some 0 := by
  rw [adaptHeads_J R L pr off W hW hW64 key0 domain hs hL G P o n hl hok, segHeads_J3, List.append_assoc]
  exact tRem_cut W (toTK R L off) _ (stepsK_ok R L off W hW hW64) _ G _ _ _
    (len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo)

/-- **The step parse at `a₃ = n1J + n2J + 1 + 2·c`** (the BAT label absorb) and `a₃ ≤ |chain|`, when the pair list
segment 3 reads off the chain has `c` entries. -/
theorem tRem_a3 (G : QB L → Dig) (P : JSegP) (o : JHd) (n c : ℕ)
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
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hc : (gensJ R L pr P o ((((nestEncB R key0 domain hs L hL).chainFrom G [] ((seg1 R L pr P o ++
      seg2 R L P o (tgtJ R L pr P o (((nestEncB R key0 domain hs L hL).chainFrom G []
        ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take (n1J pr P o)))).flatMap
          (stepsK R L off W hW hW64).items)).take (n1J pr P o + n2J P o)))).length = c) :
    tRem W ((cChain (nestEncB R key0 domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
      (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take
          (n1J pr P o + n2J P o + (1 + 2 * c))) = some 0
    ∧ n1J pr P o + n2J P o + (1 + 2 * c) ≤ (cChain (nestEncB R key0 domain hs L hL) (toTK R L off)
      (stepsK R L off W hW hW64) G (adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).length := by
  rw [adaptHeads_J R L pr off W hW hW64 key0 domain hs hL G P o n hl hok, segHeads_J3]
  generalize (tgtJ R L pr P o (((nestEncB R key0 domain hs L hL).chainFrom G []
    ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take (n1J pr P o))) = x at hc ⊢
  generalize (((nestEncB R key0 domain hs L hL).chainFrom G [] ((seg1 R L pr P o ++ seg2 R L P o x).flatMap
    (stepsK R L off W hW hW64).items)).take (n1J pr P o + n2J P o)) = τ at hc ⊢
  have hok3 := h3ok (ptJ R L pr P o τ).2 (gensJ R L pr P o τ)
  have hfit3 := h3fit (ptJ R L pr P o τ).2 (gensJ R L pr P o τ)
  have hfitL : ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ))), NIt.Fits R L (.std (some P.kOpen) it) := by
    intro it hit
    refine hfit3 it ?_
    rw [Link.stpsOps_append, opItems_append]
    exact List.mem_append_left _ hit
  have hsplit := nHeads_append R L _ (some P.kOpen) _ _ (batStps P.wB) (stpOK_left _ _ _ _ hok3) hfitL
  have hab : AbOnly (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ)) := by
    intro s hs'
    exact abOnly_t3 _ _ s (List.mem_append_left _ hs')
  have hn3 := len_nHeads_ab R L off W hW hW64 (some P.kOpen) _ _ hab hfitL
  rw [t3Stps_length, hc] at hn3
  have h1 := len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo
  have h2 := len_seg2 R L off W hW hW64 P o x (h2ok x) (h2fit x)
  have hpre : ((seg1 R L pr P o ++ seg2 R L P o x ++ nHeads R L (some P.kOpen)
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps (ptJ R L pr P o τ).2 (gensJ R L pr P o τ))).flatMap
        (stepsK R L off W hW hW64).items).length = n1J pr P o + n2J P o + (1 + 2 * c) := by
    rw [List.flatMap_append, List.flatMap_append, List.length_append, List.length_append, h1, h2, hn3]
  unfold seg3
  rw [hsplit, ← List.append_assoc]
  refine ⟨tRem_cut W (toTK R L off) _ (stepsK_ok R L off W hW hW64) _ G _ _ _ hpre, ?_⟩
  rw [cChain_length, List.flatMap_append, List.length_append, hpre]
  omega

end CutsJ

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.CutJ

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `stpHeads_append` splits a concrete list (an absorb, then a run of
two squeezes) at its absorb, and the heads are the absorb and the run's first squeeze (two heads for three items). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Link.stpHeads 0 ([Link.Stp.ab [1] [2]] ++ [Link.Stp.sq 2])
    = Link.stpHeads 0 [Link.Stp.ab [1] [2]] ++ Link.stpHeads (0 + UInt64.ofNat (Link.stpsSq [Link.Stp.ab [1] [2]]))
      [Link.Stp.sq 2]
  honestAccepts _ := (Link.stpHeads 0 [Link.Stp.ab [1] [2], Link.Stp.sq 2]).length = 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), stpHeads_append 0 _ _, stpHeads_length 0 _⟩

end ZK60.Lib.SegmentRun.JTowerSound.CutJ
