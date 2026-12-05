/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (a), session 10:
**segment 2's reader returns the executable's batched target** on the chain of segment 1 (`SegJ.lean`, `SegRun.lean`).

Segment 2 of `segsJ` absorbs `tgtJ`, the batched target read off the bind's draw run (chain entries `i0J … i0J + wT`).
On the chain of segment 1 those entries are the block run's squeeze outputs (`seg1_state`'s trace, `snd_of_trace`),
so `tgtJ` is `claimBatch`'s target at the executable's draws (`tgtRd_eq`):

* `digsAt_append`, `digsAt_take`, `digsAt_map` (digests of a chain window, unchanged by extending or cutting the chain
  past it);
* `ops_bind_split`, `len_ops_bind1` (the run through the bind's absorbs, then the `wT` draws);
* **`digs_bind`**: the chain of segment 1 carries, at `i0J … i0J + wT`, the outputs of the `wT` squeezes from the
  block transcript after the bind's absorbs;
* **`tgtJ_seg1`**: on any cut of that chain past the draw run (segment 2 reads the cut at `n1J`), `tgtJ` returns the
  target `claimBatch` computes at the executable's draws;
* `seg1Tr_key`, `seg1Tr_counter`, **`seg2_state`**: segment 2 continues the executable run: from the first rung's
  transcript after segment 1 (keyed `K_open`, counter `0`), the run of segment 2's steps at any target ends at the
  chain's last digest after segment 2's heads, its new entries the run's trace (`runSteps_nest`).

No probability bound. Witness `nonVacuity`: `digsAt_append` and `digsAt_take` at a concrete chain (the window `[1, 2)`
of `[(0, 5), (0, 6)]` is `[6]`, also after appending `(0, 7)` and after cutting at `2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegRun
import ZK60Formal.ExecBlockFS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB drawFields claimBatch)

section SegRead

/-- A chain window's digests do not change when the chain is extended. -/
theorem digsAt_append {It D : Type} (X Y : List (It × D)) (i n : ℕ) (h : i + n ≤ X.length) :
    digsAt (X ++ Y) i n = digsAt X i n := by
  unfold digsAt
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- A chain window's digests do not change when the chain is cut past it. -/
theorem digsAt_take {It D : Type} (X : List (It × D)) (i n k : ℕ) (h : i + n ≤ k) :
    digsAt (X.take k) i n = digsAt X i n := by
  unfold digsAt
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- A chain window's digests, read off the chain's digest list. -/
theorem digsAt_map {It D : Type} (X : List (It × D)) (i n : ℕ) :
    digsAt X i n = ((X.map Prod.snd).drop i).take n := by
  unfold digsAt
  rw [List.map_take, List.map_drop]

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)
variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- The block run's operations: through the bind's absorbs, then the `wT` draws. -/
theorem ops_bind_split (P : JSegP) (o : JHd) :
    Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))
      = Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ List.replicate P.wT Op.squeeze := by
  rw [← List.append_assoc, Link.stpsOps_append]
  simp [Link.stpsOps, Link.Stp.ops]

/-- The run through the bind's absorbs has `i0J` operations. -/
theorem len_ops_bind1 (o : JHd) : (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)).length = i0J pr o := by
  rw [Link.stpsOps_append, List.length_append, len_ops_ab _ (abOnly_bind o)]
  rfl

/-- **The chain of segment 1 carries the bind's draw outputs** at `i0J … i0J + wT`: the `wT` squeezes of the block
transcript after the run through `M` and the bind's four absorbs. -/
theorem digs_bind (P : JSegP) (o : JHd)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    digsAt ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        (i0J pr o) P.wT
      = (opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) (List.replicate P.wT Op.squeeze)).map Prod.snd := by
  set C := nestEncB R P.key domain hs L hL with hC
  set S := stepsK R L off W hW hW64 with hS
  set blk := (nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).flatMap S.items with hblk
  obtain ⟨rest, hrest⟩ : ∃ rest, (seg1 R L pr P o).flatMap S.items = blk ++ rest := by
    unfold seg1
    simp only [List.flatMap_append, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨ext, hext, -⟩ := C.chainFrom_eq_append G rest (C.chainFrom G [] blk)
  obtain ⟨-, hb2⟩ := runSteps_nest R L off W hW hW64 P.key domain hs hL G
    (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) (Tr.newKeyed (liftH G) domain P.key) P.key 0 [] rfl rfl
    h1ok h1fit (newKeyed_nest R L P.key domain hs hL G)
  rw [List.length_nil, List.drop_zero] at hb2
  have hlen : (C.chainFrom G [] blk).length = i0J pr o + P.wT := by
    rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add, hblk,
      len_nHeads R L off W hW hW64 _ 0 _ h1ok h1fit, len_ops_bind]
  rw [hrest, ChainEnc.chainFrom_append, hext, digsAt_append _ _ _ _ (by omega), digsAt_map,
    snd_of_trace (toTK R L off) P.key off _ _ hb2, ops_bind_split, ZK60.Exec.Block.opTrace_append, List.map_append,
    List.drop_left' (by rw [List.length_map, ZK60.Exec.Block.opTrace_length, len_ops_bind1]),
    List.take_of_length_le (by rw [List.length_map, ZK60.Exec.Block.opTrace_length, List.length_replicate])]

/-- **Segment 2's target is the executable's**: on any cut, past the draw run, of the chain of segment 1, `tgtJ`
returns the target `claimBatch` computes at the executable's draws (the draws from the block transcript after the
bind's absorbs succeed with `ws`, `claimBatch` with `tgt`). -/
theorem tgtJ_seg1 (P : JSegP) (o : JHd)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (k : ℕ) (hk : i0J pr o + P.wT ≤ k) (ws : List Fp2) (t' : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, t'))
    (tgt : Fp2) (ts : List ZK60.B6b.TowerExec.WTerm)
    (hcb : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)) :
    tgtJ R L pr P o (((nestEncB R P.key domain hs L hL).chainFrom G []
      ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).take k) = tgt := by
  unfold tgtJ
  refine tgtRd_eq (liftH G) _ t' _ _ _ _ _ _ _ _ ?_ ws hws tgt ts hcb
  rw [digsAt_take _ _ _ _ hk]
  exact digs_bind R L off W hW hW64 domain hs hL G pr P o h1ok h1fit

/-- The first rung's transcript after segment 1 is keyed `K_open`. -/
theorem seg1Tr_key (H : HIn → Dig) (P : JSegP) (o : JHd) (cA cC cF : Tr) (hkF : cF.key = some P.kOpen) :
    (seg1Tr domain pr H P o cA cC cF).key = some P.kOpen := by
  unfold seg1Tr
  rw [runOps_key]
  exact hkF

/-- The first rung's transcript after segment 1 is at counter `0` (segment 1 only absorbs under `K_open`). -/
theorem seg1Tr_counter (H : HIn → Dig) (P : JSegP) (o : JHd) (cA cC cF : Tr) (h0F : cF.counter = 0) :
    (seg1Tr domain pr H P o cA cC cF).counter = 0 := by
  unfold seg1Tr
  rw [runOps_counter, Link.opsCtr_stpsOps, stpsSq_ab _ (abOnly_geoStart P.G o), Link.u64_add_ofNat_zero]
  exact h0F

/-- **Segment 2 continues the executable run**: from the first rung's transcript after segment 1 (`seg1_state`), the
run of segment 2's steps at any target `x` ends at the chain's last digest after segment 2's heads, and the new
entries, read through `toTK`, are its trace read through `keyE`. -/
theorem seg2_state (P : JSegP) (o : JHd) (cA cC cF : Tr)
    (hkA : cA.key = some P.kOpen) (hkC : cC.key = some P.kOpen) (hkF : cF.key = some P.kOpen)
    (h0A : cA.counter = 0) (h0C : cC.counter = 0) (h0F : cF.counter = 0)
    (hpA : cA.state = o.prevA) (hpC : cC.state = o.prevC) (hpF : cF.state = o.prevF)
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
    (x : Fp2) (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it)) :
    (runOps (liftH G) (seg1Tr domain pr (liftH G) P o cA cC cF) (Link.stpsOps (s2 P o x))).state
        = (nestEncB R P.key domain hs L hL).lastD G ((nestEncB R P.key domain hs L hL).chainFrom G
            ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
            ((seg2 R L P o x).flatMap (stepsK R L off W hW hW64).items))
      ∧ (((nestEncB R P.key domain hs L hL).chainFrom G
            ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
            ((seg2 R L P o x).flatMap (stepsK R L off W hW hW64).items)).drop
            ((nestEncB R P.key domain hs L hL).chainFrom G []
              ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items)).length).map (toTE (toTK R L off))
        = (opTrace (liftH G) (seg1Tr domain pr (liftH G) P o cA cC cF) (Link.stpsOps (s2 P o x))).map
            (keyE (some P.kOpen) off) :=
  runSteps_nest R L off W hW hW64 P.key domain hs hL G (s2 P o x) _ (some P.kOpen) 0 _
    (seg1Tr_key domain pr (liftH G) P o cA cC cF hkF) (seg1Tr_counter domain pr (liftH G) P o cA cC cF h0F) h2ok h2fit
    (seg1_state R L off W hW hW64 domain hs hL G pr P o cA cC cF hkA hkC hkF h0A h0C h0F hpA hpC hpF h1ok h1fit hrA hrC
      hrF hcnt hctx hgeo).1

end SegRead

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegRead

open ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): on the chain `[(0, 5), (0, 6)]` the window `[1, 2)` is `[6]`
(`digsAt`), unchanged after appending `(0, 7)` (`digsAt_append`'s premise `1 + 1 ≤ 2` holds) and after cutting at `2`
(`digsAt_take`); cutting at `1` (BELOW the window's end) loses it. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 1 + 1 ≤ [((0 : ℕ), (5 : ℕ)), (0, 6)].length
  honestAccepts _ := digsAt [((0 : ℕ), (5 : ℕ)), (0, 6)] 1 1 = [6]
    ∧ digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)] ++ [(0, 7)]) 1 1 = [6]
    ∧ digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)].take 2) 1 1 = [6]
    ∧ digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)].take 1) 1 1 = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have h6 : digsAt [((0 : ℕ), (5 : ℕ)), (0, 6)] 1 1 = [6] := by decide
  refine ⟨(), ?_, h6, ?_, ?_, ?_⟩
  · show 1 + 1 ≤ 2
    exact le_refl 2
  · show digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)] ++ [(0, 7)]) 1 1 = [6]
    rw [digsAt_append _ _ _ _ (le_refl 2)]
    exact h6
  · show digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)].take 2) 1 1 = [6]
    rw [digsAt_take _ _ _ _ (le_refl 2)]
    exact h6
  · show digsAt ([((0 : ℕ), (5 : ℕ)), (0, 6)].take 1) 1 1 = []
    decide

end ZK60.Lib.SegmentRun.JTowerSound.SegRead
