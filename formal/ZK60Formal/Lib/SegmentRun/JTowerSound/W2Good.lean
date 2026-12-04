/-
D102 step 7, lane J7 tower soundness, bridge B6 (D63, profile J `w16b6j-dev-v1`; ruling R1, 2026-12-04): **the W2
event `W2Good` defined** as the W2 rung's `Good` on the executable hand-off, in a form the `BlkInst` constructor (the
J7 closure lane) can consume.

The block's tower (`towerStep`, `JBlockVerify.lean`; `TowerExec.towerVerify`) binds the source claims, replays the
first rung (`first.replay`) to the W2 batch `b2`, then runs the later chain (`laterChain`) from `b2`. The first rung
hands the later rungs ONE claim: the batch `b2` (weights on the W2 message's cells, row-major, and a target), which
the later rungs check against the committed W2 matrix (`replay_eq_some_iff`, `B6bTowerExecSpec.lean`: the weights fill
the source's `rows × width` cells).

**What is defined and proved.**
* `batchClaim`, `BatchGood`: a batch's claim on a message table read in `K`, and the W2 rung's `Good` (the table close
  to the code and the claim true of its decoding), for any code `enc`, radius `e`, row and column readings.
* `w2HandOf`: the hand-off the block's tower computes on its outer transcript (`towerStep`'s source split,
  `srcEval`, `decodeTower`, `bindBlock`, `first.replay`): the W2 batch, the W2 root the verifier USES
  (`(first sc).w2Root fp` of the decoded first-rung proof, `towerVerify`) and the decoded later tail.
* **`W2GoodB`**: the block's W2 event: on every run of J's block verifier up to the tower, every W2 batch the tower
  computes is `BatchGood` of the W2 table `Vw2 log w2Root` extracted from the prover's log at THAT W2 root. Consumed as
  `bi.W2Good := W2GoodB key domain bi.jp A U enc e rowOf colOf Vw2` (`A` the block's prover).
* **`towerStep_w2`**: an accepted `towerStep` computes its hand-off (`w2HandOf = some (b2, w2Root, tail)`) and its
  later chain accepts from that `b2` at that root on that tail.
* **`evLater_sub_w2`**, **`hLater_of_w2`**: with `bi.W2Good = W2GoodB ..`, `evLater` is inside `evLaterW2`: J's block
  accepts, its tower's hand-off `(b2, w2Root, tail)` is the decoded one, `b2` is not `BatchGood` of the table extracted
  at `w2Root`, and the later chain accepts from `b2` at `w2Root` on `tail` (the later rungs from a
  doomed start: the event bridge B7 bounds); the probability transfer.
* Witness `batchGood_zero` (`BatchGood` holds: zero table, zero weights, zero target) and failure fixture
  `batchGood_fail` (zero weights, target `U ≠ 0`: `BatchGood` fails): the reduced event's `¬ BatchGood` conjunct has a
  member, the premise `W2Good = W2GoodB` is a real predicate (both values occur).

No new probability bound here (inclusion and transfer). Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound
import ZK60Formal.B6bTowerExecSpec

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b.TowerExec (Batch LaterTail decodeTower bindBlock context laterChain)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The W2 rung's `Good` on a batch -/

section Good

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι]

/-- **A batch's claim** on a message table `M` (row `r`, column `c`), read in `K`: `Σ_{r<rows, c<width}
weights[r·width + c]·M r c` (the weights fill the source's cells row-major, `replay_eq_some_iff`). -/
def batchClaim (U : K) (b : Batch) (M : ℕ → ℕ → K) : K :=
  ∑ r ∈ Finset.range b.rows, ∑ c ∈ Finset.range b.width,
    (b.weights.getD (r * b.width + c) Fp2.zero).toK U * M r c

/-- **The W2 rung's `Good`** on the batch `b` and the committed table `V`: `V` is close to the code and `b`'s claim is
true of `V`'s decoding (row `r`, column `c` read at `rowOf r`, `colOf c`). -/
def BatchGood (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ) (b : Batch)
    (V : R → ι → K) : Prop :=
  Code.Close (LinearMap.range enc) e V
    ∧ batchClaim U b (fun r c => decodeRows enc e V (rowOf r) (colOf c)) = b.target.toK U

end Good

/-! ## 2. The tower's W2 batch, and the block's W2 event -/

section W2

variable {SrcC FP : Type} {L : ℕ}

/-- **The hand-off the block's tower computes** on the outer transcript `t` (`towerStep` up to `first.replay`): the W2
batch `b2`, the W2 root the verifier uses (`(J.first sc).w2Root fp`, `towerVerify`, `B6bTowerExec.lean`; the root is
read from the decoded first-rung proof `fp`) and the later rungs' decoded tail. -/
def w2HandOf (H : HIn → Dig) (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8)
    (t : Tr) : Option (Batch × Dig × LaterTail) := do
  let (hs, bal) ← splitLast hc
  guard (balanceOk bal = true)
  let sc ← J.srcEval ac hs bal
  let (fp, tail) ← decodeTower J.cfg.later ((J.first sc).decode aRoot hRoot) bytes
  let (_, parent, ws) ← bindBlock H J.cfg.kOpen t aRoot hRoot (ac.map Block.ZClaim.value)
    (hs.map Block.ZClaim.value ++ [Fp2.zero]) J.cfg.allowZero
  let b2 ← (J.first sc).replay (context H J.cfg.kOpen J.cfg.later parent) ws aRoot hRoot fp
  pure (b2, (J.first sc).w2Root fp, tail)

/-- **An accepted `towerStep` computes its hand-off, and its later chain accepts from THAT batch, at THAT W2 root,
on THAT tail** (the root and tail the verifier decoded, not any). -/
theorem towerStep_w2 (H : HIn → Dig) (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t t' : Tr) (h : towerStep H J aRoot hRoot ac hc bytes t = some t') :
    ∃ b2 w2Root tail, w2HandOf H J aRoot hRoot ac hc bytes t = some (b2, w2Root, tail)
      ∧ ∃ terminal, laterChain H J.tags J.cfg.nttLog J.cfg.later w2Root b2 tail = some terminal := by
  unfold towerStep ZK60.B6b.TowerExec.towerVerify at h
  unfold w2HandOf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨⟨hs, bal⟩, hsp, u, hg, sc, hsc, ⟨fp, tail⟩, hdec, ⟨trial, parent, ws⟩, hb, b2, hr, terminal, hl, -⟩ := h
  exact ⟨b2, (J.first sc).w2Root fp, tail,
    ⟨⟨hs, bal⟩, hsp, u, hg, sc, hsc, ⟨fp, tail⟩, hdec, ⟨trial, parent, ws⟩, hb, b2, hr, rfl⟩, terminal, hl⟩

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι]
variable (key : Option Dig) (domain : List UInt8)

/-- **The block's W2 event** (bridge B6): on every run of J's block verifier on the prover's output up to its tower
(the LogUp challenges `bga`, the slot loop, `M`'s opening, the tower's bytes), every W2 batch the tower computes is
`BatchGood` of the W2 table `Vw2 log w2Root` extracted from the prover's log at the W2 root the verifier uses (for the
code: `w2Tab` of `w2ColX` at that root, `B6bFirstRoot.lean`, `B6bFirstW2.lean`). The `BlkInst` constructor sets
`W2Good := W2GoodB key domain jp A U enc e rowOf colOf Vw2`. -/
def W2GoodB (jp : JParams SrcC FP) (A : OC (QB L) Dig JOut) (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (rowOf : ℕ → R) (colOf : ℕ → μ) (Vw2 : List (QB L × Dig) → Dig → R → ι → K) (G : QB L → Dig) : Prop :=
  ∀ (rs : List SlotRec) (acc : Acc) (t4 t5 : Tr) (bytes : List UInt8) (b2 : Batch) (w2Root : Dig) (tail : LaterTail),
    slotsLoop (liftH G) jp.P
        (jBga (liftH G) jp (A.run G).2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (A.run G).1.1)).1.1
        (jBga (liftH G) jp (A.run G).2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (A.run G).1.1)).1.2.1
        (jBga (liftH G) jp (A.run G).2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (A.run G).1.1)).1.2.2
        [] 0 (A.run G).2.slots {}
        (jHdr (liftH G) jp (A.run G).2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (A.run G).1.1))
      = .ok (rs, acc, t4) →
    jp.P.maskVerify (liftH G) (A.run G).2.maskRoot (acc.fs ++ acc.hostFs) (A.run G).2.maskOpen t4 = .ok t5 →
    (A.run G).1.2 = some bytes →
    w2HandOf (liftH G) jp (A.run G).2.aRoot (A.run G).2.hRoot acc.claims.a (acc.claims.h ++ [jp.P.logupSumClaim])
      bytes t5 = some (b2, w2Root, tail) →
    BatchGood U enc e rowOf colOf b2 (Vw2 (A.runLog G).2 w2Root)

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The later rungs' event of block `k`** (what bridge B7 bounds): J's block verifier accepts, the tower's W2 batch
`b2` is NOT `BatchGood` of the W2 table extracted at the verifier's W2 root, and the later chain accepts from `b2` at
that root on the decoded tail. -/
def evLaterW2 (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
    (Vw2 : List (QB L × Dig) → Dig → R → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
    ∧ ∃ t4 t5 bytes b2 w2Root tail, slotsLoop (liftH G) bi.jp.P bga.1 bga.2.1 bga.2.2 [] 0 (bi.A.run G).2.slots {}
        (jHdr (liftH G) bi.jp (bi.A.run G).2
          (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bi.A.run G).1.1)) = .ok (rs, acc, t4)
      ∧ bi.jp.P.maskVerify (liftH G) (bi.A.run G).2.maskRoot (acc.fs ++ acc.hostFs) (bi.A.run G).2.maskOpen t4
        = .ok t5
      ∧ (bi.A.run G).1.2 = some bytes
      ∧ w2HandOf (liftH G) bi.jp (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot acc.claims.a
          (acc.claims.h ++ [bi.jp.P.logupSumClaim]) bytes t5 = some (b2, w2Root, tail)
      ∧ (∃ terminal, laterChain (liftH G) bi.jp.tags bi.jp.cfg.nttLog bi.jp.cfg.later w2Root b2 tail = some terminal)
      ∧ ¬ BatchGood U enc e rowOf colOf b2 (Vw2 (bi.A.runLog G).2 w2Root)

/-- **`evLater` ⊆ the later rungs' event**, when `bi.W2Good` is the block's W2 event `W2GoodB`. -/
theorem evLater_sub_w2 (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
    (Vw2 : List (QB L × Dig) → Dig → R → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (hW : ∀ G, bi.W2Good G ↔ W2GoodB key domain bi.jp bi.A U enc e rowOf colOf Vw2 G) (G : QB L → Dig)
    (h : evLater key domain k bi G) :
    evLaterW2 key domain U enc e rowOf colOf Vw2 k bi G := by
  obtain ⟨bga, rs, acc, hw, hn⟩ := h
  have hw' := hw
  obtain ⟨-, hbga, t4, t5, bytes, t', hsl, -, hm, hby, ht⟩ := hw'
  rw [hW G] at hn
  simp only [W2GoodB, not_forall] at hn
  obtain ⟨rs', acc', t4', t5', bytes', b2', r', tl', hsl', hm', hby', hb2', hng⟩ := hn
  subst hbga
  rw [hsl] at hsl'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsl'
  obtain ⟨rfl, rfl, rfl⟩ := hsl'
  rw [hm] at hm'
  simp only [Except.ok.injEq] at hm'
  subst hm'
  rw [hby] at hby'
  simp only [Option.some.injEq] at hby'
  subst hby'
  obtain ⟨b2, r, tl, hb2, hlater⟩ := towerStep_w2 (liftH G) bi.jp _ _ _ _ bytes t5 t' ht
  rw [hb2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb2'
  obtain ⟨rfl, rfl, rfl⟩ := hb2'
  exact ⟨_, rs, acc, hw, t4, t5, bytes, b2, r, tl, hsl, hm, hby, hb2, hlater, hng⟩

/-- **`hLater` from a bound on the later rungs' event** (the probability transfer of `evLater_sub_w2`). -/
theorem hLater_of_w2 (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
    (Vw2 : List (QB L × Dig) → Dig → R → ι → K) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (hW : ∀ G, bi.W2Good G ↔ W2GoodB key domain bi.jp bi.A U enc e rowOf colOf Vw2 G) (ε : ℝ≥0∞)
    (hw2 : prH (evLaterW2 key domain U enc e rowOf colOf Vw2 k bi) ≤ ε) :
    prH (evLater (K := K) key domain k bi) ≤ ε :=
  le_trans (jprH_mono (evLater_sub_w2 key domain U enc e rowOf colOf Vw2 k bi hW)) hw2

end W2

/-! ## 3. Witness and failure fixture for `BatchGood` -/

section Fixture

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι]

omit [Algebra GF K] in
/-- The zero table is close to every linear code. -/
theorem close_zero (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) :
    Code.Close (LinearMap.range enc) e (0 : R → ι → K) :=
  ⟨Finset.univ, by simp, fun _ => Submodule.zero_mem _⟩

/-- A batch with all-zero weights and the given target. -/
def zeroBatch (rows width : ℕ) (target : Fp2) (tr : Tr) : Batch :=
  ⟨rows, width, List.replicate (rows * width) Fp2.zero, target, tr, false⟩

theorem batchClaim_zeroBatch (U : K) (rows width : ℕ) (target : Fp2) (tr : Tr) (M : ℕ → ℕ → K) :
    batchClaim U (zeroBatch rows width target tr) M = 0 := by
  unfold batchClaim zeroBatch
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
  have h0 : ((List.replicate (rows * width) Fp2.zero).getD (r * width + c) Fp2.zero) = Fp2.zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  simp only [h0, ZK60.B6b.TowerExec.toK_zero, zero_mul]

/-- **Witness**: `BatchGood` holds on the zero table with zero weights and the zero target. -/
theorem batchGood_zero (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
    (rows width : ℕ) (tr : Tr) :
    BatchGood U enc e rowOf colOf (zeroBatch rows width Fp2.zero tr) (0 : R → ι → K) :=
  ⟨close_zero enc e, by rw [batchClaim_zeroBatch]; exact (ZK60.B6b.TowerExec.toK_zero U).symm⟩

/-- **Failure fixture**, for any `U ≠ 0`: with zero weights and the target `fp2U` (read as `U`), `BatchGood` fails on
every table, so the later rungs' event's `¬ BatchGood` conjunct has a member. -/
theorem batchGood_fail_ne (U : K) (hU0 : U ≠ 0) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (rowOf : ℕ → R) (colOf : ℕ → μ) (rows width : ℕ) (tr : Tr) (V : R → ι → K) :
    ¬ BatchGood U enc e rowOf colOf (zeroBatch rows width fp2U tr) V := by
  rintro ⟨-, h⟩
  rw [batchClaim_zeroBatch] at h
  change (0 : K) = fp2U.toK U at h
  rw [toK_fp2U] at h
  exact hU0 h.symm

/-- **Failure fixture** at J's field (`U² = 7`). -/
theorem batchGood_fail (U : K) (hU : U ^ 2 = algebraMap GF K 7) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (rowOf : ℕ → R) (colOf : ℕ → μ) (rows width : ℕ) (tr : Tr) (V : R → ι → K) :
    ¬ BatchGood U enc e rowOf colOf (zeroBatch rows width fp2U tr) V :=
  batchGood_fail_ne U (u_ne_zero_of_sq U hU) enc e rowOf colOf rows width tr V

end Fixture

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.W2Good

open ZK60.Exec ZK60.Exec.Block ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-- The component's non-vacuity (gate convention): over the Goldilocks field (`μ = ι = R = Fin 1`, `enc = id`, the
zero table), `BatchGood` HOLDS for the zero-weight, zero-target batch on every transcript (premise), and FAILS for the
zero-weight batch with target `fp2U` at `U = 1` (`batchGood_fail_ne`: the later rungs' event's `¬ BatchGood`
conjunct inhabited). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ tr : Tr, BatchGood (1 : GF) (LinearMap.id : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF)) 0
    (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (zeroBatch 1 1 Fp2.zero tr) (0 : Fin 1 → Fin 1 → GF)
  honestAccepts _ := ∀ tr : Tr, ¬ BatchGood (1 : GF) (LinearMap.id : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF)) 0
    (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (zeroBatch 1 1 fp2U tr) (0 : Fin 1 → Fin 1 → GF)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun tr => batchGood_zero (1 : GF) _ 0 _ _ 1 1 tr,
    fun tr => batchGood_fail_ne (1 : GF) one_ne_zero _ 0 _ _ 1 1 tr _⟩

end ZK60.Lib.SegmentRun.JTowerSound.W2Good
