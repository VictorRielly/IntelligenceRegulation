/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L37: **the W2 event at the
label-free cut** (`absAny`), the twin of `W2Good.W2GoodB` / `evLaterW2` at the table the later cover reads.

`W2Good.W2GoodB` takes its W2 table `Vw2` as a parameter; the tower lane's export `Vx.Vw2J` cuts the prover's log at the
W2 root's first absorb under ONE label (`absLbl`). The later cover `LaterCovJ.ljCoverJ` reads W2's table through the
cut reader `LaterFamJ.oRd` at the first absorb of the root under ANY keyed label (`LaterFamJ.absAny`: a header reader
sees only bytes), with the extractor fixed in `LaterXCol` (`xVr := xLat .. s2.role s2.codeLog s2.rowVars s2.rows`).
Its premise `hng` (W2's batch is not `BatchGood` of that table) is therefore `evLaterW2`'s conjunct at the table
**`Vw2A`** below, not at `Vw2J`.

* **`Vw2A`**: the W2 table at the `absAny` cut (the columns `LaterXCol.xLat` extracts there); **`vw2A_oRd`**: the
  later cover's reader `oRd A xVr d ((A.runLog G).2 ++ Rl) (some r.toList)` IS `Vw2A (A.runLog G).2 r`, for every
  verifier suffix `Rl`;
* **`W2GoodA`**, **`evLaterW2A`**: `W2GoodB` and `evLaterW2` at `Vw2A`; **`evLater_sub_w2A`**, **`hLater_of_w2A`**:
  with `bi.W2Good` set to `W2GoodA`, `evLater` is inside `evLaterW2A` and its probability transfers (instances of the
  tower lane's `evLater_sub_w2`, `hLater_of_w2`, which are uniform in `Vw2`);
* **`hng_oRd`**, **`evLaterW2A_oRd`**: `evLaterW2A`'s `¬ BatchGood` conjunct is `ljCoverJ`'s `hng` exactly (at the
  reader on any log extending the prover's run log), with every other conjunct kept;
* **`vw2A_of_auth`**: outside W2's extraction failure event at the `absAny` cut (`LaterXCol.XEv` at role `.w2`, the
  event of `B6bFirstW2.firstW2_extract_fail` at `absOf := absAny`, **`xEvW2_iff`**), the table `Vw2A` on the run's log
  at the prover's root reads an authenticated column's pairs (the twin of `Vx.vw2J_of_auth`);
* **`xEvW2_bound`**: that event's bound, `≤ collBound T Dig + (2T² + 2T)/|Dig|`, from `firstW2_extract_fail` at
  `absAny` (no new error term: it is the W2 member of the later window's side event `Xw`, `LaterXCol.xEv_bound` at
  `.w2`).

No new probability bound (`xEvW2_bound` is `firstW2_extract_fail` at `absOf := absAny`). Premises named: `hq` (the
verifier asks every path query of the authenticated column), `8·lanes ≤ L`; nothing carries a conclusion.

Witness (`nonVacuity`): on the empty log `Vw2A` is the zero table (`vw2A_nil`), and `BatchGood` holds there for the
zero-weight, zero-target batch; failure fixture: with target `fp2U` at `U = 1` it fails (`W2Good.batchGood_fail_ne`),
so `evLaterW2A`'s `¬ BatchGood` conjunct has a member at this very table.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.W2Good
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXCol

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The W2 table at the `absAny` cut -/

section Tab

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **The W2 table at the label-free cut**: on the prover's log `P`, at the root `r`, the table of the columns
extracted (under role `ro`'s tag, depth `depth`) from `P` cut at `r`'s first absorb under any keyed label. -/
noncomputable def Vw2A (ro : Role) (depth k rows : ℕ) :
    List (QB L × Dig) → Dig → (Fin k → Bool) → Fin (2 ^ depth) → K :=
  fun P r => xLat tags L h64 U ro depth k rows (cutAt absAny r P) r

/-- **The later cover's W2 reader is `Vw2A`**: the cut reader `oRd` with the extractor `xLat` at the root's bytes, on
any log extending the prover's run log, is `Vw2A` on the run log at that root. -/
theorem vw2A_oRd {γ : Type} (A : OC (QB L) Dig γ) (ro : Role) (depth k rows : ℕ)
    (d : (Fin k → Bool) → Fin (2 ^ depth) → K) (G : QB L → Dig) (Rl : List (QB L × Dig)) (r : Dig) :
    oRd A (xLat tags L h64 U ro depth k rows) d ((A.runLog G).2 ++ Rl) (some r.toList)
      = Vw2A tags L h64 U ro depth k rows (A.runLog G).2 r := by
  show cutRdD A (xLat tags L h64 U ro depth k rows) d ((A.runLog G).2 ++ Rl) r.toList = _
  rw [cutRdD_root, proverLog_runLog]
  rfl

/-- Nothing is extracted from the empty log. -/
theorem colXL_nil (ro : Role) (depth : ℕ) (r : Dig) (j : ℕ) : colXL tags L h64 ro depth [] r j = none := by
  unfold colXL MerkleEnc.extractCol
  cases (merkleEncV (tags ro) L h64).descend [] depth j r <;> simp [findPre]

/-- **On the empty log `Vw2A` is the zero table.** -/
theorem vw2A_nil (ro : Role) (depth k rows : ℕ) (r : Dig) :
    Vw2A tags L h64 U ro depth k rows [] r = 0 := by
  funext b j
  have hc : cutAt absAny r ([] : List (QB L × Dig)) = [] := rfl
  have hw : wXL tags L h64 ro depth [] r j = [] := by
    unfold wXL
    rw [colXL_nil]
  simp only [Vw2A, xLat, latTab, hc, hw, pairRow, Pi.zero_apply]
  split_ifs
  · show (Fp2.zero).toK U = 0
    exact toK_zero U
  · rfl

variable {α β : Type}

/-- **W2's extraction failure event at the `absAny` cut is `firstW2_extract_fail`'s event** at `absOf := absAny`. -/
theorem xEvW2_iff (A : OC (QB L) Dig α) (rW : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) :
    XEv tags L h64 .w2 A rW V G
      ↔ ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColV L)), (merkleEncV (tags .w2) L h64).Opens G h (rW (A.run G)) j o
        ∧ (∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G j o, v ∈ OC.queries G (A.bind V))
        ∧ (merkleEncV (tags .w2) L h64).extractCol (cutAt absAny (rW (A.run G)) (A.runLog G).2) h j (rW (A.run G))
          ≠ some o.col :=
  Iff.rfl

/-- **The W2 extraction bound at the `absAny` cut**, from `B6bFirstW2.firstW2_extract_fail` at `absOf := absAny`: the
same term as `LaterXCol.xEv_bound` at `.w2` (the W2 member of the later window's `Xw`), so no new error term. -/
theorem xEvW2_bound (A : OC (QB L) Dig α) (rW : α → Dig) (V : α → OC (QB L) Dig β) (T : ℕ)
    (hCm : (A.bind V).Bounded T) :
    prH (XEv tags L h64 .w2 A rW V)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig :=
  firstW2_extract_fail tags L h64 absAny A rW V T hCm

/-- **An accepted W2 column is the `Vw2A` table's column** (twin of `Vx.vw2J_of_auth` at the `absAny` cut): outside
W2's extraction failure event `XEv .. .w2`, at a position whose column the executable check accepts against the
prover's root, `Vw2A` on the run's log at that root reads the accepted column's pair at row `rowIdx k b`. -/
theorem vw2A_of_auth (A : OC (QB L) Dig α) (rW : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hX : ¬ XEv tags L h64 .w2 A rW V G) (s : Shp) (hs : s.role = .w2) (k rows : ℕ) (j : Fin (2 ^ s.codeLog))
    (c : Col) (hL : 8 * s.lanes ≤ L) (h : authenticate (liftH G) tags s (rW (A.run G)) j c = true)
    (hq : ∀ hc : 8 * c.words.length ≤ L,
      ∀ v ∈ (merkleEncV (tags .w2) L h64).openQs G j ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) (b : Fin k → Bool) :
    Vw2A tags L h64 U s.role s.codeLog k rows (A.runLog G).2 (rW (A.run G)) b j
      = pairRow U rows c.words (rowIdx k b) := by
  have hw := wXL_of_auth tags L h64 .w2 A rW V G hX [] s hs j c hL h hq
  rw [proverLog_runLog] at hw
  rw [hs]
  simp only [Vw2A, xLat, latTab, hw]

end Tab

/-! ## 2. `W2GoodB` and `evLaterW2` at `Vw2A`, and `ljCoverJ`'s `hng` -/

section Good

variable {SrcC FP : Type} {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] {μ : Type}
variable (key : Option Dig) (domain : List UInt8)

/-- **The block's W2 event at the `absAny` cut**: `W2GoodB` with the table `Vw2A` (role `ro`, depth `depth`, `k` row
variables, `rows` real rows). The `BlkInst` constructor sets `W2Good := W2GoodA ..` for the later cover's reading. -/
def W2GoodA (jp : JParams SrcC FP) (A : OC (QB L) Dig JOut) (U : K) (ro : Role) (depth k rows : ℕ)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ) (rowOf : ℕ → (Fin k → Bool)) (colOf : ℕ → μ)
    (G : QB L → Dig) : Prop :=
  W2GoodB key domain jp A U enc e rowOf colOf (Vw2A tags L h64 U ro depth k rows) G

variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The later rungs' event of block `k` at the `absAny` cut**: `evLaterW2` with the table `Vw2A`. -/
def evLaterW2A (U : K) (ro : Role) (depth kv rows : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ)
    (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig) : Prop :=
  evLaterW2 key domain U enc e rowOf colOf (Vw2A tags L h64 U ro depth kv rows) k bi G

/-- **`evLater` ⊆ `evLaterW2A`** when `bi.W2Good` is `W2GoodA` (`evLater_sub_w2` at `Vw2A`). -/
theorem evLater_sub_w2A (U : K) (ro : Role) (depth kv rows : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ)
    (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (hW : ∀ G, bi.W2Good G ↔ W2GoodA tags h64 key domain bi.jp bi.A U ro depth kv rows enc e rowOf colOf G)
    (G : QB L → Dig) (h : evLater key domain k bi G) :
    evLaterW2A tags h64 key domain U ro depth kv rows enc e rowOf colOf k bi G :=
  evLater_sub_w2 key domain U enc e rowOf colOf (Vw2A tags L h64 U ro depth kv rows) k bi hW G h

/-- **`hLater` from a bound on `evLaterW2A`** (`hLater_of_w2` at `Vw2A`). -/
theorem hLater_of_w2A (U : K) (ro : Role) (depth kv rows : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ)
    (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (hW : ∀ G, bi.W2Good G ↔ W2GoodA tags h64 key domain bi.jp bi.A U ro depth kv rows enc e rowOf colOf G)
    (ε : ℝ≥0∞) (hw2 : prH (evLaterW2A tags h64 key domain U ro depth kv rows enc e rowOf colOf k bi) ≤ ε) :
    prH (evLater (K := K) key domain k bi) ≤ ε :=
  hLater_of_w2 key domain U enc e rowOf colOf (Vw2A tags L h64 U ro depth kv rows) k bi hW ε hw2

/-- **`hng` at the later cover's reader** (pointwise): `¬ BatchGood` of `Vw2A` on the run log at `r` is `¬ BatchGood`
of the cut reader `oRd` at `r`'s bytes on any log extending the run log. -/
theorem hng_oRd {γ : Type} (A : OC (QB L) Dig γ) (U : K) (ro : Role) (depth kv rows : ℕ)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ) (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (b2 : Batch)
    (d : (Fin kv → Bool) → Fin (2 ^ depth) → K) (G : QB L → Dig) (Rl : List (QB L × Dig)) (r : Dig)
    (h : ¬ BatchGood U enc e rowOf colOf b2 (Vw2A tags L h64 U ro depth kv rows (A.runLog G).2 r)) :
    ¬ BatchGood U enc e rowOf colOf b2 (oRd A (xLat tags L h64 U ro depth kv rows) d ((A.runLog G).2 ++ Rl)
      (some r.toList)) := by
  rwa [vw2A_oRd]

/-- **`evLaterW2A` in the later cover's form**: J's block verifier accepts, the tower computes its hand-off
`(b2, w2Root, tail)`, the later chain accepts from `b2` at `w2Root` on `tail`, and `ljCoverJ`'s `hng` holds: `b2` is
not `BatchGood` of the cut reader `oRd` at `w2Root`'s bytes, on every log extending the prover's run log. -/
theorem evLaterW2A_oRd (U : K) (ro : Role) (depth kv rows : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ depth) → K)) (e : ℕ)
    (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (d : (Fin kv → Bool) → Fin (2 ^ depth) → K) (G : QB L → Dig)
    (h : evLaterW2A tags h64 key domain U ro depth kv rows enc e rowOf colOf k bi G) :
    ∃ bga rs acc, JAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc
      ∧ ∃ t4 t5 bytes b2 w2Root tail, slotsLoop (liftH G) bi.jp.P bga.1 bga.2.1 bga.2.2 [] 0 (bi.A.run G).2.slots {}
          (jHdr (liftH G) bi.jp (bi.A.run G).2
            (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bi.A.run G).1.1)) = .ok (rs, acc, t4)
        ∧ bi.jp.P.maskVerify (liftH G) (bi.A.run G).2.maskRoot (acc.fs ++ acc.hostFs) (bi.A.run G).2.maskOpen t4
          = .ok t5
        ∧ (bi.A.run G).1.2 = some bytes
        ∧ w2HandOf (liftH G) bi.jp (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot acc.claims.a
            (acc.claims.h ++ [bi.jp.P.logupSumClaim]) bytes t5 = some (b2, w2Root, tail)
        ∧ (∃ terminal, laterChain (liftH G) bi.jp.tags bi.jp.cfg.nttLog bi.jp.cfg.later w2Root b2 tail
            = some terminal)
        ∧ ∀ Rl : List (QB L × Dig), ¬ BatchGood U enc e rowOf colOf b2
            (oRd bi.A (xLat tags L h64 U ro depth kv rows) d ((bi.A.runLog G).2 ++ Rl) (some w2Root.toList)) := by
  obtain ⟨bga, rs, acc, hw, t4, t5, bytes, b2, w2Root, tail, hsl, hm, hby, hb2, hl, hng⟩ := h
  exact ⟨bga, rs, acc, hw, t4, t5, bytes, b2, w2Root, tail, hsl, hm, hby, hb2, hl,
    fun Rl => hng_oRd tags h64 bi.A U ro depth kv rows enc e rowOf colOf b2 d G Rl w2Root hng⟩

end Good

/-! ## Fixtures -/

/-- **Witness**: on the empty log the `absAny` table is zero, and the zero-weight, zero-target batch is `BatchGood` of
it (Goldilocks field, `enc = id`). -/
theorem lwa_good (tags : Role → MTag) (r : Dig) (tr : Tr) :
    BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0 (fun _ => fun _ => false)
      (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 Fp2.zero tr) (Vw2A tags 64 le_rfl (1 : GF) .w2 0 0 1 [] r) := by
  rw [vw2A_nil]
  exact batchGood_zero (1 : GF) _ 0 _ _ 1 1 tr

/-- **Failure fixture**: with target `fp2U` at `U = 1` the batch is not `BatchGood` of the `absAny` table, so
`evLaterW2A`'s `¬ BatchGood` conjunct has a member. -/
theorem lwa_fail (tags : Role → MTag) (r : Dig) (tr : Tr) :
    ¬ BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0 (fun _ => fun _ => false)
      (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 fp2U tr) (Vw2A tags 64 le_rfl (1 : GF) .w2 0 0 1 [] r) :=
  batchGood_fail_ne (1 : GF) one_ne_zero _ 0 _ _ 1 1 tr _

/-- The component's non-vacuity (gate convention): `lwa_good` (premise: `BatchGood` holds at the empty log's `Vw2A`)
and `lwa_fail` (the target `fp2U` batch fails there). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (tags : Role → MTag) (r : Dig) (tr : Tr),
    BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0 (fun _ => fun _ => false)
      (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 Fp2.zero tr) (Vw2A tags 64 le_rfl (1 : GF) .w2 0 0 1 [] r)
  honestAccepts _ := ∀ (tags : Role → MTag) (r : Dig) (tr : Tr),
    ¬ BatchGood (1 : GF) (LinearMap.id : (Fin (2 ^ 0) → GF) →ₗ[GF] (Fin (2 ^ 0) → GF)) 0 (fun _ => fun _ => false)
      (fun _ => (0 : Fin (2 ^ 0))) (zeroBatch 1 1 fp2U tr) (Vw2A tags 64 le_rfl (1 : GF) .w2 0 0 1 [] r)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lwa_good, lwa_fail⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any
