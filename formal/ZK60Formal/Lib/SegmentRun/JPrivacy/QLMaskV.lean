/-
The shared query-log model of the honest prover, part 15: the mask verifier the block prover re-runs, at any leaf rule.

At any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin under `liftH` on EVERY input:

* `mColsOC` (`LeafRuleExec.mColsCheckR lr`: per opened column the shape checks, the rule's leaf, the `12` path
  hashes, the product and proximity checks; at most `lo.bd + 12` queries per drawn index);
* **`maskVerifyOC`** (`maskVerifyR lr`: `θ`, the `q'` absorb, the `2S + 2` row coefficients, the proximity absorb,
  the `mQ` indices, the columns; budget `maskVB`);
* `maskFieldOC` (`maskFieldR lr`, the block parameters' `maskVerify` field at rule `lr`).

The index count is bounded on every answer (`jcChIdxOC_len`: `challenge_indices(n, ·)` returns at most `n` indices),
so the column loop's budget is closed in `mQ`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at v2 a column whose index differs from the drawn one is refused with no
query (`ncCols_refused`), and an empty column list against a drawn index accepts with no query (`ncCols_empty`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLMask

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLMaskV

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcChVecOC jcChVecOC_run
  jcChVecOC_bounded jcAbOC jcAbOC_run jcAbOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcChIdxOC_run jcChIdxOC_bounded jcIdxLoopOC
  jcFoldPathOC jcFoldPathOC_run jcFoldPathOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC colLeafOC_run colLeafOC_bounded lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 colLeafR mColsCheckR maskVerifyR w16r2MCheckR
  maskFieldR)

/-! ## 1. The index count -/

section Idx

variable {L : ℕ}

/-- `idxLoop` returns at most `|acc| + rem` indices, on any answers. -/
theorem jcIdxLoopOC_len (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    AllRet (fun r : List ℕ × Tr => r.1.length ≤ acc.length + rem) (jcIdxLoopOC (L := L) bound fuel t rem acc)
  | 0, t, rem, acc => show acc.length ≤ acc.length + rem by omega
  | fuel + 1, t, rem, acc => by
    by_cases h0 : rem = 0
    · simp only [jcIdxLoopOC, h0, ↓reduceIte]
      exact show acc.length ≤ acc.length + 0 by omega
    · simp only [jcIdxLoopOC, h0, ↓reduceIte]
      refine allRet_bind (allRet_true _) fun r _ => ?_
      have hc : (chunks8 r.1).length = 4 := by simp [chunks8]
      by_cases h4 : rem ≤ 4
      · simp only [h4, ↓reduceIte]
        show (acc ++ ((chunks8 r.1).map (fun c => leNat c &&& (bound - 1))).take rem).length ≤ acc.length + rem
        simp only [List.length_append, List.length_take, List.length_map, hc]
        omega
      · simp only [h4, ↓reduceIte]
        refine allRet_mono (fun x hx => ?_) (jcIdxLoopOC_len bound fuel r.2 (rem - 4) _)
        simp only [List.length_append, List.length_map, hc] at hx
        omega

/-- **`challenge_indices(n, ·)` returns at most `n` indices**, on any answers. -/
theorem jcChIdxOC_len (t : Tr) (n bound : ℕ) :
    AllRet (fun o : Option (List ℕ × Tr) => ∀ x, o = some x → x.1.length ≤ n) (jcChIdxOC (L := L) t n bound) := by
  unfold jcChIdxOC
  split_ifs
  · refine allRet_bind (jcIdxLoopOC_len bound n t n []) fun r hr x hx => ?_
    cases hx
    simpa using hr
  · intro x hx
    cases hx

end Idx

/-! ## 2. The column checks and the mask verifier -/

section MV

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`mColsCheckR lr` by queries**: per column the shape checks, the leaf, the path, the two value checks. -/
def mColsOC (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) : List OCol → List ℕ → OC (QB L) Dig (Option MErr)
  | (j, col, salt, path) :: cs, wj :: wjs =>
    if j ≠ wj then .ret (some (.colIndex j))
    else if col.length ≠ 2 * S + 4 then .ret (some (.colLen j))
    else if path.length ≠ 12 then .ret (some (.pathLen j))
    else (colLeafOC lo tag col salt).bind fun lf => (jcFoldPathOC tag lf j path).bind fun r =>
      if decide (r = root) = false then .ret (some (.merkle j))
      else if mProdAcc S col (mEnc ω512 ws q prox (cosetPt ω4096 j)).1
          ≠ (mEnc ω512 ws q prox (cosetPt ω4096 j)).2.1 then .ret (some (.product j))
      else if mProxAcc S col rs ≠ (mEnc ω512 ws q prox (cosetPt ω4096 j)).2.2 then .ret (some (.prox j))
      else mColsOC tag ω512 ω4096 root S ws q prox rs cs wjs
  | [], _ => .ret none
  | _ :: _, [] => .ret none

theorem mColsOC_run (G : QB L → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) : ∀ (cs : List OCol) (wjs : List ℕ),
    (mColsOC lo tag ω512 ω4096 root S ws q prox rs cs wjs).run G
      = mColsCheckR lr (liftH G) tag ω512 ω4096 root S ws q prox rs cs wjs
  | [], wjs => by
    cases wjs <;> rfl
  | (j, col, salt, path) :: cs, [] => rfl
  | (j, col, salt, path) :: cs, wj :: wjs => by
    rw [mColsOC, mColsCheckR]
    simp only [apply_ite (OC.run G), OC.run_bind, colLeafOC_run, jcFoldPathOC_run, OC.run, verifyPath,
      mColsOC_run G tag ω512 ω4096 root S ws q prox rs cs wjs]
    rfl

/-- The column loop's budget: per drawn index the leaf and the `12` path hashes. -/
theorem mColsOC_bounded (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) : ∀ (cs : List OCol) (wjs : List ℕ),
    (mColsOC lo tag ω512 ω4096 root S ws q prox rs cs wjs).Bounded (wjs.length * (lo.bd + 12))
  | [], wjs => by
    rw [mColsOC]
    trivial
  | (j, col, salt, path) :: cs, [] => by
    rw [mColsOC]
    trivial
  | (j, col, salt, path) :: cs, wj :: wjs => by
    rw [mColsOC]
    by_cases h1 : j ≠ wj
    · rw [if_pos h1]
      trivial
    rw [if_neg h1]
    by_cases h2 : col.length ≠ 2 * S + 4
    · rw [if_pos h2]
      trivial
    rw [if_neg h2]
    by_cases h3 : path.length ≠ 12
    · rw [if_pos h3]
      trivial
    rw [if_neg h3]
    have hp : path.length = 12 := by omega
    refine OC.Bounded.mono (q := lo.bd + (path.length + wjs.length * (lo.bd + 12))) ?_
      (by rw [hp, List.length_cons, Nat.succ_mul]; omega)
    refine OC.Bounded.bind (colLeafOC_bounded lo tag col salt) fun lf => ?_
    refine OC.Bounded.bind (jcFoldPathOC_bounded (L := L) tag lf j path) fun r => ?_
    split_ifs <;> first
      | trivial
      | exact mColsOC_bounded tag ω512 ω4096 root S ws q prox rs cs wjs

/-- `maskVerifyR lr` with its transcript reads supplied: `θ`'s squeeze `r0`, the row coefficients `r1`, the indices
`ci`. -/
def maskVerifyX (H : HIn → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional)
    (op : MaskOpening) (r0 : Dig × Tr) (r1 : List Fp2 × Tr) (ci : Option (List ℕ × Tr)) : Except MErr Tr :=
  if op.q.length ≠ 2 * mMsg then .error .qLen
  else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      ≠ (combinedWeights S fs (challengeFp2Of r0.1)).2 then .error .sum
  else if op.prox.length ≠ 2 * mMsg then .error .proxLen
  else
    match ci with
    | none => .error .indices
    | some (idx, t5) =>
      if op.columns.length ≠ idx.length then .error .nCols
      else match mColsCheckR lr H tag ω512 ω4096 root S (combinedWeights S fs (challengeFp2Of r0.1)).1 op.q op.prox
          r1.1 op.columns idx with
        | some e => .error e
        | none => .ok t5

theorem maskVerifyR_eqX (H : HIn → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    maskVerifyR lr H tag ω512 ω4096 root S fs op t = maskVerifyX (lr := lr) H tag ω512 ω4096 root S fs op (t.squeeze H)
      (((t.squeeze H).2.absorb H maskQLabel (op.q.flatMap Fp2.toBytes)).challengeFp2Vec H (2 * S + 2))
      (((((t.squeeze H).2.absorb H maskQLabel (op.q.flatMap Fp2.toBytes)).challengeFp2Vec H (2 * S + 2)).2.absorb H
        maskProxLabel (op.prox.flatMap Fp2.toBytes)).challengeIndices H mQ mDom) := by
  unfold maskVerifyR maskVerifyX
  rfl

/-- **`maskVerifyR lr` by queries.** -/
@[irreducible] def maskVerifyOC (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) : OC (QB L) Dig (Except MErr Tr) :=
  (jcSqOC t).bind fun r0 =>
  if op.q.length ≠ 2 * mMsg then .ret (.error .qLen)
  else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg))
      ≠ (combinedWeights S fs (challengeFp2Of r0.1)).2 then .ret (.error .sum)
  else
    (jcAbOC r0.2 maskQLabel (op.q.flatMap Fp2.toBytes)).bind fun t1 =>
    (jcChVecOC t1 (2 * S + 2)).bind fun r1 =>
    if op.prox.length ≠ 2 * mMsg then .ret (.error .proxLen)
    else
      (jcAbOC r1.2 maskProxLabel (op.prox.flatMap Fp2.toBytes)).bind fun t2 =>
      (jcChIdxOC t2 mQ mDom).bind fun ci =>
      match ci with
      | none => .ret (.error .indices)
      | some (idx, t5) =>
        if op.columns.length ≠ idx.length then .ret (.error .nCols)
        else (mColsOC lo tag ω512 ω4096 root S (combinedWeights S fs (challengeFp2Of r0.1)).1 op.q op.prox r1.1
            op.columns idx).bind fun e =>
          .ret (match e with
            | some e => .error e
            | none => .ok t5)

theorem maskVerifyOC_run (G : QB L → Dig) (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ)
    (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    (maskVerifyOC lo tag ω512 ω4096 root S fs op t).run G = maskVerifyR lr (liftH G) tag ω512 ω4096 root S fs op t := by
  rw [maskVerifyR_eqX]
  unfold maskVerifyOC maskVerifyX
  simp only [OC.run_bind, jcSqOC_run, apply_ite (OC.run G), jcAbOC_run, jcChVecOC_run, jcChIdxOC_run, OC.run]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split
  · rfl
  · rw [apply_ite (OC.run G)]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    rw [OC.run_bind, mColsOC_run]
    rfl

/-- The mask verifier's budget: `θ`, the `q'` absorb, the row coefficients, the proximity absorb, the indices, then
per index the leaf and the path. -/
def maskVB (bd S : ℕ) : ℕ := 1 + ((1 + ((2 * S + 2) + (1 + (mQ + (mQ * (bd + 12) + 0))))))

theorem maskVerifyOC_bounded (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional)
    (op : MaskOpening) (t : Tr) : (maskVerifyOC lo tag ω512 ω4096 root S fs op t).Bounded (maskVB lo.bd S) := by
  unfold maskVerifyOC maskVB
  refine OC.Bounded.bind (jcSqOC_bounded (L := L) t) fun r0 => ?_
  by_cases h1 : op.q.length ≠ 2 * mMsg
  · rw [if_pos h1]
    trivial
  rw [if_neg h1]
  by_cases h2 : ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg)) ≠
      (combinedWeights S fs (challengeFp2Of r0.1)).2
  · rw [if_pos h2]
    trivial
  rw [if_neg h2]
  refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded (L := L) t1 _) fun r1 => ?_
  by_cases h3 : op.prox.length ≠ 2 * mMsg
  · rw [if_pos h3]
    trivial
  rw [if_neg h3]
  refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t2 => ?_
  refine bounded_bind_dep (jcChIdxOC_bounded (L := L) t2 mQ mDom) (jcChIdxOC_len t2 mQ mDom) fun ci hci => ?_
  rcases ci with _ | ⟨idx, t5⟩
  · trivial
  · have hl := hci (idx, t5) rfl
    dsimp only
    by_cases h4 : op.columns.length ≠ idx.length
    · rw [if_pos h4]
      trivial
    rw [if_neg h4]
    exact OC.Bounded.bind (OC.Bounded.mono (mColsOC_bounded lo tag ω512 ω4096 root S _ op.q op.prox r1.1
      op.columns idx) (Nat.mul_le_mul_right _ hl)) fun e => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **The block parameters' mask check at rule `lr`** (`maskFieldR lr`) by queries. -/
def maskFieldOC (tag : MTag) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) (t : Tr) :
    OC (QB L) Dig (Except String Tr) :=
  (maskVerifyOC lo tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t).bind fun e =>
    .ret (mapErr (mErrMsg mo) e)

theorem maskFieldOC_run (G : QB L → Dig) (tag : MTag) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t : Tr) :
    (maskFieldOC lo tag S root fs mo t).run G = maskFieldR lr tag S (liftH G) root fs mo t := by
  unfold maskFieldOC maskFieldR w16r2MCheckR
  rw [OC.run_bind, maskVerifyOC_run]
  rfl

theorem maskFieldOC_bounded (tag : MTag) (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (t : Tr) : (maskFieldOC lo tag S root fs mo t).Bounded (maskVB lo.bd S + 0) :=
  OC.Bounded.bind (maskVerifyOC_bounded lo tag _ _ root S _ _ t) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end MV

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at v2 a column whose index differs from the drawn one is refused, with no query. -/
theorem ncCols_refused (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) (col : List Fp) (salt : Dig) (path : List Dig) (G : QB 64 → Dig) :
    (mColsOC (lrV2OC (L := 64)) tag ω512 ω4096 root S ws q prox rs [(0, col, salt, path)] [1]).run G
      = some (.colIndex 0) := by
  rw [mColsOC]
  rfl

/-- **Fixture**: no opened column against one drawn index: nothing to check, no query. -/
theorem ncCols_empty (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) (G : QB 64 → Dig) :
    (mColsOC (lrV2OC (L := 64)) tag ω512 ω4096 root S ws q prox rs [] [0]).run G = none := by
  rw [mColsOC]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j = 1
  honestAccepts j := ∀ (tag : MTag) (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2))
    (q prox rs : List Fp2) (col : List Fp) (salt : Dig) (path : List Dig) (G : QB 64 → Dig),
    (mColsOC (lrV2OC (L := 64)) tag ω512 ω4096 root S ws q prox rs [(0, col, salt, path)] [j]).run G
      = some (.colIndex 0)
    ∧ (mColsOC (lrV2OC (L := 64)) tag ω512 ω4096 root S ws q prox rs [] [j]).run G = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fun tag ω512 ω4096 root S ws q prox rs col salt path G =>
    ⟨ncCols_refused tag ω512 ω4096 root S ws q prox rs col salt path G,
      by rw [mColsOC]; rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLMaskV
