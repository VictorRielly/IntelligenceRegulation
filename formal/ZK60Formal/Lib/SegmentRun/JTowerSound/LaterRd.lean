/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L8 (record item 2a): **a later
rung's chain reading on the executable's run IS `exRd`.**

`LaterExec.exRd` is the reading of an executable later rung's digests (round 0: the U sum with `ε`'s squeeze output,
the fold rounds with theirs, the next root with the `idxCnt` position outputs; the BAT label message with the
`1 + 2·checks` outputs). Here the rung's steps on the chain are written out (`lStps`: `laterT0`'s four absorbs before
the U sum, the head's message rounds `rsL`, `laterT3`'s absorbs, the BAT round `rsLB`), the executable's transcripts
are identified with the run of those steps, and the rung's complete reading `LRungP.readAll` of a header holding that
run (keyed `kk`, after any whole-step prefix, followed by anything) is `exRd` at the executable's transcripts, with the
messages the executable absorbed. This is the later rung's analogue of the tower lane's `RdExec.rdH_exec` /
`rdB_exec` and `ReadJ.readH` / `readB`; it reads the header by POSITION (the windows `a`, `a₃` are offsets into it),
not through the oracle-indexed first rung.

**What is proved.**
* `lPre`, `rsL`, `lt3Stps`, `rsLB`, `lStps` (the rung's steps); `laterT0_ops` (`laterT0` is the run of `lPre` then
  the U-sum absorb), `lt3_ops` (`laterT3` is the run of `lt3Stps`), `fRs_stps`, **`tH_eq`** (on an accepting `ε`
  draw, fold rounds and positions, the run of `lPre` then `rsL` ends at the positions' transcript),
  **`ldraws_tr`** (an accepting BAT leaves the run of `rsLB`);
* `rdL_exec`, `rdLB_exec` (the head's and the BAT's readings off their keyed traces), **`exRd_exec`** (together: the
  two readings are `exRd` at the executable's transcripts);
* `foldl_tRem_keyE`, **`tRem_keyed`** (a keyed run of whole steps after a whole-step prefix parses as whole steps);
* **`readAll_exec`**: `LRungP.readAll` of `pre ++ keyed trace of lStps ++ Z` is `some (exRd …)`.
Premises of `readAll_exec`: the reader is the code's on this rung (`hk`, `hm2`, `ht`: the rung's numbers; `hM`, `hl0`,
`hlf`, `hlN`, `hlB`: every head round a message under the executable's keyed labels), the chain's widths agree with
the steps (`hok`), the prefix is whole steps (`hpre`), the windows sit at the U-sum absorb and the BAT label absorb
(`ha`, `ha3`); the executable's `ε` draw, fold rounds and positions accept (`hd`, `hf`, `hpos`). No probability bound,
no premise carrying the conclusion.

Witness (`nonVacuity`): `rsLB` at width `3` reads, off its own trace, one round (the label message with three digests)
and `lt3Stps` on no columns is the single scalar-target absorb.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterExec
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegBat
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegExec
import ZK60Formal.Lib.SegmentRun.JTowerSound.ReadJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterRd

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)

/-! ## 1. A later rung's steps -/

/-- `laterT0`'s four absorbs before the U sum: both shapes, the source root, the incoming target. -/
def lPre (T : Trans) (root : Dig) (b : Batch) : List Link.Stp :=
  [.ab (ascii "b6b-later-fold-source") T.src.bytes, .ab (ascii "b6b-later-fold-destination") T.nxt.bytes,
    .ab (ascii "b6b-later-fold-data-and-u-root") root.toList,
    .ab (ascii "b6b-later-fold-batched-target") (fpB [b.target])]

/-- **The head's message rounds**: the U sum with `ε`'s squeeze, each fold round's message with one squeeze, the next
root with the `m2` position squeezes. -/
def rsL (p : LaterP) (m2 : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  (ascii "b6b-later-fold-u-sum", fpB [p.fold.maskSum], 1)
    :: (fRs p.fold.rounds ++ [(ascii "b6b-later-bind-next-before-old-positions", p.nextRoot.toList, m2)])

/-- `laterT3`'s absorbs: the scalar target, then each position and its two targets. -/
def lt3Stps (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Link.Stp :=
  .ab (ascii "b6b-later-scalar-target") (fpB [ptarget]) :: gens.flatMap (fun g =>
    [.ab (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
      .ab (ascii "b6b-later-old-targets") (fpB [g.2.1, g.2.2])])

/-- **The BAT round**: its label message with the `wB` draws. -/
def rsLB (wB : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  [(ascii "b6b-later-bat-weights", ascii "scalar,ordered-source-and-u", wB)]

/-- **A later rung's steps on its transcript**: `lPre`, the head's rounds, `laterT3`'s absorbs, the BAT round. -/
def lStps (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (wB : ℕ) : List Link.Stp :=
  lPre T root b ++ (rdStps (rsL p m2) ++ (lt3Stps ptarget gens ++ rdStps (rsLB wB)))

theorem rsL_length (p : LaterP) (m2 : ℕ) : (rsL p m2).length = p.fold.rounds.length + 2 := by
  simp [rsL, fRs]

theorem rdStps_append (a b : List (List UInt8 × List UInt8 × ℕ)) : rdStps (a ++ b) = rdStps a ++ rdStps b := by
  simp [rdStps, List.flatMap_append]

/-- The fold rounds' message rounds are their fold steps. -/
theorem fRs_stps (ms : List (Fp2 × Fp2)) :
    rdStps (fRs ms) = foldStps (ms.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2]))) := by
  rw [← rdStps_map1, List.map_map]
  rfl

theorem stpsSq_lPre (T : Trans) (root : Dig) (b : Batch) : Link.stpsSq (lPre T root b) = 0 := rfl

theorem abOnly_lt3 (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : AbOnly (lt3Stps ptarget gens) := by
  intro s hs
  simp only [lt3Stps, List.mem_cons, List.mem_flatMap] at hs
  rcases hs with rfl | ⟨g, -, hg⟩
  · exact ⟨_, _, rfl⟩
  · simp only [List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

variable (H : HIn → Dig)

/-- **`laterT0` is the run of `lPre`, then the U-sum absorb.** -/
theorem laterT0_ops (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    laterT0 H T root b p = (runOps H b.tr (Link.stpsOps (lPre T root b))).absorb H (ascii "b6b-later-fold-u-sum")
      (fpB [p.fold.maskSum]) := by
  unfold laterT0 lPre
  simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.cons_append, List.nil_append,
    List.append_nil, runOps]
  rfl

/-- `laterT3`'s per-position absorbs are the run of their steps. -/
theorem lgens_fold : ∀ (gens : List (ℕ × Fp2 × Fp2)) (t : Tr),
    gens.foldl (fun t g => (t.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H
        (ascii "b6b-later-old-targets") [g.2.1, g.2.2]) t
      = runOps H t (Link.stpsOps (gens.flatMap (fun g =>
          [Link.Stp.ab (ascii "b6b-later-old-index") (le64 (UInt64.ofNat g.1)),
            Link.Stp.ab (ascii "b6b-later-old-targets") (fpB [g.2.1, g.2.2])])))
  | [], _ => rfl
  | g :: gs, t => by
    rw [List.foldl_cons, List.flatMap_cons, Link.stpsOps_append, runOps_append, lgens_fold gs]
    rfl

/-- **`laterT3` is the run of `lt3Stps`.** -/
theorem lt3_ops (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    laterT3 H t ptarget gens = runOps H t (Link.stpsOps (lt3Stps ptarget gens)) := by
  unfold laterT3 lt3Stps
  rw [Link.stpsOps_cons]
  exact lgens_fold H gens _

/-- The head's operations: the U-sum absorb, `ε`'s squeeze, the fold steps, the next-root absorb, the `m2`
squeezes. -/
theorem ops_rsL (p : LaterP) (m2 : ℕ) :
    Link.stpsOps (rdStps (rsL p m2))
      = [Op.absorb (ascii "b6b-later-fold-u-sum") (fpB [p.fold.maskSum]), Op.squeeze]
        ++ (Link.stpsOps (foldStps (p.fold.rounds.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2]))))
          ++ (Op.absorb (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList
            :: List.replicate m2 Op.squeeze)) := by
  unfold rsL
  rw [rdStps_cons, rdStps_append, fRs_stps]
  simp only [Link.stpsOps_cons, Link.stpsOps_append, rdStps, List.flatMap_cons, List.flatMap_nil, Link.stpsOps_nil,
    Link.Stp.ops, List.append_nil, List.cons_append, List.nil_append, List.replicate_one]

/-- **The run of `lPre` and the head's rounds ends at the positions' transcript**, on an accepting `ε` draw, fold
rounds (any start target and coefficients) and positions. -/
theorem tH_eq (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (eps : Fp2) (t1 : Tr)
    (hd : drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1)) (tg0 : Fp2) (c0 : List Fp2)
    (r : List Fp2 × Fp2 × Tr × List Fp2) (hf : foldRounds H p.fold.rounds [] tg0 t1 c0 = some r)
    (pos : List ℕ) (t3 : Tr)
    (hpos : (r.2.2.1.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3)) :
    runOps H (runOps H b.tr (Link.stpsOps (lPre T root b)))
      (Link.stpsOps (rdStps (rsL p (idxCnt T.src.checks T.src.checks)))) = t3 := by
  have h1 : t1 = ((laterT0 H T root b p).squeeze H).2 := (drawField_eq H _ _ _ _ hd).2
  rw [challengeIndices_tr H _ _ _ pos t3 hpos, foldRounds_tr H _ _ _ _ _ r hf, h1, laterT0_ops, ops_rsL,
    runOps_append, runOps_append]
  rfl

/-- **An accepting BAT of a later rung leaves the run of `rsLB (1 + 2·|gens|)`.** -/
theorem ldraws_tr (t : Tr) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws H t (ascii "b6b-later-bat-weights") target gens z = some (sc, tg, ps, t')) :
    t' = runOps H t (Link.stpsOps (rdStps (rsLB (1 + 2 * gens.length)))) := by
  unfold draws at h
  rcases h1 : drawField H (t.absorb H (ascii "b6b-later-bat-weights") (ascii "scalar,ordered-source-and-u")) z
    with _ | ⟨s, ts⟩
  · rw [h1] at h
    cases h
  · rw [h1] at h
    dsimp only at h
    rcases h2 : gens.foldl (drawStep H z) (some (target.mul s, [], ts)) with _ | ⟨tg2, ps2, t2⟩
    · rw [h2] at h
      cases h
    · rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2.2, foldl_drawStep_tr H z gens _ _ ts tg2 ps2 t2 h2, drawField_tr H _ z s ts h1]
      unfold rsLB
      rw [rdStps_cons]
      simp only [rdStps, List.flatMap_nil, Link.stpsOps_cons, Link.stpsOps_nil, Link.Stp.ops, List.append_nil,
        show 1 + 2 * gens.length = 2 * gens.length + 1 by ring]
      rfl

/-! ## 2. The readings off the keyed traces -/

section Rd

variable (k : Option Dig) (off : Option Dig → UInt64)

/-- **The head's reading off its keyed trace** (from the transcript before the U-sum absorb). -/
theorem rdL_exec (p : LaterP) (m2 : ℕ) (t : Tr) :
    rdOut (rsL p m2) ((opTrace H t (Link.stpsOps (rdStps (rsL p m2)))).map (keyE k off))
      = hdRd (fpB [p.fold.maskSum])
          ((t.absorb H (ascii "b6b-later-fold-u-sum") (fpB [p.fold.maskSum])).squeeze H).1
          p.fold.rounds
          (foldDigs H p.fold.rounds ((t.absorb H (ascii "b6b-later-fold-u-sum") (fpB [p.fold.maskSum])).squeeze H).2)
          p.nextRoot.toList
          (Link.sqDs H ((runOps H ((t.absorb H (ascii "b6b-later-fold-u-sum") (fpB [p.fold.maskSum])).squeeze H).2
              (Link.stpsOps (rdStps (fRs p.fold.rounds)))).absorb H
            (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList) m2) := by
  unfold rsL
  rw [rdOut_trace_cons, rdOut_trace_append, rdOut_folds, rdOut_trace_cons]
  rfl

/-- **The BAT's reading off its keyed trace**: its label message with the `wB` outputs after the label absorb. -/
theorem rdLB_exec (wB : ℕ) (t : Tr) :
    rdOut (rsLB wB) ((opTrace H t (Link.stpsOps (rdStps (rsLB wB)))).map (keyE k off))
      = [(ascii "scalar,ordered-source-and-u",
          Link.sqDs H (t.absorb H (ascii "b6b-later-bat-weights") (ascii "scalar,ordered-source-and-u")) wB)] := by
  unfold rsLB
  rw [rdOut_trace_cons]
  rfl

/-- **The two readings on the executable's run are `exRd`**: at an accepting `ε` draw and fold rounds (transcript
`t2`), for any positions' transcript `t3`, target and pairs, the head's reading from the run of `lPre` and the BAT's
reading from `laterT3` are `exRd` with the messages the executable absorbed. -/
theorem exRd_exec (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (eps : Fp2) (t1 : Tr)
    (hd : drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1)) (tg0 : Fp2) (c0 : List Fp2)
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2)
    (hf : foldRounds H p.fold.rounds [] tg0 t1 c0 = some (point, ptarget, t2, coeff)) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2)) :
    rdOut (rsL p (idxCnt T.src.checks T.src.checks))
        ((opTrace H (runOps H b.tr (Link.stpsOps (lPre T root b)))
          (Link.stpsOps (rdStps (rsL p (idxCnt T.src.checks T.src.checks))))).map (keyE k off))
      ++ rdOut (rsLB (1 + 2 * T.src.checks))
        ((opTrace H (laterT3 H t3 ptarget gens) (Link.stpsOps (rdStps (rsLB (1 + 2 * T.src.checks))))).map
          (keyE k off))
      = exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) p.nextRoot.toList
          (ascii "scalar,ordered-source-and-u") := by
  have h1 : t1 = ((laterT0 H T root b p).squeeze H).2 := (drawField_eq H _ _ _ _ hd).2
  have ht2 : t2 = runOps H ((laterT0 H T root b p).squeeze H).2 (Link.stpsOps (rdStps (fRs p.fold.rounds))) := by
    rw [fRs_stps, ← h1]
    exact foldRounds_tr H _ _ _ _ _ _ hf
  rw [rdL_exec, rdLB_exec, ← laterT0_ops, ← ht2]
  rfl

end Rd

/-! ## 3. The step parse of a keyed run -/

/-- The step parse of keyed entries is the step parse of the entries at the shifted widths. -/
theorem foldl_tRem_keyE (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) :
    ∀ (es : List (TItem × Dig)) (o : Option ℕ),
      (es.map (keyE k off)).foldl (fun o x => tRemStep W o x.1) o
        = es.foldl (fun o x => tRemStep (fun c => W (c + off k)) o x.1) o
  | [], _ => rfl
  | (it, d) :: es, o => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_tRem_keyE W k off es]
    congr 1
    cases it <;> rcases o with _ | _ | r <;> rfl

/-- **A keyed run of whole steps after a whole-step prefix parses as whole steps.** -/
theorem tRem_keyed (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (π : List (TItem × Dig)) (t : Tr)
    (ss : List Link.Stp) (hπ : tRem W π = some 0) (hok : Link.StpOK (fun c => W (c + off k)) t.counter ss) :
    tRem W (π ++ (opTrace H t (Link.stpsOps ss)).map (keyE k off)) = some 0 := by
  rw [tRem_append, hπ, foldl_tRem_keyE]
  exact Link.tRem_opTrace_stps_nil (fun c => W (c + off k)) H ss t hok

/-! ## 4. The complete reading of a header holding a later rung's run -/

section ReadAll

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ]

/-- **A later rung's complete reading of a header holding its run is `exRd`.** The header is a whole-step prefix
`pre`, the keyed trace of the rung's steps `lStps` from the incoming transcript `b.tr` (at the executable's positions'
count, target, pairs and BAT width), then anything `Z`; the head's window `a` is at the U-sum absorb, the BAT's `a₃`
at the BAT label absorb. Then `readAll` is `exRd` at the executable's transcripts, with the absorbed messages. -/
theorem readAll_exec (L : LRungP F μ ν M Sx) (kk : Option Dig) (off : Option Dig → UInt64) (T : Trans) (root : Dig)
    (b : Batch) (p : LaterP) (eps : Fp2) (t1 : Tr)
    (hd : drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1)) (tg0 : Fp2) (c0 : List Fp2)
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2)
    (hf : foldRounds H p.fold.rounds [] tg0 t1 c0 = some (point, ptarget, t2, coeff)) (pos : List ℕ) (t3 : Tr)
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3)) (gens : List (ℕ × Fp2 × Fp2))
    (hk : L.k = p.fold.rounds.length) (hm2 : L.m2 = idxCnt T.src.checks T.src.checks) (ht : L.t = T.src.checks)
    (hM : ∀ i, i < L.k + 2 → L.hasMsg i = true)
    (hl0 : L.lab 0 = keyBytes kk ++ ascii "b6b-later-fold-u-sum")
    (hlf : ∀ i, 1 ≤ i → i ≤ L.k → L.lab i = keyBytes kk ++ ascii "b6b-source-fold-round")
    (hlN : L.lab (L.k + 1) = keyBytes kk ++ ascii "b6b-later-bind-next-before-old-positions")
    (hlB : L.labB = keyBytes kk ++ ascii "b6b-later-bat-weights")
    (pre Z : List (TItem × Dig)) (hpre : tRem L.W pre = some 0)
    (hok : Link.StpOK (fun c => L.W (c + off kk)) b.tr.counter
      (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens (1 + 2 * T.src.checks)))
    (ha : L.a = pre.length + 4)
    (ha3 : L.a₃ = pre.length + 4 + (Link.stpsOps (rdStps (rsL p (idxCnt T.src.checks T.src.checks)))).length
      + (lt3Stps ptarget gens).length) :
    L.readAll (pre ++ ((opTrace H b.tr (Link.stpsOps
        (lStps T root b p (idxCnt T.src.checks T.src.checks) ptarget gens (1 + 2 * T.src.checks)))).map
        (keyE kk off) ++ Z))
      = some (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) p.nextRoot.toList
          (ascii "scalar,ordered-source-and-u")) := by
  set c := T.src.checks with hc
  set m2 := idxCnt c c with hm2'
  set tL0 := runOps H b.tr (Link.stpsOps (lPre T root b)) with htL0
  set tB := laterT3 H t3 ptarget gens with htB
  -- the pieces of the trace
  have hH : runOps H tL0 (Link.stpsOps (rdStps (rsL p m2))) = t3 :=
    tH_eq H T root b p eps t1 hd tg0 c0 (point, ptarget, t2, coeff) hf pos t3 hpos
  have hB : runOps H t3 (Link.stpsOps (lt3Stps ptarget gens)) = tB := (lt3_ops H t3 ptarget gens).symm
  set K0 := (opTrace H b.tr (Link.stpsOps (lPre T root b))).map (keyE kk off) with hK0
  set KH := (opTrace H tL0 (Link.stpsOps (rdStps (rsL p m2)))).map (keyE kk off) with hKH
  set K3 := (opTrace H t3 (Link.stpsOps (lt3Stps ptarget gens))).map (keyE kk off) with hK3
  set KB := (opTrace H tB (Link.stpsOps (rdStps (rsLB (1 + 2 * c))))).map (keyE kk off) with hKB
  have htr : (opTrace H b.tr (Link.stpsOps (lStps T root b p m2 ptarget gens (1 + 2 * c)))).map (keyE kk off)
      = K0 ++ (KH ++ (K3 ++ KB)) := by
    unfold lStps
    rw [Link.stpsOps_append, Block.opTrace_append, Link.stpsOps_append, Block.opTrace_append, Link.stpsOps_append,
      Block.opTrace_append, ← htL0, hH, hB]
    simp only [List.map_append]
    rfl
  have hK0l : K0.length = 4 := by
    rw [hK0, List.length_map, Block.opTrace_length]
    rfl
  have hKHl : KH.length = (Link.stpsOps (rdStps (rsL p m2))).length := by
    rw [hKH, List.length_map, Block.opTrace_length]
  have hK3l : K3.length = (lt3Stps ptarget gens).length := by
    rw [hK3, List.length_map, Block.opTrace_length, len_ops_ab _ (abOnly_lt3 ptarget gens)]
  -- the widths
  have hok0 := stpOK_right _ _ _ _ hok
  rw [stpsSq_lPre, Link.u64_add_ofNat_zero] at hok0
  have hc0 : tL0.counter = b.tr.counter := by
    rw [htL0, runOps_counter, Link.opsCtr_stpsOps, stpsSq_lPre, Link.u64_add_ofNat_zero]
  have hokH : Link.StpOK (fun c => L.W (c + off kk)) tL0.counter (rdStps (rsL p m2)) := by
    rw [hc0]
    exact stpOK_left _ _ _ _ hok0
  have hokB : Link.StpOK (fun c => L.W (c + off kk)) tB.counter (rdStps (rsLB (1 + 2 * c))) := by
    have h := stpOK_right _ _ _ _ (stpOK_right _ _ _ _ hok0)
    rw [stpsSq_ab _ (abOnly_lt3 ptarget gens), Link.u64_add_ofNat_zero] at h
    have e : tB.counter = b.tr.counter + UInt64.ofNat (Link.stpsSq (rdStps (rsL p m2))) := by
      rw [htB, lt3_ops, runOps_counter, Link.opsCtr_stpsOps, stpsSq_ab _ (abOnly_lt3 ptarget gens),
        Link.u64_add_ofNat_zero, ← hH, runOps_counter, Link.opsCtr_stpsOps, hc0]
    rw [e]
    exact h
  have hokH3 : Link.StpOK (fun c => L.W (c + off kk)) tL0.counter (rdStps (rsL p m2) ++ lt3Stps ptarget gens) := by
    rw [hc0]
    have h := stpOK_left _ _ _ _ (show Link.StpOK _ b.tr.counter ((rdStps (rsL p m2) ++ lt3Stps ptarget gens)
      ++ rdStps (rsLB (1 + 2 * c))) by rw [List.append_assoc]; exact hok0)
    exact h
  -- the step parse at the two windows
  have hT0 : tRem L.W (pre ++ K0) = some 0 :=
    tRem_keyed H L.W kk off pre b.tr (lPre T root b) hpre (stpOK_left _ _ _ _ hok)
  have hT3 : tRem L.W (pre ++ K0 ++ (KH ++ K3)) = some 0 := by
    have h := tRem_keyed H L.W kk off (pre ++ K0) tL0 _ hT0 hokH3
    rw [Link.stpsOps_append, Block.opTrace_append, hH, List.map_append] at h
    exact h
  -- the header's parts at the windows
  set hdr := pre ++ ((opTrace H b.tr (Link.stpsOps (lStps T root b p m2 ptarget gens (1 + 2 * c)))).map
    (keyE kk off) ++ Z) with hhdr
  have hhdr' : hdr = (pre ++ K0) ++ ((KH ++ K3) ++ (KB ++ Z)) := by
    rw [hhdr, htr]
    simp only [List.append_assoc]
  have hla : (pre ++ K0).length = L.a := by rw [List.length_append, hK0l, ha]
  have hla3 : (pre ++ K0 ++ (KH ++ K3)).length = L.a₃ := by
    rw [List.length_append, List.length_append, List.length_append, hK0l, hKHl, hK3l, ha3]
    omega
  have htake_a : hdr.take L.a = pre ++ K0 := by
    rw [hhdr', ← hla, List.take_left]
  have hhdr3 : hdr = (pre ++ K0 ++ (KH ++ K3)) ++ (KB ++ Z) := by
    rw [hhdr']
    simp only [List.append_assoc]
  have htake_a3 : hdr.take L.a₃ = pre ++ K0 ++ (KH ++ K3) := by
    rw [hhdr3, ← hla3, List.take_left]
  have hdrop_a3 : hdr.drop L.a₃ = KB ++ Z := by
    rw [hhdr3, ← hla3, List.drop_left]
  have hmid : (hdr.take L.a₃).drop L.a = KH ++ K3 := by
    rw [htake_a3, ← hla, List.drop_left]
  -- the head's reading
  have hRH : cRd L.RH L.W (KH ++ K3) = some (rdOut (rsL p m2) KH, none, []) := by
    unfold cRd
    rw [List.foldl_append]
    have hrd := cRd_rdStps H L.RH L.W kk off (rsL p m2) tL0 [] (by
        rw [List.length_nil, rsL_length, ← hk]
        show 0 + (L.k + 2) ≤ L.k + 2
        omega)
      (by
        intro i hi
        rw [List.length_nil, Nat.zero_add]
        rw [rsL_length, ← hk] at hi
        refine ⟨hM i hi, ?_, ?_⟩
        · show L.lab i = _
          rcases i with _ | j
          · rw [hl0]
            simp [rsL]
          · by_cases hj : j < L.k
            · rw [hlf (j + 1) (by omega) (by omega)]
              have hjm : j < (p.fold.rounds.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2],
                  (1 : ℕ)))).length := by simp [← hk, hj]
              simp [rsL, fRs, List.getElem_append_left hjm]
            · have hjk : j = L.k := by omega
              subst hjk
              rw [hlN]
              have hj' : (fRs p.fold.rounds).length = L.k := by simp [fRs, hk]
              simp [rsL, hj']
        · show L.Rw i = _
          rcases i with _ | j
          · simp [LRungP.Rw, RungRd.w, rungRdCode, rsL]
          · by_cases hj : j < L.k
            · have hjm : j < (p.fold.rounds.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2],
                  (1 : ℕ)))).length := by simp [← hk, hj]
              have h1 : j + 1 ≤ L.k := by omega
              simp [LRungP.Rw, RungRd.w, rungRdCode, rsL, fRs, List.getElem_append_left hjm, h1]
            · have hjk : j = L.k := by omega
              subst hjk
              have hj' : (fRs p.fold.rounds).length = L.k := by simp [fRs, hk]
              simp [LRungP.Rw, RungRd.w, rungRdCode, rsL, hj', hm2])
      hokH
    rw [hrd, List.nil_append]
    exact foldl_cRdStep_frozen L.RH L.W (by
      rw [rdOut_length, rsL_length, ← hk]
      exact le_rfl) K3
  -- the BAT's reading
  have hRB : cRd L.RB L.W (KB ++ Z) = some (rdOut (rsLB (1 + 2 * c)) KB, none, []) := by
    unfold cRd
    rw [List.foldl_append]
    have hrd := cRd_rdStps H L.RB L.W kk off (rsLB (1 + 2 * c)) tB [] (by
        show 0 + 1 ≤ L.k + 3 - (L.k + 2)
        omega)
      (by
        intro i hi
        have hi0 : i = 0 := by simpa [rsLB] using hi
        subst hi0
        refine ⟨rfl, ?_, ?_⟩
        · show L.labB = _
          rw [hlB]
          rfl
        · show L.Rw (L.k + 2 + 0) = _
          have h1 : ¬ (L.k + 2 + 0 ≤ L.k) := by omega
          simp [LRungP.Rw, RungRd.w, rungRdCode, rsLB, h1, ht])
      hokB
    rw [hrd, List.nil_append]
    exact foldl_cRdStep_frozen L.RB L.W (by
      rw [rdOut_length]
      show L.k + 3 - (L.k + 2) ≤ (rsLB (1 + 2 * c)).length
      simp [rsLB]) Z
  -- assembly
  have hreadH : rdDone (L.k + 2) (cRd L.RH L.W ((hdr.take L.a₃).drop L.a)) = some (rdOut (rsL p m2) KH) := by
    rw [hmid, hRH, rdDone, if_pos (by rw [rdOut_length, rsL_length, hk])]
  have hreadB : rdDone 1 (cRd L.RB L.W (hdr.drop L.a₃)) = some (rdOut (rsLB (1 + 2 * c)) KB) := by
    rw [hdrop_a3, hRB, rdDone, if_pos (by rw [rdOut_length]; rfl)]
  unfold LRungP.readAll
  rw [if_pos ⟨by rw [htake_a]; exact hT0, by rw [htake_a3]; exact hT3⟩, hreadH, Option.bind_some, hreadB,
    Option.map_some]
  exact congrArg some (exRd_exec H kk off T root b p eps t1 hd tg0 c0 point ptarget t2 coeff hf t3 gens)

end ReadAll

end ZK60.Lib.SegmentRun.JTowerSound.LaterRd

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterRd

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): the BAT round `rsLB 3` read off "label absorb, three squeezes
(digests `d₁ d₂ d₃`)" is the label message with the three digests, and `lt3Stps` on no columns is the single
scalar-target absorb (`laterT3` with no pairs absorbs only the scalar target). No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := rdOut (rsLB 3) [((TItem.absorb [] [] : TItem), (1 : ℕ)), (TItem.squeeze 0, 2), (TItem.squeeze 1, 3),
    (TItem.squeeze 2, 4)] = [(ascii "scalar,ordered-source-and-u", [2, 3, 4])]
  honestAccepts _ := (lt3Stps Fp2.zero []).length = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterRd
