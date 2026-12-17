/-
Profile J v2 (D109), lane J7b, the coordinator's ruling on FINDING J7b-cen2, item 2: **the later-rung offsets are
constants on the pinned data**.

On an accepting replay (`replayR … = some b'`) with its parts pinned at `ptarget`, `gens` (`SBCp.PinR`), the
generator list has exactly `T.src.checks` entries (`challenge_indices` draws exactly `n` positions, the column guard
keeps them) and the fold has `T.src.rowVars` rounds. So every `LaterChainFacts` record at pinned data has its five
later offsets fixed by `a2` and the geometry (`offsets_of_pin`): `b2a = a2 + d2`, `a3 = a2 + k2`, `b3a = a3 + d3`,
`aB + 1 = a3 + k3`, `aP = aB + 3`, with `d·`, `k·` closed forms in `rowVars`, `checks` and `idxCnt checks checks`.

* `idxLoop_len`, `chIdx_len`: `challengeIndices n` returns exactly `n` positions;
* `mapM_opt_len`, `laterColsR_len`: the column step keeps `min |pos| |cols|` entries;
* **`pin_lens`**: the pinned generator list and fold rounds have the geometry's lengths;
* `rdStps_rsL_len`, `lStps_len`, `bStps`-free: the rung step counts;
* **`offsets_of_pin`**.

No probability bound; nothing here is a premise.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `challengeIndices 5` at a power-of-two bound returns `5` positions (a
concrete transcript); failure control: at bound `3` (not a power of two) it refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBOf

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lt3Stps rsL rsLB lStps lPre rdStps_append)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterChainFacts LaterFirstVals)
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (replayR_eq_some_iff)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule replayR laterColsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Circuit (GF)

/-! ## 1. Position and column counts -/

section Cnt

variable (H : HIn → Dig)

theorem idxLoop_len (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), rem ≤ fuel →
    (idxLoop H bound fuel t rem acc).1.length = acc.length + rem
  | 0, t, rem, acc, h => by
    have : rem = 0 := by omega
    subst this
    simp [idxLoop]
  | fuel + 1, t, rem, acc, h => by
    by_cases h0 : rem = 0
    · subst h0
      simp [idxLoop]
    · by_cases h4 : rem ≤ 4
      · simp only [idxLoop, h0, h4, ite_false, ite_true]
        simp [chunks8]
        omega
      · simp only [idxLoop, h0, h4, ite_false]
        rw [idxLoop_len bound fuel _ (rem - 4) _ (by omega)]
        simp [chunks8]
        omega

theorem chIdx_len (t : Tr) (n bound : ℕ) (pos : List ℕ) (t3 : Tr)
    (h : t.challengeIndices H n bound = some (pos, t3)) : pos.length = n := by
  unfold Tr.challengeIndices at h
  split_ifs at h with hb
  have hl := idxLoop_len H bound n t n [] le_rfl
  simp only [Option.some.injEq] at h
  rw [h] at hl
  simpa using hl

theorem mapM_opt_len {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β), l.mapM f = some r →
    r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, rs, hrs, rfl⟩ := h
    simp [mapM_opt_len f l rs hrs]

theorem laterColsR_len (lr : LeafRule) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (h : laterColsR lr H tags T root point pos cols = some gens) : gens.length = min pos.length cols.length := by
  unfold laterColsR at h
  rw [mapM_opt_len _ _ _ h, List.length_zip]

/-- **The pinned generator list and the fold rounds have the geometry's lengths** on an accepting replay. -/
theorem pin_lens (lr : LeafRule) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (b' : Batch) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hR : replayR lr H tags nttLog T root b p = some b') (hP : PinR lr H tags T root b p ptarget gens) :
    gens.length = T.src.checks ∧ p.fold.rounds.length = T.src.rowVars := by
  obtain ⟨hrv, -, -, eps, t1, hd, -, point', ptarget', t2', coeff', hf', pos', t3', hpos', hlen, -⟩ :=
    (replayR_eq_some_iff lr H tags nttLog T root b p b').mp hR
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  obtain ⟨point, t2, coeff, pos, t3, hf, hpos, hg⟩ := hP
  rw [hf'] at hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
  rw [hpos'] at hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at hpos
  obtain ⟨rfl, rfl⟩ := hpos
  refine ⟨?_, hrv⟩
  rw [laterColsR_len H lr tags T root _ pos' p.cols gens hg, ← hlen, Nat.min_self]
  exact chIdx_len H _ _ _ pos' t3' hpos'

end Cnt

/-! ## 2. Step counts -/

theorem stpsOps_rdStps_len : ∀ (rs : List (List UInt8 × List UInt8 × ℕ)),
    (Link.stpsOps (rdStps rs)).length = (rs.map (fun r => 1 + r.2.2)).sum
  | [] => rfl
  | r :: rs => by
    have h := stpsOps_rdStps_len rs
    simp only [rdStps, List.flatMap_cons, Link.stpsOps, List.flatMap_append, List.length_append] at h ⊢
    simp [Link.Stp.ops, h]

theorem fRs_cnt : ∀ (ms : List (Fp2 × Fp2)), (Link.stpsOps (rdStps (fRs ms))).length = 2 * ms.length
  | [] => rfl
  | m :: ms => by
    have h := fRs_cnt ms
    simp only [fRs, List.map_cons, rdStps, List.flatMap_cons, Link.stpsOps, List.flatMap_append,
      List.length_append] at h ⊢
    simp [Link.Stp.ops, h]
    omega

theorem rsL_cnt (p : LaterP) (m2 : ℕ) :
    (Link.stpsOps (rdStps (rsL p m2))).length = 2 + 2 * p.fold.rounds.length + (1 + m2) := by
  show (Link.stpsOps (rdStps ([(ascii "b6b-later-fold-u-sum", fpB [p.fold.maskSum], 1)] ++ (fRs p.fold.rounds
    ++ [(ascii "b6b-later-bind-next-before-old-positions", p.nextRoot.toList, m2)])))).length = _
  rw [rdStps_append, rdStps_append, Link.stpsOps_append, Link.stpsOps_append, List.length_append,
    List.length_append, fRs_cnt]
  simp [rdStps, Link.stpsOps, Link.Stp.ops]
  omega

theorem lt3_cnt (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (Link.stpsOps (lt3Stps ptarget gens)).length = 1 + 2 * gens.length := by
  induction gens with
  | nil => simp [lt3Stps, Link.stpsOps, Link.Stp.ops]
  | cons g gs ih =>
    simp only [lt3Stps, List.flatMap_cons, Link.stpsOps, List.flatMap_append, List.length_append] at ih ⊢
    simp [Link.Stp.ops] at ih ⊢
    omega

theorem lt3_len (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (lt3Stps ptarget gens).length = 1 + 2 * gens.length := by
  induction gens with
  | nil => simp [lt3Stps]
  | cons g gs ih =>
    simp only [lt3Stps, List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
    simp at ih ⊢
    omega

theorem lStps_cnt (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (ptarget : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    (Link.stpsOps (lStps T root b p m2 ptarget gens wB)).length
      = 4 + (2 + 2 * p.fold.rounds.length + (1 + m2)) + (1 + 2 * gens.length) + (1 + wB) := by
  simp only [lStps, Link.stpsOps_append, List.length_append]
  rw [rsL_cnt, lt3_cnt, stpsOps_rdStps_len]
  simp [lPre, rsLB, Link.stpsOps, Link.Stp.ops]
  omega


/-! ## 3. The offsets on pinned data -/

/-- **THE LATER OFFSETS ARE CONSTANTS ON THE PINNED DATA**: every `LaterChainFacts` record whose rungs 2 and 3 replay
and are pinned (`SBCp.PinR`) has `b2a`, `a3`, `b3a`, `aB`, `aP` fixed by `a2` and the geometry. -/
theorem offsets_of_pin {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
    {J : JFirst K μ ν Qc M₁ M₂ SxF Q} {a₃F : ℕ} {labF : List UInt8} {nttLog : ℕ} {s : Shp} {mw : ℕ}
    {tsOf : SxF × (Qc → K) → List WTerm} {s2 s3 sB : Shp} {L : ℕ} {ι W α : Type}
    {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {off : Option Dig → UInt64}
    {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k} {hW64 : ∀ k, Wf k ≤ 2 ^ 64}
    {kB kk : Option Dig} {a2 b2a a3 b3a aB aP : ℕ}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {w : W} {a : α}
    {w2Root : Dig} {b2 : Batch} {tail : LaterTail} {b3 bB : Batch}
    {ptarget2 ptarget3 : Fp2} {gens2 gens3 : List (ℕ × Fp2 × Fp2)} {G : QB L → Dig}
    {fv : LaterFirstVals J nttLog s mw tsOf s2 L b2 G}
    (c : LaterChainFacts J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
      aB aP Wd w a w2Root b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G fv)
    (lr : LeafRule) (tags : Role → MTag) (nL : ℕ)
    (hR2 : replayR lr (liftH G) tags nL ⟨s2, s3⟩ w2Root b2 tail.second = some b3)
    (hP2 : PinR lr (liftH G) tags ⟨s2, s3⟩ w2Root b2 tail.second ptarget2 gens2)
    (hR3 : replayR lr (liftH G) tags nL ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third = some bB)
    (hP3 : PinR lr (liftH G) tags ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3) :
    b2a = a2 + (2 + 2 * s2.rowVars + (1 + idxCnt s2.checks s2.checks) + (1 + 2 * s2.checks))
    ∧ a3 = a2 + (4 + (2 + 2 * s2.rowVars + (1 + idxCnt s2.checks s2.checks)) + (1 + 2 * s2.checks)
        + (1 + (1 + 2 * s2.checks)))
    ∧ b3a = a3 + (2 + 2 * s3.rowVars + (1 + idxCnt s3.checks s3.checks) + (1 + 2 * s3.checks))
    ∧ aB + 1 = a3 + (4 + (2 + 2 * s3.rowVars + (1 + idxCnt s3.checks s3.checks)) + (1 + 2 * s3.checks)
        + (1 + (1 + 2 * s3.checks)))
    ∧ aP = aB + 3 := by
  have l2 := pin_lens (liftH G) lr tags nL ⟨s2, s3⟩ w2Root b2 tail.second b3 ptarget2 gens2 hR2 hP2
  have l3 := pin_lens (liftH G) lr tags nL ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third bB ptarget3 gens3 hR3 hP3
  have g2 : gens2.length = s2.checks := l2.1
  have r2 : tail.second.fold.rounds.length = s2.rowVars := l2.2
  have g3 : gens3.length = s3.checks := l3.1
  have r3 : tail.third.fold.rounds.length = s3.rowVars := l3.2
  have h1 := c.ha2
  have h2 := c.hb2
  have h3 := c.ha3
  have h4 := c.hb3
  have h5 := c.haB
  have h6 := c.haP
  have lK2 : c.K2.length = 4 + (2 + 2 * tail.second.fold.rounds.length + (1 + idxCnt s2.checks s2.checks))
      + (1 + 2 * gens2.length) + (1 + (1 + 2 * s2.checks)) := by
    rw [c.hK2, List.length_map, Block.opTrace_length, lStps_cnt]
  have lK3 : c.K3.length = 4 + (2 + 2 * tail.third.fold.rounds.length + (1 + idxCnt s3.checks s3.checks))
      + (1 + 2 * gens3.length) + (1 + (1 + 2 * s3.checks)) := by
    rw [c.hK3, List.length_map, Block.opTrace_length, lStps_cnt]
  rw [rsL_cnt, lt3_len] at h2 h4
  simp only [List.length_append] at h3 h4 h5 h6
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## Non-vacuity -/

/-- `challengeIndices 5` at bound `8` returns `5` positions at the all-zero oracle's start transcript; failure
control: at bound `3` it refuses. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 5
  honestAccepts n :=
    (∃ pos t3, (Tr.new (fun _ => (List.Vector.replicate 32 (0 : UInt8) : Dig)) []).challengeIndices (fun _ => (List.Vector.replicate 32 (0 : UInt8) : Dig)) n 8 = some (pos, t3)
      ∧ pos.length = n)
    ∧ (Tr.new (fun _ => (List.Vector.replicate 32 (0 : UInt8) : Dig)) []).challengeIndices (fun _ => (List.Vector.replicate 32 (0 : UInt8) : Dig)) n 3 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(5 : ℕ), rfl, ⟨_, _, rfl, ?_⟩, by decide⟩
  exact chIdx_len (fun _ => (List.Vector.replicate 32 (0 : UInt8) : Dig)) _ 5 8 _ _ rfl

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBOf
