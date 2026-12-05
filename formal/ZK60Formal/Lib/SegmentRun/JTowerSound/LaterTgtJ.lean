/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L22: **BASE's target link `hT` of
the later rungs' inclusion, discharged** (`LaterPos.ljSix_pos`'s `hT`), from `LaterTgt.nextT_exec` applied TWICE.

W3's next target at its executable reading is `bB.target` (BASE's incoming batch's target) when W3's statement target
`(dat x3).T` is `b3.target` (W3's incoming batch's); `(dat x3).T` is W2's next target at W2's executable reading
(`nextDat` at `x3`), which is `b3.target` when W2's statement target is `b2.target`; and W2's statement target is the
bytes at `a2 − 1` (`w2X`, `tgW`), i.e. `b2.target` by position on W2's keyed steps (`LaterW2E.absAt_lPre`). Each
`nextT_exec` reads its draws, fold rounds, positions and columns off the accepting `replay` (`replay_eq_some_iff`,
matched with the named `hf`, `hpos`, `hg` by determinism) and the outgoing batch's target is `draws`' target.

**What is proved.**
* `tgt_rep`: an accepting `replay`'s outgoing target is `draws`' target at the run's own fold, positions and columns
  (the named ones);
* `w2T_pos`: W2's statement target on the chain is `b2.target` (in `K`);
* **`ljT_exec`**: `ljSix_pos`'s `hT` from the four column-link families `hF2`, `hUu2` (W2's extracted table and U row
  at W2's drawn positions are W2's opened columns' `fold`/`U` values) and `hF3`, `hUu3` (W3's likewise). These are
  extraction facts: they name the extracted values at the authenticated opened columns, not the conclusion; their
  failures are the side events `Xw` (the Merkle extraction failures of W2's and W3's opened columns).

Witness (`nonVacuity`): `gd0` (the default column read by `getD` past the end) has the zero folded value; failure
fixture: one opened column `(0, 1, 0)` read at index `0` does NOT give `gd0`'s folded value (so the links name the
opened columns, not a default). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterPos
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt (nextT_exec)
open ZK60.Circuit (GF gP)

/-! ## 1. An accepting `replay`'s data at the named fold, positions and columns -/

section Rep

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **An accepting `replay` at the named fold, positions and columns**: its `ε` draw, the rounds' count, the U sum's
canonicity, one column per position, the BAT draws, and the outgoing target is the draws' target. -/
theorem tgt_rep (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch)
    (h : replay H tags nttLog T root b p = some b')
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3))
    (hg : laterCols H tags T root point pos p.cols = some gens) :
    p.fold.rounds.length = T.src.rowVars ∧ canon p.fold.maskSum = true
      ∧ drawField H (laterT0 H T root b p) b.allowZero
        = some (challengeFp2Of ((laterT0 H T root b p).squeeze H).1, ((laterT0 H T root b p).squeeze H).2)
      ∧ pos.length = p.cols.length
      ∧ ∃ sc pairs t4, draws H (laterT3 H t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens b.allowZero
          = some (sc, b'.target, pairs, t4) := by
  obtain ⟨hr, -, hmc, eps, t1, hd, -, point', ptarget', t2', coeff', hf', pos', t3', hpos', hpl, gens', hg', sc, tg,
    pairs, t4, hdr, w, -, rfl⟩ := (replay_eq_some_iff H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf'
  rw [hpos] at hpos'
  simp only [Option.some.injEq, Prod.mk.injEq] at hpos'
  obtain ⟨rfl, rfl⟩ := hpos'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  exact ⟨hr, hmc, hd, hpl, sc, pairs, t4, hdr⟩

end Rep

/-! ## 2. `hT` of the inclusion -/

section Tgt

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)
  (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
variable (H : HIn → Dig) (tags : Role → MTag)

/-- **W2's statement target on the chain is `b2.target`** (in `K`): the bytes at `a2 − 1 = |pre| + 3` are W2's
incoming target's (`absAt_lPre`), read back by `Fp2::from_bytes`. -/
theorem w2T_pos (T2 : Trans) (w2Root : Dig) (b2 : Batch) (rest : List Link.Stp) (off : Option Dig → UInt64)
    (pre ZZ τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace H b2.tr (Link.stpsOps (lPre T2 w2Root b2 ++ rest))).map (keyE kk off) ++ ZZ))
    (ha2 : a2 = pre.length + 4) :
    (w2Dat U Vr ur (w2X J a₃F labF a2 (τ.take a2))).T = b2.target.toK U := by
  have hpos2 := absAt_lPre H b2.tr T2 w2Root b2 rest kk off pre ZZ
  rw [← hτ] at hpos2
  have htgb : Block.absAt (τ.take a2) (a2 - 1) = some (fpB [b2.target]) := by
    rw [show a2 - 1 = pre.length + 3 by omega, Link.absAt_take τ _ _ (by omega)]
    exact hpos2.2
  show (tgW (w2X J a₃F labF a2 (τ.take a2))).toK U = b2.target.toK U
  unfold tgW
  rw [show (w2X J a₃F labF a2 (τ.take a2)).2.2 = Block.absAt (τ.take a2) (a2 - 1) from rfl, htgb]
  show (Fp2.fromBytes (fpB [b2.target])).toK U = b2.target.toK U
  rw [show fpB [b2.target] = b2.target.toBytes by simp [fpB]]
  exact toK_fromBytes_toBytes U b2.target

include hU in
/-- **BASE's target link `hT` of the later rungs' inclusion** (`LaterPos.ljSix_pos`'s): W3's next target at its
executable reading is BASE's incoming target `bB.target`, by `nextT_exec` at W3 (statement target `b3.target`) and at
W2 (statement target `b2.target`, `w2T_pos`), given the opened columns' links `hF2`, `hUu2` (W2's) and `hF3`, `hUu3`
(W3's) at the executable readings `r2`, `r3`. -/
theorem ljT_exec
    -- W2's accepting replay
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2) (hc2 : 0 < s2.checks)
    (hR2 : replay H tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds H p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 H T2 w2Root b2 p2).squeeze
      H).1).mul b2.target)) ((laterT0 H T2 w2Root b2 p2).squeeze H).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb H (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      H T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols H tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replay
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3) (hc3 : 0 < s3.checks)
    (hR3 : replay H tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds H p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 H T3 root3 b3 p3).squeeze
      H).1).mul b3.target)) ((laterT0 H T3 root3 b3 p3).squeeze H).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb H (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      H T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols H tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- the chain at W2's window
    (off : Option Dig → UInt64) (pre ZZ τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks)
      ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk off) ++ ZZ))
    (ha2 : a2 = pre.length + 4)
    -- the readings
    (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2X J a₃F labF a2 (τ.take a2), r2))
    (hr3 : r3 = exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    -- W2's column links (extraction facts)
    (hF2 : ∀ q : Fin (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).t,
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).lG
          (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2X J a₃F labF a2 (τ.take a2))).folded
        (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).rd (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3
          B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)).rho
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).ldr r2))
        (w2Dat U Vr ur (w2X J a₃F labF a2 (τ.take a2))).V
        (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).rd (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3
          B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)).pos
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).ldr r2) q)
        = (gens2.getD q gd0).2.1.toK U)
    (hUu2 : ∀ q : Fin (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).t,
      (w2Dat U Vr ur (w2X J a₃F labF a2 (τ.take a2))).u
        (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).rd (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3
          B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)).pos
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).ldr r2) q)
        = (gens2.getD q gd0).2.2.toK U)
    -- W3's column links (extraction facts)
    (hF3 : ∀ q : Fin (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).t,
      ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).lG
          (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) nttLog
            Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf))) x3).folded
        (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).rd
          (ljGY3 sB hnB eB Dn)).rho
          ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).ldr r3))
        (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3
          e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
          (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3).V
        (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).rd
          (ljGY3 sB hnB eB Dn)).pos
          ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).ldr r3) q)
        = (gens3.getD q gd0).2.1.toK U)
    (hUu3 : ∀ q : Fin (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).t,
      (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3
          e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
          (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3).u
        (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).rd
          (ljGY3 sB hnB eB Dn)).pos
          ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).ldr r3) q)
        = (gens3.getD q gd0).2.2.toK U) :
    (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2)).nextT
      (ljGY3 sB hnB eB Dn)
      (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) nttLog Vn
        (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)))
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2
        e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
        (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3 r3
        = bB.target.toK U := by
  obtain ⟨hk2, hmc2, hd2, hpl2, sc2, pairs2, t42, hdr2⟩ :=
    tgt_rep H tags nttLog T2 w2Root b2 p2 b3 hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
  obtain ⟨hk3, hmc3, hd3, hpl3, sc3, pairs3, t43, hdr3⟩ :=
    tgt_rep H tags nttLog T3 root3 b3 p3 bB hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3 hpos3 hg3
  -- W2's statement target
  have hT2 : (w2Dat U Vr ur (w2X J a₃F labF a2 (τ.take a2))).T = b2.target.toK U :=
    w2T_pos U J a₃F labF s2 a2 kk Vr ur H T2 w2Root b2 _ off pre ZZ τ hτ ha2
  -- W2's next target is W3's incoming target
  have hW2 := nextT_exec H tags U hU hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)) rfl HEq.rfl
    rfl rfl rfl (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
    (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) (w2X J a₃F labF a2 (τ.take a2))
    T2 w2Root b2 p2 (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2]; exact hc2) hmc2 hk2 _ _ hd2
    _ point2 ptarget2 t22 coeff2 hf2 pos2 t32 hpos2 hpl2 gens2 hg2 sc2 b3.target pairs2 t42 hdr2 hT2
    p2.nextRoot.toList (by rw [← hr2]; exact hF2) (by rw [← hr2]; exact hUu2)
  rw [← hr2] at hW2
  -- W3's statement target
  have hT3 : (((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2X J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2
      hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2X J a₃F labF a2) Vn)
      (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3).T
        = b3.target.toK U := by
    rw [hx3]
    exact hW2
  subst hr3
  exact nextT_exec H tags U hU hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk
    (w2X J a₃F labF a2)) rfl HEq.rfl rfl rfl rfl (ljGY3 sB hnB eB Dn) _ _ x3 T3 root3 b3 p3
    (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3]; exact hc3) hmc3 hk3 _ _ hd3
    _ point3 ptarget3 t23 coeff3 hf3 pos3 t33 hpos3 hpl3 gens3 hg3 sc3 bB.target pairs3 t43 hdr3 hT3
    p3.nextRoot.toList hF3 hUu3

end Tgt

end ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ

open ZK60.Exec
open ZK60.B6b.TowerExec

/-- The component's non-vacuity (gate convention): the default column `gd0` (read by `getD` past the end) has the zero
folded value; failure fixture: the opened column `(0, 1, 0)` read at index `0` does NOT give the default's folded
value, so the links `hF2`/`hF3` name the opened columns' values. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (([] : List (ℕ × Fp2 × Fp2)).getD 0 ZK60.Lib.SegmentRun.JTower.gd0).2.1 = Fp2.zero
  honestAccepts _ := ([((0 : ℕ), Fp2.one, Fp2.zero)].getD 0 ZK60.Lib.SegmentRun.JTower.gd0).2.1
    ≠ (([] : List (ℕ × Fp2 × Fp2)).getD 0 ZK60.Lib.SegmentRun.JTower.gd0).2.1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, show ([((0 : ℕ), Fp2.one, Fp2.zero)].getD 0 ZK60.Lib.SegmentRun.JTower.gd0).2.1
    ≠ (([] : List (ℕ × Fp2 × Fp2)).getD 0 ZK60.Lib.SegmentRun.JTower.gd0).2.1 by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ
