/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L14 (record item (a)): **the
later rungs' schedule at J's instance**: `LaterSix.six_handOK` / `six_end` at `LaterJ.ljRung` (W2 on shape `s2`, W3 on
`s3`) and J's BASE (shape `sB`, `claimLin` at the outgoing weights, the RS coefficient-form encoder), with every
hand-off premise discharged: the statement readers (`hxOf`, `hxOfB`), the W-message decoders (`hgY`, `hgYB`), the
weights identities (`hW`, `hWB`), BASE's data equation (`hcB`) and the one width rule (`hWW`).

**The W-message decoders.** The model's reading of round `k + 1` is `gY m` (the next message's cells); the hand-offs
need it to be the flattening of the next table the message names (`Vn m`, read from the log at the root `m` names),
decoded. J's decoders are DEFINED so (`ljGY2`: the next rung's cells `cellY s3 (ljCol ..)` of `decodeRows` at `Vn m`;
`ljGY3`: BASE's cells of `decodeRows` at `Dn m`): `rungRdCode`'s soundness holds for EVERY reader `gY` (the round
bounds `head_rbr`, `bat_rbr` are uniform in `gY`), so `hgY`/`hgYB` hold by `rfl` and carry no assumption.

**What is proved.**
* `claimLin_dotK` (BASE's claim `claimLin` at weights of BASE's width is `dotK` on the cells read by `ljCol`);
  `zB`, `batchWt_zB` (the normalised zero batch's table is zero: the W3 statement's `none` case);
* the instance: `ljW2`, `ljW3` (`ljRung` at `s2`, `s3`; W3's statement W2's `nextX`), `ljGY2`, `ljGY3`, `ljWt2`,
  `ljWt3`, `ljBIn3` (W3's incoming batch: W2's outgoing `outB`, the zero batch without a statement), `ljBIn3_wt`,
  `ljBIn3_shape`, `ljEncB`, `ljClaimB` (BASE's `claimLin` at W3's outgoing weights), `ljCB` (BASE's `lbaseCSub`),
  `ljSixCs`;
* `lG_wt` (the binary rung reads the claim weights only at its statement);
* **`ljSix_handOK`** (`HandOK` at the instance) and **`ljSix_end`** (W2's head entering its window DOOMED: the
  later rungs' window ESCAPES at the end).
The weights identities `hW` / `hWB` come from `ljRung_hW` / `ljRung_hWB` (BASE's `claimLin` read as `dotK` by
`claimLin_dotK`). Premises left: the shapes (`hgeo`, `hrows`, `hmw`, `h64` of both rungs; BASE has one row), the W2
statement's batch shape (`hin`), the window order, each receiver's whole-step entry before the chain's end, BP alive at the end (record
item (b)). None carries a conclusion.

Witness (`nonVacuity`): J's installed shapes (`laterV2`) meet the instance's shape premises for W2 → W3 and W3 → BASE
(`hgeo`'s cell bound, `hrows`, `hmw`, `h64`, BASE's one row); failure fixture: the same cell bound for W2 → BASE
(skipping W3) FAILS (`2^15 + 138 + 37 + 138 > 2048`), so the geometry premise is a real check. No probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterSix
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX (gMtB gRB)
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. BASE's claim as `dotK`, and the zero batch -/

section Lin

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **BASE's claim is `dotK` on the cells read by `ljCol`**, at weights of BASE's width. -/
theorem claimLin_dotK (n Q : ℕ) (hn : 0 < n) (l : List Fp2) (hl : l.length = n) (v : Fin (n + Q) → K) :
    claimLin n Q (wK U l n) v = dotK U l (fun m => v (ljCol n Q hn m)) := by
  show ∑ i : Fin n, wK U l n i * v (Fin.castAdd Q i)
    = ∑ m ∈ range l.length, (l.getD m Fp2.zero).toK U * v (ljCol n Q hn m)
  rw [hl, ← Fin.sum_univ_eq_sum_range (fun m => (l.getD m Fp2.zero).toK U * v (ljCol n Q hn m)) n]
  refine sum_congr rfl fun i _ => ?_
  have hc : Fin.castAdd Q i = ljCol n Q hn i := by
    apply Fin.ext
    show (i : ℕ) = (i : ℕ) % (n + Q)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hc]
  rfl

/-- A later rung's binary rung depends on the claim weights only at the statement. -/
theorem lG_wt {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] (L : LRungP F μ ν M Sx)
    (Wt Wt' : Sx → (Fin L.k → Bool) → μ → F) (x : Sx) (h : Wt x = Wt' x) : L.lG Wt x = L.lG Wt' x := by
  unfold LRungP.lG
  rw [h]

/-- **The zero batch on a shape** (the W3 statement's `none` case): no weights. -/
def zB (s : Shp) : Batch := ⟨s.rows, s.width, [], Fp2.zero, ⟨List.Vector.replicate 32 0, 0, none⟩, false⟩

variable [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The normalised zero batch's table is zero.** -/
theorem batchWt_zB {R μ₀ : Type} [Fintype R] [Fintype μ₀] [DecidableEq R] [DecidableEq μ₀] (s : Shp)
    (rowOf : ℕ → R) (colOf : ℕ → μ₀) : batchWt U (nrmB U hbij s (zB s)) rowOf colOf = fun _ _ => 0 := by
  rw [batchWt_nrmB U hbij s (zB s) rfl rfl]
  funext x c
  unfold batchWt
  refine sum_eq_zero fun r _ => sum_eq_zero fun i _ => ?_
  show (if _ then (([] : List Fp2).getD _ Fp2.zero).toK U else 0) = 0
  rw [List.getD_nil, TowerExec.toK_zero, ite_self]

end Lin

/-! ## 2. The instance -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Sx : Type} (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2 a3 b3 : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)

/-- **J's W2 rung** (`ljRung` on `s2`, statement reader `xOf`). -/
noncomputable def ljW2 : LRungP K (Fin (s2.width + s2.pads)) ℕ (List UInt8) Sx :=
  ljRung U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf

/-- **J's W3 rung** (`ljRung` on `s3`, statement W2's `nextX`). -/
noncomputable def ljW3 :
    LRungP K (Fin (s3.width + s3.pads)) ℕ (List UInt8) (Option (Sx × List (List UInt8 × List Dig))) :=
  ljRung U hbij s3 hn3 hq3 e3 B3 W a3 b3 kk (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX

/-- **BASE's encoder** (`baseRungOf`'s: the RS coefficient form at `evalPt`). -/
noncomputable def ljEncB : (Fin (sB.width + sB.pads) → K) →ₗ[K] (Fin (2 ^ sB.codeLog) → K) :=
  encLin (ptsK sB.codeLog) (coefForm hnB)

/-- **W2's W-message decoder**: the next rung's cells of the decoded table the message names (`Vn m`). -/
noncomputable def ljGY2 (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (m : List UInt8) :
    ℕ → K :=
  cellY s3 (ljCol s3.width s3.pads hn3)
    (decodeRows (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).enc
      (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).e (Vn m))

/-- **W3's W-message decoder**: BASE's cells of the decoded data row the message names (`Dn m`). -/
noncomputable def ljGY3 (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K) (m : List UInt8) : ℕ → K :=
  fun n => decodeRows (ljEncB sB hnB) eB (fun _ : Unit => Dn m) () (ljCol sB.width sB.pads hnB n)

/-- **W2's claim weights**: the W2 statement's batch as a table. -/
noncomputable def ljWt2 (bIn : Sx → Batch) (x : Sx) : (Fin s2.rowVars → Bool) → Fin (s2.width + s2.pads) → K :=
  batchWt U (bIn x) (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2)

variable (nttLog : ℕ) (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (bIn : Sx → Batch)

/-- **W3's claim weights**: W2's outgoing batch as a table. -/
noncomputable def ljWt3 (xr : Sx × List (List UInt8 × List Dig)) :
    (Fin s3.rowVars → Bool) → Fin (s3.width + s3.pads) → K :=
  batchWt U (outB U hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf)
    (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) nttLog s2 s3 (bIn xr.1) xr.2)
    (rowBits s3.rowVars) (ljCol s3.width s3.pads hn3)

/-- **W3's incoming batch**: W2's outgoing batch, the normalised zero batch without a statement. -/
noncomputable def ljBIn3 : Option (Sx × List (List UInt8 × List Dig)) → Batch
  | some (x, r) => outB U hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf)
      (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) nttLog s2 s3 (bIn x) r
  | none => nrmB U hbij s3 (zB s3)

/-- **W3's incoming batch is its claim weights' batch**, statement or not. -/
theorem ljBIn3_wt (x : Option (Sx × List (List UInt8 × List Dig))) :
    batchWt U (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x)
        (rowBits s3.rowVars) (ljCol s3.width s3.pads hn3)
      = LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn) x := by
  rcases x with _ | ⟨x, r⟩
  · exact batchWt_zB U hbij s3 _ _
  · rfl

variable (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)

/-- **BASE's claim functional**: `claimLin` at W3's outgoing weights (`baseRungOf`'s claim). -/
noncomputable def ljClaimB (xr : Option (Sx × List (List UInt8 × List Dig)) × List (List UInt8 × List Dig)) :
    (Fin (sB.width + sB.pads) → K) →ₗ[K] K :=
  claimLin sB.width sB.pads (wK U (outB U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf)
    (ljGY3 sB hnB eB Dn) nttLog s3 sB
    (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn xr.1) xr.2).weights sB.width)

variable {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
  (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
  (Mn : Z → Fin (2 ^ sB.codeLog) → K) (A eA aB : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (zOf : List (TItem × Dig) → Z) (relB : List (TItem × Dig) → Prop)

/-- **J's BASE on the chain** (`lbaseCSub` with J's decoders, `baseRungOf`'s encoder and claim `ljClaimB`, data from
W3's reading: the data row from the log at W3's next root, the mask row from the extra header reading `zOf`). -/
noncomputable def ljCB : CSub Dig :=
  lbaseCSub gP (Equiv.ofBijective _ hbij) sB.codeLog sB.checks (idxCnt sB.checks sB.checks) hqB (gMtB U)
    (gRB U sB.width sB.pads)
    (LRungP.baseH (ljEncB sB hnB) eB (ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf
      nttLog Vn bIn eB Dn))
    ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).baseDat (ljGY3 sB hnB eB Dn)
      (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn))
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2
        a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat Vn un) Dn Mn)
    A eA aB hasMsgB labB (fun hdr => ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX hdr,
      zOf hdr)) id relB

variable (aP : ℕ) (hmP : ℕ → Bool) (labP : ℕ → List UInt8) (ext : List (TItem × Dig) → List UInt8 → List UInt8)

/-- **J's later rungs' schedule** `[W2h, W2b, W3h, W3b, BL, BP]` (`LaterSix.sixCs` at the instance). -/
noncomputable def ljSixCs : List (CSub Dig) :=
  sixCs (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf) (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk
      xOf) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat (ljGY3
        sB hnB eB Dn)
    (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn) Vn un (ljCB U hbij s2 s3 sB
      hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A eA aB hasMsgB labB zOf
        relB) aP hmP labP ext

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- **W3's incoming batch is shaped for W3** (`hin` of `ljRung_hWB` at W3). -/
theorem ljBIn3_shape (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars)
    (hin : ∀ x, (bIn x).rows = s2.rows ∧ (bIn x).width = s2.width ∧ (bIn x).weights.length = s2.rows * s2.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon) (x : Option (Sx × List (List UInt8 × List Dig))) :
    (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x).rows = s3.rows
      ∧ (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x).width = s3.width
      ∧ (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x).weights.length
        = s3.rows * s3.width
      ∧ ∀ a ∈ (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x).weights,
        a.Canon := by
  rcases x with _ | ⟨x, r⟩
  · exact nrmB_shape U hbij s3 (zB s3)
  · exact outB_shape U hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf) _ hU nttLog s2 s3 hgeo2 rfl rfl hrows2
      (bIn x) (hin x).2.2.1 (hin x).2.2.2 r

/-- **The five hand-offs hold at J's instance** (`six_handOK` with `hxOf`, `hgY`, `hW`, `hxOfB`, `hgYB`, `hWB`, `hcB`,
`hWW` discharged). Premises: the shapes (`hgeo2`, `hrows2`, `hmw2`, `h642` for W2 → W3; `hgeo3`, `hrows3`, `hmw3`,
`h643` for W3 → BASE; BASE has one row, `hBr`), the W2 statement's batch shape (`hin`), the window order, each
receiver's whole-step entry before the chain's end, BP alive at the end (`hBP`). -/
theorem ljSix_handOK
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hin : ∀ x, (bIn x).rows = s2.rows ∧ (bIn x).width = s2.width ∧ (bIn x).weights.length = s2.rows * s2.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    (h0 : a2 ≤ b2) (h1 : b2 ≤ a3) (h2 : a3 ≤ b3) (h3 : b3 ≤ aB) (h4 : aB ≤ aP)
    (τ : List (TItem × Dig))
    (en1 : b2 < τ.length) (t1 : tRem W (τ.take b2) = some 0)
    (en2 : a3 < τ.length) (t2 : tRem W (τ.take a3) = some 0)
    (en3 : b3 < τ.length) (t3 : tRem W (τ.take b3) = some 0)
    (en4 : aB < τ.length) (t4 : tRem W (τ.take aB) = some 0)
    (en5 : aP < τ.length) (t5 : tRem W (τ.take aP) = some 0)
    (hBP : rdAlive W (tailSubE W (ljCB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn
      bIn eB Dn hqB dat un Mn A eA aB hasMsgB labB zOf relB) 1 aP hmP labP ext) τ) :
    HandOK W τ (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB
      dat un Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext) := by
  have hWB : ∀ x r (v : Fin (sB.width + sB.pads) → K),
      ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn (x, r) v
        = ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).lG (LRungP.nextWt (ljWt3 U hbij s2 s3
          hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn)) x).nextVal
          (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).rd (ljGY3 sB hnB eB Dn)).eps ((ljW3
            U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).ldr r))
          (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).rd (ljGY3 sB hnB eB Dn)).rho ((ljW3
            U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).ldr r))
          (fun n => v (ljCol sB.width sB.pads hnB n))
          (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).rd (ljGY3 sB hnB eB Dn)).pos ((ljW3
            U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).ldr r))
          (((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).rd (ljGY3 sB hnB eB Dn)).beta ((ljW3
            U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).ldr r)) := by
    intro x r v
    have hsh := ljBIn3_shape U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn hU hgeo2
      hrows2 hin x
    have hl := (outB_shape U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf) (ljGY3 sB hnB
      eB Dn) hU nttLog s3 sB hgeo3 rfl rfl hrows3
      (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn x) hsh.2.2.1 hsh.2.2.2
        r).2.2.1
    rw [hBr, one_mul] at hl
    have hlin := claimLin_dotK U sB.width sB.pads hnB _ hl v
    have hout := ljRung_hWB U hbij s3 hn3 hq3 e3 B3 W a3 b3 kk (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX hU
      (ljGY3 sB hnB eB Dn) nttLog sB
      hgeo3 hrows3 hmw3 h643 (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn)
      (ljBIn3_shape U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn hU hgeo2 hrows2 hin)
        (ljCol sB.width sB.pads hnB) x r v
    rcases x with _ | ⟨x0, r0⟩
    · refine hlin.trans (hout.trans ?_)
      show ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).lG (fun _ => batchWt U (nrmB U hbij
        s3 (zB s3)) (rowBits s3.rowVars)
          (ljCol s3.width s3.pads hn3)) none).nextVal _ _ _ _ _
        = ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).lG (fun _ => fun _ _ => 0)
          none).nextVal _ _ _ _ _
      rw [lG_wt (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf)
        (fun _ => batchWt U (nrmB U hbij s3 (zB s3)) (rowBits s3.rowVars) (ljCol s3.width s3.pads hn3))
        (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn)) none
          (batchWt_zB U hbij s3 _ _)]
      rfl
    · exact hlin.trans hout
  exact six_handOK (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf) (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2
      b2 a3 b3 kk xOf) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn)
        dat (ljGY3 sB hnB eB Dn)
    (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn) Vn un (ljCB U hbij s2 s3 sB
      hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A eA aB hasMsgB labB zOf
        relB) aP hmP labP ext rfl (cellY s3 (ljCol s3.width s3.pads hn3)) rfl
    (fun _ => rfl)
    (ljRung_hW U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf hU (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3
      b3 kk xOf Vn) nttLog s3 hgeo2 hrows2 hmw2 h642 bIn hin (ljCol s3.width s3.pads hn3))
    gP (Equiv.ofBijective _ hbij) sB.codeLog sB.checks (idxCnt sB.checks sB.checks) hqB (gMtB U)
    (gRB U sB.width sB.pads) (ljEncB sB hnB) eB
    (ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn) Dn Mn A eA aB
    hasMsgB labB (fun hdr => ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).nextX hdr, zOf
      hdr)) zOf id relB
    (fun v n => v (ljCol sB.width sB.pads hnB n)) (fun _ => rfl) (fun _ => rfl) hWB rfl h0 h1 h2 h3 h4 τ en1 t1
    en2 t2 en3 t3 en4 t4 en5 t5 hBP

/-- **J's later rungs' window escapes at the end**: W2's head entering its window DOOMED (at a whole step of the
chain), with `ljSix_handOK`'s premises, is an ESCAPE of the later rungs' window at the chain's end (`six_end`). -/
theorem ljSix_end
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hin : ∀ x, (bIn x).rows = s2.rows ∧ (bIn x).width = s2.width ∧ (bIn x).weights.length = s2.rows * s2.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    (h0 : a2 ≤ b2) (h1 : b2 ≤ a3) (h2 : a3 ≤ b3) (h3 : b3 ≤ aB) (h4 : aB ≤ aP)
    (τ : List (TItem × Dig))
    (en1 : b2 < τ.length) (t1 : tRem W (τ.take b2) = some 0)
    (en2 : a3 < τ.length) (t2 : tRem W (τ.take a3) = some 0)
    (en3 : b3 < τ.length) (t3 : tRem W (τ.take b3) = some 0)
    (en4 : aB < τ.length) (t4 : tRem W (τ.take aB) = some 0)
    (en5 : aP < τ.length) (t5 : tRem W (τ.take aP) = some 0)
    (hBP : rdAlive W (tailSubE W (ljCB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn
      bIn eB Dn hqB dat un Mn A eA aB hasMsgB labB zOf relB) 1 aP hmP labP ext) τ)
    (t0 : tRem W (τ.take a2) = some 0)
    (hdoom : ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).head (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W
      a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat).St (τ.take a2) []) :
    everSt W (handL W (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB
      Dn hqB dat un Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext)) τ :=
  six_end (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf) (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3
      kk xOf) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat
        (ljGY3 sB hnB eB Dn)
    (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn) Vn un (ljCB U hbij s2 s3 sB
      hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A eA aB hasMsgB labB zOf
        relB) aP hmP labP ext τ
    (ljSix_handOK U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un
      Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext hU hgeo2 hrows2 hmw2 h642 hin hgeo3 hrows3 hmw3 h643 hBr h0 h1
        h2 h3 h4 τ en1 t1 en2 t2 en3 t3
      en4 t4 en5 t5 hBP)
    h0 (by show a2 ≤ τ.length; omega) t0 hdoom

end Inst

end ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ

open ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.J.Blk

/-- The component's non-vacuity (gate convention): J's installed shapes (`laterV2`) meet the instance's shape premises
for W2 → W3 and W3 → BASE (`hgeo`'s cell bound, `hrows`, `hmw`, `h64`, BASE's one row `hBr`); failure fixture: the
same cell bound for W2 → BASE (skipping W3) fails, so the geometry premise is a real check. No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (laterV2.w2.width + laterV2.w2.pads + laterV2.w2.maskWords + laterV2.w2.pads
        ≤ laterV2.w3.rows * laterV2.w3.width
      ∧ laterV2.w2.rows ≤ 2 ^ laterV2.w2.rowVars ∧ laterV2.w2.maskWords ≤ laterV2.w2.width
      ∧ laterV2.w2.width < 2 ^ 64)
    ∧ (laterV2.w3.width + laterV2.w3.pads + laterV2.w3.maskWords + laterV2.w3.pads
        ≤ laterV2.w4.rows * laterV2.w4.width
      ∧ laterV2.w3.rows ≤ 2 ^ laterV2.w3.rowVars ∧ laterV2.w3.maskWords ≤ laterV2.w3.width
      ∧ laterV2.w3.width < 2 ^ 64)
    ∧ laterV2.w4.rows = 1
  honestAccepts _ := ¬ (laterV2.w2.width + laterV2.w2.pads + laterV2.w2.maskWords + laterV2.w2.pads
    ≤ laterV2.w4.rows * laterV2.w4.width)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, by decide⟩,
    fun h => absurd h (by decide)⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
