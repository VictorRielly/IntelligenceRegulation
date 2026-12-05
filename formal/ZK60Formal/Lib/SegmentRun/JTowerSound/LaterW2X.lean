/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L17: **W2's statement reader
under option (A)** (the first rung's statement and complete reading), and the **W-message decoder check**.

**The reader.** W2's head (`LaterSixJ.ljW2`) reads its statement off the chain before its window `a`:
* the first rung's statement and its COMPLETE reading: `fL J a₃F labB` is the first rung `J : JFirst ..` (for J:
  `FirstJ.jfJ`, `FirstJ.jfJL`) read as a later-shaped reading record (its head rounds `R₂h` from `J.a₂`, its BAT round
  `R₃ labB` from `a₃F`, its statement `J.childX`), and the statement part is `(fL J a₃F labB).nextX`;
* the W2 root and the W2 target BY POSITION: the absorbed bytes at `a − 2` (`laterT0`'s data-and-U-root absorb) and at
  `a − 1` (its batched-target absorb), `Block.absAt` (the extraction layer's positional reader).
`w2X` is that reader; `SxW` its statement type. The W2 batch the statement names (`w2B`): rows and width of the W2 shape,
weights `firstW s w ts sc ε point` with `ε`, the points, the BAT scalar and the pairs the reader's words (`wEps`,
`wPts`, `wSc`, `wPairs` of `fL`), `w` the generator weights at those pairs, `ts` the claim terms of the first rung's
statement (`tsOf`, a reader of the statement); target the bytes at `a − 1` read as `Fp2`. W2's incoming batch is
`w2BIn := nrmB s2 (w2B ..)` (meets `hin` by `nrmB_shape`: `w2_hin`), W2's data `w2Dat` (the table and U row the root
names, read by the log readers `Vr`, `ur`; the target in `K`: `w2Dat_T`).

**What is proved.**
* `fL_RH`, `fL_RB`, `fL_nextX` (the reading record's rounds are the first rung's `R₂h`, `R₃ labB`);
* `batchGood_congr`, **`batchGood_nrmB`** (normalising a batch of the shape keeps `BatchGood`);
* **`w2x_doomed`**: at J's W2 rung `ljW2` with the reader `w2X`, claim weights `ljWt2` at `w2BIn` and data
  `w2Dat`, a header whose statement names a batch that is not `BatchGood` makes W2's head start DOOMED;
  **`w2x_doomed_of`**: the same from `¬ BatchGood b2 V` for any batch `b2` of W2's shape whose weights and target the
  reader returns (the inclusion's identification, `hwt`, `htg`), i.e. `evLaterW2`'s conjunct;
* **the W-message decoder check** (record item 2 of session 7): `rd_draws_gY` (the reading's `ε`, points, positions,
  BAT draws and running target do not depend on the W-message decoder `gY`), `outW_gY`, `outB_gY` (the outgoing
  weights and batch do not), `nextT_gY` (the model's next target does not): every link to the executable
  (`readAll_exec`, `replay_outW`, `nextT_exec`, `bp_alive_exec`) reads only these, so the decoders `ljGY2`/`ljGY3`
  (defined as the decoded next table's cells, `LaterSixJ`) need not equal any installed decoder: the installed verifier
  never decodes a W message (a Merkle root); it opens positions.

Witness (`nonVacuity`): `Block.absAt` reads an absorb's bytes at its position; failure fixture: at a squeeze it reads
nothing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterSixJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterW2X

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (absAt)
open ZK60.B6b
open ZK60.B6b.TowerExec (Batch Shp WTerm generatorWeights ptsK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Circuit (GF)
open Finset

/-! ## 1. The first rung as a reading record -/

section FL

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The first rung read as a later-shaped reading record** (for its complete reading and its words only): its
derivations and decoders, head window `J.a₂`, BAT window `a₃F` under the label `labB`, statement `J.childX`. -/
noncomputable def fL (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) :
    LRungP F μ ν M₂ (Option (Sx × (Qc → F))) where
  p := J.p
  eF := J.eF
  h := J.h
  k := J.kr
  t := J.t
  m2 := J.m2
  hnQ := J.hnQ
  gM := J.gM
  gR := J.gR
  enc := J.enc
  e := J.e
  uw := J.uw
  src := J.src
  upart := J.upart
  B := J.B
  W := J.W
  a := J.a₂
  a₃ := a₃F
  hasMsg := J.hasMsg₂
  lab := J.lab₂
  labB := labB
  dec := J.dec₂
  xOf := J.childX

variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8)

/-- The record's head rounds are the first rung's `R₂h`. -/
theorem fL_RH : (fL J a₃F labB).RH = J.R₂h := rfl

/-- The record's BAT round is the first rung's `R₃ labB`. -/
theorem fL_RB : (fL J a₃F labB).RB = J.R₃ labB := rfl

/-- The record's next statement: the first rung's statement at its head window and its complete reading. -/
theorem fL_nextX (hdr : List (TItem × Dig)) :
    (fL J a₃F labB).nextX hdr = ((fL J a₃F labB).readAll hdr).map (fun r => (J.childX (hdr.take J.a₂), r)) := rfl

end FL

/-! ## 2. The reader -/

section Reader

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **W2's statement**: the first rung's statement with its complete reading (`none` without one), the W2 root's bytes
and the W2 target's bytes. -/
abbrev SxW (F Sx Qc : Type) : Type :=
  Option (Option (Sx × (Qc → F)) × List (List UInt8 × List Dig)) × Option (List UInt8) × Option (List UInt8)

/-- **W2's statement reader** (option (A)): the first rung's `nextX`, the root at `a − 2`, the target at `a − 1`. -/
noncomputable def w2X (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (a : ℕ)
    (hdr : List (TItem × Dig)) : SxW F Sx Qc :=
  ((fL J a₃F labB).nextX hdr, absAt hdr (a - 2), absAt hdr (a - 1))

/-- The W2 target a statement names (`Fp2::from_bytes` of the bytes at `a − 1`; zero without them). -/
def tgW (x : SxW F Sx Qc) : Fp2 := (x.2.2.map Fp2.fromBytes).getD Fp2.zero

end Reader

section Batch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)

/-- **The W2 weights a statement names**: `firstW` at the first rung's reading (its words `wEps`, `wPts`, `wSc`, the
generator weights at its pairs `wPairs`) and the claim terms of its statement (`tsOf`); `[]` without a reading or when
`generatorWeights` refuses. -/
noncomputable def w2Wts : Option (Option (Sx × (Qc → K)) × List (List UInt8 × List Dig)) → List Fp2
  | some (some xθ, r) =>
    match generatorWeights nttLog s mw nxt (wPairs U hbij (fL J a₃F labB) (fun _ _ => 0) r) with
    | some w => firstW s w (tsOf xθ) (wSc U hbij (fL J a₃F labB) (fun _ _ => 0) r)
        (wEps U hbij (fL J a₃F labB) (fun _ _ => 0) r) (wPts U hbij (fL J a₃F labB) (fun _ _ => 0) r)
    | none => []
  | _ => []

/-- **The W2 batch a statement names**: W2's shape (`nxt`), the weights `w2Wts`, the target `tgW`. -/
noncomputable def w2B (x : SxW K Sx Qc) : Batch :=
  ⟨nxt.rows, nxt.width, w2Wts U hbij J a₃F labB nttLog s nxt mw tsOf x.1, tgW x,
    ⟨List.Vector.replicate 32 0, 0, none⟩, false⟩

/-- **W2's incoming batch**: `w2B` normalised to W2's shape. -/
noncomputable def w2BIn (x : SxW K Sx Qc) : Batch := nrmB U hbij nxt (w2B U hbij J a₃F labB nttLog s nxt mw tsOf x)

/-- **`hin` holds at `w2BIn`** (by construction). -/
theorem w2_hin (x : SxW K Sx Qc) :
    (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).rows = nxt.rows
      ∧ (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).width = nxt.width
      ∧ (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).weights.length = nxt.rows * nxt.width
      ∧ ∀ a ∈ (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).weights, a.Canon :=
  nrmB_shape U hbij nxt _

variable {h k : ℕ}

/-- **W2's data**: the table and U row the root names (log readers `Vr`, `ur`), the target the statement names. -/
noncomputable def w2Dat (Vr : Option (List UInt8) → (Fin k → Bool) → Fin (2 ^ h) → K)
    (ur : Option (List UInt8) → Fin (2 ^ h) → K) (x : SxW K Sx Qc) : RungData K (Fin (2 ^ h)) (Fin k → Bool) :=
  ⟨Vr x.2.1, ur x.2.1, (tgW x).toK U⟩

/-- W2's data target is its incoming batch's target. -/
theorem w2Dat_T (Vr : Option (List UInt8) → (Fin k → Bool) → Fin (2 ^ h) → K)
    (ur : Option (List UInt8) → Fin (2 ^ h) → K) (x : SxW K Sx Qc) :
    (w2Dat U Vr ur x).T = (w2BIn U hbij J a₃F labB nttLog s nxt mw tsOf x).target.toK U := rfl

end Batch

/-! ## 3. `BatchGood` under normalising, and W2's doomed start at the reader -/

section Good

variable {K : Type} [Field K] [Algebra GF K] {R μ ι : Type} [Fintype R] [Fintype μ] [DecidableEq R] [DecidableEq μ]
  [Fintype ι]

/-- `BatchGood` reads a batch only through its rows, width, weights and target. -/
theorem batchGood_congr (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
    (b b' : Batch) (hr : b.rows = b'.rows) (hw : b.width = b'.width) (hwt : b.weights = b'.weights)
    (ht : b.target = b'.target) (V : R → ι → K) :
    BatchGood U enc e rowOf colOf b V ↔ BatchGood U enc e rowOf colOf b' V := by
  unfold BatchGood batchClaim
  rw [hr, hw, hwt, ht]

variable [Fintype K] [DecidableEq K]

/-- **Normalising a batch of the shape keeps `BatchGood`.** -/
theorem batchGood_nrmB (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ) (s : Shp) (b : Batch)
    (hr : b.rows = s.rows) (hw : b.width = s.width) (V : R → ι → K) :
    BatchGood U enc e rowOf colOf (nrmB U hbij s b) V ↔ BatchGood U enc e rowOf colOf b V := by
  unfold BatchGood
  rw [← batchWt_claim U (nrmB U hbij s b) rowOf colOf (decodeRows enc e V),
    ← batchWt_claim U b rowOf colOf (decodeRows enc e V), batchWt_nrmB U hbij s b hr hw rowOf colOf]
  rfl

end Good

section Doom

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (s2 : Shp) (hn2 : 0 < s2.width) (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (e2 B2 : ℕ)
  (W : UInt64 → ℕ) (a2 b2 : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)

/-- **W2's head starts DOOMED at the reader** when the statement names a batch that is not `BatchGood` of the table
its root names: `LaterStart.w2h_doomed` at `ljW2` with the reader `w2X`, claim weights `ljWt2` at `w2BIn` and data
`w2Dat`. -/
theorem w2x_doomed (gY : List UInt8 → ℕ → K) (hdr : List (TItem × Dig))
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf (w2X J a₃F labB a2 (hdr.take a2)))
      (Vr (w2X J a₃F labB a2 (hdr.take a2)).2.1)) :
    ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk (w2X J a₃F labB a2)).head gY
      (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf)) (w2Dat U Vr ur)).St (hdr.take a2) [] :=
  w2h_doomed U (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk (w2X J a₃F labB a2)) gY
    (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf) (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2)
    (w2Dat U Vr ur) (fun _ => rfl) hdr hng

/-- **W2's head starts DOOMED from `evLaterW2`'s conjunct**: for a batch `b2` of W2's shape whose weights and target
the reader returns at the header (`hwt`, `htg`: the inclusion's identification), `¬ BatchGood b2 V` at the table the
root names makes W2's head start doomed. -/
theorem w2x_doomed_of (gY : List UInt8 → ℕ → K) (hdr : List (TItem × Dig)) (bW : Batch)
    (hr : bW.rows = s2.rows) (hw : bW.width = s2.width)
    (hwt : w2Wts U hbij J a₃F labB nttLog s s2 mw tsOf (w2X J a₃F labB a2 (hdr.take a2)).1 = bW.weights)
    (htg : tgW (w2X J a₃F labB a2 (hdr.take a2)) = bW.target)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) bW (Vr (w2X J a₃F labB a2 (hdr.take a2)).2.1)) :
    ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk (w2X J a₃F labB a2)).head gY
      (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf)) (w2Dat U Vr ur)).St (hdr.take a2) [] := by
  refine w2x_doomed U hbij J a₃F labB nttLog s mw tsOf s2 hn2 hq2 e2 B2 W a2 b2 kk Vr ur gY hdr ?_
  intro hg
  refine hng ((batchGood_congr U _ e2 _ _
    (w2B U hbij J a₃F labB nttLog s s2 mw tsOf (w2X J a₃F labB a2 (hdr.take a2))) bW hr.symm hw.symm hwt htg _).mp ?_)
  exact (batchGood_nrmB U hbij _ e2 _ _ s2 _ rfl rfl _).mp hg

end Doom

/-! ## 4. The W-message decoder check -/

section Check

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] (L : LRungP K μ ν M Sx) (gY gY' : M → ν → K)

/-- **The reading's draws do not depend on the W-message decoder**: `ε`, the fold points, the positions, the BAT
draws and the running target are the same under any two decoders. -/
theorem rd_draws_gY (τ : List (M × List Dg)) (rp : (K × K) → K → Polynomial K) (T : K) :
    (L.rd gY).eps τ = (L.rd gY').eps τ ∧ (L.rd gY).rho τ = (L.rd gY').rho τ
      ∧ (L.rd gY).pos τ = (L.rd gY').pos τ ∧ (L.rd gY).beta τ = (L.rd gY').beta τ
      ∧ (L.rd gY).tgt rp T τ = (L.rd gY').tgt rp T τ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The outgoing weights do not depend on the W-message decoder.** -/
theorem outW_gY (nttLog : ℕ) (s nxt : Shp) (win : List Fp2) (r : List (List UInt8 × List Dig)) :
    outW U hbij L gY nttLog s nxt win r = outW U hbij L gY' nttLog s nxt win r := rfl

/-- **The outgoing batch does not depend on the W-message decoder.** -/
theorem outB_gY (nttLog : ℕ) (s nxt : Shp) (b : Batch) (r : List (List UInt8 × List Dig)) :
    outB U hbij L gY nttLog s nxt b r = outB U hbij L gY' nttLog s nxt b r := rfl

/-- **The model's next target does not depend on the W-message decoder.** -/
theorem nextT_gY (Wt : Sx → (Fin L.k → Bool) → μ → K) (dat : Sx → RungData K (Fin (2 ^ L.h)) (Fin L.k → Bool))
    (x : Sx) (r : List (List UInt8 × List Dig)) : L.nextT gY Wt dat x r = L.nextT gY' Wt dat x r := rfl

end Check

/-! ## Fixtures -/

/-- The fixture header: one absorb, then one squeeze. -/
def w2xHdr : List (TItem × Dig) := [(.absorb [1] [7, 8], zeroDig), (.squeeze 0, zeroDig)]

/-- The component's non-vacuity (gate convention): the positional reader `absAt` returns an absorb's bytes at its
position (`[7, 8]` at `0`); failure fixture: at the squeeze (position `1`) and past the end it returns nothing. The
module proves identities and a doomed start; no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := w2xHdr.length = 2
  honestAccepts _ := absAt w2xHdr 0 = some [7, 8] ∧ absAt w2xHdr 1 = none ∧ absAt w2xHdr 2 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
