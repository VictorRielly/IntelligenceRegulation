/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L36: **the cover's readers at the
roots**: the header values the cut readers of `LaterCovJ.ljCoverJ` read are the executable's roots, so each reader is
the fixed extractor (`LaterXCol`) at the prover's log cut at that root. With `LaterXJ.lj_link` and
`LaterXCol.base_link` these give the six side events' links outside the four `XEv` events.

* **`w2X_root`**: on `τ = pre ++ (keyed trace of W2's steps ++ Z)` with `a2 = |pre| + 4`, W2's statement reader's
  root is `w2Root`'s bytes (`w2X`'s `absAt hdr (a − 2)`, `LaterW2E.absAt_lPre`, `absAt_take`);
* **`w2Dat_cut`**: W2's data at the cut readers `oRd A xVr dVr P`, `oRd A xur dur P` is the extractors at the prover's
  log cut at the root the statement names (`LaterXCol.cutRdD_root`);
* **`nextDat_cut`**: a rung's next data at the cut readers `cutRdD A xVn dVn P`, `cutRdD A xun dun P` is the extractors
  at the root its reading's next message names (W3's table and U row);
* **`bHd_mask`**: BASE's header value at `|Q| + 2` (`aB − 1` at `aB = |Q| + 3`) is the mask root's bytes, so
  `ljCoverJ`'s `ℓMn` reads `xMn` at the mask root.

Premises: the chain and position equations (`hτ`, `ha2`) and the statement's root (`hx`); none carries a conclusion.
No probability bound.

Witness (`nonVacuity`): `bHd_mask` at the empty prefix with the zero transcript reads the mask root (`lxr_mask`);
failure fixture `lxr_mask_ne`: the position before it (`|Q| + 1`) reads the data root, not the mask root, for
distinct roots (`zeroDig` and a nonzero digest).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterXRt

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (w2X w2Dat SxW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (cutRdD_root)
open ZK60.Circuit (GF)

/-! ## 1. W2's root in its statement -/

section Root

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8)
variable (H : HIn → Dig)

/-- **W2's statement names W2's root**: on `pre ++ (keyed trace of W2's steps ++ Z)`, with W2's window at
`|pre| + 4`, the root bytes `w2X` reads at `a2 − 2` are `w2Root`'s. -/
theorem w2X_root (T : Trans) (w2Root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (wB : ℕ) (kk : Option Dig) (off : Option Dig → UInt64) (pre Z τ : List (TItem × Dig))
    (hτ : τ = pre ++ ((opTrace H b.tr (Link.stpsOps (lStps T w2Root b p m2 pt gens wB))).map (keyE kk off) ++ Z))
    (a2 : ℕ) (ha2 : a2 = pre.length + 4) :
    (w2X J a₃F labF a2 (τ.take a2)).2.1 = some w2Root.toList := by
  show Block.absAt (τ.take a2) (a2 - 2) = some w2Root.toList
  rw [ZK60.Exec.Link.absAt_take _ _ _ (by omega), ha2, show pre.length + 4 - 2 = pre.length + 2 by omega, hτ,
    LaterPos.lStps_pre]
  exact (LaterW2E.absAt_lPre H b.tr T w2Root b _ kk off pre Z).1

end Root

/-! ## 2. The cut readers at a named root -/

section Cut

variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable {L : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (P : List (QB L × Dig))

/-- **W2's data at the cut readers is the extractors at the named root.** -/
theorem w2Dat_cut {Sx Qc : Type} {h k : ℕ} (xVr : List (QB L × Dig) → Dig → (Fin k → Bool) → Fin (2 ^ h) → K)
    (dVr : (Fin k → Bool) → Fin (2 ^ h) → K) (xur : List (QB L × Dig) → Dig → Fin (2 ^ h) → K)
    (dur : Fin (2 ^ h) → K) (x : SxW K Sx Qc) (r : Dig) (hx : x.2.1 = some r.toList) :
    (w2Dat U (oRd A xVr dVr P) (oRd A xur dur P) x).V = xVr (cutAt absAny r (proverLog A P)) r
      ∧ (w2Dat U (oRd A xVr dVr P) (oRd A xur dur P) x).u = xur (cutAt absAny r (proverLog A P)) r := by
  show oRd A xVr dVr P x.2.1 = _ ∧ oRd A xur dur P x.2.1 = _
  rw [hx]
  exact ⟨cutRdD_root L A xVr dVr P r, cutRdD_root L A xur dur P r⟩

/-- **A rung's next data at the cut readers is the extractors at the root its reading's next message names.** -/
theorem nextDat_cut {μ ν M Sx : Type} [Fintype μ] (Lr : LRungP K μ ν M Sx) (gY : M → ν → K)
    (Wt : Sx → (Fin Lr.k → Bool) → μ → K) (dat : Sx → RungData K (Fin (2 ^ Lr.h)) (Fin Lr.k → Bool)) {h' k' : ℕ}
    (Vn : M → (Fin k' → Bool) → Fin (2 ^ h') → K) (un : M → Fin (2 ^ h') → K) (x : Sx)
    (rd : List (List UInt8 × List Dig)) :
    (Lr.nextDat gY Wt dat Vn un (some (x, rd))).V = Vn (Lr.msgY rd)
      ∧ (Lr.nextDat gY Wt dat Vn un (some (x, rd))).u = un (Lr.msgY rd) :=
  ⟨rfl, rfl⟩

end Cut

/-! ## 3. BASE's mask root in its header -/

section Mask

variable (H : HIn → Dig)

/-- **BASE's header names the mask root at `|Q| + 2`** (`bPre`'s third absorb). -/
theorem bHd_mask (Q : List (TItem × Dig)) (kk : Option Dig) (off : Option Dig → UInt64) (s : Shp) (root : Dig)
    (b : Batch) (p : BaseP) :
    Block.absAt (LaterBaseRd.bHd H Q kk off s root b p) (Q.length + 2) = some p.maskRoot.toList := by
  unfold LaterBaseRd.bHd Block.absAt
  rw [List.getElem?_append_right (by omega)]
  simp [LaterBaseRd.bPre, Link.stpsOps, Link.Stp.ops, opTrace, keyE, keyT]

/-- BASE's header names the data root at `|Q| + 1` (for the fixture). -/
theorem bHd_data (Q : List (TItem × Dig)) (kk : Option Dig) (off : Option Dig → UInt64) (s : Shp) (root : Dig)
    (b : Batch) (p : BaseP) :
    Block.absAt (LaterBaseRd.bHd H Q kk off s root b p) (Q.length + 1) = some root.toList := by
  unfold LaterBaseRd.bHd Block.absAt
  rw [List.getElem?_append_right (by omega)]
  simp [LaterBaseRd.bPre, Link.stpsOps, Link.Stp.ops, opTrace, keyE, keyT]

end Mask

/-! ## Fixtures -/

/-- A nonzero digest. -/
def oneDig : Dig := List.Vector.replicate 32 1

/-- **Witness**: at the empty prefix, BASE's header reads the mask root at `2`. -/
theorem lxr_mask (H : HIn → Dig) (s : Shp) (b : Batch) (p : BaseP) :
    Block.absAt (LaterBaseRd.bHd H [] none (fun _ => 0) s zeroDig b p) 2 = some p.maskRoot.toList :=
  bHd_mask H [] none (fun _ => 0) s zeroDig b p

/-- **Failure fixture**: the position before reads the data root, which is not the mask root when they differ. -/
theorem lxr_mask_ne (H : HIn → Dig) (s : Shp) (b : Batch) (p : BaseP) (hp : p.maskRoot = oneDig) :
    Block.absAt (LaterBaseRd.bHd H [] none (fun _ => 0) s zeroDig b p) 1 ≠ some p.maskRoot.toList := by
  have hd := bHd_data H [] none (fun _ => 0) s zeroDig b p
  rw [List.length_nil, Nat.zero_add] at hd
  rw [hd, hp]
  decide

/-- The fixture's shape, batch and BASE proof (mask root `oneDig`). -/
def sF : Shp := ⟨.w4, 1, 1, 0, 1, 1⟩

/-- The fixture's batch. -/
def bF : Batch := ⟨1, 1, [], Fp2.zero, ⟨List.Vector.replicate 32 0, 0, none⟩, false⟩

/-- The fixture's BASE proof. -/
def pF : BaseP := ⟨oneDig, Fp2.zero, [], [], []⟩

/-- The component's non-vacuity (gate convention): BASE's header at the empty prefix reads the mask root at `2`
(`lxr_mask`); failure fixture `lxr_mask_ne` (position `1` reads the zero data root, not the mask root `oneDig`). No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Block.absAt (LaterBaseRd.bHd (fun _ => zeroDig) [] none (fun _ => 0) sF zeroDig bF pF) 1
    ≠ some pF.maskRoot.toList
  honestAccepts _ := Block.absAt (LaterBaseRd.bHd (fun _ => zeroDig) [] none (fun _ => 0) sF zeroDig bF pF) 2
    = some pF.maskRoot.toList

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lxr_mask_ne (fun _ => zeroDig) sF bF pF rfl, lxr_mask (fun _ => zeroDig) sF bF pF⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterXRt
