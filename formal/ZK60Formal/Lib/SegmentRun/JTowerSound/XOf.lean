/-
D102 step 7, lane J7 tower soundness, record item 4: **J's statement reader `xOf₁`** for the first rung's bind
(`JFirst.xOf₁`, read by `first_fs_adapt3` at the bind's header, the chain's first `a₁` entries).

J's bind statement is the tower's claim list with the two roots it is about. Here:
* `SxJ := Option Dig × Option Dig × Acc` and **`xOfJ key labA labH s cl hdr`**: the A and H roots are read off the
  header's first `s` entries (`hdrRoot`: the first absorb of 32 bytes under `keyBytes key ++ lab`), the claims by a
  claims reader `cl` (on the run: the slot loop's accumulator, item 5 identifies it through the closure lane's
  `jcSlotStepX`); `aRJ`, `hRJ` (the roots); **`haR_xOfJ`**, **`hhR_xOfJ`** (`first_fs_adapt3`'s premises `haR`,
  `hhR`, PROVED for every header: no premise left).
* The bind's claims are indexed by the draw count `wT` (`Qc := Fin wT`); the tower's list has
  `(towerClaims P acc).length` claims: `padC`, `padV` (zero past the list), **`firstSrcGood_unpad`** (the padded
  statement implies the unpadded one when the list fits, so `¬ FirstSrcGood` transfers to the padded statement:
  `not_pad_of_not`), `CfJ`, `vfJ` (`datLog`'s `Cf`, `vf`).
* **`datLog_xOfJ`** (with both roots named, `datLog` at `xOfJ` is the padded tower claims and the log table `vxLog`
  at the two roots) and **`not_src_xOfJ`**: `evFirstSrc`'s statement conjunct (the tower claims of `acc` false of a
  table `V`) gives `first_fs_adapt3`'s statement conjunct at `xOfJ` when the claims reader returns `acc`, the header
  names both roots, the log table at them is `V` (on the run: `vxLog_run`) and the list fits in `wT`.

No new probability bound. Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNest
import ZK60Formal.Lib.SegmentRun.JTowerSound.RoleTie

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Role keyBytes)
open ZK60.Circuit (GF)

/-! ## 1. Padding the claim list to the draw count -/

section Pad

variable {K : Type} [Field K] {μ ι : Type} [Fintype μ] [Fintype ι] {kr : ℕ}

/-- The claims' coefficient tables padded to `wT` entries (zero past the list). -/
def padC {n : ℕ} (C : Fin n → (Fin kr → Bool) → μ → K) (wT : ℕ) : Fin wT → (Fin kr → Bool) → μ → K :=
  fun q => if h : q.1 < n then C ⟨q.1, h⟩ else 0

/-- The claims' values padded to `wT` entries (zero past the list). -/
def padV {n : ℕ} (v : Fin n → K) (wT : ℕ) : Fin wT → K :=
  fun q => if h : q.1 < n then v ⟨q.1, h⟩ else 0

/-- **The padded statement implies the unpadded one** when the list fits in `wT`. -/
theorem firstSrcGood_unpad {n : ℕ} (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (C : Fin n → (Fin kr → Bool) → μ → K)
    (v : Fin n → K) (V : (Fin kr → Bool) → ι → K) (wT : ℕ) (hn : n ≤ wT)
    (h : ZK60.B6b.FirstSrcGood enc e (padC C wT) (padV v wT) V) : ZK60.B6b.FirstSrcGood enc e C v V := by
  refine ⟨h.1, fun q => ?_⟩
  have h1 := h.2 ⟨q.1, lt_of_lt_of_le q.2 hn⟩
  simpa only [padC, padV, q.2, ↓reduceDIte] using h1

/-- `¬ FirstSrcGood` transfers to the padded statement. -/
theorem not_pad_of_not {n : ℕ} (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (C : Fin n → (Fin kr → Bool) → μ → K)
    (v : Fin n → K) (V : (Fin kr → Bool) → ι → K) (wT : ℕ) (hn : n ≤ wT)
    (h : ¬ ZK60.B6b.FirstSrcGood enc e C v V) : ¬ ZK60.B6b.FirstSrcGood enc e (padC C wT) (padV v wT) V :=
  fun hp => h (firstSrcGood_unpad enc e C v V wT hn hp)

end Pad

/-! ## 2. The reader -/

section Reader

/-- **J's bind statement**: the A root, the H root, the tower's claims. -/
abbrev SxJ := Option Dig × Option Dig × Acc

/-- **J's statement reader** `xOf₁`: roots from the header's first `s` entries (`hdrRoot` under the labels `labA`,
`labH` keyed `key`), claims by the claims reader `cl`. -/
def xOfJ (key : Option Dig) (labA labH : List UInt8) (s : ℕ) (cl : List (TItem × Dig) → Acc)
    (hdr : List (TItem × Dig)) : SxJ :=
  (hdrRoot key labA s hdr, hdrRoot key labH s hdr, cl hdr)

/-- The statement's A root. -/
def aRJ (x : SxJ) : Option Dig := x.1
/-- The statement's H root. -/
def hRJ (x : SxJ) : Option Dig := x.2.1

/-- **`haR` of `first_fs_adapt3` at `xOfJ`**, for every header. -/
theorem haR_xOfJ (key : Option Dig) (labA labH : List UInt8) (s : ℕ) (cl : List (TItem × Dig) → Acc) :
    ∀ hdr a, aRJ (xOfJ key labA labH s cl hdr) = some a →
      ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s :=
  fun hdr a h => hdrRoot_mem key labA s hdr a h

/-- **`hhR` of `first_fs_adapt3` at `xOfJ`**, for every header. -/
theorem hhR_xOfJ (key : Option Dig) (labA labH : List UInt8) (s : ℕ) (cl : List (TItem × Dig) → Acc) :
    ∀ hdr r, hRJ (xOfJ key labA labH s cl hdr) = some r →
      ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s :=
  fun hdr r h => hdrRoot_mem key labH s hdr r h

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}

/-- `datLog`'s coefficient tables at J's statement: the tower's, padded to `wT`. -/
def CfJ (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (P : BlockParams) (wT : ℕ) :
    SxJ → Fin wT → (Fin kr → Bool) → μ → K :=
  fun x => padC (towerC coef P x.2.2) wT

/-- `datLog`'s values at J's statement: the tower's, padded to `wT`. -/
def vfJ (U : K) (P : BlockParams) (wT : ℕ) : SxJ → Fin wT → K :=
  fun x => padV (towerV U P x.2.2) wT

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)

/-- **The bind's log-read data at J's statement**: with both roots named, the padded tower claims of the claims
reader's list and the log table at the two roots. -/
theorem datLog_xOfJ {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (s : ℕ) (cl : List (TItem × Dig) → Acc)
    (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig) (ha : hdrRoot key labA s hdr = some a)
    (hh : hdrRoot key labH s hdr = some r) :
    datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJ key labA labH s cl hdr)
      = ⟨padC (towerC coef P (cl hdr)) wT, padV (towerV U P (cl hdr)) wT,
          vxLog tags L h64 A absOf nA dA dH pos kr rows Plog a r⟩ := by
  unfold datLog
  simp only [aRJ, hRJ, xOfJ, ha, hh]
  rfl

/-- **The statement conjunct at J's reader** (item 6's statement part): when the claims reader returns `acc`, the
header names the roots `a`, `r`, the log table at them is `V` and the tower's list fits in `wT`, a false source
statement of `evFirstSrc` (the tower claims of `acc` false of `V`) is a false bind statement at `xOfJ`. -/
theorem not_src_xOfJ {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K)
    (P : BlockParams) (wT : ℕ) (key : Option Dig) (labA labH : List UInt8) (s : ℕ) (cl : List (TItem × Dig) → Acc)
    (Plog : List (QB L × Dig)) (hdr : List (TItem × Dig)) (a r : Dig) (ha : hdrRoot key labA s hdr = some a)
    (hh : hdrRoot key labH s hdr = some r) (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (acc : Acc)
    (V : (Fin kr → Bool) → Fin (2 ^ h) → K) (hacc : cl hdr = acc)
    (hV : vxLog tags L h64 A absOf nA dA dH pos kr rows Plog a r = V) (hn : (towerClaims P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef P acc) (towerV U P acc) V) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJ key labA labH s cl hdr)).C
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJ key labA labH s cl hdr)).v
      (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Plog
        (xOfJ key labA labH s cl hdr)).V := by
  rw [datLog_xOfJ tags L h64 A absOf nA dA dH pos rows coef U P wT key labA labH s cl Plog hdr a r ha hh]
  dsimp only
  rw [hacc, hV]
  exact not_pad_of_not enc e _ _ V wT hn hsrc

end Reader

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.XOf

open ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-- The fixture's one-claim tables over `GF` (`μ = Fin 1`, `kr = 0`): the coefficient `1`, the value `0`. -/
abbrev nvC1 : Fin 1 → (Fin 0 → Bool) → Fin 1 → GF := fun _ _ _ => 1
/-- The fixture's value. -/
abbrev nvV1 : Fin 1 → GF := fun _ => 0
/-- The fixture's table: `1` everywhere. -/
abbrev nvT1 : (Fin 0 → Bool) → Fin 1 → GF := fun _ _ => 1
/-- The fixture's code: the identity. -/
abbrev nvEncX : (Fin 1 → GF) →ₗ[GF] (Fin 1 → GF) := LinearMap.id

/-- **Failure fixture of the padding transfer** (a member of its conclusion): one claim `⟨1, T⟩ = 0` is false of the
all-one table (its dot product is `1`), so the statement padded to `wT = 2` is false (`not_pad_of_not` with its
premise `n ≤ wT` met). -/
theorem nv_pad_false : ¬ ZK60.B6b.FirstSrcGood nvEncX 0 (padC nvC1 2) (padV nvV1 2) nvT1 := by
  refine not_pad_of_not nvEncX 0 nvC1 nvV1 nvT1 2 (by norm_num) ?_
  intro hg
  have h1 := hg.2 0
  have hd : decodeRows nvEncX 0 nvT1 = nvT1 := by
    funext b t
    have hc : Code.Close (LinearMap.range nvEncX) 0 nvT1 :=
      ⟨Finset.univ, by simp, fun b => Code.mem_agreeOn.mpr ⟨nvT1 b, ⟨nvT1 b, rfl⟩, fun _ _ => rfl⟩⟩
    obtain ⟨hV, S, hS, hag⟩ := closeTable_spec hc
    have hS' : S = Finset.univ := Finset.eq_univ_of_card S (by have := Finset.card_le_univ S; omega)
    unfold decodeRows
    have := hag t (by rw [hS']; exact Finset.mem_univ t) b
    obtain ⟨y, hy⟩ := hV b
    rw [← hy, decodeWord_enc nvEncX (fun _ _ h => h)]
    rw [← hy] at this
    simpa using this.symm
  rw [hd] at h1
  simp [ZK60.B6b.firstDot] at h1

/-- The component's non-vacuity (gate convention): `haR_xOfJ`/`hhR_xOfJ`'s conclusion holds for every header at
`s = 1` (the premise form `first_fs_adapt3` asks), the reader returns `none` roots on the empty header, and the
padding transfer's conclusion has a member (`nv_pad_false`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ hdr a, aRJ (xOfJ none [7] [8] 1 (fun _ => {}) hdr) = some a →
    ∃ d, (TItem.absorb (ZK60.B6b.TowerExec.keyBytes none ++ [7]) a.toList, d) ∈ hdr.take 1
  honestAccepts _ := aRJ (xOfJ none [7] [8] 1 (fun _ => {}) []) = none
    ∧ ¬ ZK60.B6b.FirstSrcGood nvEncX 0 (padC nvC1 2) (padV nvV1 2) nvT1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), haR_xOfJ none [7] [8] 1 (fun _ => {}), ⟨rfl, nv_pad_false⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.XOf
