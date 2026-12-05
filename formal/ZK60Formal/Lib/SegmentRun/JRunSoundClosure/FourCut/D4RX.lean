/-
D102 step 7, lane J7 closure: **J's role data on the first rung's PADDED message coordinates** (`D4R.jcRJ`'s twin at
`μ := Fin (2^20 + 275)`), and the tower's per-role tie `hFirst_of_srcJ` at J's REAL first-rung code.

`D4R.jcRJ` fixed the source code's coordinates at `Fin (2^20)`, while J's first-rung code (`B6bTowerGeom.firstRungV2`:
rows of `2^20` words, `275` pads, code `2^21`) encodes the words AND the pads; the tower's `FirstJ.jfJ` reads the
message on `Fin (width + pads)`. This file puts both codes of `JTower.hFirst_of_srcJ` on that coordinate type:
* `jcPtJ` (J's evaluation points in `GF`, `(evalPt 21 j).toGF`), `twoAdicRoot21_toGF`, `jcPtJ_eq` (`7·ω^j`, `ω` the
  primitive `2^21`-th root `rootGF 21`), **`jcPtJ_inj`** (the `2^21` points are distinct);
* `extCode_encLin` (`ExtCode` for a coefficient-row code at distinct base points: scalar extension, injectivity, RS
  distance), `jcEncGJ` (J's padded `GF` code: `encLin` at `jcPtJ`, coefficient rows, words then `275` pads), `jcEncKJ`
  (the same code over `K` at the embedded points), `jcPtsK_eq`, **`jcEncKJ_ptsK`** (the tower's encoder `encLin (ptsK
  21) (coefForm _)` IS `jcEncKJ`; `FirstJ.jfJ`'s field `enc` is `encLin (ptsK s.codeLog) (coefForm hn)`, at J's
  first-rung shape `codeLog = 21`),
  **`jcEncJ_ext`** (`ExtCode` for every radius `e` with `2e < 2^21 − (2^20 + 274)`), **`jcEncJ_ext_radius`** (at the
  installed radius `firstRungV2.radius = 524150`);
* **`jcRJX`** (J's role data: `isAJ kr 36`, `VxAJ`/`VxHJ`, rows `2502`/`2604`, `ρA := FirstJ.layX jcHle (jcLayA kr Q)`,
  `ρH := FirstJ.layX jcHle (jcLayH kr Q)`, `encG := jcEncGJ`), `jcRJX_hρA`, `jcRJX_hVA` (D4R's `hρA`, `hVA` at the
  twin), `jcRJX_pad` (no layout cell reads a pad coordinate), `jcCoefX` (the twin's coefficient tables, the ones
  `FirstJ.jfJ_tabJ` / `jfJL_hW` take), `jcRJX_coef` (they ARE `D4R`'s tables extended by zero, `FirstJ.jcCoefJ_layX`);
* **`jcRJX_tie`** (`CsTieR` at every fourth cut and root bytes, from `D4R.jcCsTieR_at` under `hcs`),
  **`jcRJX_hFirst`** (`hFirst_of_srcJ` at `bi.at c4 jr` with the code premise `ExtCode` DISCHARGED at J's code),
  **`jcRJX_atG_src`** (`evFirst_atG_src` likewise).

Added premises (named, adversary-free, none carries a conclusion): `hcs` (the instance's claim semantics is `withIO4`
of `jcCsAHR` at the twin; D4R's premise, unchanged) and `he` (`2e < 2^21 − (2^20 + 274)`, a fact about the public
radius, proved at `e = 524150`). The source bound `hsrc` is the tower's input, unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ExtCode` holds at J's padded code over `GF` at the installed radius
`524150`; failure fixture: the radius `524151` does NOT meet `he` (`2·524151 = 2^21 − (2^20 + 274)`), so `he` is a real
condition; at `kr = 7`, `Q = 0` every `ρA` cell of the twin is an A row read on a word coordinate (`< 2^20`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.InclJ
import ZK60Formal.BindingUCode
import ZK60Formal.OpenKnowChain
import ZK60Formal.B6bTowerGeom
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX

open ZK60.Sound Code
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (Role ptsK ptK evalPt twoAdicRoot cosetGen FirstBlock)
open ZK60.Lib.SegmentRun.JTower (idxCnt SxJ CsTieR isAJ VxAJ VxHJ VxJ ExtCode hFirst_of_srcJ evFirst_atG_src evFirstSrc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcCsAHR jcCsTieR_at jcLayA_isA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX cExt jcCoefJ_layX)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. J's first-rung evaluation points are distinct -/

section Pts

/-- **J's first-rung evaluation points in `GF`** (`evalPt 21 j`, the code's `7·ω^j`). -/
def jcPtJ (j : Fin (2 ^ 21)) : GF := (evalPt 21 j).toGF

/-- The two-adic root of order `2^21` reads as `rootGF 21` (`7^((p − 1)/2^21)`). -/
theorem twoAdicRoot21_toGF : (twoAdicRoot 21).toGF = rootGF 21 := by
  have h1 : ((P64 - 1) >>> 32).toNat = 4294967295 := by decide
  have h2 : (UInt64.ofNat (2 ^ (32 - 21))).toNat = 2048 := by decide
  have h3 : (gP - 1) / 2 ^ 21 = 4294967295 * 2048 := by
    rw [gP_div_two_pow (by norm_num : 21 ≤ 32)]
    norm_num
  rw [twoAdicRoot, Fp.toGF_pow, Fp.toGF_pow, h1, h2, rootGF, h3, pow_mul]
  rw [show (⟨7⟩ : Fp) = seven from rfl, seven_toGF]

/-- J's evaluation point `j` is `7·ω^j` in `GF`. -/
theorem jcPtJ_eq (j : Fin (2 ^ 21)) : jcPtJ j = 7 * rootGF 21 ^ (j : ℕ) := by
  have hj : (j : ℕ) < 2 ^ 64 := lt_trans j.isLt (by norm_num)
  rw [jcPtJ, evalPt, Fp.toGF_mul, Fp.toGF_pow, twoAdicRoot21_toGF, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj,
    show cosetGen = seven from rfl, seven_toGF]

/-- **J's `2^21` evaluation points are distinct.** -/
theorem jcPtJ_inj : Function.Injective jcPtJ := by
  have h : jcPtJ = cosetPts (N := 2 ^ 21) (7 : GF) (rootGF 21) := funext jcPtJ_eq
  rw [h]
  exact cosetPts_injective seven_ne_zero_GF (rootGF_isPrimitiveRoot (by norm_num))

end Pts

/-! ## 2. J's padded first-rung code, over `GF` and over `K` -/

section CodeGen

variable {K : Type} [Field K] [Algebra GF K]

/-- **`ExtCode` for a coefficient-row code at distinct base points**: the `K`-code at the embedded points extends the
`GF`-code, is injective (`n + Q ≤ N`) and has the RS distance `N − (n + Q − 1)`. -/
theorem extCode_encLin {n Q N e : ℕ} (pts : Fin N → GF) (hpts : Function.Injective pts) (hn : 0 < n)
    (hNQ : n + Q ≤ N) (he : 2 * e < N - (n + Q - 1)) :
    ExtCode (encLin (Q := Q) (fun j => algebraMap GF K (pts j)) (coefForm (F := K) hn))
      (encLin (Q := Q) pts (coefForm (F := GF) hn)) e := by
  have hK : Function.Injective (fun j => algebraMap GF K (pts j)) :=
    fun _ _ h => hpts ((algebraMap GF K).injective h)
  exact ⟨fun x => funext fun j => encLin_map_base pts (coefForm hn) (coefForm hn) (coefForm_ext hn) x j,
    encLin_injective hK _ hn hNQ, _, encLin_minDist _ hK _ hn, he⟩

end CodeGen

section Code

/-- `2^20 ≤ 2^20 + 275`: the words embed in the padded message. -/
theorem jcHle : 2 ^ 20 ≤ 2 ^ 20 + 275 := Nat.le_add_right _ _

/-- **J's padded first-rung code over `GF`**: the coefficient rows of `2^20` words plus `275` pads, evaluated at J's
`2^21` points. -/
noncomputable def jcEncGJ : (Fin (2 ^ 20 + 275) → GF) →ₗ[GF] (Fin (2 ^ 21) → GF) :=
  encLin (Q := 275) jcPtJ (coefForm (F := GF) (Nat.two_pow_pos 20))

variable (K : Type) [Field K] [Algebra GF K]

/-- **The same code over `K`**, at the embedded points (`jcEncKJ_ptsK`: the encoder `encLin (ptsK 21) (coefForm _)`
of `FirstJ.jfJ` at J's first-rung shape). -/
noncomputable def jcEncKJ : (Fin (2 ^ 20 + 275) → K) →ₗ[K] (Fin (2 ^ 21) → K) :=
  encLin (Q := 275) (fun j => algebraMap GF K (jcPtJ j)) (coefForm (F := K) (Nat.two_pow_pos 20))

/-- J's points in `K` are the embedded `GF` points. -/
theorem jcPtsK_eq : ptsK (K := K) 21 = fun j => algebraMap GF K (jcPtJ j) := rfl

/-- **The tower's encoder at `ptsK 21` is `jcEncKJ`.** -/
theorem jcEncKJ_ptsK :
    encLin (Q := 275) (ptsK (K := K) 21) (coefForm (F := K) (Nat.two_pow_pos 20)) = jcEncKJ K := by
  rw [jcPtsK_eq K]
  rfl

/-- **`ExtCode` at J's padded first-rung code**, every radius `e` with `2e < 2^21 − (2^20 + 274)`. -/
theorem jcEncJ_ext {e : ℕ} (he : 2 * e < 2 ^ 21 - (2 ^ 20 + 275 - 1)) : ExtCode (jcEncKJ K) jcEncGJ e :=
  extCode_encLin jcPtJ jcPtJ_inj (Nat.two_pow_pos 20) (by norm_num) he

/-- **`ExtCode` at J's installed first-rung radius** `firstRungV2.radius = 524150`. -/
theorem jcEncJ_ext_radius : ExtCode (jcEncKJ K) jcEncGJ ZK60.B6b.firstRungV2.radius := by
  have hr : ZK60.B6b.firstRungV2.radius = 524150 := by decide
  rw [hr]
  exact jcEncJ_ext K (by norm_num)

end Code

/-! ## 3. J's role data on the padded coordinates -/

section JInst

/-- **J's role data on the first rung's padded message coordinates**: A rows below `36`, the tower's tables
`VxAJ`/`VxHJ` on the code's `2^21` positions, A's `2502` and H's `2604` legacy rows placed by `jcLayA`/`jcLayH` read
through `FirstJ.layX` (the word coordinates of `Fin (2^20 + 275)`), J's padded `GF` code. -/
noncomputable def jcRJX (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (dA dH : ℕ) (pos : Fin (2 ^ 21) → ℕ)
    (kr rows e Q : ℕ) : JcRD L kr (Fin (2 ^ 20 + 275)) (Fin (2 ^ 21)) where
  isA := isAJ kr 36
  encG := jcEncGJ
  e := e
  VA := VxAJ tags L h64 36 dA dH pos kr rows
  VH := VxHJ tags L h64 36 dA dH pos kr rows
  rA := 2502
  rH := 2604
  Q := Q
  ρA := layX jcHle (jcLayA kr Q)
  ρH := layX jcHle (jcLayH kr Q)

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (dA dH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (kr rows e Q : ℕ)

/-- **`hρA` at the twin** (`kr ≥ 7`): every cell of `layX jcHle (jcLayA kr Q)` is an A row. -/
theorem jcRJX_hρA (hkr : 7 ≤ kr) :
    ∀ i s, (jcRJX tags L h64 dA dH pos kr rows e Q).isA ((jcRJX tags L h64 dA dH pos kr rows e Q).ρA i s).1 = true :=
  fun i s => jcLayA_isA kr Q hkr (le_refl 2502) i s

/-- **`hVA` at the twin**: `VxAJ` reads the A cut and root alone, by definition. -/
theorem jcRJX_hVA :
    ∀ cu rt, (jcRJX tags L h64 dA dH pos kr rows e Q).VA cu rt
      = (jcRJX tags L h64 dA dH pos kr rows e Q).VA (cu.1, [], []) (rt.1, none, none) :=
  fun _ _ => rfl

/-- No layout cell of the twin reads a pad coordinate: A's and H's cells are word coordinates (`< 2^20`). -/
theorem jcRJX_pad :
    (∀ i s, (((jcRJX tags L h64 dA dH pos kr rows e Q).ρA i s).2 : ℕ) < 2 ^ 20)
      ∧ ∀ i s, (((jcRJX tags L h64 dA dH pos kr rows e Q).ρH i s).2 : ℕ) < 2 ^ 20 :=
  ⟨fun i s => (jcLayA kr Q i s).2.isLt, fun i s => (jcLayH kr Q i s).2.isLt⟩

variable {K : Type} [Field K] [Algebra GF K]

/-- **The twin's coefficient tables** (the closure lane's `jcCoefJ` through the extended layouts; the tables
`FirstJ.jfJ_tabJ` and `jfJL_hW` take). -/
noncomputable abbrev jcCoefX (U : K) (kr Q : ℕ) : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (2 ^ 20 + 275) → K :=
  jcCoefJ U 2502 2604 14 Q (layX jcHle (jcLayA kr Q)) (layX jcHle (jcLayH kr Q))

/-- **The twin's coefficient tables are `jcCoefX`, and they are `D4R`'s tables extended by zero** on the pads. -/
theorem jcRJX_coef (U : K) :
    jcCoefJ U (jcRJX tags L h64 dA dH pos kr rows e Q).rA (jcRJX tags L h64 dA dH pos kr rows e Q).rH 14
        (jcRJX tags L h64 dA dH pos kr rows e Q).Q (jcRJX tags L h64 dA dH pos kr rows e Q).ρA
        (jcRJX tags L h64 dA dH pos kr rows e Q).ρH = jcCoefX U kr Q
      ∧ ∀ cm z, jcCoefX U kr Q cm z = cExt (jcCoefJ U 2502 2604 14 Q (jcLayA kr Q) (jcLayH kr Q) cm z) :=
  ⟨rfl, fun cm z => jcCoefJ_layX U 2502 2604 14 Q jcHle (jcLayA kr Q) (jcLayH kr Q) cm z⟩

end JInst

/-! ## 4. The tie at J's real first-rung code -/

section Tie

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (tags : Role → MTag) (h64 : 64 ≤ L) (dA dH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (kr rows e Q : ℕ)

/-- **The tower's per-role tie at the twin, every fourth cut and root bytes** (`D4R.jcCsTieR_at` under `hcs`), on
J's padded code. -/
theorem jcRJX_tie (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (kio : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev kio (jcCsAHR U (jcRJX tags L h64 dA dH pos kr rows e Q)) Xc4) :
    ∀ c4 jr, CsTieR (jcCoefX U kr Q) (isAJ kr 36) jcEncGJ e (VxAJ tags L h64 36 dA dH pos kr rows)
      (VxHJ tags L h64 36 dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt) :=
  fun c4 jr => jcCsTieR_at U ev kio (jcRJX tags L h64 dA dH pos kr rows e Q) Xc4 bi hcs c4 jr

/-- **`hFirst` at J's real first-rung code**: `JTower.hFirst_of_srcJ` at `bi.at c4 jr` with `encK := jcEncKJ`,
`encG := jcEncGJ`, the code premise `ExtCode` DISCHARGED (`jcEncJ_ext`), the tie from `hcs`: a bound on the source
event at the twin's tables bounds `evFirst`. -/
theorem jcRJX_hFirst (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (he : 2 * e < 2 ^ 21 - (2 ^ 20 + 275 - 1))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (kio : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev kio (jcCsAHR U (jcRJX tags L h64 dA dH pos kr rows e Q)) Xc4)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (k : ℕ) (ε : ℝ≥0∞)
    (hsrc : prH (evFirstSrc U key domain hs hL (jcCoefX U kr Q) (jcEncKJ K) e
      (VxJ tags L h64 (K := K) 36 dA dH pos kr rows) k (bi.at c4 jr)) ≤ ε) :
    prH (evFirst U key domain hs hL k (bi.at c4 jr)) ≤ ε :=
  hFirst_of_srcJ tags L h64 key domain hs hL U 36 dA dH pos kr rows (jcCoefX U kr Q) (jcEncKJ K) jcEncGJ e
    (jcEncJ_ext K he) k (bi.at c4 jr) (jcRJX_tie tags h64 dA dH pos kr rows e Q U ev kio Xc4 bi hcs c4 jr) ε hsrc

/-- **`InclJ.evFirst_atG_src` at J's real first-rung code**: the endpoint's first-rung event at the oracle-indexed
instance gives J's acceptance, the W2 event and a FALSE source statement of the run's joint table on J's padded code,
with `ExtCode` discharged and the tie from `hcs`. -/
theorem jcRJX_atG_src (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (he : 2 * e < 2 ^ 21 - (2 ^ 20 + 275 - 1))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (kio : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev kio (jcCsAHR U (jcRJX tags L h64 dA dH pos kr rows e Q)) Xc4) (k : ℕ)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig)
    (h : evFirst U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G) :
    ∃ bga rs acc, JAccW key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc
      ∧ bi.W2Good G
      ∧ ¬ ZK60.B6b.FirstSrcGood (jcEncKJ K) e (towerC (jcCoefX U kr Q) bi.jp.P acc) (towerV U bi.jp.P acc)
        (VxJ tags L h64 (K := K) 36 dA dH pos kr rows (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) :=
  evFirst_atG_src tags L h64 U key domain hs hL 36 dA dH pos kr rows (jcCoefX U kr Q) (jcEncKJ K) jcEncGJ e
    (jcEncJ_ext K he) k bi fH (jcRJX_tie tags h64 dA dH pos kr rows e Q U ev kio Xc4 bi hcs) G h

end Tie

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `ExtCode` HOLDS at J's padded first-rung code over `GF` at the
installed radius `524150`; failure fixture: the radius `524151` does not meet the premise `he`
(`2·524151 = 2^21 − (2^20 + 274)`); at `kr = 7`, `Q = 0` every `ρA` cell of the twin is an A row on a word coordinate. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (7, 0)
  honestAccepts x := ExtCode (K := GF) (jcEncKJ GF) jcEncGJ 524150
    ∧ ¬ (2 * 524151 < 2 ^ 21 - (2 ^ 20 + 275 - 1))
    ∧ ∀ (i : Fin 2502) (s : Fin (2 ^ 14 + x.2)), isAJ x.1 36 (layX jcHle (jcLayA x.1 x.2) i s).1 = true
      ∧ ((layX jcHle (jcLayA x.1 x.2) i s).2 : ℕ) < 2 ^ 20

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(7, 0), rfl, jcEncJ_ext GF (by norm_num), by norm_num,
    fun i s => ⟨jcLayA_isA 7 0 le_rfl (le_refl _) i s, (jcLayA 7 0 i s).2.isLt⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX
