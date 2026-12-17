/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer E (part 2): **S's role
data and the first rung's per-role tie at S's actual tables** (`FourCut.D4RX.jcRJX`'s twin at the checked salted
extraction).

The block instances `SBVd.b4SS` / `SBLs.b4SSw` take the role data `RD : JcRD` as a parameter; their claim semantics
is `withIO4 U ev k (jcCsAHR U RD) (xc4J xJ)` (`SBInst.b4S_hcs`, `rfl`). v1's role data `D4RX.jcRJX` reads A's and H's
tables through v1's two-query leaf (`VxAJ`, `VxHJ`). At S the tables are read through the checked salted extraction:

* **`jcRJS`**: `jcRJX` with `VA := BatRX.VxAJG (cxSR tags L h64) 36 dA pos kr rows` and
  `VH := BatRX.VxHJG (cxSR tags L h64) 36 nH dA dH pos kr rows` (everything else unchanged: A rows below `36`, J's padded
  code `jcEncGJ`, rows `2502`/`2604`, the extended layouts);
* `jcRJS_hρA`, `jcRJS_hVA` (A's table reads the A cut and root alone, `rfl`), `jcRJS_pad`, `jcRJS_coef` (the twin's
  coefficient tables ARE `D4RX.jcCoefX`, `rfl`);
* **`jcRJS_tie`**: the per-role tie `CsTieR` at S's tables, at every fourth cut and root bytes, from `hcs` (`rfl` at
  `b4S`);
* **`jcRJS_atG_src`**: `BatRD.evFirstG_atG_srcX` at S's extractor with the code premise `ExtCode` DISCHARGED at J's
  padded code (`D4RX.jcEncJ_ext`): the endpoint's first-rung event at `LC` gives the generic acceptance, the W2 event
  and a FALSE source statement of the run's table READ THROUGH THE SALTED EXTRACTION.

Named premises (adversary-free, none carries a conclusion): `hcs` (the instance's claim semantics, `rfl` at S's
instance) and `he` (`2e < 2^21 − (2^20 + 274)`, the public radius; `D4RX.jcEncJ_ext_radius` at `e = 524150`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `D4RX`'s (`ExtCode` holds at J's padded code at the installed radius;
failure fixture: the radius `524151` fails `he`), with this module's S-level fixture: S's A table at the empty cut is
zero on every A row past A's lanes' padding (`jcRJS_nil`, through `BatRX.wXG_nil_ge`'s extractor fact), so S's role
data reads the log.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRD
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRS

open ZK60.Sound Code
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (Role FirstBlock)
open ZK60.Lib.SegmentRun.JTower (idxCnt CsTieR isAJ ExtCode)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcCsAHR jcCsTieR_at jcLayA_isA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX (jcEncGJ jcEncKJ jcEncJ_ext jcHle jcCoefX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (layX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxJG VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRD (evFirstG_atG_srcX)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. S's role data -/

section SInst

/-- **S's role data on the first rung's padded coordinates**: `D4RX.jcRJX` with A's and H's tables read through the
checked salted extraction (`BatRX.cxSR`). -/
noncomputable def jcRJS (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ)
    (kr rows e Q : ℕ) : JcRD L kr (Fin (2 ^ 20 + 275)) (Fin (2 ^ 21)) where
  isA := isAJ kr 36
  encG := jcEncGJ
  e := e
  VA := VxAJG (cxSR tags L h64) 36 dA pos kr rows
  VH := VxHJG (cxSR tags L h64) 36 nH dA dH pos kr rows
  rA := 2502
  rH := 2604
  Q := Q
  ρA := layX jcHle (jcLayA kr Q)
  ρH := layX jcHle (jcLayH kr Q)

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (kr rows e Q : ℕ)

/-- **`hρA` at S** (`kr ≥ 7`): every cell of `layX jcHle (jcLayA kr Q)` is an A row. -/
theorem jcRJS_hρA (hkr : 7 ≤ kr) :
    ∀ i s, (jcRJS tags L h64 dA dH nH pos kr rows e Q).isA ((jcRJS tags L h64 dA dH nH pos kr rows e Q).ρA i s).1
      = true :=
  fun i s => jcLayA_isA kr Q hkr (le_refl 2502) i s

/-- **`hVA` at S**: S's A table reads the A cut and root alone, by definition. -/
theorem jcRJS_hVA :
    ∀ cu rt, (jcRJS tags L h64 dA dH nH pos kr rows e Q).VA cu rt
      = (jcRJS tags L h64 dA dH nH pos kr rows e Q).VA (cu.1, [], []) (rt.1, none, none) :=
  fun _ _ => rfl

/-- No layout cell of S's role data reads a pad coordinate. -/
theorem jcRJS_pad :
    (∀ i s, (((jcRJS tags L h64 dA dH nH pos kr rows e Q).ρA i s).2 : ℕ) < 2 ^ 20)
      ∧ ∀ i s, (((jcRJS tags L h64 dA dH nH pos kr rows e Q).ρH i s).2 : ℕ) < 2 ^ 20 :=
  ⟨fun i s => (jcLayA kr Q i s).2.isLt, fun i s => (jcLayH kr Q i s).2.isLt⟩

/-- **S's coefficient tables are `D4RX.jcCoefX`** (the role data's layouts are v1's). -/
theorem jcRJS_coef {K : Type} [Field K] [Algebra GF K] (U : K) :
    jcCoefJ U (jcRJS tags L h64 dA dH nH pos kr rows e Q).rA (jcRJS tags L h64 dA dH nH pos kr rows e Q).rH 14
        (jcRJS tags L h64 dA dH nH pos kr rows e Q).Q (jcRJS tags L h64 dA dH nH pos kr rows e Q).ρA
        (jcRJS tags L h64 dA dH nH pos kr rows e Q).ρH = jcCoefX U kr Q :=
  rfl

end SInst

/-! ## 2. The tie and the first-rung event at S's tables -/

section Tie

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (tags : Role → MTag) (h64 : 64 ≤ L) (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (kr rows e Q : ℕ)

/-- **The per-role tie at S's tables, every fourth cut and root bytes** (`D4R.jcCsTieR_at` under `hcs`). -/
theorem jcRJS_tie (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (kio : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev kio (jcCsAHR U (jcRJS tags L h64 dA dH nH pos kr rows e Q)) Xc4) :
    ∀ c4 jr, CsTieR (jcCoefX U kr Q) (isAJ kr 36) jcEncGJ e (VxAJG (cxSR tags L h64) 36 dA pos kr rows)
      (VxHJG (cxSR tags L h64) 36 nH dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt) :=
  fun c4 jr => jcCsTieR_at U ev kio (jcRJS tags L h64 dA dH nH pos kr rows e Q) Xc4 bi hcs c4 jr

/-- **THE ENDPOINT'S FIRST-RUNG EVENT AT S'S TABLES** (`BatRD.evFirstG_atG_srcX` at `cxSR`, `ExtCode` discharged at J's
padded code, the tie from `hcs`): J6's event at the later chains `LC` gives the generic acceptance, the W2 event and a
FALSE source statement of the run's table read through the checked salted extraction. -/
theorem jcRJS_atG_src (LC : (HIn → Dig) → LaterCh) (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (he : 2 * e < 2 ^ 21 - (2 ^ 20 + 275 - 1)) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (kio : ℕ)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hcs : bi.csX4 = withIO4 U ev kio (jcCsAHR U (jcRJS tags L h64 dA dH nH pos kr rows e Q)) Xc4) (k : ℕ)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig)
    (h : evFirstG LC U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G) :
    ∃ bga rs acc, JAccWG LC key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc
      ∧ bi.W2Good G
      ∧ ¬ ZK60.B6b.FirstSrcGood (jcEncKJ K) e (towerC (jcCoefX U kr Q) bi.jp.P acc) (towerV U bi.jp.P acc)
        (VxJG (cxSR tags L h64) (K := K) 36 nH dA dH pos kr rows (cutsOf key domain hs hL bi.A G)
          (rootsOf (bi.A.run G).2)) :=
  evFirstG_atG_srcX LC L (cxSR tags L h64) U key domain hs hL 36 nH dA dH pos kr rows (jcCoefX U kr Q) (jcEncKJ K)
    jcEncGJ e (jcEncJ_ext K he) k bi fH (jcRJS_tie tags h64 dA dH nH pos kr rows e Q U ev kio Xc4 bi hcs) G h

end Tie

/-! ## Non-vacuity -/

section NonVac

/-- **S's role data reads the log**: on the empty cut, S's A table is zero at every A row at or past `36` words of the
column (the extracted A column is empty, so A's padded words are zeros). -/
theorem jcRJS_nil (tags : Role → MTag) (h64 : 64 ≤ 2 ^ 20) (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ)
    (kr rows e Q : ℕ) (rt : RootsO) (b : Fin kr → Bool) (j : Fin (2 ^ 21)) :
    (jcRJS tags (2 ^ 20) h64 dA dH nH pos kr rows e Q).VA ([], [], []) rt b j = 0 := by
  have ha : cxSR tags (2 ^ 20) h64 .a dA 36 [] rt.1 (pos j) = [] :=
    SWExt.cxS_nil (tags .a) (2 ^ 20) h64 dA 36 rt.1 (pos j)
  show ZK60.B6b.TowerExec.colRow (K := GF) rows
    (BatRX.wAHG 36 (cxSR tags (2 ^ 20) h64 .a dA 36 [] rt.1 (pos j)) []) (ZK60.B6b.TowerExec.rowIdx kr b) = 0
  rw [ha]
  simp only [ZK60.B6b.TowerExec.colRow, BatRX.wAHG, List.nil_append, List.append_nil, List.take_replicate,
    Nat.min_self]
  split_ifs
  · have hz : ∀ (n r : ℕ), (List.replicate n Fp.zero).getD r Fp.zero = Fp.zero := by
      intro n r
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [hz]
    exact ZK60.Lib.SegmentRun.JTower.ptK_zero_GF
  · rfl

/-- The component's non-vacuity (gate convention): `D4RX`'s (`ExtCode` HOLDS at J's padded code at the installed
radius `524150`; failure fixture: `524151` fails `he`), and S's A table is zero on the empty cut (`jcRJS_nil`: the
role data reads the log through the salted extraction). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.premises x
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuitySpec.honestAccepts x
    ∧ ∀ (tags : Role → MTag) (h64 : 64 ≤ 2 ^ 20) (rt : RootsO) (b : Fin 7 → Bool) (j : Fin (2 ^ 21)),
      (jcRJS tags (2 ^ 20) h64 21 21 2604 (fun j => (j : ℕ)) 7 5106 524150 0).VA ([], [], []) rt b j = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RX.nonVacuity
  exact ⟨x, h1, h2, fun tags h64 rt b j => jcRJS_nil tags h64 21 21 2604 _ 7 5106 524150 0 rt b j⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRS
