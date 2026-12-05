/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 6: **the four-cut block
bounds `hSc`, `hRel`, `hLk`, `hIO` with J's block verifier at the oracle-indexed first rung** (the four-cut files
`FourCut/Base.lean`, `FourCut/Def.lean`, `FourCut/ScN.lean` untouched).

Each four-cut bound (`jsc_bound4N`, `jrel_bound4`, `jlk_bound4`, `jio_bound4`) is `measure_mono` (or the closure
`rel_of_definesJ_pos`/`lk_of_logupJ_pos`) into a Fiat–Shamir event that reads J's block parameters only through `P`,
`srcA`, `srcH` and the header length, plus a POINTWISE cover. The first rung is not among them, so at the
oracle-indexed parameters (`jcJpH J fH G`, `Run.lean`) the same Fiat–Shamir event and the same bound serve; only the
cover is taken at the oracle at hand. So:

* `jcAt4H bi fH G`: the four-cut instance with its first rung `fH (liftH G)`; `jcAt4H_atG`, `jcAt4H_base` (`rfl`: the
  instance at the fourth cut and the base commute with it, `(jcAt4H bi fH G).base = Run.jcAtH bi.base fH G`), and
  `jcAt4H_const` (the old model is the constant family).
* **`jsc_bound4NH`**, **`jrel_bound4H`**, **`jlk_bound4H`**, **`jio_bound4H`**, **`jio_bound_run4H`**: the events at
  `(jcAt4H bi fH G).atG … G`, the SAME bounds as the originals. Premises as the originals', except that the decoder
  fact `hdec` and the per-outcome facts on `AccTJ4` (`hvR`, `hgdR`, `hvH`, `hgdH`, `hbr`, `hhr`, `hvIO`) are stated
  DIAGONALLY: at oracle `G` for the parameters at the same `G` (`∀ G, … (jcAt4H bi fH G) G … → …`). The original at
  `jcAt4H bi fH G₀` for every `G₀` gives these (take `G₀ := G`); the proofs use nothing else.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `BlkRep.ncJP` the parameters at two oracles share `P`, `srcA`,
`srcH` (all the bounds' Fiat–Shamir events read) while the first rung moves (`Run.jcJpH_moves`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.ScN
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.ScN
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open scoped ENNReal

/-! ## 1. The four-cut instance at the oracle-indexed first rung -/

section AtH

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **Four-cut instance `bi` with its first rung at the oracle**: `jp := jcJpH bi.jp fH G`, all else unchanged. -/
def jcAt4H (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    BlkInst4 K L SrcC FP S Lay :=
  { bi with jp := jcJpH bi.jp fH G }

theorem jcAt4H_A (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcAt4H bi fH G).A = bi.A := rfl

/-- The instance at the fourth cut read off `G'` commutes with the oracle-indexed first rung. -/
theorem jcAt4H_atG (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (bi : BlkInst4 K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G G' : QB L → Dig) :
    (jcAt4H bi fH G).atG key domain hs hL G' = jcAtH (bi.atG key domain hs hL G') fH G := rfl

/-- The base instance commutes with the oracle-indexed first rung. -/
theorem jcAt4H_base (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcAt4H bi fH G).base = jcAtH bi.base fH G := rfl

/-- **The old model is the constant family**: a first rung that ignores the oracle and equals `bi.jp.first` gives `bi`
back. -/
theorem jcAt4H_const (bi : BlkInst4 K L SrcC FP S Lay) (f : SrcC → FirstBlock FP) (hf : bi.jp.first = f)
    (G : QB L → Dig) : jcAt4H bi (fun _ => f) G = bi := by
  subst hf
  rfl

end AtH

/-! ## 2. `hSc` at the oracle-indexed first rung -/

section Sc

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hSc` at the four-cut instance and the oracle-indexed first rung** (`jsc_bound4N`'s bound): `evSc` at
`(jcAt4H bi fH G).atG … G`; `hdec` diagonal. -/
theorem jsc_bound4NH (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hjpos : bi.jpos < bi.hdrLen)
    (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hpolyC : ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), bi.jp.P.define j hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt))
    (hdeg : ∀ cu c4 jr rt j sn, IndDegLE (slotShape bi.jp.P j).2.2 (bi.F4 cu c4 jr rt j sn))
    (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) :
    prH (fun G : QB L → Dig => evSc U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G)
      ≤ (((q * dmax + blockND bi.jp.P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1) Dig
        + collBound (q + blockLen bi.jp.P.draws bi.jp.P.geom.slots (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (jblock_terminal_knowledge_pos4N U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen
      bi.jpos hjpos bi.F4 bi.csX4 bi.msX hpolyC hEval dmax hdp hgeom hgt q bi.A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hncl⟩ := hG
  obtain ⟨hacc, hbga, t4, t5, bytes, t', hWl, -, -, -, -⟩ := hw
  obtain ⟨hcan, hsh⟩ := hdec G hacc
  obtain ⟨hl, hfit, -⟩ := hacc
  push Not at hncl
  obtain ⟨j, r, hr, hne⟩ := hncl
  subst hbga
  exact ⟨_, rs, acc, ⟨hl, hfit, hcan, hsh, t4, blockSlotsJ_of (liftH G) (jcJpH bi.jp fH G) (bi.A.run G).2 _ rs acc
    t4 hWl⟩, ho.1, ho.mfs, j, r, hr, hdeg _ _ _ _ _ _, hne⟩

end Sc

/-! ## 3. `hRel` and `hLk` at the oracle-indexed first rung -/

section RelLk

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hRel` at the four-cut instance and the oracle-indexed first rung** (`jrel_bound4`'s bound): `evRel` at
`(jcAt4H bi fH G).atG … G`; `hdec`, `hvR`, `hgdR` diagonal. -/
theorem jrel_bound4H [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (nR : ℕ) (DR : ℕ → DefSched K L bi.jp.P) (dd NDd : ℕ)
    (hksR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, j < bi.jp.P.geom.slots.length)
    (hdgR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, (DR i).dg j ≤ dd)
    (hdegR : ∀ i, i < nR → ∀ j ∈ (DR i).ks, ∀ cu rt h, IndDegLE ((DR i).dg j) ((DR i).Φ cu rt j h))
    (hΦR : ∀ i, i < nR → ∀ cu rt j h, j ∈ (DR i).ks → (∀ x, (DR i).Φ cu rt j h x = 0) → (DR i).Gd cu rt j h)
    (hNDR : ∀ i, i < nR → defND bi.jp.P (DR i).ks (DR i).dg ≤ NDd)
    (hvR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < nR →
      (∀ j, j < i → SchedGd (DR j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdR : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < nR → SchedGd (DR i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      ZK60.Layout.W16Rels S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))) :
    prH (fun G : QB L → Dig => evRel U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G)
      ≤ (nR : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig) :=
  rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen hgeom hgt nR DR dd
    NDd hksR hdgR hdegR hΦR hNDR q bi.A hA _ (fun G hG => by
      obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
      have hT : AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc := ⟨hw, ho, hcl⟩
      exact cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen nR DR _ _ G (bi.A.run G) bga rs acc _
        (slotsAccJ_of_jAccW key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hw (hdec G hw.1))
        (hvR G bga rs acc hT) (hgdR G bga rs acc hT) hng)

/-- **`hLk` at the four-cut instance and the oracle-indexed first rung** (`jlk_bound4`'s bound): `evLk` at
`(jcAt4H bi fH G).atG … G`; `hdec`, `hvH`, `hgdH`, `hbr`, `hhr` diagonal. -/
theorem jlk_bound4H [Fintype K] [DecidableEq K] {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]
    (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (fams : List (ℕ × ℕ)) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (q : ℕ) (hA : bi.A.Bounded q)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (HGd : Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop)
    (nH : ℕ) (DH : ℕ → DefSched K L bi.jp.P) (dd NDd : ℕ)
    (hksH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, j < bi.jp.P.geom.slots.length)
    (hdgH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, (DH i).dg j ≤ dd)
    (hdegH : ∀ i, i < nH → ∀ j ∈ (DH i).ks, ∀ cu rt h, IndDegLE ((DH i).dg j) ((DH i).Φ cu rt j h))
    (hΦH : ∀ i, i < nH → ∀ cu rt j h, j ∈ (DH i).ks → (∀ x, (DH i).Φ cu rt j h x = 0) → (DH i).Gd cu rt j h)
    (hNDH : ∀ i, i < nH → defND bi.jp.P (DH i).ks (DH i).dg ≤ NDd)
    (hvH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc → ∀ i, i < nH →
      (∀ j, j < i → SchedGd (DH j) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      SchedVan U bi.jp.P (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (hgdH : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      (∀ i, i < nH → SchedGd (DH i) (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (hN : Fintype.card ι + 2 * Fintype.card π < ringChar K)
    (hbr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      ¬ ZK60.Layout.W16Lookups S bi.Pb Lay bi.Bp (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2))
        fams →
      ∃ l, ∀ j, T j ≠ Alk (cutsOf key domain hs hL bi.A G).1 l)
    (hhr : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga →
      ∃ Hh, HelperRel (fun l => fold (bga.1.toK U) (bga.2.1.toK U) (Alk (cutsOf key domain hs hL bi.A G).1 l))
        (fun j => fold (bga.1.toK U) (bga.2.1.toK U) (T j)) (mlk (cutsOf key domain hs hL bi.A G).1)
          (bga.2.2.toK U) Hh) :
    prH (fun G : QB L → Dig => evLk U key domain hs hL fams k ((jcAt4H bi fH G).atG key domain hs hL G) G)
      ≤ (nH : ℝ≥0∞) * ((((q * dd + NDd) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
          + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig)
        + ((((q * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)
            + 3 * (Fintype.card ι + 2 * Fintype.card π + 2 * (Finset.univ.image T).card)) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
          + collBound (q + (bi.hdrLen + 16) + 1) Dig + collBound (q + (bi.hdrLen + 16) + 1 + 1) Dig) := by
  -- the helpers' event at the four-cut instance at the oracle
  let EvH : (QB L → Dig) → Prop := fun G => ∃ bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc
    ∧ ¬ HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
  refine lk_of_logupJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen Alk T mlk hN q
    bi.A hA _ EvH _
    (rel_of_definesJ_pos U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen hgeom hgt nH DH
      dd NDd hksH hdgH hdegH hΦH hNDH q bi.A hA EvH (fun G hG => ?_)) (fun G hG => ?_)
  · obtain ⟨bga, rs, acc, hT, hng⟩ := hG
    exact cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen nH DH _ _ G (bi.A.run G) bga rs acc _
      (slotsAccJ_of_jAccW key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hT.1
        (hdec G hT.1.1))
      (hvH G bga rs acc hT) (hgdH G bga rs acc hT) hng
  · obtain ⟨bga, rs, acc, hw, ho, hcl, hnl⟩ := hG
    have hT : AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc := ⟨hw, ho, hcl⟩
    by_cases hh : HGd (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga
    · exact Or.inr ⟨bga, rs, acc, slotsAccJ_of_jAccW key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs
        acc hw (hdec G hw.1), hbr G bga rs acc hT hnl, hhr G bga rs acc hT hh⟩
    · exact Or.inl ⟨bga, rs, acc, hT, hh⟩

end RelLk

/-! ## 4. `hIO` at the oracle-indexed first rung -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The IO slots' event at the four-cut instance and the oracle-indexed first rung** (`jio_bound4`'s bound):
`evIO` at `(jcAt4H bi fH G).atG … G`; `hdec`, `hvIO` diagonal. -/
theorem jio_bound4H [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hjpos : bi.jpos < bi.hdrLen)
    (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool))
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) :
    prH (fun G : QB L → Dig => evIO U key domain hs hL π ix k ((jcAt4H bi fH G).atG key domain hs hL G)
        (Xc4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
          (rootsOf (bi.A.run G).2)) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  have hks : ∀ j ∈ [21, 22], j < bi.jp.P.geom.slots.length := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  have h := jblock_defines_fs_knowledge_pos4 U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH
    bi.hdrLen bi.jpos hjpos [21, 22] hks (ioGd4 bi.jp.P n h21 h22 aIn aOut bIn4 bOut4)
    (ioPhi4 bi.jp.P n h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1) 1 (fun _ _ => le_rfl)
    (fun j _ cu c4 jr rt hh => ioDefSchedJ_indDeg bi.jp.P n h21 h22 aIn aOut _ _ cu rt j hh)
    (fun cu c4 jr rt j hh hj h0 => ioDefSchedJ_hΦ bi.jp.P n h21 h22 aIn aOut _ _ cu rt j hh hj h0) hgeom hgt q bi.A hA0
  rw [Nat.mul_one] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
  have hT : AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc := ⟨hw, ho, hcl⟩
  obtain ⟨i, -, hw'⟩ := cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen 1
    (fun _ => ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
      (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
      (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
    _ _ G (bi.A.run G) bga rs acc _
    (slotsAccJ_of_jAccW key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc hw (hdec G hw.1))
    (fun _ _ _ => hvIO G bga rs acc hT) (fun hall => by
      have hg := hall 0 Nat.one_pos
      have g21 := (hg 21 (by simp [ioDefSchedJ])).1 rfl
      have g22 := (hg 22 (by simp [ioDefSchedJ])).2 rfl
      intro c
      show (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)).X c = _
        ∧ (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)).X2 c = _
      rw [(hA _ _ c).1, (hA _ _ c).2, g21, g22]
      beta_reduce
      rw [(hB _ _ _ _ c).1, (hB _ _ _ _ c).2]
      exact ⟨rfl, rfl⟩) hng
  exact hw'

/-- **The run theorems' `hIO` at the four-cut instance and the oracle-indexed first rung** (`jio_bound_run4`'s
bound): on any event `RA` on which the matrix read at block `k`'s four cuts is the run's `X`, `RA ∧ evIO` at
`(jcAt4H bi fH G).atG … G` is at most `jio_bound4`'s term. -/
theorem jio_bound_run4H [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (hjpos : bi.jpos < bi.hdrLen)
    (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool))
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k (jcAt4H bi fH G) G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (RA : (QB L → Dig) → Prop) (X : (QB L → Dig) → ℕ → K)
    (hXs4 : ∀ G, RA G → Xc4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G)
      (jr4 bi.jpos bi.A G) (rootsOf (bi.A.run G).2) = X G) :
    prH (fun G : QB L → Dig => RA G
        ∧ evIO U key domain hs hL π ix k ((jcAt4H bi fH G).atG key domain hs hL G) (X G) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (jprH_mono fun G h => ?_) (jio_bound4H U hU hK2 key domain hs hL hL64 hL81 k bi fH hjpos q hA0
    hgeom hgt h22s hdec n h21 h22 aIn aOut bIn4 bOut4 π ix pos Xc4 hA hB hvIO)
  rw [hXs4 G h.1]
  exact h.2

end IO

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- The component's non-vacuity (gate convention): at `ncJP` the constant family gives the parameters back; at two
oracles the oracle-indexed parameters keep `P`, `srcA`, `srcH` (everything the four bounds' Fiat–Shamir events read)
while the first rung's W2 root reader differs. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jcJpH (L := 256) ncJP (fun _ => ncJP.first) ncG0 = ncJP
  honestAccepts _ := (jcJpH ncJP ncFH ncG0).P = (jcJpH ncJP ncFH ncG1).P
    ∧ (jcJpH ncJP ncFH ncG0).srcA = (jcJpH ncJP ncFH ncG1).srcA
    ∧ (jcJpH ncJP ncFH ncG0).srcH = (jcJpH ncJP ncFH ncG1).srcH
    ∧ ((jcJpH ncJP ncFH ncG0).first ()).w2Root () ≠ ((jcJpH ncJP ncFH ncG1).first ()).w2Root ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcJpH_const _ _, rfl, rfl, rfl, jcJpH_moves⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4
