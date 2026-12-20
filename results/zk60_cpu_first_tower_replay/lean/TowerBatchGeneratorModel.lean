import TowerBatchSections
import TowerWeightModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000

namespace TowerBatch

open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (Shp evalPt generatorWeights powSeq vadd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (accW powSeq_length vadd_length)

private def padFactor (width : Nat) (z : Fp) : Fp :=
  (z.pow (UInt64.ofNat width)).sub Fp.one

private def sourcePadPair (log width : Nat) (p : Draw) : Fp × Fp2 :=
  let z := evalPt log p.1
  (z, p.2.1.mulBase (padFactor width z))

private def maskWordPair (log : Nat) (p : Draw) : Fp × Fp2 :=
  (evalPt log p.1, p.2.2)

private def maskPadPair (log width : Nat) (p : Draw) : Fp × Fp2 :=
  let z := evalPt log p.1
  (z, p.2.2.mulBase (padFactor width z))

private theorem accumulates_sections (samples : List Draw) (log width pad maskWords : Nat)
    (start : ModelSections) (sourceLen : start.sourcePad.length = pad)
    (maskLen : start.maskWords.length = maskWords) (padLen : start.maskPad.length = pad) :
    let final := samples.foldl (addSectionSample log width) start
    final =
      ⟨accW pad (sourcePadPair log width) samples start.sourcePad,
       accW maskWords (maskWordPair log) samples start.maskWords,
       accW pad (maskPadPair log width) samples start.maskPad⟩ := by
  induction samples generalizing start with
  | nil =>
    cases start
    rfl
  | cons p rest ih =>
    let next := addSectionSample log width start p
    have sLen : next.sourcePad.length = pad := by
      simp only [next, addSectionSample, sourceLen, vadd_length, powSeq_length, Nat.min_self]
    have mLen : next.maskWords.length = maskWords := by
      simp only [next, addSectionSample, maskLen, vadd_length, powSeq_length, Nat.min_self]
    have pLen : next.maskPad.length = pad := by
      simp only [next, addSectionSample, padLen, vadd_length, powSeq_length, Nat.min_self]
    change rest.foldl (addSectionSample log width) next = _
    rw [ih next sLen mLen pLen]
    simp only [accW, List.foldl_cons, next, addSectionSample, sourceLen, maskLen, padLen,
      sourcePadPair, maskWordPair, maskPadPair, padFactor]

/-- The ordered sections and the separately verified forward message assemble the model's outgoing generator weights. -/
theorem generator_weights_split (s next : Shp) (nttLog maskWords : Nat) (samples : List Draw)
    (supports : s.codeLog ≤ nttLog)
    (fits : s.width + s.pads + maskWords + s.pads ≤ next.rows * next.width)
    (domain : samples.all (fun p => decide (p.1 < s.domain)) = true) :
    let sections := samples.foldl (addSectionSample s.codeLog s.width) (zeroSections s.pads maskWords)
    generatorWeights nttLog s maskWords next samples =
      some (TowerWeights.modelMessage s samples ++ sections.sourcePad ++ sections.maskWords ++ sections.maskPad ++
        List.replicate (next.rows * next.width - (s.width + s.pads + maskWords + s.pads)) Fp2.zero) := by
  have split := accumulates_sections samples s.codeLog s.width s.pads maskWords
    (zeroSections s.pads maskWords) List.length_replicate List.length_replicate List.length_replicate
  dsimp only
  rw [split]
  simp only [generatorWeights, supports, fits, domain, decide_true, Bool.true_and, ↓reduceIte,
    TowerWeights.modelMessage, zeroSections, accW, sourcePadPair, maskWordPair, maskPadPair, padFactor]

#print axioms generator_weights_split

end TowerBatch
