/-
Dense reference sender for the B6b row folds. The installed sparse
first-fold implementation is a different execution strategy for the
same coefficient products. This sender works on the actual padded
coefficient/data/RS-pad vectors and the separately committed U words.
-/
import ZK60Formal.B6bFirstExec
import ZK60Formal.Lib.SegmentRun.JHonest.StageSlot

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverFold

open ZK60.Exec ZK60.B6b.TowerExec

abbrev Quadratic := Fp2 × Fp2 × Fp2

private def fp (i : ℕ) : Fp2 := Fp2.fromBase (Fp.new (UInt64.ofNat i))
private def qpAdd (a b : Quadratic) : Quadratic :=
  (a.1.add b.1, a.2.1.add b.2.1, a.2.2.add b.2.2)
private def qpScale (a : Quadratic) (s : Fp2) : Quadratic :=
  (s.mul a.1, s.mul a.2.1, s.mul a.2.2)

def cubeSumQuadratic (p : Quadratic) : Fp2 := (dbl p.1).add (p.2.1.add p.2.2)

/-- Coefficients of the sum of products of pairs of row interpolants.
The split is by the most significant row bit, also for the pad vector. -/
def productCoefficients (coeff data : List Fp2) : Quadratic :=
  let h := data.length / 2
  let c := List.zip (coeff.take h) (coeff.drop h)
  let d := List.zip (data.take h) (data.drop h)
  (List.zip c d).foldl (fun a p =>
    let (cl, cr) := p.1
    let (dl, dr) := p.2
    let dc := cr.sub cl
    let dd := dr.sub dl
    qpAdd a (cl.mul dl, (dc.mul dl).add (cl.mul dd), dc.mul dd)) (Fp2.zero, Fp2.zero, Fp2.zero)

private def uAt (u : List Fp2) (i : ℕ) : Fp2 × Fp2 :=
  (u.getD (1 + 2 * i) Fp2.zero, u.getD (2 + 2 * i) Fp2.zero)

private def uPrefix (u point : List Fp2) : Fp2 :=
  point.zipIdx.foldl (fun acc (x, i) =>
    let (a, b) := uAt u i
    acc.add (x.mul (a.add (b.mul x)))) (u.getD 0 Fp2.zero)

private def uTail (u : List Fp2) (k startAt : ℕ) : Fp2 :=
  ((List.range (k - startAt)).map (fun j => uAt u (j + startAt))).foldl
    (fun acc (a, b) => (acc.add a).add b) Fp2.zero

private def halfScale (s : Fp2) : Fp2 := s.mulBase (Fp.new 9223372034707292161)

/-- The honest sum of U on the Boolean cube, with the constant and
quadratic words at their actual native offsets. -/
def maskCubeSum (k : ℕ) (u : List Fp2) : Fp2 :=
  let scale := fp (2 ^ k)
  (scale.mul (u.getD 0 Fp2.zero)).add ((halfScale scale).mul (uTail u k 0))

private def maskCoefficients (k : ℕ) (u point : List Fp2) : Quadratic :=
  let i := point.length
  let scale := fp (2 ^ (k - i - 1))
  let (a, b) := uAt u i
  ((scale.mul (uPrefix u point)).add ((halfScale scale).mul (uTail u k (i + 1))), scale.mul a, scale.mul b)

structure RoundState where
  point : List Fp2
  sum : Fp2
  tr : Tr
  coeff : List Fp2
  data : List Fp2
  pads : List Fp2

private def stepCoefficients (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) : Quadratic :=
  qpAdd (qpScale (productCoefficients s.coeff s.data) eps) (maskCoefficients k u s.point)

private def transmitted (p : Quadratic) : Fp2 × Fp2 := (p.1, p.2.2)

def makeRound (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    Option ((Fp2 × Fp2) × RoundState) :=
  let poly := stepCoefficients k u eps s
  if cubeSumQuadratic poly ≠ s.sum then none else
    let words := transmitted poly
    match advance H words s.sum s.tr with
    | none => none
    | some (x, target, tr) =>
      some (words, ⟨s.point ++ [x], target, tr, shrink s.coeff x, shrink s.data x, shrink s.pads x⟩)

/-- Every round checks the sum from the actual coefficient product. The
only parity-dependent change to the public message is the genuine
constant and quadratic coefficients. Zero ε is allowed by this fold. -/
def makeRounds (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ℕ → RoundState → Option (List (Fp2 × Fp2) × RoundState)
  | 0, s => some ([], s)
  | n + 1, s => do
    let (word, next) ← makeRound H k u eps s
    let (rest, final) ← makeRounds H k u eps n next
    some (word :: rest, final)

theorem makeRound_replays (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) (s next : RoundState)
    (m : Fp2 × Fp2) (h : makeRound H k u eps s = some (m, next)) :
    ∃ x, advance H m s.sum s.tr = some (x, next.sum, next.tr) ∧ next.point = s.point ++ [x] ∧
      next.coeff = shrink s.coeff x ∧ next.data = shrink s.data x ∧ next.pads = shrink s.pads x := by
  dsimp only [makeRound] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x target t hr
      have hh := Prod.mk.inj (Option.some.inj h)
      let result : RoundState := ⟨s.point ++ [x], target, t, shrink s.coeff x, shrink s.data x, shrink s.pads x⟩
      have hm : transmitted (stepCoefficients k u eps s) = m := hh.1
      have hs : result = next := hh.2
      rw [← hm, ← hs]
      exact ⟨x, hr, rfl, rfl, rfl, rfl⟩

/-- Read the complete generated messages with the installed fold
reader. The private folded data and pads are retained, but the BAT
sees the exact point and target derived by the verifier. -/
def replayFold (H : HIn → Dig) (initial after : RoundState) (words : List (Fp2 × Fp2)) : Option RoundState := do
  let (pt, target, tr, coeff) ← foldRounds H words initial.point initial.sum initial.tr initial.coeff
  some { after with point := pt, sum := target, tr := tr, coeff := coeff }

theorem replayFold_cut (H : HIn → Dig) (initial after out : RoundState) (words : List (Fp2 × Fp2))
    (h : replayFold H initial after words = some out) :
    foldRounds H words initial.point initial.sum initial.tr initial.coeff = some (out.point, out.sum, out.tr, out.coeff) ∧
      out.data = after.data ∧ out.pads = after.pads := by
  unfold replayFold at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨pt, target, tr, coeff⟩, hr, hs⟩ := h
  have ho := Option.some.inj hs
  rw [← ho]
  exact ⟨hr, rfl, rfl⟩

/-- Begin from exact logical rows, pad each input to the same row cube,
and carry only the folded rows into the later switch. `start` is the
existing rung-specific prefix bind after seeing this actual U sum. -/
def proveMaskedFold (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) : Option (FoldP × RoundState) := do
  guard (s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
    data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords)
  guard ((coeff ++ data ++ pads ++ u).all canon = true)
  let sum := maskCubeSum s.rowVars u
  let (eps, target, tr) ← start sum
  let z := pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero
  let initial : RoundState := ⟨[], target, tr, padded s coeff, padded s data, z⟩
  let (words, written) ← makeRounds H s.rowVars u eps s.rowVars initial
  let next ← replayFold H initial written words
  guard (next.data.length = s.width ∧ next.pads.length = s.pads)
  some (⟨sum, words⟩, next)

private def fixture (eps : ℕ) (wrong : Bool) : Option ((Fp2 × Fp2) × Fp2 × List Fp2 × List Fp2) := do
  let t := StageSlot.fixtureStart
  let initial : RoundState :=
    ⟨[], fp (52 + 31 * eps + if wrong then 1 else 0), t, [fp 2, fp 3], [fp 5, fp 7], [fp 19, fp 23]⟩
  let (ms, written) ← makeRounds StageSlot.fixtureHash 1 [fp 11, fp 13, fp 17] (fp eps) 1 initial
  let final ← replayFold StageSlot.fixtureHash initial written ms
  let m ← ms.head?
  some (m, final.sum, final.data, final.pads)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem maskedFold_fixture :
    fixture 3 false = some ((fp 41, fp 23), fp 213, [fp 9], [fp 27]) ∧
    fixture 0 false = some ((fp 11, fp 17), fp 105, [fp 9], [fp 27]) ∧ fixture 3 true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises wrong := wrong = false
  honestAccepts wrong := fixture 3 wrong = some ((fp 41, fp 23), fp 213, [fp 9], [fp 27])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, maskedFold_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ProverFold
