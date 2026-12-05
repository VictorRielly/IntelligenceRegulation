/-
Honest B6b source/switch commitments. The packed witness, U coefficients,
RS pads and salts are distinct inputs. Physical lanes follow the installed
shape. Radix-two coset evaluation is checked on a nonzero fixture against
the existing point evaluator; no general fast/slow equivalence is assumed.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
import ZK60Formal.ExecMerkle

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverCommit

open ZK60.Exec ZK60.B6b.TowerExec

private def vget (xs : Array Fp) (i : ℕ) : Fp := xs[i]?.getD Fp.zero

/-- Natural-order radix-two evaluations of polynomial coefficients.
The stage root is squared in the even/odd recursive calls. -/
def evalRadix : ℕ → Fp → Array Fp → Array Fp
  | 0, _, xs => #[vget xs 0]
  | l + 1, w, xs =>
    let half := List.range (2 ^ l)
    let lft := evalRadix l (w.mul w) (half.map (fun i => vget xs (2 * i))).toArray
    let rgt := evalRadix l (w.mul w) (half.map (fun i => vget xs (2 * i + 1))).toArray
    let (_, terms) := half.foldl (fun (p, acc) i =>
      (p.mul w, acc.push ((vget rgt i).mul p))) (Fp.one, (#[] : Array Fp))
    ((half.map (fun i => (vget lft i).add (vget terms i))) ++
      (half.map (fun i => (vget lft i).sub (vget terms i)))).toArray

/-- Coefficients of `m(z) + (z^width − 1)·p(z)`, twisted by the coset
generator before the evaluations on roots of unity. -/
def encodeCoeffRow (g : Shp) (m p : List Fp) : Array Fp :=
  let m := m.toArray
  let p := p.toArray
  let (_, coeff) := (List.range g.domain).foldl (fun (tw, acc) j =>
    let a := if j < g.width then (vget m j).sub (vget p j) else vget p (j - g.width)
    (tw.mul cosetGen, acc.push (a.mul tw))) (Fp.one, (#[] : Array Fp))
  evalRadix g.codeLog (twoAdicRoot g.codeLog) coeff

private def wantMask (s : Shp) : Bool := match s.role with
  | .h | .joint | .w2 | .w3 => true
  | _ => false
private def extRows (s : Shp) : Bool := match s.role with
  | .w2 | .w3 | .w4 | .baseMask => true
  | _ => false

structure SourceRows where
  data : List Fp2
  pads : List Fp2
  u : List Fp2

def sourceRowsOkWith (s : Shp) (uWords : ℕ) (rows : SourceRows) : Bool :=
  decide (s.width ≥ 2 ∧ s.rows > 0 ∧ s.checks > 0 ∧ s.checks ≤ s.pads ∧ s.pads ≤ s.width ∧ s.codeLog ≤ 32 ∧ s.width + s.pads + 2 ≤ s.domain ∧
    rows.data.length = s.rows * s.width ∧ rows.pads.length = s.rows * s.pads ∧
    rows.u.length = (if wantMask s then uWords + s.pads else 0)) && isPow2 s.width &&
    (rows.data ++ rows.pads ++ rows.u).all canon &&
    (extRows s || (rows.data ++ rows.pads).all (fun x => x.c1 == Fp.zero))

def sourceRowsOk (s : Shp) (rows : SourceRows) : Bool := sourceRowsOkWith s s.maskWords rows

private def rowSlice (v : List Fp2) (width r : ℕ) : List Fp2 := (v.drop (r * width)).take width
private def lanes (liftExt : Bool) (m p : List Fp2) : List (List Fp × List Fp) :=
  let real := (m.map Fp2.c0, p.map Fp2.c0)
  if liftExt then [real, (m.map Fp2.c1, p.map Fp2.c1)] else [real]

/-- Data rows first, in lane order, and then the two U lanes. U message
positions after its actual polynomial are zero; its RS pad is separate. -/
def physicalRows (s : Shp) (uWords : ℕ) (rows : SourceRows) : List (List Fp × List Fp) :=
  let data := (List.range s.rows).flatMap fun r =>
    lanes (extRows s) (rowSlice rows.data s.width r) (rowSlice rows.pads s.pads r)
  if wantMask s then
    data ++ lanes true (rows.u.take uWords ++ List.replicate (s.width - uWords) Fp2.zero)
      (rows.u.drop uWords)
  else data

structure OracleData where
  shape : Shp
  root : Dig
  rows : List (Array Fp)
  salts : ℕ → Dig
  tree : List (Array Dig)

private def treeLevels (node : Dig → Dig → Dig) (fallback : Dig) : ℕ → Array Dig → List (Array Dig)
  | 0, current => [current]
  | n + 1, current =>
    let up := ((List.range (current.size / 2)).map fun i =>
      node (current[2 * i]?.getD fallback) (current[2 * i + 1]?.getD fallback)).toArray
    current :: treeLevels node fallback n up

/-- Commit each encoded column exactly once and reuse the stored path
levels for all later openings. -/
def commitRowsWith (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := do
  guard (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true)
  let phys := physicalRows s uWords source
  guard (phys.length = s.lanes ∧ phys.all (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true)
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    saltLeaf H tag (colDigest H tag (enc.map fun row => vget row i)) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  let tree := treeLevels node (salts 0) s.codeLog nodes
  let root ← tree.getLast?.bind fun xs => xs[0]?
  some ⟨s, root, enc, salts, tree⟩

/-- Ordinary source: U is measured position this shape's row cube. H's paired
first fold instead calls `commitRowsWith` position the union's row cube. -/
def commitRows (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := commitRowsWith H tags s s.maskWords source salts

def opening (data : OracleData) (position : ℕ) : Option Col := do
  guard (position < data.shape.domain)
  let path ← (data.tree.take data.shape.codeLog).zipIdx.mapM fun (level, i) =>
    let j := position / 2 ^ i
    level[if j % 2 = 0 then j + 1 else j - 1]?
  some ⟨data.rows.map (fun row => vget row position), data.salts position, path⟩

structure SwitchCoins where
  unusedWords : List Fp2
  freshPads : List Fp2
  freshU : List Fp2
  salts : ℕ → Dig

/-- Preserve the folded data, old pads and complete old U in order.
Fresh data-tail words cannot be supplied from the separately fresh
RS pads or the next rung's U. -/
def switchPack (old next : Shp) (fold : ProverFold.RoundState) (oldU : List Fp2) (coins : SwitchCoins) : Option SourceRows := do
  let carry := fold.data ++ fold.pads ++ oldU
  guard (fold.data.length = old.width ∧ fold.pads.length = old.pads ∧ oldU.length = old.maskWords + old.pads)
  guard (carry.length ≤ next.rows * next.width ∧ (next.rows - 1) * next.width < carry.length)
  let row := SourceRows.mk (carry ++ coins.unusedWords) coins.freshPads coins.freshU
  guard (sourceRowsOk next row = true)
  some row

private def d (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def h (q : HIn) : Dig := d (q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31)
private def toy : Shp := ⟨.a, 1, 2, 1, 1, 3⟩
private def base (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def toyWords : SourceRows := ⟨[base 3, base 5], [base 7], []⟩
private def tags : Role → MTag := fun _ => .legacy
private def fixture (alt : Bool) : Option Bool := do
  let rows := if alt then {toyWords with pads := []} else toyWords
  let a ← commitRows h tags toy rows (fun i => d (UInt8.ofNat i))
  let o ← opening a 3
  let y ← generatorAt toyWords.data toyWords.pads toy.codeLog 3
  some (decide (o.words = [y.c0]) && authenticate h tags toy a.root 3 o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem coefficientOracle_fixture : fixture false = some true ∧ fixture true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises alter := alter = false
  honestAccepts alter := fixture alter = some true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, coefficientOracle_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.ProverCommit
