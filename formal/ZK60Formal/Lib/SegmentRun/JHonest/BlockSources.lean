/-
Installed /2 A/H source schedules. The compact coefficient commitments
and the slot's logical table view read the same base data and sampled
pairs. The old reserved mask rows are virtual constant rows, never
included in either compact source commitment. Claim offsets, mask
ordinals, and the H balance are checked against the verifier's layout.
-/
import ZK60Formal.B6bFirstExec
import ZK60Formal.Lib.SegmentRun.JHonest.CensusFold

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockSources

open ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec

structure SourceLayout where
  legacyLog : ℕ
  dataRows : ℕ
  count : ℕ
  packedLog : ℕ

def SourceLayout.legacyWidth (g : SourceLayout) : ℕ := 2 ^ g.legacyLog
def SourceLayout.width (g : SourceLayout) : ℕ := 2 ^ g.packedLog
def SourceLayout.messageWords (g : SourceLayout) : ℕ := g.dataRows * g.legacyWidth
def SourceLayout.used (g : SourceLayout) : ℕ := g.messageWords + 2 * g.count
def SourceLayout.rows (g : SourceLayout) : ℕ := (g.used + g.width - 1) / g.width
def SourceLayout.capacity (g : SourceLayout) : ℕ := g.rows * g.width

def shieldA : SourceLayout := ⟨14, 2280, 111, 20⟩
def shieldH : SourceLayout := ⟨14, 2516, 44, 20⟩

theorem shieldPackedDimensions : shieldA.rows = 36 ∧ shieldH.rows = 40 := by decide

structure SourceWords where
  data : List Fp
  pairs : List Fp2
  unused : List Fp

def packedWords (v : SourceWords) : List Fp :=
  v.data ++ v.pairs.flatMap (fun p => [p.c0, p.c1]) ++ v.unused

def packSource (g : SourceLayout) (v : SourceWords) : Option (List Fp) := do
  guard (0 < g.legacyLog ∧ g.legacyLog < 64 ∧ 0 < g.packedLog ∧ g.packedLog < 64 ∧
    0 < g.dataRows ∧ v.data.length = g.messageWords ∧ v.pairs.length = g.count ∧ v.unused.length = g.capacity - g.used)
  let packed := packedWords v
  guard (packed.length = g.capacity ∧ packed.all (fun w => decide (w.v < P64)) = true)
  some packed

/-- Read the uncommitted legacy view without allocating the old mask
rows. The slot cannot read unused compact filler through this view. -/
def legacyWord (g : SourceLayout) (v : SourceWords) (i : ℕ) : Option Fp :=
  if i < g.messageWords then v.data[i]? else
    let r := (i - g.messageWords) / g.legacyWidth
    (v.pairs[r / 2]?).map fun p => if r % 2 = 0 then p.c0 else p.c1

/-- The first `messageWords` field words are the same in the compact tape
and the uncommitted legacy table. -/
theorem sourceData_same (g : SourceLayout) (v : SourceWords) (i : ℕ)
    (hLen : v.data.length = g.messageWords) (hi : i < g.messageWords) :
    (packedWords v)[i]? = legacyWord g v i := by
  unfold packedWords legacyWord
  rw [ite_eq_left hi, List.append_assoc, List.getElem?_append_left (hLen.symm ▸ hi)]

private theorem packedPairsLength (ps : List Fp2) : (ps.flatMap (fun p => [p.c0, p.c1])).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [ih]; omega

/-- The compact tape contains the very pair that the virtual old rows
read; the extra unused words do not affect either ordinal. -/
theorem packedPair_at (g : SourceLayout) (v : SourceWords) (i : ℕ)
    (hLen : v.data.length = g.messageWords) (hi : i < v.pairs.length) :
    (packedWords v)[g.messageWords + 2 * i]? = some (v.pairs[i]).c0 ∧
    (packedWords v)[g.messageWords + 2 * i + 1]? = some (v.pairs[i]).c1 := by
  have hlt : 2 * i + 1 < (v.pairs.flatMap (fun p => [p.c0,p.c1])).length := by
    rw [packedPairsLength]
    omega
  have ht := ZK60.J.flatMap_pair_getElem? (v.pairs.map (fun p => (p.c0,p.c1))) i (by simpa using hi)
  simp only [List.flatMap_map, List.getElem_map] at ht
  have h0lt : 2 * i < (v.pairs.flatMap (fun p => [p.c0, p.c1])).length :=
    Nat.lt_trans (Nat.lt_succ_self _) hlt
  have hd0 : v.data.length ≤ g.messageWords + 2 * i := by omega
  have hd1 : v.data.length ≤ g.messageWords + 2 * i + 1 := by omega
  have hr : g.messageWords + 2 * i - g.messageWords = 2 * i := by omega
  have hm : g.messageWords + 2 * i + 1 - g.messageWords = 2 * i + 1 := by omega
  unfold packedWords
  rw [List.append_assoc]
  constructor
  · rw [List.getElem?_append_right hd0, hLen, hr, List.getElem?_append_left h0lt]
    exact ht.1
  · rw [List.getElem?_append_right hd1, hLen, hm, List.getElem?_append_left hlt]
    exact ht.2

theorem legacyWord_atMaskRow (g : SourceLayout) (v : SourceWords) (row col : ℕ) (hc : col < g.legacyWidth) :
    legacyWord g v (g.messageWords + row * g.legacyWidth + col) =
      (v.pairs[row / 2]?).map (fun p => if row % 2 = 0 then p.c0 else p.c1) := by
  unfold legacyWord
  have hn : ¬g.messageWords + row * g.legacyWidth + col < g.messageWords := by omega
  rw [ite_eq_right hn]
  have he : (g.messageWords + row * g.legacyWidth + col - g.messageWords) = row * g.legacyWidth + col := by omega
  rw [he, Nat.mul_comm row, Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem virtualAndCompactPair (g : SourceLayout) (v : SourceWords) (i col : ℕ)
    (hLen : v.data.length = g.messageWords) (hi : i < v.pairs.length) (hc : col < g.legacyWidth) :
    legacyWord g v (g.messageWords + (2 * i) * g.legacyWidth + col) = (packedWords v)[g.messageWords + 2 * i]? ∧
    legacyWord g v (g.messageWords + (2 * i + 1) * g.legacyWidth + col) = (packedWords v)[g.messageWords + 2 * i + 1]? := by
  obtain ⟨hre, him⟩ := packedPair_at g v i hLen hi
  rw [hre, him, legacyWord_atMaskRow g v _ _ hc, legacyWord_atMaskRow g v _ _ hc]
  have hr : (2 * i) / 2 = i := by omega
  have hs : (2 * i + 1) / 2 = i := by omega
  have h0 : (2 * i) % 2 = 0 := by omega
  simp [hr, hs, h0, List.getElem?_eq_getElem hi]

/-- A private table's value from the virtual legacy rows, with the
claim's published value deliberately ignored. -/
def readLogical (g : SourceLayout) (v : SourceWords) (z : Block.ZClaim) : Option Fp2 := do
  let terms ← z.parts.mapM fun p => do
    guard (p.logSize < 64 ∧ p.point.length = p.logSize)
    let vals ← (List.range (2 ^ p.logSize)).mapM fun i => (legacyWord g v (p.offset + i)).map Fp2.fromBase
    some (p.coef.mul (dot ((List.range (2 ^ p.logSize)).map (eqW p.point)) vals))
  some (terms.foldl Fp2.add Fp2.zero)

private def termOf (g : SourceLayout) (physical log : ℕ) (coef : Fp2) (pt : Option (List Fp2)) : TermJ :=
  ⟨physical / g.width, physical % g.width, log, coef, pt⟩

/-- `usize::trailing_zeros`, capped at the physical width log, which is
already an upper bound on every chunk. Zero has the full cap. -/
private def boundedTz : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => if x % 2 = 0 then 1 + boundedTz n (x / 2) else 0

private def splitDyadic (g : SourceLayout) (offset log : ℕ) (coef : Fp2) (pt : Option (List Fp2)) :
    ℕ → ℕ → List TermJ
  | 0, _ => []
  | fuel + 1, i =>
    if i < 2 ^ log then
      let physical := offset + i
      let c := min g.packedLog (min (Nat.log2 (2 ^ log - i)) (min (boundedTz g.packedLog i) (boundedTz g.packedLog physical)))
      let (scale, point) := match pt with
        | none => (coef, none)
        | some xs => (coef.mul (eqW (xs.take (log - c)) (i >>> c)), some (xs.drop (log - c)))
      termOf g physical c scale point :: splitDyadic g offset log coef pt fuel (i + 2 ^ c)
    else []

private def dataPart (g : SourceLayout) (p : Block.ZPart) (evaluation : Bool) : Option (List TermJ) := do
  guard (p.logSize < 64 ∧ p.offset + 2 ^ p.logSize ≤ g.messageWords)
  guard (if evaluation then p.point.length = p.logSize else p.point = [])
  guard (canon p.coef && p.point.all canon)
  some (splitDyadic g p.offset p.logSize p.coef (if evaluation then some p.point else none) (2 ^ p.logSize) 0)

private def oneSite (g : SourceLayout) (z : Block.ZClaim) : Option (ℕ × List TermJ × Fp2) := do
  guard (canon z.value)
  let n := z.parts.length - 2
  let data := z.parts.take n
  let main ← data.head?
  let [re, im] := z.parts.drop n | none
  let log := main.logSize
  let tailLog := min log g.legacyLog
  let column := if log < g.legacyLog then main.offset % g.legacyWidth else 0
  guard (g.messageWords ≤ re.offset)
  let maskRow := (re.offset - g.messageWords) / g.legacyWidth
  let ordinal := maskRow / 2
  guard (maskRow % 2 = 0 ∧ ordinal < g.count ∧ re.offset % g.legacyWidth = column ∧ im.offset = re.offset + g.legacyWidth ∧
    re.logSize = tailLog ∧ im.logSize = tailLog ∧ main.point.length = log ∧ re.point = main.point.drop (log - tailLog) ∧
    im.point = re.point ∧ column + 2 ^ tailLog ≤ g.legacyWidth ∧ re.coef ≠ Fp2.zero ∧ im.coef = re.coef.mul fp2U)
  guard (canon re.coef && data.all (fun p => decide (p.logSize = log ∧ p.point = main.point)))
  let terms ← data.mapM fun p => dataPart g p true
  let atRe := g.messageWords + 2 * ordinal
  some (ordinal, terms.flatten ++ [termOf g atRe 0 re.coef none, termOf g (atRe + 1) 0 im.coef none], z.value)

/-- Preserve the order of claims, but require each ordinal exactly
once. A claim's legacy row number never becomes a physical wide row. -/
def siteClaims (g : SourceLayout) (claims : List Block.ZClaim) : Option (List (List TermJ × Fp2)) := do
  guard (claims.length = g.count)
  let mapped ← claims.mapM (oneSite g)
  guard ((mapped.map Prod.fst).Nodup)
  some (mapped.map Prod.snd)

/-- The H LogUp balance is a point-free sum of data cubes. It is never
an extra compact-mask site or a proof-supplied choice of layout. -/
def mapBlockClaims (A H : SourceLayout) (ac hc : List Block.ZClaim) (balance : Block.ZClaim) : Option BlockSrc := do
  let a ← siteClaims A ac
  let h ← siteClaims H hc
  guard (balance.value = Fp2.zero ∧ balance.parts ≠ [])
  let terms ← balance.parts.mapM fun p => dataPart H p false
  some ⟨a, h ++ [(terms.flatten, Fp2.zero)], true⟩

def mapShieldClaims := mapBlockClaims shieldA shieldH

/-! An unaligned two-word cube spans two physical lanes and the real/imag
mask terms remain distinct. The virtual legacy view reads the same pair. -/
private def g : SourceLayout := ⟨3, 1, 1, 2⟩
private def fp (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def fixture (wrong : Bool) : Option (List (ℕ × ℕ × ℕ) × Fp) := do
  let re := if wrong then Fp2.zero else Fp2.one
  let z : Block.ZClaim := ⟨[⟨3, 1, Fp2.one, [fp 2]⟩, ⟨11, 1, re, [fp 2]⟩,
    ⟨19, 1, re.mul fp2U, [fp 2]⟩], fp 7⟩
  let c ← siteClaims g [z]
  let one ← c.head?
  let word ← legacyWord g ⟨[], [⟨Fp.new 5, Fp.new 9⟩], []⟩ 19
  some (one.1.map (fun t => (t.row, t.column, t.log)), word)

set_option maxRecDepth 8192 in
theorem compactSource_fixture :
    fixture false = some ([(0, 3, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0)], Fp.new 9) ∧ fixture true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = false
  honestAccepts x := fixture x = some ([(0, 3, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0)], Fp.new 9)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, compactSource_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.BlockSources
