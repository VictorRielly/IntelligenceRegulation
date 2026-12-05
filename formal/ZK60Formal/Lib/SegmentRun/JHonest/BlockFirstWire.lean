/-
The native compact block first rung has one shared ordered vector of
positions followed by two frontier payloads. The two roots are bound by
the parent, not repeated in the opening bytes.
-/
import ZK60Formal.B6bFirstExec
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.BlockFirstWire

open ZK60.Exec ZK60.B6b.TowerExec

def magic : List UInt8 := ascii "HLB6BF01"

private def geometry (s : Shp) : RetainedFrontier.Columns := ⟨s.checks, s.lanes, s.codeLog⟩
private def sibling (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- Payload bytes excluding the shared index header. The count is
independent of the sibling emission order, which remains the codec's. -/
def payloadExtent (g : Shp) (positions : List ℕ) : ℕ :=
  let selected := positions.eraseDups
  let (_, missing) := (List.range g.codeLog).foldl (fun acc _ =>
    let extra := acc.1.filter fun i => !(acc.1.contains (sibling i))
    ((acc.1.map (· / 2)).eraseDups, acc.2 + extra.length)) (selected, 0)
  selected.length * (8 * g.lanes + 32) + missing * 32

private def plainRecord (pos : ℕ) (col : Col) : List UInt8 :=
  le64 (UInt64.ofNat pos) ++ col.words.flatMap Fp.toBytes ++ col.salt.toList ++ col.path.flatMap (·.toList)

private def foldBytes (p : FoldP) : List UInt8 :=
  p.maskSum.toBytes ++ p.rounds.flatMap (fun (a, b) => a.toBytes ++ b.toBytes)

private def wellSized (s : Shp) (pos : ℕ) (col : Col) : Bool :=
  decide (pos < s.domain ∧ col.words.length = s.lanes ∧ col.path.length = s.codeLog) &&
    col.words.all (fun w => decide (w.v < P64))

def encode (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (p : FirstRungP) :
    Option (List UInt8) := do
  guard (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k)
  guard (canon p.fold.maskSum && p.fold.rounds.all (fun (a,b) => canon a && canon b))
  guard (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h))
  let a ← (RetainedFrontier.pack H (tags G.a.role) (geometry G.a) aRoot
    (p.cols.flatMap fun o => plainRecord o.pos o.a)).toOption
  let h ← (RetainedFrontier.pack H (tags G.h.role) (geometry G.h) hRoot
    (p.cols.flatMap fun o => plainRecord o.pos o.h)).toOption
  let extent := G.a.checks * 8
  guard (a.take extent = h.take extent)
  some (magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ h.drop extent)

/-- Restore both ordered column lists with the one shared vector of
indices, then check the two native lists have identical positions. -/
def decode (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    Option FirstRungP := do
  guard (G.a.checks = G.h.checks)
  let (m, rest) ← rdTake 8 bytes
  guard (m = magic)
  let (w2, rest) ← rdDig rest
  let (f, rest) ← rdFold G.k rest
  let (header, rest) ← rdTake (G.a.checks * 8) rest
  let (ps, noIndexRest) ← rdMany (rdIndex G.a.cols) G.a.checks header
  guard (noIndexRest = [])
  let (pA, rest) ← rdTake (payloadExtent G.a ps) rest
  let (pH, rest) ← rdTake (payloadExtent G.h ps) rest
  guard (rest = [])
  let a ← (RetainedFrontier.expand H (tags G.a.role) (geometry G.a) aRoot (header ++ pA)).toOption
  let h ← (RetainedFrontier.expand H (tags G.h.role) (geometry G.h) hRoot (header ++ pH)).toOption
  let (aColumns, leftA) ← rdMany (rdOpened G.a.cols) G.a.checks a
  let (hs, leftH) ← rdMany (rdOpened G.h.cols) G.h.checks h
  guard (leftA = [] ∧ leftH = [])
  guard (aColumns.map Opened.pos = ps ∧ hs.map Opened.pos = ps)
  some ⟨w2, f, List.zipWith (fun a h => ⟨a.pos, a.col, h.col⟩) aColumns hs⟩

private def d (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def h (q : HIn) : Dig := d (q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31)
private def tags : Role → MTag := fun _ => .legacy
private def G : FirstGeo := ⟨⟨.a, 1, 2, 1, 1, 0⟩, ⟨.h, 1, 2, 1, 1, 0⟩, ⟨.w2, 1, 2, 1, 1, 0⟩⟩
private def ca : Col := ⟨[Fp.new 7], d 19, []⟩
private def ch : Col := ⟨[Fp.new 11, Fp.new 13, Fp.new 17], d 23, []⟩
private def leaf (r : Role) (c : Col) : Dig := saltLeaf h (tags r) (colDigest h (tags r) c.words) c.salt
private def small (wrong : Bool) : Option (ℕ × ℕ × List Fp) := do
  let ar := leaf .a ca
  let hr := leaf .h ch
  let p : FirstRungP := ⟨d 31, ⟨Fp2.zero, [(Fp2.one, Fp2.zero)]⟩, [⟨0, ca, ch⟩]⟩
  let bytes ← encode h tags G ar hr p
  let r ← decode h tags G ar (if wrong then d 41 else hr) bytes
  let c ← r.cols.head?
  some (bytes.length, c.pos, c.h.words)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem compactFirst_fixture :
    small false = some (192, 0, [Fp.new 11, Fp.new 13, Fp.new 17]) ∧ small true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises wrong := wrong = false
  honestAccepts wrong := small wrong = some (192, 0, [Fp.new 11, Fp.new 13, Fp.new 17])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, compactFirst_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.BlockFirstWire
