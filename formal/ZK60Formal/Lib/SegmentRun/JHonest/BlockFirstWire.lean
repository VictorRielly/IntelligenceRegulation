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

/-! ## Monadic-Hash First-Rung Decode (Option (a) for Oracle-Computation `FirstExpandOC`)

`decodeM` threads a monadic hash oracle `hashM : HIn → m Dig` through both `RetainedFrontier.expandM`
calls while keeping all pure wire parsing untouched. Existing `decode`, `encode`, and
`compactFirst_fixture` above are unmodified. -/

private def decodeHeader (G : FirstGeo) (bytes : List UInt8) :
    Option (Dig × FoldP × List UInt8 × List ℕ × List UInt8 × List UInt8) := do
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
  some (w2, f, header, ps, pA, pH)

private def decodeTail (G : FirstGeo) (w2 : Dig) (f : FoldP) (ps : List ℕ) (a h : List UInt8) :
    Option FirstRungP := do
  let (aColumns, leftA) ← rdMany (rdOpened G.a.cols) G.a.checks a
  let (hs, leftH) ← rdMany (rdOpened G.h.cols) G.h.checks h
  guard (leftA = [] ∧ leftH = [])
  guard (aColumns.map Opened.pos = ps ∧ hs.map Opened.pos = ps)
  some ⟨w2, f, List.zipWith (fun a h => ⟨a.pos, a.col, h.col⟩) aColumns hs⟩

/-- Monadic-hash first-rung decoder: identical to `decode` at `m := Id` (`decodeM_id`), commutes
with any monad homomorphism (`decodeM_hom`), and makes at most
`(2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks` hash queries (`decodeM_bd`). -/
def decodeM {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    m (Option FirstRungP) :=
  match decodeHeader G bytes with
  | none => pure none
  | some (w2, f, header, ps, pA, pH) => do
    let aRes ← RetainedFrontier.expandM hashM (tags G.a.role) (geometry G.a) aRoot (header ++ pA)
    match aRes.toOption with
    | none => pure none
    | some a => do
      let hRes ← RetainedFrontier.expandM hashM (tags G.h.role) (geometry G.h) hRoot (header ++ pH)
      match hRes.toOption with
      | none => pure none
      | some h => pure (decodeTail G w2 f ps a h)

/-- Exact identity between `decodeM (m := Id) H` and `decode H` on every hash, tag map, geometry,
root pair, and wire input. -/
theorem decodeM_id (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) :
    decodeM (m := Id) H tags G aRoot hRoot bytes = decode H tags G aRoot hRoot bytes := by
  unfold decodeM decode decodeHeader decodeTail
  dsimp only [guard, Bind.bind, Id.run, Option.bind, Pure.pure]
  by_cases hchk : G.a.checks = G.h.checks
  · rw [ite_eq_left hchk]; dsimp only
    cases rdTake 8 bytes with
    | none => rfl
    | some mr =>
      rcases mr with ⟨m, rest1⟩
      dsimp only
      by_cases hm : m = magic
      · rw [ite_eq_left hm]; dsimp only
        cases rdDig rest1 with
        | none => rfl
        | some wr =>
          rcases wr with ⟨w2, rest2⟩
          dsimp only
          cases rdFold G.k rest2 with
          | none => rfl
          | some fr =>
            rcases fr with ⟨f, rest3⟩
            dsimp only
            cases rdTake (G.a.checks * 8) rest3 with
            | none => rfl
            | some hr =>
              rcases hr with ⟨header, rest4⟩
              dsimp only
              cases rdMany (rdIndex G.a.cols) G.a.checks header with
              | none => rfl
              | some pr =>
                rcases pr with ⟨ps, noIndexRest⟩
                dsimp only
                by_cases hni : noIndexRest = []
                · rw [ite_eq_left hni]; dsimp only
                  cases rdTake (payloadExtent G.a ps) rest4 with
                  | none => rfl
                  | some pa =>
                    rcases pa with ⟨pA, rest5⟩
                    dsimp only
                    cases rdTake (payloadExtent G.h ps) rest5 with
                    | none => rfl
                    | some ph =>
                      rcases ph with ⟨pH, rest6⟩
                      dsimp only
                      by_cases hr6 : rest6 = []
                      · rw [ite_eq_left hr6]; dsimp only
                        rw [RetainedFrontier.expandM_id]
                        cases (RetainedFrontier.expand H (tags G.a.role) (geometry G.a) aRoot
                            (header ++ pA)).toOption with
                        | none => rfl
                        | some a =>
                          dsimp only
                          rw [RetainedFrontier.expandM_id]
                          cases (RetainedFrontier.expand H (tags G.h.role) (geometry G.h) hRoot
                              (header ++ pH)).toOption with
                          | none => rfl
                          | some h => rfl
                      · rw [ite_eq_right hr6]; rfl
                · rw [ite_eq_right hni]; rfl
      · rw [ite_eq_right hm]; rfl
  · rw [ite_eq_right hchk]; rfl

/-- Monad-homomorphism law for `decodeM`: any monad homomorphism `φ` commutes with `decodeM`. -/
theorem decodeM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) :
    φ (decodeM hashM tags G aRoot hRoot bytes) =
      decodeM (fun q => φ (hashM q)) tags G aRoot hRoot bytes := by
  unfold decodeM
  cases decodeHeader G bytes with
  | none => exact hpure none
  | some hdr =>
    rcases hdr with ⟨w2, f, header, ps, pA, pH⟩
    dsimp only
    rw [hbind, RetainedFrontier.expandM_hom φ hpure hbind]
    congr 1
    funext aRes
    cases aRes.toOption with
    | none => exact hpure none
    | some a =>
      dsimp only
      rw [hbind, RetainedFrontier.expandM_hom φ hpure hbind]
      congr 1
      funext hRes
      cases hRes.toOption with
      | none => exact hpure none
      | some h => exact hpure _

/-- Generic monadic query bound for `decodeM`: at most
`(2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks` hash queries on every path. -/
theorem decodeM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hmono : ∀ {α : Type} (x : m α) {n₁ n₂ : ℕ}, n₁ ≤ n₂ → Bd x n₁ → Bd x n₂)
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    Bd (decodeM hashM tags G aRoot hRoot bytes)
      ((2 + G.a.codeLog) * G.a.checks + (2 + G.h.codeLog) * G.h.checks) := by
  unfold decodeM
  cases decodeHeader G bytes with
  | none => exact hpure _ _
  | some hdr =>
    rcases hdr with ⟨w2, f, header, ps, pA, pH⟩
    dsimp only
    refine hbind _ _ ((2 + G.a.codeLog) * G.a.checks) ((2 + G.h.codeLog) * G.h.checks)
      (RetainedFrontier.expandM_bd Bd hpure hbind hmono hashM hhash (tags G.a.role) (geometry G.a)
        aRoot (header ++ pA))
      (fun aRes => ?_)
    cases aRes.toOption with
    | none => exact hpure _ _
    | some a =>
      dsimp only
      have h0 : (2 + G.h.codeLog) * G.h.checks + 0 = (2 + G.h.codeLog) * G.h.checks := Nat.add_zero _
      rw [← h0]
      refine hbind _ _ ((2 + G.h.codeLog) * G.h.checks) 0
        (RetainedFrontier.expandM_bd Bd hpure hbind hmono hashM hhash (tags G.h.role) (geometry G.h)
          hRoot (header ++ pH))
        (fun hRes => ?_)
      cases hRes.toOption with
      | none => exact hpure _ 0
      | some h => exact hpure _ 0

/-- Empty wire bytes are rejected immediately with zero hash queries. -/
theorem decodeM_nil {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) :
    decodeM hashM tags G aRoot hRoot [] = pure none := by
  unfold decodeM decodeHeader
  by_cases h : G.a.checks = G.h.checks
  · simp [h, guard, rdTake]
  · simp [h, guard]

end ZK60.Lib.SegmentRun.JHonest.BlockFirstWire
