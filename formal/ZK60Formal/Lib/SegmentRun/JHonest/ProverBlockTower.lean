/-
The installed /2 block tower on separate A/H commitments. Fold the
logical union, but open the A and H oracles position the same positions and
write only one position header. Later rungs are the common J8 sender.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverBlockTower

open ZK60.Exec ZK60.B6b.TowerExec

/-- H's U is measured on A ++ H, not on H alone. The per-column
physical shapes of A and H are not changed by the logical union. -/
def unionShape (G : FirstGeo) : Shp := { G.a with rows := G.a.rows + G.h.rows }

def commitA (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (salts : ℕ → Dig) :
    Option ProverTower.Committed :=
  ProverTower.commitSource H tags G.a ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ salts

def commitH (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) : Option ProverTower.Committed :=
  let rows : ProverCommit.SourceRows := ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩
  (ProverCommit.commitRowsWith H tags G.h G.uWords rows salts).map (fun o => ⟨rows, o⟩)

/-- The fold reads A then H position logical row offsets. The complete U
coefficient-and-pad witness belongs only to H. -/
def unionWitness (G : FirstGeo) (a h : ProverCommit.SourceRows) : Option ProverCommit.SourceRows := do
  guard (G.a.role = .a ∧ G.h.role = .h ∧ G.a.width = G.h.width ∧ G.a.pads = G.h.pads ∧
    G.a.checks = G.h.checks ∧ G.a.codeLog = G.h.codeLog)
  guard (ProverCommit.sourceRowsOk G.a a = true ∧ ProverCommit.sourceRowsOkWith G.h G.uWords h = true)
  some ⟨a.data ++ h.data, a.pads ++ h.pads, h.u⟩

def produceBlockTower (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
    (a h : ProverTower.Committed) (claims : BlockSrc) (outer : Tr) (coins : ProverTower.TowerCoins) :
    Option (List UInt8 × Tr) := do
  let (ar, hr) := (a.oracle.root, h.oracle.root)
  guard (a.oracle.shape = G.a ∧ h.oracle.shape = G.h ∧ C.later.w2 = G.w2 ∧ claims.auditOk = true)
  guard (claims.a ≠ [] ∧ claims.h ≠ [])
  let source ← unionWitness G a.source h.source
  let va := claims.a.map Prod.snd
  let vh := claims.h.map Prod.snd
  let (_, parent, ws) ← bindBlock H C.kOpen outer ar hr va vh C.allowZero
  let anchor := context H C.kOpen C.later parent
  let logical := unionShape G
  let (target, terms) ← claimBatch G.k G.a.width C.allowZero [(0, claims.a), (G.a.rows, claims.h)] ws
  let coeff ← ProverTower.initialWeights logical terms
  let startFold := fun sum => do
    let t := firstStartT H G (firstT0 H C.kOpen G anchor) ar hr target sum
    let (eps, t) ← drawField H t C.allowZero
    guard (canon eps = true)
    some (eps, sum.add (eps.mul target), t)
  let (fold, st) ← ProverFold.proveMaskedFold H logical coeff source.data source.pads (source.u.take G.uWords) startFold
  let w2data ← ProverCommit.switchPack logical G.w2 st source.u coins.firstSwitch
  let w2 ← ProverTower.commitSource H tags G.w2 w2data coins.firstSwitch.salts
  let t := st.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList
  let (ps, _) ← t.challengeIndices H G.a.checks G.a.domain
  let cols ← ps.mapM fun position => do
    let ac ← ProverCommit.opening a.oracle position
    let hc ← ProverCommit.opening h.oracle position
    some (⟨position, ac, hc⟩ : OldCol)
  let first : FirstRungP := ⟨w2.oracle.root, fold, cols⟩
  let b2 ← firstBlockReplay H tags G C.kOpen C.nttLog C.allowZero claims anchor ws ar hr first
  let (tail, _) ← ProverTower.proveSuffix H tags C.nttLog C.later w2 b2 coins
  let b ← BlockFirstWire.encode H tags G ar hr first
  guard (b.length < 2 ^ 32)
  let bytes := towerMagic ++ leBytes 4 b.length ++ b ++ ProverTower.encodeSuffix tail
  let first := firstBlock H tags G C.kOpen C.nttLog C.allowZero claims (BlockFirstWire.decode H tags G)
  let endTr ← towerVerify H tags C first outer ar hr va vh bytes
  some (bytes, endTr)

/-! A small union makes A/H ordering and U ownership observable. -/
private def fp (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def fixture (bad : Bool) : Option (List Fp2 × List Fp2 × ℕ) := do
  let G : FirstGeo := ⟨⟨.a, 1, 4, 1, 1, 3⟩, ⟨.h, 1, 4, 1, 1, 3⟩, ⟨.w2, 2, 4, 1, 1, 3⟩⟩
  let a : ProverCommit.SourceRows := ⟨[fp 1, fp 2, fp 3, fp 4], [fp 5], []⟩
  let h : ProverCommit.SourceRows := ⟨[fp 6, fp 7, fp 8, fp 9], [fp 10], [fp 11, fp 12, fp 13, fp 14]⟩
  let r ← unionWitness G (if bad then { a with u := h.u } else a) h
  some (r.data, r.pads, r.u.length)

set_option maxRecDepth 8192 in
theorem unionWitness_fixture :
    fixture false = some ([fp 1, fp 2, fp 3, fp 4, fp 6, fp 7, fp 8, fp 9], [fp 5, fp 10], 4) ∧
    fixture true = none := by decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = false
  honestAccepts b := fixture b = some ([fp 1, fp 2, fp 3, fp 4, fp 6, fp 7, fp 8, fp 9], [fp 5, fp 10], 4)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, unionWitness_fixture.1⟩

/-! Small full A/H tower with the real compact read/write path. -/
private def d (x : UInt8) : Dig := ⟨List.replicate 32 x, by simp⟩
private def toyH (q : HIn) : Dig := d (q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31)
private def toyTags : Role → MTag := fun _ => .legacy
private def toyLater : LaterGeo := ⟨⟨.w2, 2, 8, 1, 1, 4⟩, ⟨.w3, 2, 8, 1, 1, 4⟩, ⟨.w4, 1, 16, 1, 1, 5⟩⟩
private def toyFirst : FirstGeo := ⟨⟨.a, 1, 8, 1, 1, 4⟩, ⟨.h, 1, 8, 1, 1, 4⟩, toyLater.w2⟩
private def toyCoins : ProverTower.TowerCoins :=
  let middle := fun salt : UInt8 =>
    (⟨[fp 21, fp 23, fp 27], [fp 31, fp 33], [fp 37, fp 39, fp 41, fp 43], fun i => d (salt + UInt8.ofNat i)⟩ : ProverCommit.SwitchCoins)
  ⟨middle 45, middle 65, ⟨[fp 51, fp 53, fp 57], [fp 59], [], fun i => d (85 + UInt8.ofNat i)⟩,
    ⟨(List.range 16).map (fun i => fp (71 + UInt64.ofNat i)), [fp 97], fun i => d (115 + UInt8.ofNat i)⟩⟩

def miniatureBlockRead (keyed : Bool) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let G := toyFirst
  let C : BlockCfg := ⟨toyLater, true, d 23, 5⟩
  let a ← commitA toyH toyTags G ((List.range 8).map fun i => Fp.new (UInt64.ofNat (i + 1)))
    [Fp.new 3] (fun i => d (141 + UInt8.ofNat i))
  let h ← commitH toyH toyTags G ((List.range 8).map fun i => Fp.new (UInt64.ofNat (i + 11)))
    [Fp.new 5] [fp 7, fp 11, fp 13, fp 17] (fun i => d (161 + UInt8.ofNat i))
  let term : TermJ := ⟨0, 0, 0, Fp2.one, some []⟩
  let src : BlockSrc := ⟨[([term], Fp2.one)], [([term], fp 11), ([], Fp2.zero)], true⟩
  let outer := if keyed then Tr.newTagged toyH (ascii "toy block outer") (d 187) else Tr.new toyH (ascii "toy block outer")
  let (raw, _) ← produceBlockTower toyH toyTags G C a h src outer toyCoins
  let (first, tail) ← decodeTower C.later (BlockFirstWire.decode toyH toyTags G a.oracle.root h.oracle.root) raw
  some (raw.length, first.fold.rounds.length, tail.second.fold.rounds.length, tail.third.fold.rounds.length, tail.base.cols.length)

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2000000 in
theorem miniatureBlock_roundTrip :
    miniatureBlockRead true = some (1796, 1, 1, 1, 1) ∧ miniatureBlockRead false = none := by
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.ProverBlockTower
