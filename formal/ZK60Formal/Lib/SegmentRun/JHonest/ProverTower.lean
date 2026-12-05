/-
The J attached tower sender, including the real first/second/third fold
and BASE witness generation. It opens the same committed source used to
bind the run and shares replay's transcript and BAT edges.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverTower

open ZK60.Exec ZK60.B6b.TowerExec

structure Committed where
  source : ProverCommit.SourceRows
  oracle : ProverCommit.OracleData

def commitSource (H : HIn → Dig) (tags : Role → MTag) (g : Shp) (rows : ProverCommit.SourceRows)
    (salts : ℕ → Dig) : Option Committed :=
  (ProverCommit.commitRows H tags g rows salts).map fun o => ⟨rows, o⟩

def commitJointSource (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (pads : List Fp) (u : List Fp2) (salts : ℕ → Dig) (words : List Fp) : Option Committed :=
  commitSource H tags C.geo.src ⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ salts

/-- Expand each source claim into its bounded dyadic span once. The
simultaneous masked fold needs the full coefficient vector, but does not
scan every claim for every cell. -/
def initialWeights (g : Shp) (terms : List WTerm) : Option (List Fp2) := do
  guard (terms.all fun t => decide (t.1 < g.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ g.width))
  let w := terms.foldl (fun vec t =>
    (List.range (2 ^ t.2.2.1)).foldl (fun vec j =>
      let col := t.2.1 + j
      vec.modify (t.1 * g.width + col) (fun x => x.add (termAmt col t))) vec)
    (Array.replicate (g.rows * g.width) Fp2.zero)
  some w.toList

private def openAt (s : Committed) (pos : List ℕ) : Option (List Opened) :=
  pos.mapM fun position => (ProverCommit.opening s.oracle position).map fun c => ⟨position, c⟩

private def afterSwitch (H : HIn → Dig) (tags : Role → MTag) (before : Committed)
    (target : Shp) (st : ProverFold.RoundState) (coins : ProverCommit.SwitchCoins) : Option Committed := do
  let next ← ProverCommit.switchPack before.oracle.shape target st before.source.u coins
  commitSource H tags target next coins.salts

/-- Make a later fold and its next commitment, then open old columns position
positions drawn only after the new root is bound. `replay` computes the
actual next BAT, including its zero-draw policy. -/
def proveLater (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) : Option (LaterP × Committed × Batch) := do
  guard (data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width)
  let start := fun sum => do
    let t := laterT0 H T data.oracle.root batch ⟨data.oracle.root, ⟨sum, []⟩, []⟩
    let (eps, tr) ← drawField H t batch.allowZero
    some (eps, sum.add (eps.mul batch.target), tr)
  let (p, fold) ← ProverFold.proveMaskedFold H T.src batch.weights data.source.data data.source.pads
    (data.source.u.take T.src.maskWords) start
  let next ← afterSwitch H tags data T.nxt fold coins
  let bound := fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList
  let (positions, _) ← bound.challengeIndices H T.src.checks T.src.domain
  let columns ← openAt data positions
  let proof : LaterP := ⟨next.oracle.root, p, columns⟩
  let b ← replay H tags nttLog T data.oracle.root batch proof
  some (proof, next, b)

structure BaseCoins where
  message : List Fp2
  pads : List Fp2
  salts : ℕ → Dig

/-- The independent BASE mask is committed before λ. The responses are
computed from those exact two coefficient-form polynomials. -/
def proveBaseLine (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (data : Committed)
    (batch : Batch) (coins : BaseCoins) : Option (BaseP × Tr) := do
  guard (data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
    batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads)
  guard (dot batch.weights data.source.data = batch.target)
  let mask ← commitSource H tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts
  let maskedTarget := dot batch.weights coins.message
  let t := batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") data.oracle.root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") mask.oracle.root.toList
  let t := t.absorbFp2 H (ascii "b6b-base-targets") [batch.target, maskedTarget]
  let (lam, t) ← drawField H t batch.allowZero
  let response := fun x m => List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) x m
  let message := response data.source.data coins.message
  let pads := response data.source.pads coins.pads
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") message
  let t := t.absorbFp2 H (ascii "b6b-base-masked-pads") pads
  let (pos, _) ← t.challengeIndices H s.checks s.domain
  let cols ← pos.mapM fun position => do
    let d ← ProverCommit.opening data.oracle position
    let m ← ProverCommit.opening mask.oracle position
    some (⟨position, d, m⟩ : BaseCol)
  let proof : BaseP := ⟨mask.oracle.root, maskedTarget, message, pads, cols⟩
  let endTr ← verifyBase H tags s data.oracle.root batch proof
  some (proof, endTr)

structure TowerCoins where
  firstSwitch : ProverCommit.SwitchCoins
  secondSwitch : ProverCommit.SwitchCoins
  thirdSwitch : ProverCommit.SwitchCoins
  base : BaseCoins

def proveSuffix (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (G : LaterGeo)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) : Option (LaterTail × Tr) := do
  let (second, w3, b3) ← proveLater H tags nttLog ⟨G.w2, G.w3⟩ w2 b2 coins.secondSwitch
  let (third, w4, b4) ← proveLater H tags nttLog ⟨G.w3, G.w4⟩ w3 b3 coins.thirdSwitch
  let (base, ending) ← proveBaseLine H tags G.w4 w4 b4 coins.base
  some (⟨second, third, base⟩, ending)

private def encBody (p : Col) : List UInt8 := p.words.flatMap Fp.toBytes ++ p.salt.toList ++ p.path.flatMap (·.toList)
private def encFold (p : FoldP) : List UInt8 := p.maskSum.toBytes ++ p.rounds.flatMap (fun (a, b) => a.toBytes ++ b.toBytes)
private def encLater (p : LaterP) : List UInt8 := p.nextRoot.toList ++ encFold p.fold ++
  p.cols.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.col)
private def encBase (p : BaseP) : List UInt8 := p.maskRoot.toList ++ p.maskTarget.toBytes ++
  (p.msg ++ p.pads).flatMap Fp2.toBytes ++
  p.cols.flatMap (fun c => le64 (UInt64.ofNat c.pos) ++ encBody c.data ++ encBody c.mask)

def encodeSuffix (p : LaterTail) : List UInt8 := encLater p.second ++ encLater p.third ++ encBase p.base

def encodeJointTower (first : LaterP) (tail : LaterTail) : List UInt8 := jointMagic ++ encLater first ++ encodeSuffix tail

/-- Generate all four J rungs from the one committed witness and its
separate fresh coin slices. Verify the exact encoded bytes, including
both the installed first-rung check and the terminal absorb. -/
def produceJointTower (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins) : Option (List UInt8 × Tr) := do
  let g := C.geo
  guard (source.oracle.shape = g.src ∧ g.src.role = .joint ∧ claims ≠ [])
  let (_, child, ws) ← bindJoint H C.kJoint g C.evalSites outer source.oracle.root claims
  let (target, terms) ← claimBatch g.src.rowVars g.src.width true [(0, claims.map fun c => (c.terms, c.value))] ws
  let coeff ← initialWeights g.src terms
  let start := fun sum => do
    let head := (child.absorbFp2 H (ascii "joint-classifier-fold-target") [target]).absorbFp2 H
      (ascii "joint-classifier-fold-mask-sum") [sum]
    let (eps, t) ← drawField H head true
    some (eps, sum.add (eps.mul target), t)
  let (fold, s) ← ProverFold.proveMaskedFold H g.src coeff source.source.data source.source.pads
    (source.source.u.take g.src.maskWords) start
  let w2 ← afterSwitch H tags source g.later.w2 s coins.firstSwitch
  let beforeCols := s.tr.absorb H (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList
  let (positions, _) ← beforeCols.challengeIndices H g.src.checks g.src.domain
  let columns ← openAt source positions
  let first : LaterP := ⟨w2.oracle.root, fold, columns⟩
  let b2 ← firstJoint H tags C claims child ws source.oracle.root first
  let (tail, _) ← proveSuffix H tags C.nttLog g.later w2 b2 coins
  let bytes := encodeJointTower first tail
  let ending ← jointVerifyX H tags C outer source.oracle.root claims bytes
  some (bytes, ending)

/-! Local BASE fixture with real committed inputs, column positions and
masked responses. It is not an installed-geometry full J test. -/
private def d (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def h (q : HIn) : Dig := d (q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31)
private def tags : Role → MTag := fun _ => .legacy
private def fp (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def baseFixture (wrong : Bool) : Option (ℕ × ℕ) := do
  let s : Shp := ⟨.w4, 1, 2, 1, 1, 3⟩
  let data ← commitSource h tags s ⟨[fp 2, fp 5], [fp 7], []⟩ (fun i => d (UInt8.ofNat i))
  let b : Batch := ⟨1, 2, [Fp2.one, Fp2.zero], if wrong then fp 3 else fp 2, Tr.new h [], true⟩
  let (proof, _) ← proveBaseLine h tags s data b ⟨[fp 11, fp 13], [fp 17], fun i => d (UInt8.ofNat i + 11)⟩
  some (proof.msg.length, proof.cols.length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem baseLine_fixture : baseFixture false = some (2, 1) ∧ baseFixture true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises alter := alter = false
  honestAccepts alter := baseFixture alter = some (2, 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, baseLine_fixture.1⟩

/-! All four rungs on a small admissible geometry. This tests the entire
J byte path and all replay equations, not the deployed 3B dimensions. -/
private def toyLater : LaterGeo := ⟨⟨.w2, 2, 8, 1, 1, 4⟩, ⟨.w3, 2, 8, 1, 1, 4⟩, ⟨.w4, 1, 16, 1, 1, 5⟩⟩
private def toyJointCfg : JointCfg := ⟨⟨⟨.joint, 2, 8, 1, 1, 4⟩, toyLater⟩, 1, d 23, 5⟩
private def toyCoins : TowerCoins :=
  let middle := fun salt : UInt8 =>
    (⟨[fp 21, fp 23, fp 27], [fp 31, fp 33], [fp 37, fp 39, fp 41, fp 43], fun i => d (salt + UInt8.ofNat i)⟩ : ProverCommit.SwitchCoins)
  ⟨middle 45, middle 65, ⟨[fp 51, fp 53, fp 57], [fp 59], [], fun i => d (85 + UInt8.ofNat i)⟩,
    ⟨(List.range 16).map (fun i => fp (71 + UInt64.ofNat i)), [fp 97], fun i => d (115 + UInt8.ofNat i)⟩⟩

def miniatureJointRead (keyed : Bool) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let cfg := toyJointCfg
  let src ← commitJointSource h tags cfg [Fp.new 3, Fp.new 5] [fp 7, fp 11, fp 13, fp 17]
    (fun i => d (141 + UInt8.ofNat i)) ((List.range 16).map fun i => Fp.new (UInt64.ofNat (i + 1)))
  let outer := if keyed then Tr.newTagged h (ascii "toy J outer") (d 167) else Tr.new h (ascii "toy J outer")
  let claims : List SiteJ := [⟨true, some 0, Fp2.one, [⟨0, 0, 0, Fp2.one, some []⟩]⟩]
  let (raw, _) ← produceJointTower h tags cfg src claims outer toyCoins
  let (first, tail) ← decodeJoint cfg.geo raw
  some (raw.length, first.fold.rounds.length, tail.second.fold.rounds.length, tail.third.fold.rounds.length, tail.base.cols.length)

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2000000 in
theorem miniatureJoint_roundTrip :
    miniatureJointRead true = some (1624, 1, 1, 1, 1) ∧ miniatureJointRead false = none := by
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.ProverTower
