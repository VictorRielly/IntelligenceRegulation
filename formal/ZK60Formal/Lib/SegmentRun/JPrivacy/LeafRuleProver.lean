/-
Leaf-rule-generic twins of the honest commit and opening provers on the deployed Profile J path (part 2 of 4).

Same convention as `LeafRuleExec`: each twin has its original's body, the leaf replaced by the rule's leaf and every
spine call replaced by its twin. This file: the honest PCS and mask openers (`HonestOpenPcs`, `HonestOpenM`,
`HonestOpenFields`, `JHonest/OpeningBackends`); the retained-frontier compact writer and reader
(`JHonest/RetainedFrontier`, whose payload leaf hashes the raw column bytes); the B6b tower commit and prover
(`JHonest/ProverCommit`, `ProverTower`, `ProverBlockTower`, `BlockFirstWire`, `TowerBackend`).

At v2, `commitRowsWithR lrV2` has the leaf of the D109 `ProverCommitSalted.commitRowsWithS`
(`ExecMerkleSalted.saltedColLeaf`); the node queries are `H ((merkleEnc tag).nodeQ a b)` with the role's tag, so the
v2 tower node keys enter through `tags`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.Lib.SegmentRun.JHonest.OpeningBackends
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBackend

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity

/-! ## 1. Honest PCS and mask openings -/

section HonestOpen

open ZK60.HonestOpen

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-- Twin of `HonestOpen.leafAt`. -/
def leafAtR (T : Table) (j : ℕ) : Dig := colLeafR lr H tag (T.cols j) (T.salts j)

/-- Twin of `HonestOpen.rootOf`. -/
def rootOfR (depth : ℕ) (T : Table) : Dig := ZK60.Complete.treeRoot (merkleEnc tag) H depth (leafAtR lr H tag T)

/-- Twin of `HonestOpen.pathOf`. -/
def pathOfR (depth : ℕ) (T : Table) (j : ℕ) : List Dig :=
  ZK60.Complete.treePath (merkleEnc tag) H depth (leafAtR lr H tag T) j

/-- Twin of `HonestOpen.pcsProve`. -/
def pcsProveR (prm : PcsPrm) (depth : ℕ) (T : Table) (claims : List ZClaim) (t : Tr) : OpeningZk × Tr :=
  (⟨pVecs H prm T claims t, pProx H prm T claims t,
    (pIdx H prm T claims t).1.map (fun j => (j, T.cols j, T.salts j, pathOfR lr H tag depth T j))⟩,
    (pIdx H prm T claims t).2)

/-- Twin of `HonestOpen.bOpen`. -/
def bOpenR (prm : PcsPrm) (depth : ℕ) (T : Table) (cl : List Block.ZClaim) (t : Tr) : Block.OpeningZk × Tr :=
  (ofOZ (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).1, (pcsProveR lr H tag prm depth T (cl.map toZClaim) t).2)

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- Twin of `HonestOpen.maskProve`. -/
noncomputable def maskProveR (ω512 ω4096 : Fp) (M : MTable) (S : ℕ) (fs : List MaskFunctional) (t : Tr) :
    MaskOpening × Tr :=
  (⟨mQw H U hbij ω512 M S fs t, mPw H U hbij ω512 M S fs t,
    (mIdx H U hbij ω512 M S fs t).1.map (fun j => (j, mCol S (cosetPt ω4096) M j, M.salts j,
      pathOfR lr H tag 12 (mTab S (cosetPt ω4096) M) j))⟩,
    (mIdx H U hbij ω512 M S fs t).2)

/-- Twin of `HonestOpen.bMask`. -/
noncomputable def bMaskR (M : MTable) (S : ℕ) (fs : List Block.MaskFunctional) (t : Tr) :
    Block.MaskOpening × Tr :=
  (ofMO (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t).1,
    (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) M S (fs.map toMF) t).2)

end HonestOpen

section Backends

open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends

variable (lr : LeafRule)

/-- Twin of `OpeningBackends.pcsFrom`. -/
def pcsFromR (H : HIn → Dig) (tag : MTag) (g : CommitShape) (table : Table)
    (root : Dig) (cs : List Block.ZClaim) (t : Tr) : Except String Block.OpeningZk :=
  if g.depth < g.logN ∨ rootOfR lr H tag g.depth table ≠ root then .error "endpoint table root or rate differs"
  else .ok (bOpenR lr H tag ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ g.depth table cs t).1

/-- Twin of `OpeningBackends.maskRootOf`. -/
noncomputable def maskRootOfR (H : HIn → Dig) (tag : MTag) (slots : ℕ) (table : MTable) : Dig :=
  rootOfR lr H tag 12 (mTab slots (cosetPt (rootFp 12)) table)

/-- Twin of `OpeningBackends.maskFrom`. -/
noncomputable def maskFromR (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (table : MTable)
    (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) : Except String Block.MaskOpening :=
  if maskRootOfR lr H tag slots table ≠ root then .error "mask table root differs"
  else .ok (bMaskR lr H tag U hbij table slots fs t).1

/-- Twin of `OpeningBackends.endpointFrom`. -/
noncomputable def endpointFromR (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (shape : CommitShape)
    (t : StageTables) : EndpointAlgorithms :=
  ⟨⟨rootOfR lr H tag shape.depth t.a, maskRootOfR lr H tag slots t.m, fun ch => rootOfR lr H tag shape.depth (t.h ch)⟩,
    ⟨maskFromR lr H tag U hbij slots t.m, pcsFromR lr H tag shape t.a, fun ch => pcsFromR lr H tag shape (t.h ch)⟩⟩

/-- Twin of `OpeningBackends.tokenFrom`. -/
def tokenFromR (H : HIn → Dig) (tag : MTag) (V : ZK60.Exec.StageV.IncV) (endpoint : Table) :
    Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk :=
  pcsFromR lr H tag (CommitShape.ofStage V.pub.epLogN V.ed) endpoint

end Backends

/-! ## 2. The retained-frontier compact reader and writer -/

section Frontier

open ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open private Records Nodes sortedUnique nativeTake nativeDig node readParentLevel readRestored rdRecord packCandidate
  rdPosition from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

variable (lr : LeafRule)

/-- Twin of `RetainedFrontier.payloadLeaf` (the leaf of the raw column bytes `payload.take (8 * D.rows)`). -/
def payloadLeafR (H : HIn → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) : Except String Dig := do
  let (_, rest) ← match (rdMany rdFp D.rows) payload with
    | .ok p => .ok p
    | .error e => .error (if e = noncanonMsg then "noncanonical column word" else e)
  let (salt, ending) ← nativeDig rest
  if ending.isEmpty then
    pure (lr.leaf H tag salt (payload.take (8 * D.rows)))
  else
    .error "invalid column payload extent"

/-- Twin of `RetainedFrontier.readInitialLevel`. -/
def readInitialLevelR (H : HIn → Dig) (tag : MTag) (D : Columns)
    (selected : List ℕ) (wire : List UInt8) : Except String (Records × Nodes × List UInt8) :=
  selected.foldlM (fun a i => do
    let (payload, rest) ← nativeTake (8 * D.rows + 32) a.2.2
    let h ← payloadLeafR lr H tag D payload
    pure (a.1.insert i payload, a.2.1.insert (0, i) h, rest)) (∅, ∅, wire)

/-- Twin of `RetainedFrontier.expand`. -/
def expandR (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    Except String (List UInt8) := do
  let _ ← OutWire.jOutColumnsLimit D.count D.rows D.depth
  let (positions, rest) ← rdMany (rdPosition D) D.count wire
  let selected := sortedUnique positions
  let (records, tree, rest) ← readInitialLevelR lr H tag D selected rest
  let (_, tree, ending) ← (List.range D.depth).foldlM
    (fun a level => readParentLevel H tag level a) (selected, tree, rest)
  let actual ← node tree D.depth 0
  if !ending.isEmpty || actual ≠ root then .error "compact proof extent or commitment root differs" else
    let restored ← positions.mapM (readRestored D records tree)
    pure restored.flatten

/-- Twin of `RetainedFrontier.expandOut`. -/
def expandOutR (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (i : ℕ) (key compact : List UInt8) : Except String (List UInt8) := do
  let d ← match outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group"
  let root ← match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent"
  expandR lr H tag d root compact

/-- Twin of `RetainedFrontier.nativeRoot`. -/
def nativeRootR (H : HIn → Dig) (tag : MTag) (D : Columns) (native : List UInt8) : Except String Dig := do
  let ((i, raw, path), _) ← rdRecord D native
  let leaf ← payloadLeafR lr H tag D raw
  pure (foldPath H tag leaf i path)

/-- Twin of `RetainedFrontier.pack`. -/
def packR (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    Except String (List UInt8) := do
  let compact ← packCandidate D native
  let restored ← expandR lr H tag D root compact
  if restored = native then .ok compact else .error "native path or repeated column differs"

/-- Twin of `RetainedFrontier.packOut`. -/
def packOutR (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (i : ℕ) (ordinary : List UInt8) : Except String (List UInt8) := do
  let d ← match outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group"
  let clear := match i with
    | 0 => 2 * g.g.maskVec * 16
    | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
    | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16
  let extent ← OutWire.jOutColumnsLimit d.count d.rows d.depth
  let (head, native) ← nativeTake clear ordinary
  if native.length ≠ extent then .error "native opening length" else
    let root ← nativeRootR lr H tag d native
    let compact ← packR lr H tag d root native
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      pure (head ++ leBytes 4 compact.length ++ compact)

end Frontier

/-! ## 3. The B6b tower commit and prover -/

section Commit

open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open private vget wantMask treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

variable (lr : LeafRule)

/-- Twin of `ProverCommit.commitRowsWith`. -/
def commitRowsWithR (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows)
    (salts : ℕ → Dig) : Option OracleData := do
  guard (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true)
  let phys := physicalRows s uWords source
  guard (phys.length = s.lanes ∧ phys.all (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true)
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    colLeafR lr H tag (enc.map fun row => vget row i) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  let tree := treeLevels node (salts 0) s.codeLog nodes
  let root ← tree.getLast?.bind fun xs => xs[0]?
  some ⟨s, root, enc, salts, tree⟩

/-- Twin of `ProverCommit.commitRows`. -/
def commitRowsR (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := commitRowsWithR lr H tags s s.maskWords source salts

end Commit

section Tower

open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

variable (lr : LeafRule)

/-- Twin of `ProverTower.commitSource`. -/
def commitSourceR (H : HIn → Dig) (tags : Role → MTag) (g : Shp) (rows : ProverCommit.SourceRows)
    (salts : ℕ → Dig) : Option Committed :=
  (commitRowsR lr H tags g rows salts).map fun o => ⟨rows, o⟩

/-- Twin of `ProverTower.commitJointSource`. -/
def commitJointSourceR (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (pads : List Fp) (u : List Fp2) (salts : ℕ → Dig) (words : List Fp) : Option Committed :=
  commitSourceR lr H tags C.geo.src ⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ salts

/-- Twin of `ProverTower.afterSwitch`. -/
def afterSwitchR (H : HIn → Dig) (tags : Role → MTag) (before : Committed)
    (target : Shp) (st : ProverFold.RoundState) (coins : ProverCommit.SwitchCoins) : Option Committed := do
  let next ← ProverCommit.switchPack before.oracle.shape target st before.source.u coins
  commitSourceR lr H tags target next coins.salts

/-- Twin of `ProverTower.proveLater`. -/
def proveLaterR (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) : Option (LaterP × Committed × Batch) := do
  guard (data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width)
  let start := fun sum => do
    let t := laterT0 H T data.oracle.root batch ⟨data.oracle.root, ⟨sum, []⟩, []⟩
    let (eps, tr) ← drawField H t batch.allowZero
    some (eps, sum.add (eps.mul batch.target), tr)
  let (p, fold) ← ProverFold.proveMaskedFold H T.src batch.weights data.source.data data.source.pads
    (data.source.u.take T.src.maskWords) start
  let next ← afterSwitchR lr H tags data T.nxt fold coins
  let bound := fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList
  let (positions, _) ← bound.challengeIndices H T.src.checks T.src.domain
  let columns ← openAt data positions
  let proof : LaterP := ⟨next.oracle.root, p, columns⟩
  let b ← replayR lr H tags nttLog T data.oracle.root batch proof
  some (proof, next, b)

/-- Twin of `ProverTower.proveBaseLine`. -/
def proveBaseLineR (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (data : Committed)
    (batch : Batch) (coins : BaseCoins) : Option (BaseP × Tr) := do
  guard (data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
    batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads)
  guard (dot batch.weights data.source.data = batch.target)
  let mask ← commitSourceR lr H tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts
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
  let endTr ← verifyBaseR lr H tags s data.oracle.root batch proof
  some (proof, endTr)

/-- Twin of `ProverTower.proveSuffix`. -/
def proveSuffixR (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (G : LaterGeo)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) : Option (LaterTail × Tr) := do
  let (second, w3, b3) ← proveLaterR lr H tags nttLog ⟨G.w2, G.w3⟩ w2 b2 coins.secondSwitch
  let (third, w4, b4) ← proveLaterR lr H tags nttLog ⟨G.w3, G.w4⟩ w3 b3 coins.thirdSwitch
  let (base, ending) ← proveBaseLineR lr H tags G.w4 w4 b4 coins.base
  some (⟨second, third, base⟩, ending)

/-- Twin of `ProverTower.produceJointTower`. -/
def produceJointTowerR (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (source : Committed)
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
  let w2 ← afterSwitchR lr H tags source g.later.w2 s coins.firstSwitch
  let beforeCols := s.tr.absorb H (ascii "joint-classifier-w2-root-before-source-columns") w2.oracle.root.toList
  let (positions, _) ← beforeCols.challengeIndices H g.src.checks g.src.domain
  let columns ← openAt source positions
  let first : LaterP := ⟨w2.oracle.root, fold, columns⟩
  let b2 ← firstJointR lr H tags C claims child ws source.oracle.root first
  let (tail, _) ← proveSuffixR lr H tags C.nttLog g.later w2 b2 coins
  let bytes := encodeJointTower first tail
  let ending ← jointVerifyXR lr H tags C outer source.oracle.root claims bytes
  some (bytes, ending)

end Tower

section FirstWire

open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire
open private geometry plainRecord foldBytes wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable (lr : LeafRule)

/-- Twin of `BlockFirstWire.encode`. -/
def firstEncodeR (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (p : FirstRungP) :
    Option (List UInt8) := do
  guard (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k)
  guard (canon p.fold.maskSum && p.fold.rounds.all (fun (a,b) => canon a && canon b))
  guard (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h))
  let a ← (packR lr H (tags G.a.role) (geometry G.a) aRoot
    (p.cols.flatMap fun o => plainRecord o.pos o.a)).toOption
  let h ← (packR lr H (tags G.h.role) (geometry G.h) hRoot
    (p.cols.flatMap fun o => plainRecord o.pos o.h)).toOption
  let extent := G.a.checks * 8
  guard (a.take extent = h.take extent)
  some (magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ h.drop extent)

/-- Twin of `BlockFirstWire.decode`. -/
def firstDecodeR (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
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
  let a ← (expandR lr H (tags G.a.role) (geometry G.a) aRoot (header ++ pA)).toOption
  let h ← (expandR lr H (tags G.h.role) (geometry G.h) hRoot (header ++ pH)).toOption
  let (aColumns, leftA) ← rdMany (rdOpened G.a.cols) G.a.checks a
  let (hs, leftH) ← rdMany (rdOpened G.h.cols) G.h.checks h
  guard (leftA = [] ∧ leftH = [])
  guard (aColumns.map Opened.pos = ps ∧ hs.map Opened.pos = ps)
  some ⟨w2, f, List.zipWith (fun a h => ⟨a.pos, a.col, h.col⟩) aColumns hs⟩

end FirstWire

section BlockTower

open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower

variable (lr : LeafRule)

/-- Twin of `ProverBlockTower.commitA`. -/
def commitAR (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (salts : ℕ → Dig) :
    Option ProverTower.Committed :=
  commitSourceR lr H tags G.a ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, []⟩ salts

/-- Twin of `ProverBlockTower.commitH`. -/
def commitHR (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (data pads : List Fp) (u : List Fp2)
    (salts : ℕ → Dig) : Option ProverTower.Committed :=
  let rows : ProverCommit.SourceRows := ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩
  (commitRowsWithR lr H tags G.h G.uWords rows salts).map (fun o => ⟨rows, o⟩)

/-- Twin of `ProverBlockTower.produceBlockTower`. -/
def produceBlockTowerR (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg)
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
  let w2 ← commitSourceR lr H tags G.w2 w2data coins.firstSwitch.salts
  let t := st.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList
  let (ps, _) ← t.challengeIndices H G.a.checks G.a.domain
  let cols ← ps.mapM fun position => do
    let ac ← ProverCommit.opening a.oracle position
    let hc ← ProverCommit.opening h.oracle position
    some (⟨position, ac, hc⟩ : OldCol)
  let first : FirstRungP := ⟨w2.oracle.root, fold, cols⟩
  let b2 ← firstBlockReplayR lr H tags G C.kOpen C.nttLog C.allowZero claims anchor ws ar hr first
  let (tail, _) ← proveSuffixR lr H tags C.nttLog C.later w2 b2 coins
  let b ← firstEncodeR lr H tags G ar hr first
  guard (b.length < 2 ^ 32)
  let bytes := towerMagic ++ leBytes 4 b.length ++ b ++ ProverTower.encodeSuffix tail
  let first := firstBlockR lr H tags G C.kOpen C.nttLog C.allowZero claims (firstDecodeR lr H tags G)
  let endTr ← towerVerifyR lr H tags C first outer ar hr va vh bytes
  some (bytes, endTr)

end BlockTower

section Backend

open ZK60.Exec.Block ZK60.J
open ZK60.B6b.TowerExec (BlockSrc FirstRungP FirstGeo Role SiteJ)
open ZK60.J.Blk (JParams jParamsV2 jCfgV2)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend

variable (lr : LeafRule)

/-- Twin of `TowerBackend.blockVerifier`. -/
def blockVerifierR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    JParams BlockSrc FirstRungP :=
  let G := blockFirstGeometry key nttLog
  jParamsV2 P readClaims tags key nttLog (fun src =>
    firstBlockR lr H tags G key nttLog true src (firstDecodeR lr H tags G))

/-- Twin of `TowerBackend.jointCommit`. -/
def jointCommitR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : JointSample)
    (filled : List Fp) : Option ProverTower.Committed :=
  commitJointSourceR lr H tags (InstalledProducer.attachmentCfg key nttLog)
    coin.sourcePads coin.sourceU coin.sourceSalt filled

/-- Twin of `TowerBackend.jointOpen`. -/
def jointOpenR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : JointSample)
    (src : ProverTower.Committed) (claims : List SiteJ) (t : Tr) : Option (List UInt8) :=
  (produceJointTowerR lr H tags (InstalledProducer.attachmentCfg key nttLog) src claims t coin.switch).map Prod.fst

/-- Twin of `TowerBackend.blockOpeners`. -/
def blockOpenersR (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (getSources : Fp2 × Fp2 × Fp2 → Option CommittedAH)
    (mask : Dig → List Block.MaskFunctional → Tr → Except String Block.MaskOpening)
    (coins : ProverTower.TowerCoins) : OwnedBlock.Openers BlockSrc where
  mask := mask
  tower bga ar hr claims va vh t := do
    let ah ← match getSources bga with
      | some x => .ok x
      | none => .error "joint block sources unavailable at the actual draws"
    if ah.a.oracle.root ≠ ar ∨ ah.h.oracle.root ≠ hr then .error "joint block source root differs from header" else
      if claims.a.map Prod.snd ≠ va ∨ claims.h.map Prod.snd ≠ vh then
        .error "joint block source values differ from slot claims"
      else
        match produceBlockTowerR lr H tags (blockFirstGeometry key nttLog) (jCfgV2 key nttLog)
            ah.a ah.h claims t coins with
        | some out => .ok out.1
        | none => .error "joint block witness tower refused"

end Backend

/-! ## 4. Non-vacuity -/

/-- **Fixture.** The v2 payload leaf of a one-word column is the single query of the salt and the payload's column
bytes; a payload with a trailing byte is refused. -/
theorem payloadLeafR_fixture :
    payloadLeafR lrV2 toyH MTag.legacy ⟨1, 1, 0⟩ (List.replicate 8 0 ++ (toyDig 1).toList) =
        .ok (toyH ⟨MTag.legacy.leaf, (toyDig 1).toList ++ List.replicate 8 0⟩) ∧
      payloadLeafR lrV2 toyH MTag.legacy ⟨1, 1, 0⟩ (List.replicate 8 0 ++ (toyDig 1).toList ++ [0]) ≠
        .ok (toyH ⟨MTag.legacy.leaf, (toyDig 1).toList ++ List.replicate 8 0⟩) := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises s := s = toyDig 1
  honestAccepts s :=
    payloadLeafR lrV2 toyH MTag.legacy ⟨1, 1, 0⟩ (List.replicate 8 0 ++ s.toList) =
        .ok (toyH ⟨MTag.legacy.leaf, s.toList ++ List.replicate 8 0⟩) ∧
      payloadLeafR lrV2 toyH MTag.legacy ⟨1, 1, 0⟩ (List.replicate 8 0 ++ (toyDig 1).toList ++ [0]) ≠
        .ok (toyH ⟨MTag.legacy.leaf, (toyDig 1).toList ++ List.replicate 8 0⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨toyDig 1, rfl, payloadLeafR_fixture⟩

end ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver
