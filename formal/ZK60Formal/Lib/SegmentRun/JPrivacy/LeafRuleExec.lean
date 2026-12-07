/-
Leaf-rule-generic twins of the executable verifiers on the deployed Profile J path (part 1 of 4).

Profile J v2 (D109) changes only the Merkle leaf of a committed column: v1 hashes the column and then the digest with
the salt (`saltLeaf H tag (colDigest H tag col) salt`, two queries), v2 hashes the salt and the column bytes in one
keyed query (`ExecMerkleSalted.saltedColLeaf`). Every definition between that leaf and the deployed `prove` therefore
changes at v2. This file and its three successors (`LeafRuleProver`, `LeafRuleRun`, `DeployedV2`) restate that
definitional spine once, generic in a `LeafRule`, and instantiate it at `lrV2`.

The spine was computed from the environment (every definition reachable from `jDeployedShieldProtocol` whose value
reaches `saltLeaf`, `colDigest`, `MerkleEnc.leafDigest` or `merkleEncB`): 138 constants in 36 modules. Every other
definition is reused unchanged. Each twin below has the body of its original, with the leaf replaced by
`lr.leaf H tag salt (colBytes col)` and every spine call replaced by its twin; structure values are restated with
`{ original with field := twin }` so that the fields off the spine stay the original's.

This file: the leaf rules; the Merkle column check; the PCS and mask opening verifiers (`ExecOpening`,
`ExecOpeningM`, `ExecOpeningBlock`); the stage and block verifier parameters (`StageVerifyExec`, `BlockW16U1Cover`,
`RunBlkU1Spec`, `JRunInst`, `RunShieldInstP`); the B6b tower verifiers (`B6bTowerExec`, `B6bFirstExec`); the block
tower step and interface (`JBlockVerify`, `JRunBridge`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecMerkleSalted
import ZK60Formal.B6bFirstExec
import ZK60Formal.StageVerifyExec
import ZK60Formal.RunShieldInstP
import ZK60Formal.JRunInst
import ZK60Formal.JRunBridge
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec

open ZK60 ZK60.Exec

/-! ## 1. Leaf rules -/

/-- **A Merkle leaf rule**: the leaf digest of a committed column from the oracle, the tag keys, the column's salt and
the column's bytes (`colBytes`, or the raw payload bytes the retained-frontier reader hashes). -/
structure LeafRule where
  leaf : (HIn → Dig) → MTag → Dig → List UInt8 → Dig

/-- **Profile J v1**: `salt_leaf_keyed(hash_column_keyed(bytes), salt)` (two queries). -/
def lrV1 : LeafRule := ⟨fun H tag s b => saltLeaf H tag (H ⟨tag.col, b⟩) s⟩

/-- **Profile J v2 (D109)**: one keyed query `H(tag.leaf; salt ‖ bytes)`. -/
def lrV2 : LeafRule := ⟨fun H tag s b => H ⟨tag.leaf, s.toList ++ b⟩⟩

section Leaf

variable (lr : LeafRule) (H : HIn → Dig)

/-- The leaf of column `col` with salt `salt` under rule `lr`. -/
def colLeafR (tag : MTag) (col : List Fp) (salt : Dig) : Dig := lr.leaf H tag salt (colBytes col)

/-- Twin of `ExecMerkle.verifyColumn`. -/
def verifyColumnR (tag : MTag) (depth rows : ℕ) (root : Dig) (j : ℕ) (col : List Fp) (salt : Dig)
    (path : List Dig) : Bool :=
  decide (path.length = depth) && decide (col.length = rows)
    && verifyPath H tag root j (colLeafR lr H tag col salt) path

end Leaf

/-- At v1 the leaf is the existing two-query leaf. -/
theorem colLeafR_v1 (H : HIn → Dig) (tag : MTag) (col : List Fp) (salt : Dig) :
    colLeafR lrV1 H tag col salt = saltLeaf H tag (colDigest H tag col) salt := rfl

/-- At v2 the leaf is the D109 single-query leaf. -/
theorem colLeafR_v2 (H : HIn → Dig) (tag : MTag) (col : List Fp) (salt : Dig) :
    colLeafR lrV2 H tag col salt = saltedColLeaf H tag salt col := rfl

/-- At v1 the column check is the existing one. -/
theorem verifyColumnR_v1 (H : HIn → Dig) (tag : MTag) (depth rows : ℕ) (root : Dig) (j : ℕ) (col : List Fp)
    (salt : Dig) (path : List Dig) :
    verifyColumnR lrV1 H tag depth rows root j col salt path = verifyColumn H tag depth rows root j col salt path :=
  rfl

/-- At v2 the column check is the D109 `verifyColumnSalted`. -/
theorem verifyColumnR_v2 (H : HIn → Dig) (tag : MTag) (depth rows : ℕ) (root : Dig) (j : ℕ) (col : List Fp)
    (salt : Dig) (path : List Dig) :
    verifyColumnR lrV2 H tag depth rows root j col salt path =
      verifyColumnSalted H tag depth rows root j col salt path := rfl

/-! ## 2. PCS and mask opening verifiers -/

section Open

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

/-- Twin of `ExecOpening.colsCheck`. -/
def colsCheckR (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) :
    List OCol → List ℕ → Option PcsErr
  | (j, col, salt, path) :: cs, wj :: ws =>
    if j ≠ wj then some (.colIndex j wj)
    else if col.length ≠ rows then some .colLen
    else if verifyPath H tag root j (colLeafR lr H tag col salt) path = false then some (.merkle j)
    else match firstBad col 0 rhos (evAt j) with
      | some g => some (.colVec j g)
      | none => colsCheckR root rows rhos evAt cs ws
  | _, _ => none

/-- Twin of `ExecOpening.pcsVerify`. -/
def pcsVerifyR (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ)
    (claims : List ZClaim) (op : OpeningZk) (t : Tr) : Except PcsErr Tr :=
  if cmLogCols ≠ prm.logCols then .error .logCols
  else if prm.qPad < prm.nQ then .error .fewPads
  else match badPath (Nat.log2 prm.nn) op.columns with
  | some at_ => .error (.pathLen at_)
  | none =>
    let groups := groupZclaims claims rows prm.logCols
    if op.groupVecs.length ≠ groups.length then .error .nGroups
    else
      let r := zkRhosAux H rows groups t
      match groupCheck prm.n prm.qPad 0 (groups.map (·.1)) r.2.1 op.groupVecs with
      | some e => .error e
      | none =>
        let t1 := absorbVecs H op.groupVecs r.2.2
        if op.proxVec.length ≠ prm.n + prm.qPad then .error .proxLen
        else
          let t2 := t1.absorbFp2 H pcsProxLabel op.proxVec
          match t2.challengeIndices H prm.nQ prm.nn with
          | none => .error .indices
          | some (idx, t3) =>
            if op.columns.length ≠ idx.length then .error .nCols
            else match colsCheckR lr H tag root rows r.1 (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec]))
                op.columns idx with
              | some e => .error e
              | none => .ok t3

/-- Twin of `ExecOpening.w16r2OpenCheck`. -/
def w16r2OpenCheckR : Dig → ℕ → ℕ → List ZClaim → OpeningZk → Tr → Except PcsErr Tr :=
  pcsVerifyR lr H tag w16r2Prm (cosetPt (rootFp 15)) (colEncLag (rootFp 14) (2 ^ 14) 280)

/-- Twin of `ExecOpeningM.mColsCheck`. -/
def mColsCheckR (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) :
    List OCol → List ℕ → Option MErr
  | (j, col, salt, path) :: cs, wj :: wjs =>
    if j ≠ wj then some (.colIndex j)
    else if col.length ≠ 2 * S + 4 then some (.colLen j)
    else if path.length ≠ 12 then some (.pathLen j)
    else if verifyPath H tag root j (colLeafR lr H tag col salt) path = false then some (.merkle j)
    else
      let e := mEnc ω512 ws q prox (cosetPt ω4096 j)
      if mProdAcc S col e.1 ≠ e.2.1 then some (.product j)
      else if mProxAcc S col rs ≠ e.2.2 then some (.prox j)
      else mColsCheckR ω512 ω4096 root S ws q prox rs cs wjs
  | _, _ => none

/-- Twin of `ExecOpeningM.maskVerify`. -/
def maskVerifyR (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List MaskFunctional) (op : MaskOpening) (t : Tr) :
    Except MErr Tr :=
  let r0 := t.challengeFp2 H
  let cw := combinedWeights S fs r0.1
  if op.q.length ≠ 2 * mMsg then .error .qLen
  else if ((op.q.getD 0 Fp2.zero).add (op.q.getD mMsg Fp2.zero)).mulBase (Fp.new (UInt64.ofNat mMsg)) ≠ cw.2
    then .error .sum
  else
    let r1 := (r0.2.absorbFp2 H maskQLabel op.q).challengeFp2Vec H (2 * S + 2)
    if op.prox.length ≠ 2 * mMsg then .error .proxLen
    else
      match (r1.2.absorbFp2 H maskProxLabel op.prox).challengeIndices H mQ mDom with
      | none => .error .indices
      | some (idx, t5) =>
        if op.columns.length ≠ idx.length then .error .nCols
        else match mColsCheckR lr H tag ω512 ω4096 root S cw.1 op.q op.prox r1.1 op.columns idx with
          | some e => .error e
          | none => .ok t5

/-- Twin of `ExecOpeningM.w16r2MCheck`. -/
def w16r2MCheckR : Dig → ℕ → List MaskFunctional → MaskOpening → Tr → Except MErr Tr :=
  maskVerifyR lr H tag (rootFp 9) (rootFp 12)

end Open

section Fields

variable (lr : LeafRule) (tag : MTag)

/-- Twin of `ExecOpeningBlock.maskField`. -/
def maskFieldR (S : ℕ) (H : HIn → Dig) (root : Dig) (fs : List Block.MaskFunctional) (mo : Block.MaskOpening)
    (t : Tr) : Except String Tr :=
  mapErr (mErrMsg mo) (w16r2MCheckR lr H tag root S (fs.map toMF) (toMO mo) t)

/-- Twin of `ExecOpeningBlock.pcsField`. -/
def pcsFieldR (rowsOf : Block.Cm → ℕ) (H : HIn → Dig) (cm : Block.Cm) (root : Dig) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t : Tr) : Except String Tr :=
  mapErr (pcsErrMsg o (groupZclaims (cl.map toZClaim) (rowsOf cm) 14).length (Nat.log2 w16r2Prm.nn))
    (w16r2OpenCheckR lr H tag root (rowsOf cm) 14 (cl.map toZClaim) (toOZ o) t)

/-- Twin of `StageVerifyExec.pcsAt`. -/
def pcsAtR (logN lr' q : ℕ) (H : HIn → Dig) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim)
    (o : Block.OpeningZk) (t : Tr) : Except String Tr :=
  mapErr (pcsErrMsg o (groupZclaims (cl.map toZClaim) rows logN).length (logN + lr'))
    (pcsVerifyR lr H tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr'))) (colEncLag (rootFp logN) (2 ^ logN) q)
      root rows logN (cl.map toZClaim) (toOZ o) t)

end Fields

/-! ## 3. Stage and block verifier parameters -/

section Params

open ZK60.Exec.StageV

variable (lr : LeafRule) (tag : MTag)

/-- Twin of `StageV.incVAt`: the three opening-check fields at rule `lr`. -/
def incVAtR (pub : IncPub) (geo : IncGeo) (blk ed : Block.Dim) (lr' elr q eq : ℕ) : IncV :=
  { incVAt tag pub geo blk ed lr' elr q eq with
    maskVerify := maskFieldR lr tag 4
    pcsVerify := fun H cm root cl o t =>
      pcsAtR lr tag pub.lt lr' q H root
        (match cm with | .a => (incLay pub geo.bLogN).aRows | _ => (incLay pub geo.bLogN).hRows) cl o t
    epVerify := fun H root cl o t => pcsAtR lr tag pub.epLogN elr eq H root geo.epRows cl o t }

/-- Twin of `StageV.outcVAt`: the three opening-check fields at rule `lr`. -/
def outcVAtR (pub : OutcPub) (geo : OutcGeo) (blk bd : Block.Dim) (stageIndex lr' blr q bq : ℕ) : OutcV :=
  { outcVAt tag pub geo blk bd stageIndex lr' blr q bq with
    maskVerify := maskFieldR lr tag 8
    pcsVerify := fun H cm root cl o t =>
      pcsAtR lr tag pub.lt lr' q H root
        (match cm with | .a => (outcLay pub geo.bLogN).aRows | _ => (outcLay pub geo.bLogN).hRows) cl o t
    bVerify := fun H root cl o t => pcsAtR lr tag geo.bLogN blr bq H root geo.bRows cl o t }

/-- Twin of `ProtocolClassify.shdP_incV`. -/
def shdP_incVR (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) : IncV :=
  incVAtR lr tag (ZK60.ProtocolClassify.shdP_incPub Rp embDigest embFold) (ZK60.ProtocolClassify.shdP_incGeo bInRow)
    ZK60.ProtocolClassify.shdP_stgDim ZK60.ProtocolClassify.shdP_epDim 2 3 256 256

/-- Twin of `ProtocolClassify.shdP_outcV`. -/
def shdP_outcVR (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (wDigest : Dig)
    (bOutRow v : ℕ) : OutcV :=
  outcVAtR lr tag (ZK60.ProtocolClassify.rcVerdict (ZK60.ProtocolClassify.shdP_outcPub Rp wDigest) v)
    (ZK60.ProtocolClassify.shdP_outcGeo bOutRow) ZK60.ProtocolClassify.shdP_stgDim Exec.Block.R13.blkDim 27 2 2 256 256

/-- Twin of `BlockW16U1Cover.covParamsW16` (= `ProtocolClassify.shdU1_blkParams`): the two opening-check fields at
rule `lr`. -/
def covParamsW16R (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Ly : ZK60.RunShape.Shield.ShieldLayer)
    (Pb : ZK60.Block.BlockPublic (ZK60.RunShape.Shield.shieldShape Ly)) : Block.BlockParams :=
  { ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 tag ioIn ioOut checkOpening Ly Pb with
    maskVerify := maskFieldR lr tag 23
    pcsVerify := pcsFieldR lr tag ZK60.Exec.Block.Join.W16U1.Cover.covRowsW16 }

open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape zeroPub) in
open ZK60.RunShape.ShieldU1 (shieldExportU1) in
open ZK60.Block (BlockPublic) in
/-- Twin of `ProtocolClassify.shdU1_Pk0`. -/
noncomputable def shdU1_Pk0R (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (k : ℕ) : Block.BlockParams := by
  classical
  exact match shieldExportU1[min k 25]?, Rp.blks[min k 25]? with
    | some Ly, some b =>
        if hcal : b.cal = shieldCal Ly then
          covParamsW16R lr tag ioIn ioOut checkOpening Ly
            (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub)
        else
          covParamsW16R lr tag ioIn ioOut checkOpening Ly (zeroPub (shieldShape Ly))
    | _, _ =>
        let Ly0 : ShieldLayer := ⟨7, 7, 16, 8, 20, 848, 1716, 3⟩
        covParamsW16R lr tag ioIn ioOut checkOpening Ly0 (zeroPub (shieldShape Ly0))

/-- Twin of `J.Run.jPk`. -/
noncomputable def jPkR (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) : Block.BlockParams :=
  ZK60.J.Run.jNoLeg (shdU1_Pk0R lr tag ioIn ioOut checkOpening Rp k)

end Params

/-! ## 4. The B6b tower verifiers -/

section Tower

open ZK60.B6b.TowerExec

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- Twin of `B6bTowerExec.authenticate`. -/
def authenticateR (s : Shp) (root : Dig) (pos : ℕ) (c : Col) : Bool :=
  decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
    && c.words.all (fun w => decide (w.v.toNat < P64.toNat))
    && verifyColumnR lr H (tags s.role) s.codeLog s.lanes root pos c.words c.salt c.path

/-- Twin of `B6bTowerExec.laterCols`. -/
def laterColsR (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticateR lr H tags T.src root x.1 x.2.col = true)
    let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
    pure (x.1, fu.1, fu.2)

/-- Twin of `B6bTowerExec.replay`. -/
def replayR (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Option Batch := do
  guard (p.fold.rounds.length = T.src.rowVars)
  guard (b.width = T.src.width ∧ b.rows = T.src.rows)
  guard (canon p.fold.maskSum = true)
  let (eps, t) ← drawField H (laterT0 H T root b p) b.allowZero
  guard (b.weights.length = T.src.rows * T.src.width)
  let (point, ptarget, t, coeff) ←
    foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t (padded T.src b.weights)
  let (pos, t) ← (t.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
    H T.src.checks T.src.domain
  guard (pos.length = p.cols.length)
  let gens ← laterColsR lr H tags T root point pos p.cols
  let (sc, dtarget, pairs, t) ← draws H (laterT3 H t ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens
    b.allowZero
  let w ← generatorWeights nttLog T.src T.src.maskWords T.nxt pairs
  pure ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w coeff point sc eps, dtarget, t, b.allowZero⟩

/-- Twin of `B6bTowerExec.verifyBase`. -/
def verifyBaseR (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : Option Tr := do
  guard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width)
  guard (canon p.maskTarget = true)
  let t := b.tr.absorb H (ascii "b6b-base-geometry") s.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") p.maskRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-base-targets") [b.target, p.maskTarget]
  let (lam, t) ← drawField H t b.allowZero
  guard (p.msg.length = s.width ∧ p.pads.length = s.pads)
  guard ((p.msg ++ p.pads).all canon = true)
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") p.msg
  let t := t.absorbFp2 H (ascii "b6b-base-masked-pads") p.pads
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = p.cols.length)
  guard (p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg)
  let _ ← (List.zip pos p.cols).mapM fun (q, c) => do
    guard (q = c.pos)
    guard (authenticateR lr H tags s root q c.data = true)
    guard (authenticateR lr H tags (s.withRole .baseMask) p.maskRoot q c.mask = true)
    let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
    let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
    let r ← generatorAt p.msg p.pads s.codeLog q
    guard ((d.mul lam).add m = r)
    pure ()
  pure t

/-- Twin of `B6bTowerExec.laterChain`. -/
def laterChainR (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) : Option Tr := do
  let b3 ← replayR lr H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second
  let b4 ← replayR lr H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third
  verifyBaseR lr H tags G.w4 p.third.nextRoot b4 p.base

end Tower

section TowerTop

open ZK60.B6b.TowerExec

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- Twin of `B6bTowerExec.towerVerify`. -/
def towerVerifyR {FP : Type} (C : BlockCfg) (first : FirstBlock FP) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) : Option Tr := do
  let (fp, tail) ← decodeTower C.later (first.decode aRoot hRoot) bytes
  let (trial, parent, ws) ← bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero
  let b2 ← first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp
  let terminal ← laterChainR lr H tags C.nttLog C.later (first.w2Root fp) b2 tail
  pure (absorbTerminal H trial terminal)

/-- Twin of `B6bTowerExec.jointVerify`. -/
def jointVerifyR (C : JointCfg) (first : FirstJoint) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) : Option Tr := do
  let (fr, tail) ← decodeJoint C.geo bytes
  let (trial, child, ws) ← bindJoint H C.kJoint C.geo C.evalSites outer root sites
  let b2 ← first child ws root fr
  let terminal ← laterChainR lr H tags C.nttLog C.geo.later fr.nextRoot b2 tail
  pure (absorbTerminal H trial terminal)

/-- Twin of `B6bFirstExec.srcCols`. -/
def srcColsR (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticateR lr H tags s root x.1 x.2.col = true)
    let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
    pure (x.1, fu.1, fu.2)

/-- Twin of `B6bFirstExec.firstJoint`. -/
def firstJointR (C : JointCfg) (sites : List SiteJ) : FirstJoint := fun child ws root fr => do
  let s := C.geo.src
  guard (sites ≠ [])
  let (tgt, ts) ← claimBatch s.rowVars s.width true [(0, sites.map fun c => (c.terms, c.value))] ws
  guard (fr.fold.rounds.length = s.rowVars)
  guard (canon fr.fold.maskSum = true)
  let t := (child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
    (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
  let (eps, t) ← drawField H t true
  let (point, ptarget, t, _) ← foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t []
  let t := t.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = fr.cols.length)
  let gens ← srcColsR lr H tags s root point pos fr.cols
  firstBatchW H C.nttLog s s.maskWords C.geo.later.w2 (jointT3 H t ptarget gens)
    (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true

/-- Twin of `B6bFirstExec.jointVerifyX`. -/
def jointVerifyXR (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ) (bytes : List UInt8) : Option Tr :=
  jointVerifyR lr H tags C (firstJointR lr H tags C sites) outer root sites bytes

/-- Twin of `B6bFirstExec.oldCols`. -/
def oldColsR (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticateR lr H tags G.a aRoot x.1 x.2.a = true)
    guard (authenticateR lr H tags G.h hRoot x.1 x.2.h = true)
    let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
      (x.2.a.words ++ x.2.h.words)
    pure (x.1, fu.1, fu.2)

/-- Twin of `B6bFirstExec.firstBlockReplay`. -/
def firstBlockReplayR (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig)
    (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) : Option Batch := do
  guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true)
  let k := G.k
  let (tgt, ts) ← claimBatch k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws
  guard (p.fold.rounds.length = k)
  guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width)
  guard (canon p.fold.maskSum = true)
  let (eps, t) ← some ((firstStartT H G (firstT0 H kOpen G parent) aRoot hRoot tgt p.fold.maskSum).challengeFp2 H)
  guard (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false))
  let (point, ptarget, t, _) ← foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t []
  let (pos, t) ← (t.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H
    G.a.checks G.a.domain
  guard (pos.length = p.cols.length)
  let gens ← oldColsR lr H tags G aRoot hRoot point pos p.cols
  firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t ptarget gens) (ascii "b6b-w2-bat-weights") eps ptarget point ts gens
    allowZero

/-- Twin of `B6bFirstExec.firstBlock`. -/
def firstBlockR (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) : FirstBlock FirstRungP where
  decode := expand
  w2Root := FirstRungP.w2Root
  replay := firstBlockReplayR lr H tags G kOpen nttLog allowZero src

end TowerTop

/-! ## 5. The block tower step and interface -/

section Block

open ZK60.J.Blk

variable (lr : LeafRule) (H : HIn → Dig)

/-- Twin of `J.Blk.towerStep`. -/
def towerStepR {SrcC FP : Type} (J : JParams SrcC FP) (aRoot hRoot : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) : Option Tr := do
  let (hs, bal) ← splitLast hc
  guard (balanceOk bal = true)
  let sc ← J.srcEval ac hs bal
  towerVerifyR lr H J.tags J.cfg (J.first sc) t aRoot hRoot (ac.map Block.ZClaim.value)
    (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes

/-- Twin of `J.Run.jBlockTower`. -/
def jBlockTowerR {SrcC FP : Type} (tags : ZK60.B6b.TowerExec.Role → MTag) (cfg : ZK60.B6b.TowerExec.BlockCfg)
    (first : SrcC → ZK60.B6b.TowerExec.FirstBlock FP) :
    ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8) where
  geom := ZK60.B6b.blockTowerV2
  bind outer roots cl :=
    (ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer roots.1 roots.2 cl.2.1 cl.2.2 cfg.allowZero).map
      fun r => (r.1, (cl.1, r.2.1, r.2.2, r.1))
  rungs cs roots bytes := do
    let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower cfg.later ((first cs.1).decode roots.1 roots.2) bytes
    let b2 ← (first cs.1).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later cs.2.1) cs.2.2.1 roots.1 roots.2 fp
    let terminal ← laterChainR lr H tags cfg.nttLog cfg.later ((first cs.1).w2Root fp) b2 tail
    pure (cs.1, cs.2.1, cs.2.2.1, terminal)
  absorbTerminal parent cs := ZK60.B6b.TowerExec.absorbTerminal H parent cs.2.2.2

end Block

/-! ## 6. Non-vacuity: the two rules give different leaves, and v2 is one query -/

/-- A toy oracle reading the key's presence, the message length and the first byte. -/
def toyH (q : HIn) : Dig :=
  ⟨List.replicate 31 (UInt8.ofNat q.msg.length) ++ [q.msg.headD 0 + (if q.key.isSome then 1 else 0)], by simp⟩

/-- An all-`b` digest. -/
def toyDig (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩

/-- **Fixture.** On one column and salt the v1 and v2 leaves differ (the v2 query is `32 + 8` bytes long, the v1
outer query `64`), and the v2 leaf is the single query of the salt and the column bytes. -/
theorem leafRule_fixture :
    colLeafR lrV1 toyH MTag.legacy [Fp.zero] (toyDig 1) ≠ colLeafR lrV2 toyH MTag.legacy [Fp.zero] (toyDig 1) ∧
      colLeafR lrV2 toyH MTag.legacy [Fp.zero] (toyDig 1) =
        toyH ⟨MTag.legacy.leaf, (toyDig 1).toList ++ colBytes [Fp.zero]⟩ := by
  refine ⟨?_, rfl⟩
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises s := s = toyDig 1
  honestAccepts s :=
    colLeafR lrV1 toyH MTag.legacy [Fp.zero] s ≠ colLeafR lrV2 toyH MTag.legacy [Fp.zero] s ∧
      colLeafR lrV2 toyH MTag.legacy [Fp.zero] s = toyH ⟨MTag.legacy.leaf, s.toList ++ colBytes [Fp.zero]⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨toyDig 1, rfl, leafRule_fixture⟩

end ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
