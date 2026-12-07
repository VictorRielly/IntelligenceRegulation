/-
Wire the generated B6b witnesses into J8's actual J and /2 block
producer interfaces. A callback supplies source tables and coin slices,
not a tower proof, root mismatch, or claimed ending transcript.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledProducer
import ZK60Formal.Lib.SegmentRun.JHonest.ProverBlockTower
import ZK60Formal.JBlockInst

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBackend

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.B6b.TowerExec (BlockSrc FirstRungP FirstGeo Role SiteJ firstBlock)
open ZK60.J.Blk (JParams jParamsV2 jCfgV2 shpAV2 shpHV2)

def blockFirstGeometry (key : Dig) (nttLog : ℕ) : FirstGeo :=
  ⟨shpAV2, shpHV2, (jCfgV2 key nttLog).later.w2⟩

/-- Deploy the real compact decoder and executable first-rung replay.
No external first-rung verdict remains in the /2 block instance. -/
def blockVerifier (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (readClaims : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) : JParams BlockSrc FirstRungP :=
  let G := blockFirstGeometry key nttLog
  jParamsV2 P readClaims tags key nttLog (fun src =>
    firstBlock H tags G key nttLog true src (BlockFirstWire.decode H tags G))

structure JointSample where
  sourcePads : List Fp
  sourceU : List Fp2
  sourceSalt : ℕ → Dig
  switch : ProverTower.TowerCoins

/-- Both source operations use the installed J geometry and the same
privately committed packed rows. -/
def jointCommit (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : JointSample)
    (filled : List Fp) : Option ProverTower.Committed :=
  ProverTower.commitJointSource H tags (InstalledProducer.attachmentCfg key nttLog)
    coin.sourcePads coin.sourceU coin.sourceSalt filled

def jointOpen (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (coin : JointSample)
    (src : ProverTower.Committed) (claims : List SiteJ) (t : Tr) : Option (List UInt8) :=
  (ProverTower.produceJointTower H tags (InstalledProducer.attachmentCfg key nttLog) src claims t coin.switch).map Prod.fst

structure CommittedAH where
  a : ProverTower.Committed
  h : ProverTower.Committed

/-- The H source may depend on the real draws. The exact roots published
in the block header are checked before any first-rung generation. -/
def blockOpeners (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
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
        match ProverBlockTower.produceBlockTower H tags (blockFirstGeometry key nttLog) (jCfgV2 key nttLog)
            ah.a ah.h claims t coins with
        | some out => .ok out.1
        | none => .error "joint block witness tower refused"

/-! The module's fixture tests geometry, in particular the otherwise
easy-to-confuse H-only and A/H-union mask counts. -/
theorem blockGeometry_fixture (key : Dig) :
    (blockFirstGeometry key 21).uWords = 15 ∧ (blockFirstGeometry key 21).h.maskWords = 13 := by
  change (1 + 2 * ZK60.B6b.rowVars (shpAV2.rows + shpHV2.rows) = 15) ∧
    (1 + 2 * ZK60.B6b.rowVars shpHV2.rows = 13)
  decide

/-- Non-vacuity: the installed block geometry at the zero key; failure control: the H-only mask count is not the
A/H-union count, so the two cannot be confused. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Dig
  premises k := k = List.Vector.replicate 32 0
  honestAccepts k := ((blockFirstGeometry k 21).uWords = 15 ∧ (blockFirstGeometry k 21).h.maskWords = 13) ∧
    (blockFirstGeometry k 21).h.maskWords ≠ (blockFirstGeometry k 21).uWords

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, blockGeometry_fixture _, ?_⟩
  rw [(blockGeometry_fixture _).1, (blockGeometry_fixture _).2]
  decide

end ZK60.Lib.SegmentRun.JHonest.TowerBackend
