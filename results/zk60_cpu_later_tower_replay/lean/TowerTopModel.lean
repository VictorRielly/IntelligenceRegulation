import TowerFirstAtSource
import TowerLaterSchedule

set_option autoImplicit false
set_option Elab.async false

namespace TowerFold

open ZK60.Exec (Dig HIn Tr MTag Fp2)
open ZK60.B6b.TowerExec (Role BlockCfg BlockSrc FirstRungP WTerm bindBlock decodeTower
  context absorbTerminal)
open ZK60.J.Blk (laterV2)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 towerVerifyR firstBlockR laterChainR)

def boundClaims (H : HIn → Dig) (key : Dig) (outer : Tr) (aRoot hRoot : Dig) (src : BlockSrc) :
    Option (Tr × Dig × Fp2 × List WTerm) := do
  let (trial, parent, draws) ← bindBlock H key outer aRoot hRoot (src.a.map Prod.snd) (src.h.map Prod.snd) true
  let (target, terms) ← sourceBatch src draws
  some (trial, parent, target, terms)

/-- The executable tower can use an already bound batch at the same transcript point. -/
theorem tower_verify_after_batch (H : HIn → Dig) (tags : Role → MTag)
    (key aRoot hRoot : Dig) (outer : Tr) (src : BlockSrc)
    (firstDecode : Dig → Dig → List UInt8 → Option FirstRungP) (bytes : List UInt8) :
    towerVerifyR lrV2 H tags (⟨laterV2, true, key, 21⟩ : BlockCfg)
        (firstBlockR lrV2 H tags (blockFirstGeometry key 21) key 21 true src firstDecode)
        outer aRoot hRoot (src.a.map Prod.snd) (src.h.map Prod.snd) bytes =
      (do
        let (first, tail) ← decodeTower laterV2 (firstDecode aRoot hRoot) bytes
        let (trial, parent, target, terms) ← boundClaims H key outer aRoot hRoot src
        let scalar ← firstScalar H (blockFirstGeometry key 21) key (context H key laterV2 parent)
          aRoot hRoot true target first.fold
        let w2 ← replayAfterScalar lrV2 H tags (blockFirstGeometry key 21) 21 true
          aRoot hRoot first terms scalar
        let ending ← laterChainR lrV2 H tags 21 laterV2 first.w2Root w2 tail
        some (absorbTerminal H trial ending)) := by
  simp only [towerVerifyR, firstBlockR, boundClaims, Option.bind_eq_bind, Option.bind_assoc]
  apply Option.bind_congr
  rintro ⟨first, tail⟩ _
  apply Option.bind_congr
  rintro ⟨trial, parent, draws⟩ _
  rw [first_replay_scalar_split]
  have rounds : (blockFirstGeometry key 21).k = 7 := by
    change ZK60.B6b.rowVars 76 = 7
    decide +kernel
  simp only [sourceBatch, rounds, show (blockFirstGeometry key 21).a.width = 1048576 from rfl,
    show (blockFirstGeometry key 21).a.rows = 36 from rfl, Option.bind_eq_bind, Option.bind_assoc]
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  rintro ⟨target, terms⟩ _
  rfl

#print axioms tower_verify_after_batch

end TowerFold
