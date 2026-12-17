/-
Tower completeness at any Merkle leaf rule, part 10: `TowerJointTower` with the leaf generic.

The whole leaf-generic joint tower: `proveSuffix_completeR` (W2 to W3 to W4 to BASE) and
`produceJointTower_completeR` (the joint prover returns bytes that `jointVerifyXR lr` accepts).

Each statement and proof here is its `TowerJointTower` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerJointTower` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerJointTower
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFirstJointR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWireR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBaseR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerJointTowerR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerJointTower hiding nonVacuitySpec nonVacuity

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerLater (LaterGeoOk SwitchCoinsOk TrueBatch)
open ZK60.Lib.SegmentRun.JHonest.TowerLaterR (proveLater_completeR)
open ZK60.Lib.SegmentRun.JHonest.TowerBaseR (proveBaseLine_completeR)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJCol (FirstSwitchOk firstSwitchOk_joint)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJoint
open ZK60.Lib.SegmentRun.JHonest.TowerFirstJointR
open ZK60.Lib.SegmentRun.JHonest.TowerWire
open ZK60.Lib.SegmentRun.JHonest.TowerWireR
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (SitesWellFormed TowerClaimsTrue AllCanon JointTowerOkK jointCfgJ)
open private openAt afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. The later suffix -/

/-- **The later suffix is complete.** -/
theorem proveSuffix_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (G : LaterGeo)
    (GS : SuffixGeoOk nttLog G)
    (w2 : Committed) (salts : ℕ → Dig) (b2 : Batch) (coins : TowerCoins)
    (C2 : SwitchCoinsOk ⟨G.w2, G.w3⟩ coins.secondSwitch) (C3 : SwitchCoinsOk ⟨G.w3, G.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk G.w4 coins.base)
    (hc : commitRowsR lr H tags G.w2 w2.source salts = some w2.oracle) (B : TrueBatch G.w2 w2.source.data b2) :
    ∃ tail ending, proveSuffixR lr H tags nttLog G w2 b2 coins = some (tail, ending) ∧
      laterChainR lr H tags nttLog G w2.oracle.root b2 tail = some ending ∧ TailOk G tail := by
  obtain ⟨p2, w3, b3, h2, hc3, hr2, hn2, B3⟩ :=
    proveLater_completeR (lr := lr) H tags nttLog ⟨G.w2, G.w3⟩ w2 salts b2 coins.secondSwitch GS.l23 C2 hc B
  obtain ⟨p3, w4, b4, h3, hc4, hr3, hn3, B4⟩ :=
    proveLater_completeR (lr := lr) H tags nttLog ⟨G.w3, G.w4⟩ w3 coins.secondSwitch.salts b3 coins.thirdSwitch GS.l34 C3 hc3 B3
  obtain ⟨pb, et, hb, hvb⟩ :=
    proveBaseLine_completeR (lr := lr) H tags G.w4 w4 coins.thirdSwitch.salts b4 coins.base GS.role4 GS.rows4 CB hc4 B4
  refine ⟨⟨p2, p3, pb⟩, et, ?_, ?_, laterOk_of_replayR (lr := lr) H tags nttLog _ _ _ _ _ hr2,
    laterOk_of_replayR (lr := lr) H tags nttLog _ _ _ _ _ hr3, baseOk_of_verifyBaseR (lr := lr) H tags _ _ _ _ _ hvb GS.role4⟩
  · unfold proveSuffixR
    simp only [Option.bind_eq_bind]
    rw [h2]
    simp only [Option.bind_some]
    rw [h3]
    simp only [Option.bind_some]
    rw [hb]
    rfl
  · unfold laterChainR
    simp only [Option.bind_eq_bind]
    rw [hr2]
    simp only [Option.bind_some]
    rw [hn2, hr3]
    simp only [Option.bind_some]
    rw [hn3, hvb]

/-! ## 2. J's whole joint tower -/

/-- **J's joint tower is complete.** On a keyed outer transcript, an honestly committed J source, well-formed sites
TRUE about the source, J's geometry and shaped coins, the honest J tower prover returns: every rung, the encoding,
and its own final `jointVerifyXR` re-check on the encoded bytes. -/
theorem produceJointTower_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (G : JointGeoOkJ C)
    (source : Committed) (salts : ℕ → Dig)
    (hc : commitRowsR lr H tags C.geo.src source.source salts = some source.oracle)
    (sites : List SiteJ) (W : SitesWellFormed C sites)
    (T : TowerClaimsTrue C.geo.src source.source.data 0 (sites.map fun c => (c.terms, c.value)))
    (coins : TowerCoins) (C1 : SwitchCoinsOk ⟨C.geo.src, C.geo.later.w2⟩ coins.firstSwitch)
    (C2 : SwitchCoinsOk ⟨C.geo.later.w2, C.geo.later.w3⟩ coins.secondSwitch)
    (C3 : SwitchCoinsOk ⟨C.geo.later.w3, C.geo.later.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk C.geo.later.w4 coins.base) (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ out, produceJointTowerR lr H tags C source sites outer coins = some out := by
  obtain ⟨trial, child, ws, tgt, ts, coeff, fp, fold, w2, pos, t3, cols, b2, hbind, hcb, hiw, hpf, hAS, hidx, hoa, hfj,
    hc2, B2⟩ := jointFirst_completeR (lr := lr) H tags C G.first source salts hc sites W T coins.firstSwitch C1 outer hk
  obtain ⟨tail, ending, hsuf, hchain, htail⟩ :=
    proveSuffix_completeR (lr := lr) H tags C.nttLog C.geo.later G.suf w2 coins.firstSwitch.salts b2 coins C2 C3 CB hc2 B2
  have hsh : source.oracle.shape = C.geo.src := (commitRowsWith_rowsR (lr := lr) H tags C.geo.src _ _ _ _ hc).2
  have hFirstOk := laterOk_of_firstJointR (lr := lr) H tags C sites child ws source.oracle.root _ b2 hfj
  have hdec := decodeJoint_encode C.geo ⟨G.srcCl, G.suf.cl⟩ ⟨w2.oracle.root, fp, cols⟩ tail hFirstOk htail
  obtain ⟨ending', hver⟩ : ∃ e, jointVerifyXR lr H tags C outer source.oracle.root sites
      (encodeJointTower ⟨w2.oracle.root, fp, cols⟩ tail) = some e :=
    ⟨_, (jointVerifyX_ok_iffR (lr := lr) H tags C outer source.oracle.root sites _ _).mpr
      ⟨_, tail, trial, child, ws, b2, ending, hdec, hbind, hfj, hchain, rfl⟩⟩
  refine ⟨(encodeJointTower ⟨w2.oracle.root, fp, cols⟩ tail, ending'), ?_⟩
  have hg : (guard (source.oracle.shape = C.geo.src ∧ C.geo.src.role = .joint ∧ sites ≠ []) : Option Unit) =
      some () := by
    rw [guard, if_pos ⟨hsh, G.first.role, W.1⟩]
    rfl
  unfold produceJointTowerR
  simp only [Option.bind_eq_bind]
  rw [hg]
  simp only [Option.bind_some]
  rw [hbind]
  simp only [Option.bind_some]
  rw [hcb]
  simp only [Option.bind_some]
  rw [hiw]
  simp only [Option.bind_some]
  rw [hpf]
  simp only [Option.bind_some]
  rw [hAS]
  simp only [Option.bind_some]
  rw [hidx]
  simp only [Option.bind_some]
  rw [hoa]
  simp only [Option.bind_some]
  rw [hfj]
  simp only [Option.bind_some]
  rw [hsuf]
  simp only [Option.bind_some]
  rw [hver]
  rfl

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerJointTower`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerJointTower.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerJointTower.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerJointTowerR
