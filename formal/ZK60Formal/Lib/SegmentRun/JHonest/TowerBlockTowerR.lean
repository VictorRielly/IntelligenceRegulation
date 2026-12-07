/-
Tower completeness at any Merkle leaf rule, part 16: `TowerBlockTower` with the leaf generic.

The whole leaf-generic block tower: on a keyed outer transcript, A and H committed by `commitRowsWithR lr`,
well-formed TRUE block claims, the block geometry and shaped coins, `produceBlockTowerR lr` returns bytes that
`towerVerifyR lr` (with `firstBlockR lr` and `firstDecodeR lr`) accepts with the prover's own ending transcript
(`produceBlockTower_completeR`).

Each statement and proof here is its `TowerBlockTower` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerBlockTower` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTower
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockWireR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerJointTowerR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockTowerR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTower hiding nonVacuitySpec nonVacuity

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerLater (SwitchCoinsOk TrueBatch)
open ZK60.Lib.SegmentRun.JHonest.TowerWire
open ZK60.Lib.SegmentRun.JHonest.TowerWireR
open ZK60.Lib.SegmentRun.JHonest.TowerJointTower (SuffixGeoOk switchCoins_of_J8 baseCoins_of_J8)
open ZK60.Lib.SegmentRun.JHonest.TowerJointTowerR (proveSuffix_completeR)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockCol (openAH)
open ZK60.Lib.SegmentRun.JHonest.TowerFirstBlock
open ZK60.Lib.SegmentRun.JHonest.TowerFirstBlockR
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWire (BlockWireGeoOk)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWireR (blockWire_completeR)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (BlockClaimsWellFormed TowerClaimsTrue)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)

/-! ## 2. The whole block tower -/

/-- **The block tower is complete.** -/
theorem produceBlockTower_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (later : LaterGeo)
    (kOpen : Dig) (nttLog limA limH : ℕ) (GO : BlockGeoOkJ G later nttLog limA limH)
    (ca ch : Committed) (sa sh : ℕ → Dig)
    (hca : commitRowsWithR lr H tags G.a G.a.maskWords ca.source sa = some ca.oracle)
    (hch : commitRowsWithR lr H tags G.h G.uWords ch.source sh = some ch.oracle)
    (claims : BlockSrc) (W : BlockClaimsWellFormed G claims (claims.a.map Prod.snd) (claims.h.map Prod.snd))
    (TA : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) 0 claims.a)
    (TH : TowerClaimsTrue (unionShape G) (ca.source.data ++ ch.source.data) G.a.rows claims.h)
    (coins : TowerCoins) (C1 : SwitchCoinsOk ⟨unionShape G, G.w2⟩ coins.firstSwitch)
    (C2 : SwitchCoinsOk ⟨later.w2, later.w3⟩ coins.secondSwitch)
    (C3 : SwitchCoinsOk ⟨later.w3, later.w4⟩ coins.thirdSwitch)
    (CB : TowerBase.BaseCoinsOk later.w4 coins.base) (outer : Tr) (hk : outer.key.isSome = true) :
    ∃ bytes e, produceBlockTowerR lr H tags G ⟨later, true, kOpen, nttLog⟩ ca ch claims outer coins = some (bytes, e) ∧
      towerVerifyR lr H tags ⟨later, true, kOpen, nttLog⟩
        (firstBlockR lr H tags G kOpen nttLog true claims (firstDecodeR lr H tags G)) outer ca.oracle.root
        ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) bytes = some e := by
  obtain ⟨trial, parent, ws, tgt, ts, coeff, fp, fold, w2src, w2, pos, t3, cols, b2, hUW, hbind, hcb, hiw, hpf, hpack,
    hCS, hidx, hoa, hfj, hc2, B2⟩ :=
    blockFirst_completeR (lr := lr) H tags G later kOpen nttLog GO.first ca ch sa sh hca hch claims W TA TH coins.firstSwitch C1
      outer hk
  rw [← GO.w2] at hc2 B2
  obtain ⟨tail, ending, hsuf, hchain, htail⟩ :=
    proveSuffix_completeR (lr := lr) H tags nttLog later GO.suf w2 coins.firstSwitch.salts b2 coins C2 C3 CB hc2 B2
  -- the rung's shapes
  obtain ⟨-, tgt', ts', -, hk', -, hmC, eps, t1, -, -, point, ptarget, t2, c', hfr, -⟩ :=
    (firstBlockReplay_eq_some_iffR (lr := lr) H tags G kOpen nttLog true claims _ ws _ _ _ _).mp hfj
  have hrC := foldRounds_canon H _ _ _ _ _ _ hfr
  obtain ⟨pos', t3', h', hl', hlt', -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList) G.a.checks G.a.codeLog
  have h'' : (fold.tr.absorb H (ascii "b6b-bind-w2-before-old-positions") w2.oracle.root.toList).challengeIndices H
      G.a.checks G.a.domain = some (pos', t3') := h'
  rw [hidx] at h''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h'')
  -- the wire
  obtain ⟨b, henc, hblen, hdec⟩ := blockWire_completeR (lr := lr) H tags G limA limH GO.wire ca ch sa sh _ _ hca hch pos hl' hlt'
    cols hoa w2.oracle.root fp hmC hrC hk'
  have hdt := decodeTower_encode later GO.suf.cl (firstDecodeR lr H tags G ca.oracle.root ch.oracle.root) b hblen
    ⟨w2.oracle.root, fp, cols⟩ hdec tail htail
  have hver : towerVerifyR lr H tags ⟨later, true, kOpen, nttLog⟩
      (firstBlockR lr H tags G kOpen nttLog true claims (firstDecodeR lr H tags G)) outer ca.oracle.root
      ch.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)
      (towerMagic ++ leBytes 4 b.length ++ b ++ encodeSuffix tail) = some (absorbTerminal H trial ending) :=
    (towerVerify_ok_iffR
    (lr := lr) H tags _ _ _ _ _ _ _ _ _).mpr ⟨_, tail, trial, parent, ws, b2, ending, hdt, hbind, hfj,
      hchain, rfl⟩
  refine ⟨_, _, ?_, hver⟩
  have hshA := (commitRowsWith_rowsR (lr := lr) H tags G.a _ _ _ _ hca).2
  have hshH := (commitRowsWith_rowsR (lr := lr) H tags G.h _ _ _ _ hch).2
  obtain ⟨Wa, Wh, Wau, -⟩ := W
  have hg1 : (guard (ca.oracle.shape = G.a ∧ ch.oracle.shape = G.h ∧ later.w2 = G.w2 ∧ claims.auditOk = true) :
      Option Unit) = some () := by
    rw [guard, if_pos ⟨hshA, hshH, GO.w2, Wau⟩]; rfl
  have hg2 : (guard (claims.a ≠ [] ∧ claims.h ≠ []) : Option Unit) = some () := by
    rw [guard, if_pos ⟨Wa, Wh⟩]; rfl
  have hg3 : (guard (b.length < 2 ^ 32) : Option Unit) = some () := by
    rw [guard, if_pos hblen]; rfl
  have hpf' : ProverFold.proveMaskedFold H (unionShape G) coeff (ca.source.data ++ ch.source.data)
      (ca.source.pads ++ ch.source.pads) (List.take G.uWords ch.source.u) (fun sum =>
        (drawField H (firstStartT H G (firstT0 H kOpen G (context H kOpen later parent)) ca.oracle.root ch.oracle.root
          tgt sum) true).bind fun a => Option.bind (guard (canon a.1 = true) : Option Unit) fun _ =>
          some (a.1, sum.add (a.1.mul tgt), a.2))
      = some (fp, fold) := hpf
  have hoa' : List.mapM (fun position => (opening ca.oracle position).bind fun ac =>
      (opening ch.oracle position).bind fun hc => some ({ pos := position, a := ac, h := hc } : OldCol)) pos =
      some cols := hoa
  unfold produceBlockTowerR
  simp only [Option.bind_eq_bind]
  rw [hg1]
  simp only [Option.bind_some]
  rw [hg2]
  simp only [Option.bind_some]
  rw [hUW]
  simp only [Option.bind_some]
  rw [hbind]
  simp only [Option.bind_some]
  rw [hcb]
  simp only [Option.bind_some]
  rw [hiw]
  simp only [Option.bind_some]
  rw [hpf']
  simp only [Option.bind_some]
  rw [hpack]
  simp only [Option.bind_some]
  rw [hCS]
  simp only [Option.bind_some]
  rw [hidx]
  simp only [Option.bind_some]
  rw [hoa']
  simp only [Option.bind_some]
  rw [hfj]
  simp only [Option.bind_some]
  rw [hsuf]
  simp only [Option.bind_some]
  rw [henc]
  simp only [Option.bind_some]
  rw [hg3]
  simp only [Option.bind_some]
  rw [hver]
  rfl

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerBlockTower`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerBlockTower.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerBlockTower.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerBlockTowerR
