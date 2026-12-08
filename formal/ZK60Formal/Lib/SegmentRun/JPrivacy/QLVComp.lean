/-
The shared query-log model of the honest prover, part 40: the receipt verifier's remaining components by queries.

* **`jBlockTowerR_verify`**: the block tower interface at rule `lr` (`LeafRuleExec.jBlockTowerR`) verifies as
  `towerVerifyR` (twin of `JRunBridge.jBlockTower_verify`);
* **`jointAttOC`**: J's tower on a decoded OUT-C attachment by queries, with **`jointAttOC_run`** (= `jointVerify` of
  `LeafRuleRun.jointTowerR`, on every attachment: the attachment's own first rung and tail, no re-decode) and its
  budget (`QLJoint.jointVB`);
* the block's absorbs and draws: `absSrcOC` (`absorb_source`), `absMOC` (`absorb("M", …)`), `chalOC` (`β, γ, α`),
  each with run and budget lemmas.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64` the draws `chalOC` run as `jBlockSteps`'s draws and ask
exactly three queries (bounded by `3`); failure control: an empty site list makes the joint bind refuse, so
`jointAttOC` returns `none` at every oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVAcc
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVStageB
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVDec
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlock
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLJoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVComp

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.J.Blk (SrcShape absorbSource srcOps)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg FirstBlock bindJoint absorbTerminal TermJ)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerVerifyR jBlockTowerR firstJointR laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (jointTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJOC bindJOC_run bindJOC_bounded firstJointOC firstJointOC_run
  firstJointOC_bounded absTermOC absTermOC_run absTermOC_bounded jointVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (laterChainOC laterChainOC_run laterChainOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOBind_run jcOBind_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcOB_some jcOB_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (labelSites_preserves_claims)
open private labelSites claimPairs from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

/-! ## 1. The two towers at rule `lr` -/

section Towers

variable (lr : LeafRule) (H : HIn → Dig)

/-- **Twin of `jBlockTower_verify`.** -/
theorem jBlockTowerR_verify {SrcC FP : Type} (tags : Role → MTag) (cfg : ZK60.B6b.TowerExec.BlockCfg)
    (first : SrcC → FirstBlock FP) (a h : Dig) (sc : SrcC) (va vh : List Fp2) (bytes : List UInt8) (t : Tr) :
    ZK60.B6b.towerVerify (jBlockTowerR lr H tags cfg first) a h (sc, va, vh) bytes t
      = towerVerifyR lr H tags cfg (first sc) t a h va vh bytes := by
  unfold ZK60.B6b.towerVerify ZK60.B6b.TowerIface.verify towerVerifyR jBlockTowerR
  dsimp only
  cases hd : ZK60.B6b.TowerExec.decodeTower cfg.later ((first sc).decode a h) bytes with
  | none =>
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r => simp [hd]
  | some d =>
    obtain ⟨fp, tail⟩ := d
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      cases hr : (first sc).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws a h fp with
      | none => simp [hd, hr]
      | some b2 =>
        cases hl : laterChainR lr H tags cfg.nttLog cfg.later ((first sc).w2Root fp) b2 tail with
        | none => simp [hd, hr, hl]
        | some term => simp [hd, hr, hl]

/-- The first joint rung reads only the sites' terms and values (twin of `WireVerify.firstJoint_labeled`). -/
theorem firstJointR_labeled (tags : Role → MTag) (C : JointCfg) (xs : List SiteJ) :
    firstJointR lr H tags C (labelSites (claimPairs xs)) = firstJointR lr H tags C xs := by
  funext child ws root fr
  have hmap : (labelSites (claimPairs xs)).map (fun s => (s.terms, s.value)) = xs.map (fun s => (s.terms, s.value)) :=
    labelSites_preserves_claims (claimPairs xs)
  unfold firstJointR
  rw [hmap]
  cases xs <;> rfl

end Towers

section Joint

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **J's tower on a decoded attachment by queries**: the bind, the attachment's first rung, its later chain, the
terminal absorb. -/
def jointAttOC (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (pf : OutWire.DecodedOutAttachment) : OC (QB L) Dig (Option Tr) :=
  jcOBind (bindJOC C.kJoint C.geo C.evalSites outer root sites) fun r =>
  jcOBind (firstJointOC lo tags C sites r.2.1 r.2.2 root pf.first) fun b2 =>
  jcOBind (laterChainOC lo tags C.nttLog C.geo.later pf.first.nextRoot b2 pf.tail) fun terminal =>
  (absTermOC r.1 terminal).bind fun t => .ret (some t)

theorem jointAttOC_run (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (pf : OutWire.DecodedOutAttachment) :
    (jointAttOC lo tags C outer root sites pf).run G
      = ZK60.B6b.jointVerify (jointTowerR lr (liftH G) tags C) root sites pf outer := by
  unfold jointAttOC ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify jointTowerR
  dsimp only
  rw [jcOBind_run, bindJOC_run]
  cases bindJoint (liftH G) C.kJoint C.geo C.evalSites outer root sites with
  | none => rfl
  | some r =>
    obtain ⟨trial, child, ws⟩ := r
    rw [jcOB_some]
    dsimp only
    rw [jcOBind_run, firstJointOC_run]
    have hp : ∀ {α β : Type} (x : α) (f : α → Option β), (pure x : Option α).bind f = f x := fun _ _ => rfl
    have hg : (guard (root = root) : Option Unit) = pure () := ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [jcOB_some, hp]
    dsimp only
    rw [firstJointR_labeled, hg]
    show _ = Option.map _ (firstJointR lr (liftH G) tags C sites child ws root pf.first >>= _)
    cases firstJointR lr (liftH G) tags C sites child ws root pf.first with
    | none => rfl
    | some b2 =>
      simp only [jcOB_some]
      rw [jcOBind_run, laterChainOC_run]
      cases laterChainR lr (liftH G) tags C.nttLog C.geo.later pf.first.nextRoot b2 pf.tail with
      | none => rfl
      | some terminal =>
        rw [jcOB_some, OC.run_bind, absTermOC_run]
        rfl

theorem jointAttOC_bounded (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (pf : OutWire.DecodedOutAttachment) : (jointAttOC lo tags C outer root sites pf).Bounded (jointVB lo.bd C sites) :=
  jcOBind_bounded (bindJOC_bounded _ _ _ _ _ _) fun _ =>
    jcOBind_bounded (firstJointOC_bounded lo _ _ _ _ _ _ _) fun _ =>
      jcOBind_bounded (laterChainOC_bounded lo _ _ _ _ _ _) fun _ =>
        OC.Bounded.bind (absTermOC_bounded _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Joint

/-! ## 2. The block's absorbs and draws -/

section Block

variable {L : ℕ}

/-- **`absorb_source` by queries** (six absorbs). -/
def absSrcOC (lab : List UInt8) (root : Dig) (s : SrcShape) (t : Tr) : OC (QB L) Dig (Option Tr) :=
  (jOpsOC t (srcOps lab root s)).bind fun t => .ret (some t)

theorem absSrcOC_run (G : QB L → Dig) (lab : List UInt8) (root : Dig) (s : SrcShape) (t : Tr) :
    (absSrcOC lab root s t).run G = some (absorbSource (liftH G) t lab root s) := by
  rw [absSrcOC, OC.run_bind, jOpsOC_run]
  simp only [absorbSource, absorbRoot, Tr.absorbU64, srcOps, runOps, OC.run]

theorem absSrcOC_bounded (lab : List UInt8) (root : Dig) (s : SrcShape) (t : Tr) :
    (absSrcOC (L := L) lab root s t).Bounded (6 + 0) :=
  OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [srcOps])) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

/-- **`absorb("M", root)` by one query.** -/
def absMOC (root : Dig) (t : Tr) : OC (QB L) Dig Tr := jOpsOC t [.absorb labM root.toList]

theorem absMOC_run (G : QB L → Dig) (root : Dig) (t : Tr) :
    (absMOC root t).run G = t.absorb (liftH G) labM root.toList := by
  rw [absMOC, jOpsOC_run]
  rfl

theorem absMOC_bounded (root : Dig) (t : Tr) : (absMOC (L := L) root t).Bounded 1 :=
  jOpsOC_bounded _ _ 1 (by simp)

/-- **The draws `β, γ, α`** by three squeezes. -/
def chalOC (t : Tr) : OC (QB L) Dig (Tr × Fp2 × Fp2 × Fp2) :=
  (jcSqOC t).bind fun s1 => (jcSqOC s1.2).bind fun s2 => (jcSqOC s2.2).bind fun s3 =>
    .ret (s3.2, (challengeFp2Of s1.1, challengeFp2Of s2.1, challengeFp2Of s3.1))

theorem chalOC_run (G : QB L → Dig) (t : Tr) :
    (chalOC t).run G =
      let b := t.challengeFp2 (liftH G)
      let g := b.2.challengeFp2 (liftH G)
      let a := g.2.challengeFp2 (liftH G)
      (a.2, (b.1, g.1, a.1)) := by
  simp only [chalOC, OC.run_bind, jcSqOC_run, OC.run, Tr.challengeFp2]

theorem chalOC_bounded (t : Tr) : (chalOC (L := L) t).Bounded (1 + (1 + (1 + 0))) :=
  OC.Bounded.bind (jcSqOC_bounded _) fun _ => OC.Bounded.bind (jcSqOC_bounded _) fun _ =>
    OC.Bounded.bind (jcSqOC_bounded _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Block

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Failure control.** With no site, J's bind refuses, so the tower on any attachment returns `none`. -/
theorem ncJointAtt_none (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (pf : OutWire.DecodedOutAttachment) (G : QB 64 → Dig)
    (hb : bindJoint (liftH G) C.kJoint C.geo C.evalSites outer root [] = none) :
    (jointAttOC lrV2OC tags C outer root [] pf).run G = none := by
  rw [jointAttOC, jcOBind_run, bindJOC_run, hb]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = (⟨zeroDig, 0, none⟩ : Tr)
  honestAccepts t := (chalOC (L := 64) t).Bounded 3 ∧ ∀ G : QB 64 → Dig,
    (chalOC t).run G = ((((t.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).2,
      ((t.challengeFp2 (liftH G)).1, ((t.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1,
        (((t.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).2.challengeFp2 (liftH G)).1))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨zeroDig, 0, none⟩ : Tr), rfl, chalOC_bounded _, fun G => chalOC_run G _⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVComp
