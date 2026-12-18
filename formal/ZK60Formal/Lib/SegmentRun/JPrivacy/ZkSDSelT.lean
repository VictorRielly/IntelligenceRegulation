/-
Route (b1), piece [D], `D2`'s `T` / `hterm`, the selected lanes: **the joint view's terminal at a selected lane's site
is the slot's selected terminal value** (the law `SelTermAt` the `D2` decomposition takes), at the tower side
`ZkSDTowAt.towSideAt` on `jAccepts`.

* `terminalFor_eq_selTerm`: a terminal `terminalFor` returns is `ZkSDJCen.selTerm` of its selection (no premise);
* `view_joint` (`rfl`): the Level-1 view's joint terminals are `execTerminals` of the tower side's census;
* `pairAt_site`, `plane_site`: at a stage's site `i` for a lane, the pair `ZkSD2BlkG.pairAt` is site `i`'s pair coin and
  the scheduled plane of the input half's source `ZkSD2IncF.srcL1` is `planeOf (jointMsgOf ..) i`;
* **`selTermAt_site`**: on `jAccepts`, the view's joint terminal at site `i` is the value, at site `i`'s pair coin, of
  any terminal `terminalFor` returns for the answer-read selection `selOf .. i` on `planeOf (jointMsgOf ..) i`;
* **`selTermAt`** (stage form): the same at a stage and lane with `Stage.site = some i`, for a selection `(p, ρ, e)`
  equal to `selOf .. i`, on `scheduledPlane (srcL1 ..)`, at the pair `pairAt ω st (some lane)`;
* the selections in the `D2` decomposition's terms, at EVERY verdict: `rho_bridge` (the answer-read slot point and
  extension challenges are `segRhos`'s take / drop), **`selOf_inC`** (site `0`: IN-C slot `1`, `incDfU`),
  **`selOf_blkIn`** / **`selOf_blkOut`** (sites `2k + 1` / `2(k + 1)`: block slots `21` / `22`, `blkDfU`),
  **`selOf_outC`** (site `53`: OUT-C slot `0`, `outDfU`);
* **`selTermAt_inC`**, **`selTermAt_blkIn`**, **`selTermAt_blkOut`**, **`selTermAt_outC`**: the law in the exact form
  of `ZkSD2Trm.slotPolynomial_at_vecK_sel`'s premises `hs` (`selectedPrivate lane 0 df.tabs = some (idx, p)`) and `hT`
  (`terminalFor (plane lane) p (rhoFull.take n) (rhoFull.drop n) = some Tm`, `rhoFull := segRhos ..`), with the
  segment's own plane (`incPlaneL1`, `blkPlaneL1`, `outPlaneL1`) and pair `pairAt ω st (some lane)`.

Premises: `jAccepts .. (vJ B W v)` (the tower side's branch condition; off it the census is idle and the law is not
claimed) and the decomposition's own `hs` / `hT`. No value is quantified beyond the run's.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a terminal `terminalFor` returns on a one-word plane exists and is
`selTerm`; failure control (`nonVacuity_discriminates`): with no extension challenge it refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDTowAt
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Pln
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2RdB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelT

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (StgSame shdP_K shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate sourcePlane terminalFor evalPlaneTable)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain
  JEndpointPcsSpec JEndpointPcsOpenK JEndpointPcsData)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2 execTerminals)
open ZK60.Lib.SegmentRun.JPrivacy.PrvParams (prvJointRung prvJointTail prvBlkRung prvBlkTail prvKs)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame
  shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk selTerm planeOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoFullAt selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (tabOf tabOf_eq siteSel inSel blkSel outSel selOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAt (selOf_verdict selRhoFullAt_congr atLog_geom atLog_draws)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDMsg (jointMsgOf msgOf_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt jReadersAt vJ towSideAt_J_pos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segP segSlot0 segSlotPos segRhos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (pairsL1 srcL1 incTraj incCfg incBp incEl incB0 incDfU incPlaneL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns segP_segOf pairAt blkB0 blkBgaU blkDfU blkPlaneL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outB0 outChU outBp outDfU outPlaneL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pln (srcL1_eq_prepOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDf)

/-! ## 1. Generic facts -/

/-- **A terminal `terminalFor` returns is `selTerm` of its selection.** -/
theorem terminalFor_eq_selTerm {plane : List Fp} {p : Priv} {rho es : List Fp2} {Tm : SelectedTerminal}
    (h : terminalFor plane p rho es = some Tm) : Tm = selTerm (p, rho, es) plane := by
  unfold terminalFor at h
  cases he : es[p.extRound]? with
  | none => simp [he] at h
  | some e =>
    cases hv : evalPlaneTable plane p (claimPoint p rho) with
    | none => simp [he, hv] at h
    | some ev =>
      simp only [he, hv, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      unfold selTerm
      dsimp only
      rw [List.getD_eq_getElem?_getD, he, hv, Option.getD_some, Option.getD_some]

section Gen

variable {Vs : Unit → Type} {Dts : ℕ → Type}

/-- The Level-1 view's joint terminals are `execTerminals` of the tower side's joint census. -/
theorem view_joint {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (verdict : ℕ) → JEndpointPcsData (Dts verdict) E ks)
    (W : Unit) (v : Vs W) (verdict : ℕ) (d : Dts verdict)
    (ω : JNativeL1Coins E (prvJointRung (S.jdOf W v)) (prvJointTail (S.jdOf W v))
      (fun k => prvBlkRung (S.bdOf W v k)) (fun k => prvBlkTail (S.bdOf W v k))) :
    ((S.D1 ep W v verdict).view d ω).2.1.2.1 = execTerminals shdP_U ((S.J W v verdict).tsJ d) ω.2.1.2.1 := by
  rw [TowSide.D1_view]
  rfl

end Gen

section Site

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- At a stage's site `i` for a lane, `pairAt` is site `i`'s pair coin. -/
theorem pairAt_site (ω : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (st : Stage) (lane : Lane) (i : Fin sites)
    (hs : st.site lane = some i.val) : pairAt ω st (some lane) = pairToFp2 (ω.2.1.2.1 i) := by
  simp only [pairAt, hs, dif_pos i.isLt]
  rfl

/-- At a stage's site `i` for a lane, the scheduled plane of the input half's source is `planeOf` of the input's joint
message. -/
theorem plane_site {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (vd : ℕ) (y : AdmissibleFor R vd) (ω : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (st : Stage) (lane : Lane) (i : ℕ) (hs : st.site lane = some i) :
    ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hWeights hIn vd y) ω) st lane =
      planeOf (jointMsgOf R hR hWeights hIn vd y) i := by
  unfold ConcreteSlots.scheduledPlane
  rw [hs]
  show sourcePlane (srcL1 (incTraj hR hWeights hIn vd y) ω) i = _
  rw [srcL1_eq_prepOf R hR hWeights hIn vd y ω]
  exact ZkSDJCen.sourcePlane_prepOf _ _ _ i

end Site

/-! ## 2. The law at the tower side -/

section At

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec prvKs)

/-- **The view's joint terminal at site `i`** on `jAccepts`: the value at site `i`'s pair coin of any terminal
`terminalFor` returns for the answer-read selection on the input's plane `i`. -/
theorem selTermAt_site (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
    (ω : JNativeL1Coins jInstalledEpSpec (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (fun k => prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (fun k => prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
    (i : Fin sites) (Tm : SelectedTerminal)
    (hT : terminalFor (planeOf (jointMsgOf R hR hWeights hIn verdict d) i.val) (selOf cfg hx0 (vJ B W v) i).1
      (selOf cfg hx0 (vJ B W v) i).2.1 (selOf cfg hx0 (vJ B W v) i).2.2 = some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1 i =
      (Tm.value (pairToFp2 (ω.2.1.2.1 i))).toK shdP_U := by
  rw [view_joint, ZkSDJCen.execTerminals_at, towSideAt_J_pos B hdom hsh hx0 W v verdict hacc,
    ZkSDJCen.jointCensusOf_tsJ, terminalFor_eq_selTerm hT]
  have h1 : (jReadersAt B hdom hsh hx0).Sel W v = selOf cfg hx0 (vJ B W v) := by dsimp only [jReadersAt]
  have h2 : (jReadersAt B hdom hsh hx0).msg verdict d = jointMsgOf R hR hWeights hIn verdict d := by
    dsimp only [jReadersAt]
  rw [h1, h2]

/-- **`SelTermAt`, stage form**: at a stage and lane whose site is `i`, for the answer-read selection `(p, ρ, e)` of
site `i`, the view's joint terminal at `i` is the value at `pairAt ω st (some lane)` of the terminal `terminalFor`
returns on the scheduled plane of the input half's source. -/
theorem selTermAt (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
    (ω : JNativeL1Coins jInstalledEpSpec (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
      (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
      (fun k => prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
      (fun k => prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))
    (st : Stage) (lane : Lane) (i : Fin sites) (hs : st.site lane = some i.val)
    (p : Priv) (rho es : List Fp2) (hsel : selOf cfg hx0 (vJ B W v) i = (p, rho, es)) (Tm : SelectedTerminal)
    (hT : terminalFor (ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hWeights hIn verdict d) ω) st lane) p rho es =
      some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1 i =
      (Tm.value (pairAt ω st (some lane))).toK shdP_U := by
  rw [plane_site hR hWeights hIn verdict d ω st lane i.val hs] at hT
  rw [pairAt_site ω st lane i hs]
  refine selTermAt_site B hdom hsh hx0 ep W v verdict d ω hacc i Tm ?_
  rw [hsel]
  exact hT

end At

/-! ## 3. The answer-read selections in the decomposition's terms -/

/-- The answer-read slot challenges at `StgSame` parameters are the fixed schedule's (`slotRhoFull`). -/
theorem rhoFull_bridge {P Q : BlockParams} (h : StgSame P Q) (e : ℕ) (u : ℕ → Dig) (b t : ℕ) :
    selRhoFullAt (atLog P e) u (b + slotsFixedLen P 0 t) t = slotRhoFull Q u (b + slotsFixedLen Q 0 t) t := by
  rw [slotsFixedLen_of_stgSame h]
  rw [selRhoFullAt_congr (P₂ := Q) (by rw [atLog_geom]; exact h.2) (by rw [atLog_draws]; exact h.1)]
  rfl

theorem segP_zero : segP ⟨0, by decide⟩ = jIncP0 := by
  unfold segP
  rw [if_pos rfl]

theorem segSlot0_zero : segSlot0 ⟨0, by decide⟩ = incB0 := by
  unfold segSlot0
  rw [dif_pos rfl]

theorem segP_out : segP ⟨27, by decide⟩ = cCfg.output.bp := by
  unfold segP
  rw [if_neg (by decide), if_pos rfl]

theorem segSlot0_out : segSlot0 ⟨27, by decide⟩ = outB0 := by
  unfold segSlot0
  rw [dif_neg (by decide), dif_pos rfl]

theorem segBlk_blkSeg (k : Fin blocks) (h0 : (blkSeg k).val ≠ 0) (h27 : (blkSeg k).val ≠ 27) :
    ZkSD2Rd.segBlk (blkSeg k) h0 h27 = k :=
  Fin.ext (by simp [ZkSD2Rd.segBlk, blkSeg])

theorem segSlot0_blk (k : Fin blocks) : segSlot0 (blkSeg k) = blkB0 k := by
  have hk := ZkSD2BlkF.blk_lt k
  have h0 : (blkSeg k).val ≠ 0 := by simp [blkSeg]
  have h27 : (blkSeg k).val ≠ 27 := by simp [blkSeg]; omega
  unfold segSlot0
  rw [dif_neg h0, dif_neg h27]
  simp only [segBlk_blkSeg k h0 h27]
  rfl

section Sel

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
  (hx0 : Nonempty (JAdmInput R))

/-- **Site `0`** (IN-C slot `1`, lane output): the answer-read selection in the decomposition's terms, at every
verdict. -/
theorem selOf_inC (vd : ℕ) (v : Fin jZKShape.pts → Dig) :
    selOf cfg hx0 v ⟨0, by decide⟩ =
      (tabOf .output (incDfU cfg vd (extend v) 1),
        (segRhos (extend v) ⟨0, by decide⟩ ⟨1, by decide⟩).take
          (slotShape (atLog (incBp cfg vd (extend v)) (incEl cfg vd 1)) 1).1,
        (segRhos (extend v) ⟨0, by decide⟩ ⟨1, by decide⟩).drop
          (slotShape (atLog (incBp cfg vd (extend v)) (incEl cfg vd 1)) 1).1) := by
  rw [← selOf_verdict cfg hx0 vd v]
  have hs : siteSel (shieldConfigR lrV2 (dInstStatic cfg vd)) (extend v) ⟨0, by decide⟩ =
      inSel (incCfg cfg vd) (extend v) := by
    unfold siteSel
    rw [dif_pos rfl]
  rw [hs]
  have hr := rhoFull_bridge (shieldConfigR_inc_stgSame (dInstStatic cfg vd)
    (incCtx (incCfg cfg vd).input.pub (ZkSD2IncF.incChU (extend v)))) (incEl cfg vd 1) (extend v) incB0 1
  show (tabOf .output (incDfU cfg vd (extend v) 1),
      selRhoAt (atLog (incBp cfg vd (extend v)) (incEl cfg vd 1)) (extend v)
        (incB0 + slotsFixedLen (incBp cfg vd (extend v)) 0 1) 1,
      selEsAt (atLog (incBp cfg vd (extend v)) (incEl cfg vd 1)) (extend v)
        (incB0 + slotsFixedLen (incBp cfg vd (extend v)) 0 1) 1) = _
  have hg : segRhos (extend v) ⟨0, by decide⟩ ⟨1, by decide⟩ =
      slotRhoFull jIncP0 (extend v) (incB0 + slotsFixedLen jIncP0 0 1) 1 := by
    unfold segRhos segSlotPos
    rw [segP_zero, segSlot0_zero]
  unfold selRhoAt selEsAt
  rw [hr, hg]

/-- **Site `2k + 1`** (block `k` slot `21`, lane input). -/
theorem selOf_blkIn (vd : ℕ) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) :
    selOf cfg hx0 v ⟨2 * k.val + 1, by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩ =
      (tabOf .input (blkDfU cfg vd (extend v) k 21),
        (segRhos (extend v) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).take
          (slotShape (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) 21).1,
        (segRhos (extend v) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).drop
          (slotShape (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) 21).1) := by
  have hk := ZkSD2BlkF.blk_lt k
  rw [← selOf_verdict cfg hx0 vd v]
  have hs : siteSel (shieldConfigR lrV2 (dInstStatic cfg vd)) (extend v)
      ⟨2 * k.val + 1, by unfold sites planes; omega⟩ = blkSel (incCfg cfg vd) (extend v) k 21 .input := by
    unfold siteSel
    have h0 : (2 * k.val + 1) ≠ 0 := by omega
    have h53 : (2 * k.val + 1) ≠ sites - 1 := by unfold sites planes; omega
    rw [dif_neg h0, dif_neg h53, if_pos (show (2 * k.val + 1) % 2 = 1 by omega)]
    congr 1
    all_goals exact Fin.ext (by simp [ZkSDSelMap.siteBlk])
  rw [hs]
  have hr := rhoFull_bridge (shieldConfigR_blk_stgSame (dInstStatic cfg vd) k)
    ((incCfg cfg vd).middle k).endpointLogN (extend v) (blkB0 k) 21
  show (tabOf .input (blkDfU cfg vd (extend v) k 21),
      selRhoAt (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) (extend v)
        (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 21) 21,
      selEsAt (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) (extend v)
        (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 21) 21) = _
  have hg : segRhos (extend v) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩ =
      slotRhoFull cBlkP (extend v) (blkB0 k + slotsFixedLen cBlkP 0 21) 21 := by
    unfold segRhos segSlotPos
    rw [segP_segOf, segSlot0_blk]
  unfold selRhoAt selEsAt
  rw [hr, hg]

/-- **Site `2(k + 1)`** (block `k` slot `22`, lane output). -/
theorem selOf_blkOut (vd : ℕ) (v : Fin jZKShape.pts → Dig) (k : Fin blocks) :
    selOf cfg hx0 v ⟨2 * (k.val + 1), by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩ =
      (tabOf .output (blkDfU cfg vd (extend v) k 22),
        (segRhos (extend v) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).take
          (slotShape (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) 22).1,
        (segRhos (extend v) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).drop
          (slotShape (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) 22).1) := by
  have hk := ZkSD2BlkF.blk_lt k
  rw [← selOf_verdict cfg hx0 vd v]
  have hs : siteSel (shieldConfigR lrV2 (dInstStatic cfg vd)) (extend v)
      ⟨2 * (k.val + 1), by unfold sites planes; omega⟩ = blkSel (incCfg cfg vd) (extend v) k 22 .output := by
    unfold siteSel
    have h0 : 2 * (k.val + 1) ≠ 0 := by omega
    have h53 : 2 * (k.val + 1) ≠ sites - 1 := by unfold sites planes; omega
    rw [dif_neg h0, dif_neg h53, if_neg (show ¬ (2 * (k.val + 1)) % 2 = 1 by omega)]
    congr 1
    all_goals exact Fin.ext (by simp [ZkSDSelMap.siteBlk]; omega)
  rw [hs]
  have hr := rhoFull_bridge (shieldConfigR_blk_stgSame (dInstStatic cfg vd) k)
    ((incCfg cfg vd).middle k).endpointLogN (extend v) (blkB0 k) 22
  show (tabOf .output (blkDfU cfg vd (extend v) k 22),
      selRhoAt (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) (extend v)
        (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 22) 22,
      selEsAt (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN) (extend v)
        (blkB0 k + slotsFixedLen ((incCfg cfg vd).middle k) 0 22) 22) = _
  have hg : segRhos (extend v) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩ =
      slotRhoFull cBlkP (extend v) (blkB0 k + slotsFixedLen cBlkP 0 22) 22 := by
    unfold segRhos segSlotPos
    rw [segP_segOf, segSlot0_blk]
  unfold selRhoAt selEsAt
  rw [hr, hg]

/-- **Site `53`** (OUT-C slot `0`, lane input). -/
theorem selOf_outC (vd : ℕ) (v : Fin jZKShape.pts → Dig) :
    selOf cfg hx0 v ⟨53, by decide⟩ =
      (tabOf .input (outDfU cfg vd (extend v) 0),
        (segRhos (extend v) ⟨27, by decide⟩ ⟨0, by decide⟩).take
          (slotShape (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) 0).1,
        (segRhos (extend v) ⟨27, by decide⟩ ⟨0, by decide⟩).drop
          (slotShape (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) 0).1) := by
  rw [← selOf_verdict cfg hx0 vd v]
  have hs : siteSel (shieldConfigR lrV2 (dInstStatic cfg vd)) (extend v) ⟨53, by decide⟩ =
      outSel (incCfg cfg vd) (extend v) := by
    unfold siteSel
    rw [dif_neg (by decide), dif_pos (by decide)]
  rw [hs, ZkSDSelAt.outSel_eq]
  have hr := rhoFull_bridge (shieldConfigR_outc_stgSame (dInstStatic cfg vd)) (outBp cfg vd).endpointLogN
    (extend v) outB0 0
  show (tabOf .input (outDfU cfg vd (extend v) 0),
      selRhoAt (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) (extend v)
        (outB0 + slotsFixedLen (outBp cfg vd) 0 0) 0,
      selEsAt (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN) (extend v)
        (outB0 + slotsFixedLen (outBp cfg vd) 0 0) 0) = _
  have hg : segRhos (extend v) ⟨27, by decide⟩ ⟨0, by decide⟩ =
      slotRhoFull cCfg.output.bp (extend v) (outB0 + slotsFixedLen cCfg.output.bp 0 0) 0 := by
    unfold segRhos segSlotPos
    rw [segP_out, segSlot0_out]
  unfold selRhoAt selEsAt
  rw [hr, hg]

end Sel

/-! ## 4. `SelTermAt` in the decomposition's exact form -/

theorem site_inC : Stage.site .inC .output = some 0 := by decide

theorem site_outC : Stage.site .outC .input = some 53 := by decide

theorem site_blkIn (k : Fin blocks) : Stage.site (.block k.val) .input = some (2 * k.val + 1) := by
  show (if k.val < blocks then some (2 * k.val + 1) else none) = _
  rw [if_pos k.isLt]

theorem site_blkOut (k : Fin blocks) : Stage.site (.block k.val) .output = some (2 * (k.val + 1)) := by
  show (if k.val < blocks then some (2 * (k.val + 1)) else none) = _
  rw [if_pos k.isLt]

section Law

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ Lq)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq) (hx0 : Nonempty (JAdmInput R))
  (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec prvKs)
  (W : Unit) (v : Fin (B.FM W).k → Dig) (verdict : ℕ) (d : AdmissibleFor R verdict)
  (ω : JNativeL1Coins jInstalledEpSpec (prvJointRung ((towSideAt B hdom hsh hx0).jdOf W v))
    (prvJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
    (fun k => prvBlkRung ((towSideAt B hdom hsh hx0).bdOf W v k))
    (fun k => prvBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k)))
  (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB (vJ B W v))

include hacc

/-- **`SelTermAt`, IN-C** (segment `0`, slot `1`, lane output, site `0`). -/
theorem selTermAt_inC (idx : ℕ) (p : Priv)
    (hs : selectedPrivate .output 0 (incDfU cfg verdict (extend (vJ B W v)) 1).tabs = some (idx, p))
    (Tm : SelectedTerminal)
    (hT : terminalFor (incPlaneL1 hR hWeights hIn verdict d ω .output) p
      ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ ⟨1, by decide⟩).take
        (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict 1)) 1).1)
      ((segRhos (extend (vJ B W v)) ⟨0, by decide⟩ ⟨1, by decide⟩).drop
        (slotShape (atLog (incBp cfg verdict (extend (vJ B W v))) (incEl cfg verdict 1)) 1).1) = some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1 ⟨0, by decide⟩ =
      (Tm.value (pairAt ω .inC (some .output))).toK shdP_U :=
  selTermAt B hdom hsh hx0 ep W v verdict d ω hacc .inC .output ⟨0, by decide⟩ site_inC p _ _
    (by rw [selOf_inC cfg hx0 verdict, tabOf_eq hs]) Tm hT

/-- **`SelTermAt`, block `k` input** (segment `k + 1`, slot `21`, site `2k + 1`). -/
theorem selTermAt_blkIn (k : Fin blocks) (idx : ℕ) (p : Priv)
    (hs : selectedPrivate .input 0 (blkDfU cfg verdict (extend (vJ B W v)) k 21).tabs = some (idx, p))
    (Tm : SelectedTerminal)
    (hT : terminalFor (blkPlaneL1 hR hWeights hIn verdict d ω k .input) p
      ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).take
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 21).1)
      ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨21, by rw [segOf_ns]; decide⟩).drop
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 21).1) =
      some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
        ⟨2 * k.val + 1, by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩ =
      (Tm.value (pairAt ω (.block k.val) (some .input))).toK shdP_U :=
  selTermAt B hdom hsh hx0 ep W v verdict d ω hacc (.block k.val) .input _ (site_blkIn k) p _ _
    (by rw [selOf_blkIn cfg hx0 verdict, tabOf_eq hs]) Tm hT

/-- **`SelTermAt`, block `k` output** (segment `k + 1`, slot `22`, site `2(k + 1)`). -/
theorem selTermAt_blkOut (k : Fin blocks) (idx : ℕ) (p : Priv)
    (hs : selectedPrivate .output 0 (blkDfU cfg verdict (extend (vJ B W v)) k 22).tabs = some (idx, p))
    (Tm : SelectedTerminal)
    (hT : terminalFor (blkPlaneL1 hR hWeights hIn verdict d ω k .output) p
      ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).take
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 22).1)
      ((segRhos (extend (vJ B W v)) (blkSeg k) ⟨22, by rw [segOf_ns]; decide⟩).drop
        (slotShape (atLog ((incCfg cfg verdict).middle k) ((incCfg cfg verdict).middle k).endpointLogN) 22).1) =
      some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1
        ⟨2 * (k.val + 1), by have := ZkSD2BlkF.blk_lt k; unfold sites planes; omega⟩ =
      (Tm.value (pairAt ω (.block k.val) (some .output))).toK shdP_U :=
  selTermAt B hdom hsh hx0 ep W v verdict d ω hacc (.block k.val) .output _ (site_blkOut k) p _ _
    (by rw [selOf_blkOut cfg hx0 verdict, tabOf_eq hs]) Tm hT

/-- **`SelTermAt`, OUT-C** (segment `27`, slot `0`, lane input, site `53`). -/
theorem selTermAt_outC (idx : ℕ) (p : Priv)
    (hs : selectedPrivate .input 0 (outDfU cfg verdict (extend (vJ B W v)) 0).tabs = some (idx, p))
    (Tm : SelectedTerminal)
    (hT : terminalFor (outPlaneL1 hR hWeights hIn verdict d ω .input) p
      ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ ⟨0, by decide⟩).take
        (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) 0).1)
      ((segRhos (extend (vJ B W v)) ⟨27, by decide⟩ ⟨0, by decide⟩).drop
        (slotShape (atLog (outBp cfg verdict) (outBp cfg verdict).endpointLogN) 0).1) = some Tm) :
    (((towSideAt B hdom hsh hx0).D1 ep W v verdict).view d ω).2.1.2.1 ⟨53, by decide⟩ =
      (Tm.value (pairAt ω .outC (some .input))).toK shdP_U :=
  selTermAt B hdom hsh hx0 ep W v verdict d ω hacc .outC .input ⟨53, by decide⟩ site_outC p _ _
    (by rw [selOf_outC cfg hx0 verdict, tabOf_eq hs]) Tm hT

end Law

/-! ## Non-vacuity -/

/-- A one-word plane. -/
def nvPlaneT : List Fp := [Fp.zero]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (terminalFor nvPlaneT ZkSDJCen.nvPriv [] [ZkSDJCen.nvTwo]).isSome = true
  honestAccepts _ := ∀ Tm, terminalFor nvPlaneT ZkSDJCen.nvPriv [] [ZkSDJCen.nvTwo] = some Tm →
    Tm = selTerm ZkSDJCen.nvSel nvPlaneT

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show (terminalFor nvPlaneT ZkSDJCen.nvPriv [] [ZkSDJCen.nvTwo]).isSome = true by decide,
    fun _ h => terminalFor_eq_selTerm h⟩

/-- **Failure control**: with no extension challenge, `terminalFor` refuses. -/
theorem nonVacuity_discriminates : (terminalFor nvPlaneT ZkSDJCen.nvPriv [] []).isSome = false := by decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelT
