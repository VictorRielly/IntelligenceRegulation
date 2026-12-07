/-
The shared query-log model of the honest prover, part 43: the receipt verifier's query budget at the instance.

* **`decodeStage_slots`**: a stage segment the pure codec accepts has the geometry's slot count `nSlotsG s`;
* `decJointInOC_slots`, **`decodeInOC_slots`**, `decJOutOC_slots`, **`decodeOutOC_slots`**: every segment the stage
  decoders by queries return, on any answers, has that slot count (the shape facts `PIn`/`POut` of the generic budget);
* **`vSourceClaims_len`**: the twin of `QLBlockC.openingInput_len` for the verifier's source claims (`nT` values);
* `vDecFrameOC_bounded`; **`vCosts`** (the components' budgets, closed in the instance) and **`vBoundedBy`**;
* **`verifyOC_bounded`**: the receipt verifier by queries asks at most `acceptB (vCosts lo.bd V Pb …)` queries, on every
  answer and every frame list.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a stage segment of the wrong length is refused by the codec (the failure
control), and the stage-segment slot count of the empty geometry is `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVerifyB
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLDriveB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jCfgV2)
open ZK60.B6b.TowerExec (BlockSrc JointGeo)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (Costs BoundedBy acceptB acceptOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLVComp (absSrcOC_bounded absMOC_bounded chalOC_bounded jointAttOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (decodeBlockOC_bounded decBlkB decJointInOC decodeInOC decodeInOC_bounded
  decJOutOC decodeOutOC decodeOutOC_bounded opsB grpB outGrpB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC_bounded incVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStageB (outcVerifyOC_bounded outcVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockC (nT mapBlockClaims_len towerVBn towerVB_eq)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (jointVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (bindJB_projected jointVBn)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vDecFrameOC vStepsOC vPureR vPureB verifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyB (vDecFrameOC_slots)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC jcSlotsLoopOC_bounded jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC_bounded)

variable {PublicBlock : Type}

/-! ## 1. The stage segments' slot counts -/

section Seg

/-- The slot count of a stage geometry (one slot proof per `(slot, terms)` pair the reader walks). -/
def nSlotsG (s : StageGeom) : ℕ := (s.g.slots.zip s.g.terms).length

theorem exBind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **A stage segment the codec accepts has the geometry's slot count.** -/
theorem decodeStage_slots (s : StageGeom) (bindg startTag : Dig) (bytes : List UInt8) (v : StageSeg × Dig)
    (h : decodeStage s bindg startTag bytes = .ok v) : v.1.core.slots.length = nSlotsG s := by
  unfold decodeStage at h
  split_ifs at h
  split at h
  · cases h
  · rename_i r rest hr
    split_ifs at h
    cases h
    unfold rdStageBody at hr
    obtain ⟨_, m1, -, e2⟩ := Rd.bnd_ok hr
    obtain ⟨br, m2, -, e4⟩ := Rd.bnd_ok e2
    obtain ⟨c, m3, e5, e6⟩ := Rd.bnd_ok e4
    obtain ⟨cl, m4, -, e8⟩ := Rd.bnd_ok e6
    obtain ⟨en, m5, -, e10⟩ := Rd.bnd_ok e8
    obtain ⟨hv, -⟩ := Rd.ret_ok e10
    subst hv
    unfold rdCore at e5
    obtain ⟨a, n1, -, f2⟩ := Rd.bnd_ok e5
    obtain ⟨hh, n2, -, f4⟩ := Rd.bnd_ok f2
    obtain ⟨mm, n3, -, f6⟩ := Rd.bnd_ok f4
    obtain ⟨ss, n4, f7, f8⟩ := Rd.bnd_ok f6
    obtain ⟨mo, n5, -, f10⟩ := Rd.bnd_ok f8
    obtain ⟨ao, n6, -, f12⟩ := Rd.bnd_ok f10
    obtain ⟨ho, n7, -, f14⟩ := Rd.bnd_ok f12
    obtain ⟨hc, -⟩ := Rd.ret_ok f14
    subst hc
    exact (rdSlots_ok _ f7).2.1

variable {L : ℕ}

theorem allRet_ebind {γ δ : Type} {P : Except String δ → Prop} (hE : ∀ e, P (.error e))
    (A : OC (QB L) Dig (Except String γ)) (k : γ → OC (QB L) Dig (Except String δ)) (hk : ∀ y, AllRet P (k y)) :
    AllRet P (ebind A k) :=
  allRet_bind (allRet_true A) fun e _ => by
    rcases e with e | y
    · exact hE e
    · exact hk y

theorem decJointInOC_slots (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming binding start : Dig) (bytes : List UInt8) :
    AllRet (fun r => ∀ v, r = .ok v → v.1.core.slots.length = nSlotsG g)
      (decJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes) := by
  have hE : ∀ (e : String) (v : StageSeg × Dig × Dig), (Except.error e : Except String (StageSeg × Dig × Dig)) = .ok v →
      v.1.core.slots.length = nSlotsG g := fun e v hv => by cases hv
  unfold decJointInOC
  split
  · exact hE _
  split
  · exact hE _
  refine allRet_ebind hE _ _ fun hr => allRet_ebind hE _ _ fun p0 => allRet_ebind hE _ _ fun jroot =>
    allRet_ebind hE _ _ fun p1 => allRet_ebind hE _ _ fun pa => allRet_ebind hE _ _ fun ph =>
    allRet_ebind hE _ _ fun pm => allRet_ebind hE _ _ fun po => allRet_ret fun v hv => ?_
  obtain ⟨pt, -, h2⟩ := exBind_ok hv
  split_ifs at h2
  obtain ⟨r, hr', h3⟩ := exBind_ok h2
  cases Except.ok.inj h3
  exact decodeStage_slots g binding start _ r hr'

theorem decJOutOC_slots {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8) :
    AllRet (fun r => ∀ v, r = .ok v → v.1.core.slots.length = nSlotsG g)
      (decJOutOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes) := by
  have hE : ∀ (e : String) (v : StageSeg × Proof × Dig), (Except.error e : Except String (StageSeg × Proof × Dig))
      = .ok v → v.1.core.slots.length = nSlotsG g := fun e v hv => by cases hv
  unfold decJOutOC
  split
  · exact hE _
  split
  · exact hE _
  refine allRet_ebind hE _ _ fun hr => allRet_ebind hE _ _ fun body => allRet_ebind hE _ _ fun pa =>
    allRet_ebind hE _ _ fun ph => allRet_ebind hE _ _ fun pm => allRet_ebind hE _ _ fun po =>
    allRet_ret fun v hv => ?_
  obtain ⟨att, -, h2⟩ := exBind_ok hv
  obtain ⟨proof, -, h3⟩ := exBind_ok h2
  obtain ⟨pt, -, h4⟩ := exBind_ok h3
  split_ifs at h4
  obtain ⟨r, hr', h5⟩ := exBind_ok h4
  cases Except.ok.inj h5
  exact decodeStage_slots g binding start _ r hr'

theorem toOption_some {α : Type} {r : Except String α} {v : α} (h : r.toOption = some v) : r = .ok v := by
  cases r with
  | error e => cases h
  | ok a =>
    cases h
    rfl

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **Every IN-C segment the decoder by queries returns has the geometry's slot count.** -/
theorem decodeInOC_slots (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    AllRet (fun o => ∀ v, o = some v → v.1.core.slots.length = nSlotsG g)
      (decodeInOC lo tag g incoming bytes binding start) := by
  unfold decodeInOC
  exact allRet_bind (decJointInOC_slots _ _ _ _ _ _ _ _ _ _) fun r hr =>
    allRet_ret fun v hv => hr v (toOption_some hv)

/-- **Every OUT-C segment the decoder by queries returns has the geometry's slot count.** -/
theorem decodeOutOC_slots (tag : MTag) (g : StageGeom) (J : JointGeo) (bytes : List UInt8)
    (binding start : Dig) :
    AllRet (fun o => ∀ v, o = some v → v.1.core.slots.length = nSlotsG g)
      (decodeOutOC lo tag g J bytes binding start) := by
  unfold decodeOutOC
  exact allRet_bind (decJOutOC_slots _ _ _ _ _ _ _ _ _ _ _) fun r hr =>
    allRet_ret fun v hv => hr v (toOption_some hv)

end Seg

/-! ## 2. The verifier's source claims -/

/-- **The verifier's source-claim values have `nT` entries** (the twin of `QLBlockC.openingInput_len`). -/
theorem vSourceClaims_len (Pb : ℕ → BlockParams) (k : ℕ) (ac hc : List Block.ZClaim)
    (sc : BlockSrc × List Fp2 × List Fp2)
    (h : (vPureB (PublicBlock := PublicBlock) Pb).sourceClaims k ac hc = some sc) :
    sc.2.1.length + sc.2.2.length = nT := by
  unfold vPureB at h
  dsimp only at h
  cases hs : ZK60.J.Blk.splitLast hc with
  | none =>
    rw [hs] at h
    nomatch h
  | some p =>
    obtain ⟨hs', bal⟩ := p
    rw [hs] at h
    by_cases hb : ZK60.J.Blk.balanceOk bal = true
    · cases hm : BlockSources.mapShieldClaims ac hs' bal with
      | none => simp [hb, hm, guard] at h
      | some src =>
        simp only [hb, hm, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, pure, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := mapBlockClaims_len _ _ _ _ _ _ hm
        subst h
        simp only [List.length_map, List.length_append, List.length_singleton, h1, h2]
    · simp [hb, guard] at h

/-! ## 3. The components' budgets and the receipt verifier's budget -/

section Budget

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The block frame decoder by queries: one `M` expansion. -/
theorem vDecFrameOC_bounded (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (k : ℕ) (bytes : List UInt8)
    (b s : Dig) : (vDecFrameOC lo V Pb k bytes b s).Bounded (decBlkB lo.bd (Pb k).geom + 0) := by
  unfold vDecFrameOC
  split_ifs
  · exact OC.Bounded.bind (decodeBlockOC_bounded lo _ _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial
  · trivial

/-- **The components' budgets** at the instance `V`, the block parameters `Pb` and the PCS parameters. -/
def vCosts (bd : ℕ) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (ilr iq ielr ieq olr oq : ℕ) :
    Costs (Layout PublicBlock) where
  pos := 2
  decIn := opsB (grpB bd (InWire.jInStageGeom V.input)) 0 4 + 0
  bindRoot := 2
  inC := incVB bd V.input (nSlotsG (InWire.jInStageGeom V.input)) ilr iq ielr ieq + 0
  frame k := decBlkB bd (Pb k).geom + 0
  stage _ := 2
  absA _ := 6 + 0
  absM _ := 1
  chal _ := 1 + (1 + (1 + 0))
  absH _ := 6 + 0
  slots k := jcSlotsB (Pb k) 0 (Pb k).geom.slots.length + 0
  mask _ := maskVB bd 23 + 0 + 0
  tower _ := towerVBn bd (TowerBackend.blockFirstGeometry V.blockKey V.nttLog) (jCfgV2 V.blockKey V.nttLog) nT
  decOut := opsB (outGrpB bd (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)) 0 3 + 0
  outC := outcVB bd V.output (nSlotsG (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)) olr oq
    + 0
  joint := jointVBn bd (InstalledProducer.attachmentCfg V.jointKey V.nttLog) sites
  PIn s := s.core.slots.length = nSlotsG (InWire.jInStageGeom V.input)
  POut s := s.core.slots.length = nSlotsG (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
  PF k fr := fr.1.slots.length = (Pb k).geom.slots.length

/-- **The components keep `vCosts`.** -/
theorem vBoundedBy (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) :
    BoundedBy (vPureR V) (vPureB Pb) (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag)
      (vCosts lo.bd V Pb ilr iq ielr ieq olr oq) where
  pos t := posOC_bounded t
  decodeIn b d s := decodeInOC_bounded lo _ _ _ _ _ _
  decodeInP b d s := decodeInOC_slots lo _ _ _ _ _ _
  bindRoot b r t := jOpsOC_bounded _ _ 2 le_rfl
  inC s t hs := OC.Bounded.bind (incVerifyOC_bounded lo V.input itag ilr iq ielr ieq V.tokenRoot s t _ hs) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0
  decodeFrame k b d s := vDecFrameOC_bounded lo V Pb k b d s
  decodeFrameP k b d s := vDecFrameOC_slots lo V Pb k b d s
  absorbStage k t := jOpsOC_bounded _ _ 2 le_rfl
  absorbA k fr t := absSrcOC_bounded _ _ _ _
  absorbM k fr t := absMOC_bounded _ _
  challenges k t := chalOC_bounded t
  absorbH k fr t := absSrcOC_bounded _ _ _ _
  slots k blk fr ch t hF := by
    show ((jcSlotsLoopOC (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind _).Bounded _
    refine OC.Bounded.bind ((jcSlotsLoopOC_bounded (Pb k) k _ _ _ _ _ _ _ _ _).mono (le_of_eq ?_)) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0
    rw [hF]
  maskVerify k fr acc t := by
    by_cases hn : (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals
    · have e1 : (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).bind
              fun x => .ret x.toOption := if_pos hn
      rw [e1]
      exact OC.Bounded.bind (maskFieldOC_bounded lo _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
    · have e1 : (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t = .ret none :=
        if_neg hn
      rw [e1]
      trivial
  tower k ac hc sc hsc a h pf t := by
    obtain ⟨src, va, vh⟩ := sc
    refine (towerVerifyOC_bounded lo _ _ _ src t a h va vh pf).mono (le_of_eq ?_)
    show _ = towerVBn lo.bd (TowerBackend.blockFirstGeometry V.blockKey V.nttLog) (jCfgV2 V.blockKey V.nttLog) nT
    rw [towerVB_eq, show va.length + vh.length = nT from vSourceClaims_len Pb k ac hc _ hsc]
  decodeOut b d s := decodeOutOC_bounded lo _ _ _ _ _ _
  decodeOutP b d s := decodeOutOC_slots lo _ _ _ _ _ _
  outC s t hs := OC.Bounded.bind (outcVerifyOC_bounded lo V.output otag olr oq s t _ hs) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0
  joint c c' wc _ hwc root pf t := by
    refine (jointAttOC_bounded lo _ _ t root wc pf).mono (le_of_eq ?_)
    show jointVB lo.bd _ wc = jointVBn lo.bd _ sites
    unfold jointVB jointVBn
    rw [bindJB_projected c' wc hwc]

/-- **The receipt verifier by queries asks at most `acceptB (vCosts lo.bd V Pb …)` queries**, on every answer. -/
theorem verifyOC_bounded (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag) (frames : List (List UInt8)) :
    (verifyOC lo V Pb itag ilr iq ielr ieq otag olr oq btag frames).Bounded
      (acceptB (vCosts lo.bd V Pb ilr iq ielr ieq olr oq)) :=
  acceptOC_bounded (vBoundedBy lo V Pb itag ilr iq ielr ieq otag olr oq btag) _ _ _

end Budget

/-! ## 4. Non-vacuity -/

section NonVac

/-- A one-slot stage geometry. -/
def ncGeom : StageGeom :=
  ⟨[], ⟨[(1, 1, 1)], [1], 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩, false, [], 0, 0⟩

/-- **Failure control.** A stage segment one byte longer than its counted length is refused. -/
theorem ncDecodeStage_refuses (s : StageGeom) (b st : Dig) (bytes : List UInt8) (h : bytes.length = s.len + 1) :
    ∃ e, decodeStage s b st bytes = .error e := by
  unfold decodeStage
  rw [if_pos (by omega)]
  exact ⟨_, rfl⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := StageGeom × List UInt8
  premises x := x.2.length = x.1.len + 1
  honestAccepts x := (∀ b st : Dig, ∃ e, decodeStage x.1 b st x.2 = .error e) ∧ nSlotsG x.1 = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(ncGeom, List.replicate (ncGeom.len + 1) 0), List.length_replicate,
    fun b st => ncDecodeStage_refuses _ b st _ List.length_replicate, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC
