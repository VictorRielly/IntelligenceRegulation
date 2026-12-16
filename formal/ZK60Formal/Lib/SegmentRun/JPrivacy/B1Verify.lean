/-
Route (b1), D110: the zero-fresh-query tagged twin of the receipt verifier (`QLVerify.verifyOC` / `QLVAcc.acceptOC`).

Every hashing step in `verifyT` re-asks queries already recorded during `B1Drive.traceT`, so:
* `toOC_verifyT`: `toOC (verifyT ...) = QLVerify.verifyOC ...` (no premise);
* `rlog_verifyT`: `rlog G (verifyT ...) = []` (zero fresh queries on every oracle, no premise).

Fixture: `acceptT` on an entry whose rulings are not built returns `none` with zero fresh queries and agrees with
`QLVAcc.acceptOC`; positive control: `ofoldMT` on an empty list returns `some b` with zero fresh queries.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Drive
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVerify

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Verify

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (JFrame jCfgV2 jCoreOf jSrcAV2 jSrcHV2 rdRestore rdJHeader jLimit jValidates)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg JointGeo jointWireLen)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JHonest.InWire (groupAt groupBound jInWireGeomOk jInWirePrefix jInWireLimit)
open ZK60.Lib.SegmentRun.JHonest.OutWire (DecodedOutAttachment jOutColumnsLimit jOutWireGeomOk jOutWirePrefix
  jOutWireLimit)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (outColumns)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotStepOC jcSlotsLoopOC jcJSlotStepX jcSlotB)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind obind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayB baseB)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (bindJOC firstJointOC absTermOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps incHeadOps checkTokenEpOC geoA geoH)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotStepOC jcStSlotsLoopOC jcJStSlotStepX)
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (RdOC qvLift qvBnd qvRestore mtPost qvJBody qvJDecode decodeBlockOC
  decOpensOC groupReadOCR decJointInOC decodeInOC outReadOC expandOutOCR decJOutOC decodeOutOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC ogeoA ogeoH outcSlotsOC outcVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVComp (jointAttOC absSrcOC absMOC chalOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC accTailOC accRunOC entryChecks acceptOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vDecFrameOC vStepsOC vPureR vPureB verifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain (laterChainT toOC_laterChainT)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBlock (toOC_towerVerifyT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (expPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain (chainL)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI vFirst b1sl_ret_bind)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockEnd (againOf toOC_againOf rlog_againOf verifyOfInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (OpenMAHI pcsList)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI maskList)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI)
open ZK60.Lib.SegmentRun.JPrivacy.B1Emit (reaskOnly toOC_reaskOnly run_reaskOnly rlog_reaskOnly honest_reaskOnly GrpInfo InEmitI BlkEmitI OutEmitI)
open ZK60.Lib.SegmentRun.JPrivacy.B1Drive (TraceI)

/-! ## 1. Pure-reask combinators (`rlog = []`) -/

section Comb

variable {L : ℕ} {α β : Type}

theorem honest_bind0 {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (k : α → TOC Q D β)
    (log : List Q) (hr : rlog H t = []) (ht : Honest H t log) (hk : Honest H (k (t.run H)) log) :
    Honest H (bindC t 0 fun a _ => k a) log := by
  rw [honest_bindC, hr, List.append_nil]
  exact ⟨ht, hk⟩

/-- Bind two `TOC` computations without advancing a counter (for zero-fresh-query re-ask steps). -/
def bind0 (t : TOC (QB L) Dig α) (k : α → TOC (QB L) Dig β) : TOC (QB L) Dig β :=
  bindC t 0 fun a _ => k a

def obind0 (t : TOC (QB L) Dig (Option α)) (k : α → TOC (QB L) Dig (Option β)) : TOC (QB L) Dig (Option β) :=
  bind0 t fun x => match x with | none => ret none | some a => k a

def ebind0 {ε : Type} (t : TOC (QB L) Dig (Except ε α)) (k : α → TOC (QB L) Dig (Except ε β)) :
    TOC (QB L) Dig (Except ε β) :=
  bind0 t fun x => match x with | .error e => ret (.error e) | .ok a => k a

theorem toOC_bind0 (t : TOC (QB L) Dig α) (k : α → TOC (QB L) Dig β) :
    toOC (bind0 t k) = (toOC t).bind fun a => toOC (k a) :=
  toOC_bindC_eq (G := fun a => toOC (k a)) t 0 (fun a _ => k a) (fun _ _ => rfl)

theorem toOC_obind0 (t : TOC (QB L) Dig (Option α)) (k : α → TOC (QB L) Dig (Option β)) :
    toOC (obind0 t k) = obind (toOC t) fun a => toOC (k a) := by
  unfold obind0 obind
  rw [toOC_bind0]
  congr 1; funext x; cases x <;> rfl

theorem toOC_ebind0 {ε : Type} (t : TOC (QB L) Dig (Except ε α)) (k : α → TOC (QB L) Dig (Except ε β)) :
    toOC (ebind0 t k) = ebind (toOC t) fun a => toOC (k a) := by
  unfold ebind0 ebind
  rw [toOC_bind0]
  congr 1; funext x; cases x <;> rfl

private theorem b1v_toOC_eb0 {ε : Type} {A : OC (QB L) Dig (Except ε α)} {K : α → OC (QB L) Dig (Except ε β)}
    (t : TOC (QB L) Dig (Except ε α)) (k : α → TOC (QB L) Dig (Except ε β))
    (ht : toOC t = A) (hk : ∀ a, toOC (k a) = K a) : toOC (ebind0 t k) = ebind A K := by
  rw [toOC_ebind0, ht]; congr 1; funext a; exact hk a

theorem rlog_bind0 (G : QB L → Dig) (t : TOC (QB L) Dig α) (k : α → TOC (QB L) Dig β)
    (ht : rlog G t = []) (hk : ∀ a, rlog G (k a) = []) : rlog G (bind0 t k) = [] := by
  unfold bind0
  rw [rlog_bindC, ht, hk]
  rfl

theorem rlog_obind0 (G : QB L → Dig) (t : TOC (QB L) Dig (Option α)) (k : α → TOC (QB L) Dig (Option β))
    (ht : rlog G t = []) (hk : ∀ a, rlog G (k a) = []) : rlog G (obind0 t k) = [] := by
  refine rlog_bind0 G t _ ht fun x => ?_
  cases x with
  | none => rfl
  | some a => exact hk a

theorem rlog_ebind0 {ε : Type} (G : QB L → Dig) (t : TOC (QB L) Dig (Except ε α))
    (k : α → TOC (QB L) Dig (Except ε β)) (ht : rlog G t = []) (hk : ∀ a, rlog G (k a) = []) :
    rlog G (ebind0 t k) = [] := by
  refine rlog_bind0 G t _ ht fun x => ?_
  cases x with
  | error e => rfl
  | ok a => exact hk a

end Comb

/-! ## 2. Pure-reask frame decoders (`decodeBlockT`, `decodeInT`, `decodeOutT`) -/

section Dec

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

abbrev RdT (L : ℕ) (α : Type) : Type := List UInt8 → TOC (QB L) Dig (Except String (α × List UInt8))

def qvLiftT {α : Type} (r : Rd α) : RdT L α := fun bs => ret (r bs)

def qvBndT {α β : Type} (r : RdT L α) (f : α → RdT L β) : RdT L β := fun bs =>
  bind0 (r bs) fun x => match x with
    | .ok (a, rest) => f a rest
    | .error e => ret (.error e)

theorem toOC_qvBndT {α β : Type} (rT : RdT L α) (rOC : RdOC L α) (hr : ∀ bs, toOC (rT bs) = rOC bs)
    (fT : α → RdT L β) (fOC : α → RdOC L β) (hf : ∀ a bs, toOC (fT a bs) = fOC a bs) (bs : List UInt8) :
    toOC (qvBndT rT fT bs) = qvBnd rOC fOC bs := by
  unfold qvBndT qvBnd
  rw [toOC_bind0, hr bs]
  congr 1; funext x
  cases x with
  | error e => rfl
  | ok p => exact hf p.1 p.2

theorem rlog_qvBndT {α β : Type} (G : QB L → Dig) (rT : RdT L α) (hr : ∀ bs, rlog G (rT bs) = [])
    (fT : α → RdT L β) (hf : ∀ a bs, rlog G (fT a bs) = []) (bs : List UInt8) :
    rlog G (qvBndT rT fT bs) = [] := by
  refine rlog_bind0 G (rT bs) _ (hr bs) fun x => ?_
  cases x with
  | error e => rfl
  | ok p => exact hf p.1 p.2

/-- Re-asked `qvRestore`. -/
def qvRestoreT (clear : ℕ) (limit : Except String ℕ) (ps : List ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) : RdT L (List UInt8) := fun bs =>
  match limit with
  | .error e => ret (.error e)
  | .ok lim =>
      qvBndT (qvLiftT (rdBytes clear)) (fun c => qvBndT (qvLiftT ZK60.J.Blk.rdU32) fun n =>
        qvBndT (qvLiftT (Rd.guard (lim < n) "compact opening exceeds geometry")) fun _ =>
        qvBndT (qvLiftT (rdBytes n)) fun w rest =>
          bind0 (reaskOnly ps (eOC w)) fun r => ret (match r with
            | .ok recs => .ok (c ++ recs, rest)
            | .error e => .error e)) bs

theorem toOC_qvRestoreT (clear : ℕ) (limit : Except String ℕ) (ps : List ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (bs : List UInt8) :
    toOC (qvRestoreT clear limit ps eOC bs) = qvRestore clear limit eOC bs := by
  unfold qvRestoreT qvRestore
  cases limit with
  | error e => rfl
  | ok lim =>
      refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun c bs1 => ?_) bs
      refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun n bs2 => ?_) bs1
      refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun _ bs3 => ?_) bs2
      refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun w rest => ?_) bs3
      rw [toOC_bind0, toOC_reaskOnly]
      rfl

theorem rlog_qvRestoreT (G : QB L → Dig) (clear : ℕ) (limit : Except String ℕ) (ps : List ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (bs : List UInt8) :
    rlog G (qvRestoreT clear limit ps eOC bs) = [] := by
  unfold qvRestoreT
  cases limit with
  | error e => rfl
  | ok lim =>
      refine rlog_qvBndT G _ (fun _ => rfl) _ (fun c bs1 => ?_) bs
      refine rlog_qvBndT G _ (fun _ => rfl) _ (fun n bs2 => ?_) bs1
      refine rlog_qvBndT G _ (fun _ => rfl) _ (fun _ bs3 => ?_) bs2
      refine rlog_qvBndT G _ (fun _ => rfl) _ (fun w rest => ?_) bs3
      exact rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl)

/-- Re-asked `qvJBody`. -/
def qvJBodyT (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ) (ps : List ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) : RdT L (JFrame × Dig) :=
  qvBndT (qvLiftT (rdJHeader total index bindg start)) fun _ =>
  qvBndT (qvLiftT rdDig) fun a => qvBndT (qvLiftT rdDig) fun h => qvBndT (qvLiftT rdDig) fun m =>
  qvBndT (qvLiftT (rdSlots (g.slots.zip g.terms))) fun slots =>
  qvBndT (qvBndT (qvRestoreT (2 * g.maskVec * 16) mLimit ps (eOC m)) fun mb => qvLiftT (mtPost g maxTower mb)) fun mt =>
  qvBndT (qvLiftT rdDig) fun e => qvLiftT (Rd.ret (⟨a, h, m, slots, mt.1, mt.2⟩, e))

theorem toOC_qvJBodyT (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ) (ps : List ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (bs : List UInt8) :
    toOC (qvJBodyT g total index bindg start mLimit ps eOC maxTower bs) =
      qvJBody g total index bindg start mLimit eOC maxTower bs := by
  unfold qvJBodyT qvJBody
  refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun _ _ => ?_) bs
  refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun a _ => ?_) _
  refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun h _ => ?_) _
  refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun m _ => ?_) _
  refine toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun slots _ => ?_) _
  refine toOC_qvBndT _ _ (fun bs' => toOC_qvBndT _ _ (toOC_qvRestoreT _ _ _ _) _ _ (fun _ _ => rfl) bs')
    _ _ (fun mt _ => ?_) _
  exact toOC_qvBndT _ _ (fun _ => rfl) _ _ (fun _ _ => rfl) _

theorem rlog_qvJBodyT (G : QB L → Dig) (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (ps : List ℕ) (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ)
    (bs : List UInt8) : rlog G (qvJBodyT g total index bindg start mLimit ps eOC maxTower bs) = [] := by
  unfold qvJBodyT
  refine rlog_qvBndT G _ (fun _ => rfl) _ (fun _ _ => ?_) bs
  refine rlog_qvBndT G _ (fun _ => rfl) _ (fun a _ => ?_) _
  refine rlog_qvBndT G _ (fun _ => rfl) _ (fun h _ => ?_) _
  refine rlog_qvBndT G _ (fun _ => rfl) _ (fun m _ => ?_) _
  refine rlog_qvBndT G _ (fun _ => rfl) _ (fun slots _ => ?_) _
  refine rlog_qvBndT G _ (fun bs' => rlog_qvBndT G _ (rlog_qvRestoreT G _ _ _ _) _ (fun _ _ => rfl) bs')
    _ (fun mt _ => ?_) _
  exact rlog_qvBndT G _ (fun _ => rfl) _ (fun _ _ => rfl) _

/-- Re-asked `decodeBlockOC`. -/
def decodeBlockT (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig) (bytes : List UInt8)
    (ps : List ℕ) : TOC (QB L) Dig (Except String (JFrame × Dig)) :=
  match jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | .error e => ret (.error e)
  | .ok lim =>
      if lim < bytes.length then ret (.error "joint classifier block exceeds expected extent")
      else bind0 (qvJBodyT g segments (k.val + 1) binding start (retainedMaskExtent g) ps
          (expandOCR lo tag (maskColumns g)) blockTowerCap bytes) fun x => ret (match x with
        | .error e => .error e
        | .ok (r, rest) =>
          if rest ≠ [] then .error "trailing joint classifier block bytes"
          else if jValidates g blockTowerCap r.1 then .ok r else .error "joint compact block opening shape")

theorem toOC_decodeBlockT (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) (ps : List ℕ) :
    toOC (decodeBlockT lo tag g rev2 k binding start bytes ps) = decodeBlockOC lo tag g rev2 k binding start bytes := by
  unfold decodeBlockT decodeBlockOC qvJDecode
  cases jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rfl
  | ok lim =>
      dsimp only
      split_ifs
      · rfl
      · rw [toOC_bind0, toOC_qvJBodyT]; rfl

theorem rlog_decodeBlockT (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks)
    (binding start : Dig) (bytes : List UInt8) (ps : List ℕ) :
    rlog G (decodeBlockT lo tag g rev2 k binding start bytes ps) = [] := by
  unfold decodeBlockT
  cases jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rfl
  | ok lim =>
      dsimp only
      split_ifs
      · rfl
      · exact rlog_bind0 G _ _ (rlog_qvJBodyT G _ _ _ _ _ _ _ _ _ _) (fun _ => rfl)

/-- Re-asked `decOpensOC`. -/
def decOpensT (opT : ℕ → List UInt8 → List UInt8 → TOC (QB L) Dig (Except String (List UInt8 × List UInt8))) :
    ℕ → List (List UInt8) → List UInt8 → TOC (QB L) Dig (Except String (List UInt8 × List UInt8))
  | _, [], raw => ret (.ok ([], raw))
  | i, k :: ks, raw =>
      ebind0 (opT i k raw) fun p => ebind0 (decOpensT opT (i + 1) ks p.2) fun q => ret (.ok (p.1 ++ q.1, q.2))

theorem toOC_decOpensT
    (opT : ℕ → List UInt8 → List UInt8 → TOC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hO : ∀ i k raw, toOC (opT i k raw) = opOC i k raw) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8),
      toOC (decOpensT opT i ks raw) = decOpensOC opOC i ks raw
  | _, [], _ => rfl
  | i, k :: ks, raw => by
      rw [decOpensT, decOpensOC, toOC_ebind0, hO]
      congr 1; funext p
      rw [toOC_ebind0, toOC_decOpensT opT opOC hO]
      rfl

theorem rlog_decOpensT (G : QB L → Dig)
    (opT : ℕ → List UInt8 → List UInt8 → TOC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (hO : ∀ i k raw, rlog G (opT i k raw) = []) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8), rlog G (decOpensT opT i ks raw) = []
  | _, [], _ => rfl
  | i, k :: ks, raw =>
      rlog_ebind0 G _ _ (hO i k raw) fun p =>
        rlog_ebind0 G _ _ (rlog_decOpensT G opT hO (i + 1) ks p.2) (fun _ => rfl)

/-- Re-asked `groupReadOCR`. -/
def groupReadT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ) (key raw : List UInt8) :
    TOC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  match groupAt g i with
  | none => ret (.error "unexpected IN-C retained group")
  | some d =>
      match digOf? key with
      | none => ret (.error "invalid retained root extent")
      | some root => qvRestoreT d.clear (groupBound d) (psOf i) (expandOCR lo tag d.columns root) raw

theorem toOC_groupReadT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ) (key raw : List UInt8) :
    toOC (groupReadT lo tag g psOf i key raw) = groupReadOCR lo tag g i key raw := by
  unfold groupReadT groupReadOCR
  cases groupAt g i with
  | none => rfl
  | some d => cases digOf? key with | none => rfl | some root => exact toOC_qvRestoreT _ _ _ _ _

theorem rlog_groupReadT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ)
    (key raw : List UInt8) : rlog G (groupReadT lo tag g psOf i key raw) = [] := by
  unfold groupReadT
  cases groupAt g i with
  | none => rfl
  | some d => cases digOf? key with | none => rfl | some root => exact rlog_qvRestoreT G _ _ _ _ _

/-- Re-asked `decodeInOC`. -/
def decodeInT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) : TOC (QB L) Dig (Option (StageSeg × Dig × Dig)) :=
  bind0 (if jInWireGeomOk g = false then ret (.error "joint endpoint geometry does not match installed stage") else
    if jInWireLimit g < bytes.length then ret (.error "joint endpoint exceeds its geometry") else
    ebind0 (ret (ZK60.J.Blk.rdJHeader (ZK60.J.blocks + 2) 0 binding start bytes)) fun hr =>
    ebind0 (ret (jTake 32 hr.2)) fun p0 =>
    ebind0 (ret (jDigOf p0.1)) fun jroot =>
    ebind0 (ret (jTake (jInWirePrefix g - ZK60.J.Blk.runHeader) p0.2)) fun p1 =>
    ebind0 (ret (jTake 32 p1.1)) fun pa =>
    ebind0 (ret (jTake 32 pa.2)) fun ph =>
    ebind0 (ret (jTake 32 ph.2)) fun pm =>
    ebind0 (decOpensT (groupReadT lo tag g psOf) 0 [pm.1, pa.1, ph.1, incoming.toList] p1.2) fun po =>
    ret (jTake 32 po.2 >>= fun pt =>
      if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
      decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (p1.1 ++ (po.1 ++ pt.1))) >>= fun r =>
      .ok (r.1, jroot, r.2))) fun r => ret r.toOption

theorem toOC_decodeInT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    toOC (decodeInT lo tag g psOf incoming bytes binding start) = decodeInOC lo tag g incoming bytes binding start := by
  unfold decodeInT decodeInOC decJointInOC
  rw [toOC_bind0]
  congr 1
  split_ifs
  · rfl
  · rfl
  · refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext hr
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext p0
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext jroot
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext p1
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext pa
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext ph
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext pm
    rw [toOC_ebind0, toOC_decOpensT _ _ (toOC_groupReadT lo tag g psOf)]
    rfl

theorem rlog_decodeInT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) :
    rlog G (decodeInT lo tag g psOf incoming bytes binding start) = [] := by
  unfold decodeInT
  refine rlog_bind0 G _ _ ?_ (fun _ => rfl)
  split_ifs
  · rfl
  · rfl
  · exact rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
      rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
      rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ (rlog_decOpensT G _ (rlog_groupReadT lo G tag g psOf) _ _ _)
        fun _ => rfl

/-- Re-asked `outReadOC` + `expandOutOCR`. -/
def outReadT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ) (key raw : List UInt8) :
    TOC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  match i with
  | 0 => qvRestoreT (2 * g.g.maskVec * 16) (jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath) (psOf 0)
      (expandOutOCR lo tag g 0 key) raw
  | 1 => qvRestoreT ((g.g.aGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path)
      (psOf 1) (expandOutOCR lo tag g 1 key) raw
  | 2 => qvRestoreT ((g.g.hGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path)
      (psOf 2) (expandOutOCR lo tag g 2 key) raw
  | _ => ret (.error "unexpected OUT-C retained group")

theorem toOC_outReadT (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ) (key raw : List UInt8) :
    toOC (outReadT lo tag g psOf i key raw) = outReadOC g (expandOutOCR lo tag g) i key raw := by
  match i with
  | 0 => exact toOC_qvRestoreT _ _ _ _ _
  | 1 => exact toOC_qvRestoreT _ _ _ _ _
  | 2 => exact toOC_qvRestoreT _ _ _ _ _
  | n + 3 => rfl

theorem rlog_outReadT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (psOf : ℕ → List ℕ) (i : ℕ)
    (key raw : List UInt8) : rlog G (outReadT lo tag g psOf i key raw) = [] := by
  match i with
  | 0 => exact rlog_qvRestoreT G _ _ _ _ _
  | 1 => exact rlog_qvRestoreT G _ _ _ _ _
  | 2 => exact rlog_qvRestoreT G _ _ _ _ _
  | n + 3 => rfl

/-- Re-asked `decodeOutOC`. -/
def decodeOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (psOf : ℕ → List ℕ) (bytes : List UInt8)
    (binding start : Dig) : TOC (QB L) Dig (Option (StageSeg × DecodedOutAttachment × Dig)) :=
  bind0 (if jOutWireGeomOk g = false then ret (.error "joint endpoint geometry does not match installed stage") else
    if jOutWireLimit g J < bytes.length then ret (.error "joint endpoint exceeds its geometry") else
    ebind0 (ret (ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start bytes)) fun hr =>
    ebind0 (ret (jTake (jOutWirePrefix g - ZK60.J.Blk.runHeader) hr.2)) fun body =>
    ebind0 (ret (jTake 32 body.1)) fun pa =>
    ebind0 (ret (jTake 32 pa.2)) fun ph =>
    ebind0 (ret (jTake 32 ph.2)) fun pm =>
    ebind0 (decOpensT (outReadT lo tag g psOf) 0 [pm.1, pa.1, ph.1] body.2) fun po =>
    ret (jTake (jointWireLen J) po.2 >>= fun att =>
      decodeJAttachment J att.1 >>= fun proof =>
      jTake 32 att.2 >>= fun pt =>
      if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
      decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (body.1 ++ (po.1 ++ pt.1))) >>= fun r =>
      .ok (r.1, proof, r.2))) fun r => ret r.toOption

theorem toOC_decodeOutT (tag : MTag) (g : StageGeom) (J : JointGeo) (psOf : ℕ → List ℕ) (bytes : List UInt8)
    (binding start : Dig) :
    toOC (decodeOutT lo tag g J psOf bytes binding start) = decodeOutOC lo tag g J bytes binding start := by
  unfold decodeOutT decodeOutOC decJOutOC
  rw [toOC_bind0]
  congr 1
  split_ifs
  · rfl
  · rfl
  · refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext hr
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext body
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext pa
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext ph
    refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext pm
    rw [toOC_ebind0, toOC_decOpensT _ _ (toOC_outReadT lo tag g psOf)]
    rfl

theorem rlog_decodeOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (psOf : ℕ → List ℕ)
    (bytes : List UInt8) (binding start : Dig) :
    rlog G (decodeOutT lo tag g J psOf bytes binding start) = [] := by
  unfold decodeOutT
  refine rlog_bind0 G _ _ ?_ (fun _ => rfl)
  split_ifs
  · rfl
  · rfl
  · exact rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
      rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
      rlog_ebind0 G _ _ (rlog_decOpensT G _ (rlog_outReadT lo G tag g psOf) _ _ _) fun _ => rfl

end Dec

/-! ## 3. Pure-reask slot loops, stage verifiers, and joint attachment -/

section StageV

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- Pure-reask block slot verifier (`SrcRep.jcSlotStepOC`). -/
def vSlotReaskT (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) :
    TOC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  bind0 (reaskOnly ((List.range (jcSlotB P s)).map (i.1 + ·)) (vFirst P s hist sp acc t)) fun x =>
  bind0 (reaskOnly [i.2] (jcAbOC x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes))) fun t6 =>
  ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)

theorem toOC_vSlotReaskT (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) :
    toOC (vSlotReaskT (L := L) P k s hist sp acc t i) = jcSlotStepOC P k s hist sp acc t := by
  unfold vSlotReaskT
  rw [toOC_bind0, toOC_reaskOnly]
  have h2 : ∀ x : (List Fp2 × Tr) × (Dig × Tr) × (Except ScErr (Fp2 × List Fp2) × Tr),
      toOC (bind0 (reaskOnly [i.2] (jcAbOC (L := L) x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)))
        fun t6 => ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)) =
      (jcAbOC (L := L) x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
        .ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6) := fun x => by
    rw [toOC_bind0, toOC_reaskOnly]; rfl
  simp only [h2]
  unfold vFirst jcSlotStepOC
  simp only [b1_oc_bind_assoc, b1sl_ret_bind]

theorem rlog_vSlotReaskT (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (i : SlotI) : rlog G (vSlotReaskT P k s hist sp acc t i) = [] :=
  rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl)

/-- Pure-reask block slot loop (`SrcRep.jcSlotsLoopOC`). -/
def vLoopReaskT (P : BlockParams) (k : ℕ) (beta gamma alpha : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr → List SlotI →
      TOC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t, _ => ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: rest, acc, ios, t, is =>
      ebind0 (vSlotReaskT P k s (histOf beta gamma alpha recs) sp acc t (is.headD (0, 0))) fun r =>
        vLoopReaskT P k beta gamma alpha (recs ++ [r.1]) (s + 1) rest r.2.1 (ios ++ r.2.2.1) r.2.2.2 is.tail

theorem toOC_vLoopReaskT (P : BlockParams) (k : ℕ) (beta gamma alpha : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI),
      toOC (vLoopReaskT (L := L) P k beta gamma alpha recs s sps acc ios t is) =
        jcSlotsLoopOC P k beta gamma alpha recs s sps acc ios t
  | _, _, [], _, _, _, _ => rfl
  | recs, s, sp :: rest, acc, ios, t, is => by
      rw [vLoopReaskT, jcSlotsLoopOC, toOC_ebind0, toOC_vSlotReaskT]
      unfold ebind
      congr 1; funext x
      cases x with
      | error e => rfl
      | ok r => exact toOC_vLoopReaskT P k beta gamma alpha _ _ rest _ _ _ is.tail

theorem rlog_vLoopReaskT (G : QB L → Dig) (P : BlockParams) (k : ℕ) (beta gamma alpha : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI), rlog G (vLoopReaskT P k beta gamma alpha recs s sps acc ios t is) = []
  | _, _, [], _, _, _, _ => rfl
  | _, _, _ :: rest, _, _, _, is =>
      rlog_ebind0 G _ _ (rlog_vSlotReaskT G _ _ _ _ _ _ _ _) fun _ =>
        rlog_vLoopReaskT G P k beta gamma alpha _ _ rest _ _ _ is.tail

/-- Pure-reask endpoint stage slot verifier (`QLStSlots.jcStSlotStepOC`). -/
def vStSlotReaskT (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (i : SlotI) : TOC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  bind0 (reaskOnly ((List.range (jcSlotB P s)).map (i.1 + ·)) (vFirst P s hist sp acc t)) fun x =>
  bind0 (reaskOnly [i.2] (jcAbOC x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes))) fun t6 =>
  ret (jcJStSlotStepX P sel s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)

theorem toOC_vStSlotReaskT (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (i : SlotI) :
    toOC (vStSlotReaskT (L := L) P sel s hist sp acc t i) = jcStSlotStepOC P sel s hist sp acc t := by
  unfold vStSlotReaskT
  rw [toOC_bind0, toOC_reaskOnly]
  have h2 : ∀ x : (List Fp2 × Tr) × (Dig × Tr) × (Except ScErr (Fp2 × List Fp2) × Tr),
      toOC (bind0 (reaskOnly [i.2] (jcAbOC (L := L) x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)))
        fun t6 => ret (jcJStSlotStepX P sel s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)) =
      (jcAbOC (L := L) x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
        .ret (jcJStSlotStepX P sel s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6) := fun x => by
    rw [toOC_bind0, toOC_reaskOnly]; rfl
  simp only [h2]
  unfold vFirst jcStSlotStepOC
  simp only [b1_oc_bind_assoc, b1sl_ret_bind]

theorem rlog_vStSlotReaskT (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) : rlog G (vStSlotReaskT P sel s hist sp acc t i) = [] :=
  rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl)

/-- Pure-reask endpoint stage slot loop (`QLStSlots.jcStSlotsLoopOC`). -/
def vStLoopReaskT (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (beta gamma alpha : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr → List SlotI →
      TOC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t, _ => ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: rest, acc, ios, t, is =>
      ebind0 (vStSlotReaskT (atLog P (elog s)) (selOf s) s (histOf beta gamma alpha recs) sp acc t (is.headD (0, 0))) fun r =>
        vStLoopReaskT P elog selOf beta gamma alpha (recs ++ [r.1]) (s + 1) rest r.2.1 (ios ++ r.2.2.1) r.2.2.2 is.tail

theorem toOC_vStLoopReaskT (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (beta gamma alpha : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI),
      toOC (vStLoopReaskT (L := L) P elog selOf beta gamma alpha recs s sps acc ios t is) =
        jcStSlotsLoopOC P elog selOf beta gamma alpha recs s sps acc ios t
  | _, _, [], _, _, _, _ => rfl
  | recs, s, sp :: rest, acc, ios, t, is => by
      rw [vStLoopReaskT, jcStSlotsLoopOC, toOC_ebind0, toOC_vStSlotReaskT]
      unfold ebind
      congr 1; funext x
      cases x with
      | error e => rfl
      | ok r => exact toOC_vStLoopReaskT P elog selOf beta gamma alpha _ _ rest _ _ _ is.tail

theorem rlog_vStLoopReaskT (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane)
    (beta gamma alpha : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI), rlog G (vStLoopReaskT P elog selOf beta gamma alpha recs s sps acc ios t is) = []
  | _, _, [], _, _, _, _ => rfl
  | _, _, _ :: rest, _, _, _, is =>
      rlog_ebind0 G _ _ (rlog_vStSlotReaskT G _ _ _ _ _ _ _ _) fun _ =>
        rlog_vStLoopReaskT G P elog selOf beta gamma alpha _ _ rest _ _ _ is.tail

/-- Pure-reask IN-C verifier (`QLVStage.incVerifyOC`). -/
def incVerifyT (V : IncV) (tag : MTag) (lr' q elr eq cL depthAH depthTok offTok : ℕ)
    (lvTok : List (Array Dig)) (inCI : InCI) (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    TOC (QB L) Dig (Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr)) :=
  ebind0 (ret (refuseIf (seg.closes.length ≠ 1) "classifier: stage IN-C's segment parts are not the run schedule's"))
    fun _ =>
  ebind0 (ret (pathsDepth "stage IN-C A" V.blk.path 0 seg.core.aOpen.columns)) fun _ =>
  ebind0 (ret (pathsDepth "stage IN-C H" V.blk.path 0 seg.core.hOpen.columns)) fun _ =>
  ebind0 (ret (pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns)) fun _ =>
  ebind0 (ret (pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns)) fun _ =>
  ebind0 (ret (refuseIf (seg.bRoot.isSome = true) "classifier: stage IN-C boundary root disagrees with its schedule"))
    fun _ =>
  bind0 (reaskOnly ((List.range 6).map (inCI.offHead + ·)) (jOpsOC t (incHeadOps V seg.core.aRoot seg.core.maskRoot)))
    fun t1 =>
  bind0 (reaskOnly ((List.range (incHeadDraws V.pub)).map (inCI.offDraws + ·)) (jcChVecOC t1 (incHeadDraws V.pub)))
    fun p =>
  bind0 (reaskOnly ((List.range 3).map (inCI.offRootH + ·))
      (jOpsOC p.2 (rootAbsOps labH seg.core.hRoot V.lay.hRows V.lay.logN))) fun tH =>
  ebind0 (vStLoopReaskT (V.bp (incCtx V.pub p.1)) (incElog V.pub V.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero
      [] 0 seg.core.slots {} [] tH inCI.slotIs) fun r =>
  ebind0 (ret (refuseIf ((r.2.1.fs ++ r.2.1.hostFs).length ≠ V.lay.nFunctionals)
      "token I/O stage IN-C: functional count differs from the declared schedule")) fun _ =>
  ebind0 (bind0 (reaskOnly (maskList cL inCI.offM inCI.lvM inCI.mahI.cM1 inCI.mahI.cM2 seg.core.maskOpen)
      (maskFieldOC lo tag 4 seg.core.maskRoot (r.2.1.fs ++ r.2.1.hostFs) seg.core.maskOpen r.2.2.2))
      fun x => ret (withPre "stage IN-C M: " x)) fun t5 =>
  ebind0 (reaskOnly ((List.range (inCI.mahI.cA3 - inCI.mahI.cA1)).map (inCI.mahI.cA1 + ·))
      (checkOpeningOC (geoA V) V.lay.logN r.2.1.claims.a t5)) fun _ =>
  ebind0 (bind0 (reaskOnly (pcsList cL depthAH inCI.offA inCI.lvA inCI.mahI.cA1 inCI.mahI.cA3 seg.core.aOpen)
      (pcsAtOC lo tag V.lay.logN lr' q seg.core.aRoot V.lay.aRows r.2.1.claims.a seg.core.aOpen t5))
      fun x => ret (withPre "stage IN-C A: " x)) fun t6 =>
  ebind0 (reaskOnly ((List.range (inCI.mahI.cH3 - inCI.mahI.cH1)).map (inCI.mahI.cH1 + ·))
      (checkOpeningOC (geoH V) V.lay.logN (r.2.1.claims.h ++ [V.lay.logupSumClaim]) t6)) fun _ =>
  ebind0 (bind0 (reaskOnly (pcsList cL depthAH inCI.offH inCI.lvH inCI.mahI.cH1 inCI.mahI.cH3 seg.core.hOpen)
      (pcsAtOC lo tag V.lay.logN lr' q seg.core.hRoot V.lay.hRows (r.2.1.claims.h ++ [V.lay.logupSumClaim])
        seg.core.hOpen t6))
      fun x => ret (withPre "stage IN-C H (the LogUp sum claim is part of this opening): " x)) fun t7 =>
  ebind0 (reaskOnly ((List.range (inCI.cTok3 - inCI.cTok1)).map (inCI.cTok1 + ·))
      (checkTokenEpOC r.2.1.claims.inp V.geo.epDataRows V.pub.epN t7)) fun _ =>
  ebind0 (bind0 (reaskOnly (pcsList cL depthTok offTok lvTok inCI.cTok1 inCI.cTok3 (seg.closes.headD IncV.ozk0))
      (pcsAtOC lo tag V.pub.epLogN elr eq epRoot V.geo.epRows r.2.1.claims.inp (seg.closes.headD IncV.ozk0) t7))
      fun x => ret (withPre "input token endpoint: " x)) fun t8 =>
  ret (.ok ((r.2.2.1, r.2.1.claims.out), t8))

theorem toOC_incVerifyT (V : IncV) (tag : MTag) (lr' q elr eq cL depthAH depthTok offTok : ℕ)
    (lvTok : List (Array Dig)) (inCI : InCI) (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    toOC (incVerifyT lo V tag lr' q elr eq cL depthAH depthTok offTok lvTok inCI epRoot seg t) =
      incVerifyOC lo V tag lr' q elr eq epRoot seg t := by
  unfold incVerifyT incVerifyOC
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext t1
  rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext p
  rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext tH
  rw [toOC_ebind0, toOC_vStLoopReaskT]; congr 1; funext r
  refine toOC_ebind0 _ _ |>.trans ?_; congr 1; funext _
  rw [toOC_ebind0, toOC_bind0, toOC_reaskOnly]; congr 1; funext t5
  rw [toOC_ebind0, toOC_reaskOnly]; congr 1; funext _
  rw [toOC_ebind0, toOC_bind0, toOC_reaskOnly]; congr 1; funext t6
  rw [toOC_ebind0, toOC_reaskOnly]; congr 1; funext _
  rw [toOC_ebind0, toOC_bind0, toOC_reaskOnly]; congr 1; funext t7
  rw [toOC_ebind0, toOC_reaskOnly]; congr 1; funext _
  rw [toOC_ebind0, toOC_bind0, toOC_reaskOnly]; rfl

theorem rlog_incVerifyT (G : QB L → Dig) (V : IncV) (tag : MTag) (lr' q elr eq cL depthAH depthTok offTok : ℕ)
    (lvTok : List (Array Dig)) (inCI : InCI) (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    rlog G (incVerifyT lo V tag lr' q elr eq cL depthAH depthTok offTok lvTok inCI epRoot seg t) = [] := by
  unfold incVerifyT
  refine rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
    rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => ?_
  refine rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => ?_
  refine rlog_ebind0 G _ _ (rlog_vStLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    rlog_ebind0 G _ _ rfl fun _ => ?_
  refine rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ =>
    rlog_ebind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ =>
    rlog_ebind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ =>
    rlog_ebind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ => rfl

/-- Pure-reask OUT-C verifier (`QLVStage.outcVerifyOC`). -/
def outcVerifyT (V : OutcV) (tag : MTag) (lr' q cL depthOutAH : ℕ) (outCI : OutCI) (seg : StageSeg) (t : Tr) :
    TOC (QB L) Dig (Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr)) :=
  ebind0 (ret (refuseIf (seg.closes.length ≠ 0 ∨ seg.bRoot.isSome = true)
    "classifier: stage OUT-C's segment parts are not the run schedule's")) fun _ =>
  ebind0 (ret (pathsDepth "stage OUT-C A" V.blk.path 0 seg.core.aOpen.columns)) fun _ =>
  ebind0 (ret (pathsDepth "stage OUT-C H" V.blk.path 0 seg.core.hOpen.columns)) fun _ =>
  ebind0 (ret (pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns)) fun _ =>
  ebind0 (bind0 (reaskOnly ((List.range 6).map (outCI.offHead + ·)) (jOpsOC t (outcHeadOps V seg.core.aRoot seg.core.maskRoot)))
    fun t1 =>
    bind0 (reaskOnly ((List.range 2).map (outCI.offDraws + ·)) (jcChVecOC t1 2)) fun p =>
    bind0 (reaskOnly ((List.range 3).map (outCI.offRootH + ·))
      (jOpsOC p.2 (rootAbsOps labH seg.core.hRoot V.bp.hRows V.bp.logCols))) fun tH =>
    bind0 (vStLoopReaskT V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga p.1).1 (OutcV.bga p.1).2.1
      (OutcV.bga p.1).2.2 [] 0 seg.core.slots {} [] tH outCI.slotIs) fun x =>
    ret (match x with | .ok r => .ok (p.1, r) | .error e => .error e)) fun r =>
  ebind0 (ret (refuseIf ((r.2.2.1.fs ++ r.2.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage OUT-C: functional count differs from the declared schedule")) fun _ =>
  ebind0 (bind0 (reaskOnly (maskList cL outCI.offM outCI.lvM outCI.mahI.cM1 outCI.mahI.cM2 seg.core.maskOpen)
      (maskFieldOC lo tag 8 seg.core.maskRoot (r.2.2.1.fs ++ r.2.2.1.hostFs) seg.core.maskOpen r.2.2.2.2))
      fun x => ret (withPre "stage OUT-C M: " x)) fun t5 =>
  ebind0 (ret (refuseIf (r.2.2.1.claims.out ≠ [])
    "classifier stage OUT-C: a claim on an output endpoint (there is none)")) fun _ =>
  ebind0 (reaskOnly ((List.range (outCI.mahI.cA3 - outCI.mahI.cA1)).map (outCI.mahI.cA1 + ·))
      (checkOpeningOC (ogeoA V) V.lay.logN r.2.2.1.claims.a t5)) fun _ =>
  ebind0 (bind0 (reaskOnly (pcsList cL depthOutAH outCI.offA outCI.lvA outCI.mahI.cA1 outCI.mahI.cA3 seg.core.aOpen)
      (pcsAtOC lo tag V.lay.logN lr' q seg.core.aRoot V.lay.aRows r.2.2.1.claims.a seg.core.aOpen t5))
      fun x => ret (withPre "stage OUT-C A: " x)) fun t6 =>
  ebind0 (reaskOnly ((List.range (outCI.mahI.cH3 - outCI.mahI.cH1)).map (outCI.mahI.cH1 + ·))
      (checkOpeningOC (ogeoH V) V.lay.logN (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) t6)) fun _ =>
  ebind0 (bind0 (reaskOnly (pcsList cL depthOutAH outCI.offH outCI.lvH outCI.mahI.cH1 outCI.mahI.cH3 seg.core.hOpen)
      (pcsAtOC lo tag V.lay.logN lr' q seg.core.hRoot V.lay.hRows (r.2.2.1.claims.h ++ [V.lay.logupSumClaim])
        seg.core.hOpen t6))
      fun x => ret (withPre "stage OUT-C H (the LogUp sum claim is part of this opening): " x)) fun t7 =>
  ret (.ok ((r.2.2.2.1, r.2.2.1.claims.inp), t7))

theorem toOC_outcVerifyT (V : OutcV) (tag : MTag) (lr' q cL depthOutAH : ℕ) (outCI : OutCI) (seg : StageSeg) (t : Tr) :
    toOC (outcVerifyT lo V tag lr' q cL depthOutAH outCI seg t) = outcVerifyOC lo V tag lr' q seg t := by
  unfold outcVerifyT outcVerifyOC outcSlotsOC
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ ?_ fun r => ?_
  · rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext t1
    rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext p
    rw [toOC_bind0, toOC_reaskOnly]; congr 1; funext tH
    rw [toOC_bind0, toOC_vStLoopReaskT]; rfl
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ (by rw [toOC_bind0, toOC_reaskOnly]; rfl) fun t5 => ?_
  refine b1v_toOC_eb0 _ _ rfl fun _ => ?_
  refine b1v_toOC_eb0 _ _ (toOC_reaskOnly _ _) fun _ => ?_
  refine b1v_toOC_eb0 _ _ (by rw [toOC_bind0, toOC_reaskOnly]; rfl) fun t6 => ?_
  refine b1v_toOC_eb0 _ _ (toOC_reaskOnly _ _) fun _ => ?_
  refine b1v_toOC_eb0 _ _ (by rw [toOC_bind0, toOC_reaskOnly]; rfl) fun _ => rfl

theorem rlog_outcVerifyT (G : QB L → Dig) (V : OutcV) (tag : MTag) (lr' q cL depthOutAH : ℕ) (outCI : OutCI)
    (seg : StageSeg) (t : Tr) : rlog G (outcVerifyT lo V tag lr' q cL depthOutAH outCI seg t) = [] := by
  unfold outcVerifyT
  refine rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ => rlog_ebind0 G _ _ rfl fun _ =>
    rlog_ebind0 G _ _ rfl fun _ => ?_
  refine rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
      rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
      rlog_bind0 G _ _ (rlog_vStLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => rfl) fun _ => ?_
  refine rlog_ebind0 G _ _ rfl fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ =>
    rlog_ebind0 G _ _ rfl fun _ =>
    rlog_ebind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ =>
    rlog_ebind0 G _ _ (rlog_reaskOnly G _ _) fun _ =>
    rlog_ebind0 G _ _ (rlog_bind0 G _ _ (rlog_reaskOnly G _ _) fun _ => rfl) fun _ => rfl

/-- Inner joint-attachment twin matching `B1TOCJoint.jointVerifyXT` after `decodeJoint`. -/
def jointAttInnerT (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (pf : DecodedOutAttachment) (ji : JInfo) : TOC (QB L) Dig (Option Tr) :=
  obindT (reaskL ji.1.1 (bindJOC C.kJoint C.geo C.evalSites outer root sites)) fun r =>
  obindT (reaskL ji.1.2 (firstJointOC lo tags C sites r.2.1 r.2.2 root pf.first)) fun b2 =>
  obindT (laterChainT lo tags C.nttLog C.geo.later pf.first.nextRoot b2 pf.tail
    (chainL ji.2.1.1 (replayB lo.bd ⟨C.geo.later.w2, C.geo.later.w3⟩))
    (fun _ => chainL ji.2.1.2.1 (replayB lo.bd ⟨C.geo.later.w3, C.geo.later.w4⟩))
    (fun _ => chainL ji.2.1.2.2 (baseB lo.bd C.geo.later.w4))) fun terminal =>
  ofOC ((absTermOC r.1 terminal).bind fun t => .ret (some t))

/-- Pure-reask joint attachment verifier (`QLVComp.jointAttOC`) via `againOf`. -/
def jointAttT (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (pf : DecodedOutAttachment) (ji : JInfo) : TOC (QB L) Dig (Option Tr) :=
  againOf (jointAttInnerT lo tags C outer root sites pf ji) ji.2.2

theorem toOC_jointAttT (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (pf : DecodedOutAttachment) (ji : JInfo) :
    toOC (jointAttT lo tags C outer root sites pf ji) = jointAttOC lo tags C outer root sites pf := by
  unfold jointAttT jointAttInnerT jointAttOC
  rw [toOC_againOf, toOC_obindT, toOC_reaskL]
  congr 1; funext r
  rw [toOC_obindT, toOC_reaskL]
  congr 1; funext b2
  rw [toOC_obindT, toOC_laterChainT]
  congr 1; funext terminal
  exact toOC_ofOC _

theorem rlog_jointAttT (G : QB L → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (pf : DecodedOutAttachment) (ji : JInfo) :
    rlog G (jointAttT lo tags C outer root sites pf ji) = [] :=
  rlog_againOf G _ _

end StageV

/-! ## 4. Pure-reask `acceptT` and `verifyT` -/

section Accept

variable {S : Sig} {L : ℕ}

/-- Indexed pure-reask steps matching `QLVAcc.StepsOC` with zero fresh queries. -/
structure StepsT (S : Sig) (L : ℕ) where
  posIn0 : S.TS → TOC (QB L) Dig S.Dig
  posInEnd : S.TS → TOC (QB L) Dig S.Dig
  posBlk0 : ℕ → S.TS → TOC (QB L) Dig S.Dig
  posBlkEnd : ℕ → S.TS → TOC (QB L) Dig S.Dig
  posOut0 : S.TS → TOC (QB L) Dig S.Dig
  posOutEnd : S.TS → TOC (QB L) Dig S.Dig
  decodeIn : S.Bytes → S.Dig → S.Dig → TOC (QB L) Dig (Option (S.InSeg × S.Dig × S.Dig))
  bindRoot : S.Dig → S.Dig → S.TS → TOC (QB L) Dig S.TS
  decodeFrame : ℕ → S.Bytes → S.Dig → S.Dig → TOC (QB L) Dig (Option (S.Frame × S.Dig))
  absorbStage : ℕ → S.TS → TOC (QB L) Dig S.TS
  decodeOut : S.Bytes → S.Dig → S.Dig → TOC (QB L) Dig (Option (S.OutSeg × S.JointProof × S.Dig))
  absorbA : ℕ → S.Frame → S.TS → TOC (QB L) Dig (Option S.TS)
  absorbM : ℕ → S.Frame → S.TS → TOC (QB L) Dig S.TS
  challenges : ℕ → S.TS → TOC (QB L) Dig (S.TS × S.Chal)
  absorbH : ℕ → S.Frame → S.TS → TOC (QB L) Dig (Option S.TS)
  slots : ℕ → S.Blk → S.Frame → S.Chal → S.TS → TOC (QB L) Dig (Option (S.TS × List (Lane × TermClaim) × S.Acc))
  maskVerify : ℕ → S.Frame → S.Acc → S.TS → TOC (QB L) Dig (Option S.TS)
  tower : ℕ → S.Dig → S.Dig → S.SrcClaims → S.TowerProof → S.TS → TOC (QB L) Dig (Option S.TS)
  inC : S.InSeg → S.TS → TOC (QB L) Dig (Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim × Option S.Dig))
  outC : S.OutSeg → S.TS → TOC (QB L) Dig (Option (S.TS × List (Lane × TermClaim) × List S.SeqClaim))
  joint : S.Dig → S.WideClaims → S.JointProof → S.TS → TOC (QB L) Dig (Option S.TS)

/-- Every step in `XT` forgets to `X`. -/
structure StepsForgets (XT : StepsT S L) (X : StepsOC S (QB L) Dig) : Prop where
  posIn0 : ∀ t, toOC (XT.posIn0 t) = X.pos t
  posInEnd : ∀ t, toOC (XT.posInEnd t) = X.pos t
  posBlk0 : ∀ k t, toOC (XT.posBlk0 k t) = X.pos t
  posBlkEnd : ∀ k t, toOC (XT.posBlkEnd k t) = X.pos t
  posOut0 : ∀ t, toOC (XT.posOut0 t) = X.pos t
  posOutEnd : ∀ t, toOC (XT.posOutEnd t) = X.pos t
  decodeIn : ∀ b d s, toOC (XT.decodeIn b d s) = X.decodeIn b d s
  bindRoot : ∀ b r t, toOC (XT.bindRoot b r t) = X.bindRoot b r t
  decodeFrame : ∀ k b d s, toOC (XT.decodeFrame k b d s) = X.decodeFrame k b d s
  absorbStage : ∀ k t, toOC (XT.absorbStage k t) = X.absorbStage k t
  decodeOut : ∀ b d s, toOC (XT.decodeOut b d s) = X.decodeOut b d s
  absorbA : ∀ k fr t, toOC (XT.absorbA k fr t) = X.absorbA k fr t
  absorbM : ∀ k fr t, toOC (XT.absorbM k fr t) = X.absorbM fr t
  challenges : ∀ k t, toOC (XT.challenges k t) = X.challenges t
  absorbH : ∀ k fr t, toOC (XT.absorbH k fr t) = X.absorbH k fr t
  slots : ∀ k blk fr ch t, toOC (XT.slots k blk fr ch t) = X.slots k blk fr ch t
  maskVerify : ∀ k fr acc t, toOC (XT.maskVerify k fr acc t) = X.maskVerify k fr acc t
  tower : ∀ k a h sc pf t, toOC (XT.tower k a h sc pf t) = X.tower a h sc pf t
  inC : ∀ s t, toOC (XT.inC s t) = X.inC s t
  outC : ∀ s t, toOC (XT.outC s t) = X.outC s t
  joint : ∀ root wc pf t, toOC (XT.joint root wc pf t) = X.joint root wc pf t

/-- Every step in `XT` has zero fresh queries. -/
structure StepsNoFresh (G : QB L → Dig) (XT : StepsT S L) : Prop where
  posIn0 : ∀ t, rlog G (XT.posIn0 t) = []
  posInEnd : ∀ t, rlog G (XT.posInEnd t) = []
  posBlk0 : ∀ k t, rlog G (XT.posBlk0 k t) = []
  posBlkEnd : ∀ k t, rlog G (XT.posBlkEnd k t) = []
  posOut0 : ∀ t, rlog G (XT.posOut0 t) = []
  posOutEnd : ∀ t, rlog G (XT.posOutEnd t) = []
  decodeIn : ∀ b d s, rlog G (XT.decodeIn b d s) = []
  bindRoot : ∀ b r t, rlog G (XT.bindRoot b r t) = []
  decodeFrame : ∀ k b d s, rlog G (XT.decodeFrame k b d s) = []
  absorbStage : ∀ k t, rlog G (XT.absorbStage k t) = []
  decodeOut : ∀ b d s, rlog G (XT.decodeOut b d s) = []
  absorbA : ∀ k fr t, rlog G (XT.absorbA k fr t) = []
  absorbM : ∀ k fr t, rlog G (XT.absorbM k fr t) = []
  challenges : ∀ k t, rlog G (XT.challenges k t) = []
  absorbH : ∀ k fr t, rlog G (XT.absorbH k fr t) = []
  slots : ∀ k blk fr ch t, rlog G (XT.slots k blk fr ch t) = []
  maskVerify : ∀ k fr acc t, rlog G (XT.maskVerify k fr acc t) = []
  tower : ∀ k a h sc pf t, rlog G (XT.tower k a h sc pf t) = []
  inC : ∀ s t, rlog G (XT.inC s t) = []
  outC : ∀ s t, rlog G (XT.outC s t) = []
  joint : ∀ root wc pf t, rlog G (XT.joint root wc pf t) = []

def ofoldMT {α β : Type} (f : β → α → TOC (QB L) Dig (Option β)) : β → List α → TOC (QB L) Dig (Option β)
  | b, [] => ret (some b)
  | b, a :: l => obind0 (f b a) fun b' => ofoldMT f b' l

theorem toOC_ofoldMT {α β : Type} (fT : β → α → TOC (QB L) Dig (Option β)) (fOC : β → α → OC (QB L) Dig (Option β))
    (hf : ∀ b a, toOC (fT b a) = fOC b a) :
    ∀ (b : β) (l : List α), toOC (ofoldMT fT b l) = ofoldM fOC b l
  | _, [] => rfl
  | b, a :: l => by
      rw [ofoldMT, ofoldM, toOC_obind0, hf]
      congr 1; funext b'
      exact toOC_ofoldMT fT fOC hf b' l

theorem rlog_ofoldMT {α β : Type} (G : QB L → Dig) (fT : β → α → TOC (QB L) Dig (Option β))
    (hf : ∀ b a, rlog G (fT b a) = []) : ∀ (b : β) (l : List α), rlog G (ofoldMT fT b l) = []
  | _, [] => rfl
  | b, a :: l => rlog_obind0 G _ _ (hf b a) fun b' => rlog_ofoldMT G fT hf b' l

def blockStepT (R : PureR S) (B : PureB S) (XT : StepsT S L) (segs : List S.Bytes) (binding : S.Dig)
    (st : S.TS × Census) (k : ℕ) : TOC (QB L) Dig (Option (S.TS × Census)) :=
  match st with
  | (tr, c) =>
  obind0 (ret (R.load k)) fun blk =>
  obind0 (ret (if (!R.passed k) = true then guard (R.stageOk k blk = true) else some ())) fun _ =>
  obind0 (ret (guard (R.layoutOk k = true))) fun _ =>
  obind0 (ret segs[k + 1]?) fun raw =>
  bind0 (XT.posBlk0 k tr) fun p =>
  obind0 (XT.decodeFrame k raw binding p) fun x => match x with
  | (fr, fin) =>
  bind0 (XT.absorbStage k tr) fun tr =>
  obind0 (ret (guard (B.revision2 k = true))) fun _ =>
  obind0 (ret (guard (B.pre k blk fr = true))) fun _ =>
  obind0 (XT.absorbA k fr tr) fun tr =>
  bind0 (XT.absorbM k fr tr) fun tr =>
  bind0 (XT.challenges k tr) fun y => match y with
  | (tr, ch) =>
  obind0 (XT.absorbH k fr tr) fun tr =>
  obind0 (XT.slots k blk fr ch tr) fun z => match z with
  | (tr, recs, acc) =>
  obind0 (ret (pushAll c (.block k) recs)) fun c =>
  obind0 (XT.maskVerify k fr acc tr) fun tr =>
  match B.finishClaims k acc with
  | (ac, hc, ic, oc) =>
  obind0 (ret (B.towerDecode k fr)) fun proof =>
  obind0 (ret (B.sourceClaims k ac hc)) fun sc =>
  obind0 (XT.tower k (B.aRoot fr) (B.hRoot fr) sc proof tr) fun tr =>
  obind0 (ret (guard ((ic.isEmpty && oc.isEmpty) = true))) fun _ =>
  bind0 (XT.posBlkEnd k tr) fun p =>
  obind0 (ret (guard (p = fin))) fun _ =>
  ret (some (tr, c))

def accTailT (R : PureR S) (XT : StepsT S L) (segs : List S.Bytes) (binding root : S.Dig) (tr : S.TS) (c : Census) :
    TOC (QB L) Dig (Option Unit) :=
  obind0 (ret (guard (R.towerOk = true))) fun _ =>
  obind0 (ret (guard (R.wireOk = true))) fun _ =>
  obind0 (ret segs[outIndex]?) fun rawO =>
  bind0 (XT.posOut0 tr) fun p =>
  obind0 (XT.decodeOut rawO binding p) fun x => match x with
  | (outSeg, proof, endO) =>
  obind0 (ret (guard (R.boundaryL = true))) fun _ =>
  obind0 (XT.outC outSeg tr) fun y => match y with
  | (tr, recs, ic) =>
  obind0 (ret (pushAll c .outC recs)) fun c =>
  obind0 (ret (guard (ic.isEmpty = true))) fun _ =>
  obind0 (ret (censusFinish c)) fun c =>
  obind0 (ret (R.evalClaims c)) fun wc =>
  obind0 (XT.joint root wc proof tr) fun tr =>
  bind0 (XT.posOutEnd tr) fun p =>
  ret (guard (p = endO))

def accRunT (R : PureR S) (B : PureB S) (XT : StepsT S L) (segs : List S.Bytes) (tr : S.TS) (raw0 : S.Bytes) :
    TOC (QB L) Dig (Option Unit) :=
  bind0 (XT.posIn0 tr) fun p =>
  obind0 (XT.decodeIn raw0 (R.state tr) p) fun x => match x with
  | (inSeg, root, end0) =>
  obind0 (ret (guard (R.towerOk = true))) fun _ =>
  obind0 (ret (guard (R.keyed tr = true))) fun _ =>
  bind0 (XT.bindRoot (R.state tr) root tr) fun tr' =>
  obind0 (XT.inC inSeg tr') fun y => match y with
  | (tr', recs, pending, bRoot) =>
  obind0 (ret (pushAll [] .inC recs)) fun c =>
  obind0 (ret (guard ((pending.isEmpty && bRoot.isNone) = true))) fun _ =>
  bind0 (XT.posInEnd tr') fun p =>
  obind0 (ret (guard (p = end0))) fun _ =>
  obind0 (ofoldMT (blockStepT R B XT segs (R.state tr)) (tr', c) (List.range blocks)) fun z => match z with
  | (tr', c) => accTailT R XT segs (R.state tr) root tr' c

def acceptT (R : PureR S) (B : PureB S) (XT : StepsT S L) (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    TOC (QB L) Dig (Option Unit) :=
  match entryChecks R E l segs with
  | none => ret none
  | some (tr, raw0) => accRunT R B XT segs tr raw0

theorem toOC_blockStepT {XT : StepsT S L} {X : StepsOC S (QB L) Dig} (hF : StepsForgets XT X)
    (R : PureR S) (B : PureB S) (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    toOC (blockStepT R B XT segs binding st k) = blockStepOC R B X segs binding st k := by
  obtain ⟨tr, c⟩ := st
  unfold blockStepT blockStepOC
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext blk
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext raw
  rw [toOC_bind0, hF.posBlk0]; congr 1; funext p
  rw [toOC_obind0, hF.decodeFrame]; congr 1; funext x; obtain ⟨fr, fin⟩ := x
  rw [toOC_bind0, hF.absorbStage]; congr 1; funext tr
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
  rw [toOC_obind0, hF.absorbA]; congr 1; funext tr
  rw [toOC_bind0, hF.absorbM]; congr 1; funext tr
  rw [toOC_bind0, hF.challenges]; congr 1; funext y; obtain ⟨tr, ch⟩ := y
  rw [toOC_obind0, hF.absorbH]; congr 1; funext tr
  rw [toOC_obind0, hF.slots]; congr 1; funext z; obtain ⟨tr, recs, acc⟩ := z
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext c
  rw [toOC_obind0, hF.maskVerify]; congr 1; funext tr
  obtain ⟨ac, hc, ic, oc⟩ := B.finishClaims k acc
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext proof
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext sc
  rw [toOC_obind0, hF.tower]; congr 1; funext tr
  refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
  rw [toOC_bind0, hF.posBlkEnd]; congr 1; funext p
  exact toOC_obind0 _ _

theorem rlog_blockStepT (G : QB L → Dig) {XT : StepsT S L} (hN : StepsNoFresh G XT)
    (R : PureR S) (B : PureB S) (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    rlog G (blockStepT R B XT segs binding st k) = [] := by
  obtain ⟨tr, c⟩ := st
  unfold blockStepT
  refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
    rlog_obind0 G _ _ rfl fun _ => rlog_bind0 G _ _ (hN.posBlk0 k _) fun _ =>
    rlog_obind0 G _ _ (hN.decodeFrame k _ _ _) fun x => ?_
  obtain ⟨fr, fin⟩ := x
  refine rlog_bind0 G _ _ (hN.absorbStage k _) fun _ => rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
    rlog_obind0 G _ _ (hN.absorbA k _ _) fun _ => rlog_bind0 G _ _ (hN.absorbM k _ _) fun _ =>
    rlog_bind0 G _ _ (hN.challenges k _) fun y => ?_
  obtain ⟨tr, ch⟩ := y
  refine rlog_obind0 G _ _ (hN.absorbH k _ _) fun _ => rlog_obind0 G _ _ (hN.slots k _ _ _ _) fun z => ?_
  obtain ⟨tr, recs, acc⟩ := z
  refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ (hN.maskVerify k _ _ _) fun _ => ?_
  obtain ⟨ac, hc, ic, oc⟩ := B.finishClaims k acc
  exact rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
    rlog_obind0 G _ _ (hN.tower k _ _ _ _ _) fun _ => rlog_obind0 G _ _ rfl fun _ =>
    rlog_bind0 G _ _ (hN.posBlkEnd k _) fun _ => rlog_obind0 G _ _ rfl fun _ => rfl

theorem toOC_acceptT {XT : StepsT S L} {X : StepsOC S (QB L) Dig} (hF : StepsForgets XT X)
    (R : PureR S) (B : PureB S) (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    toOC (acceptT R B XT E l segs) = acceptOC R B X E l segs := by
  unfold acceptT acceptOC
  cases entryChecks R E l segs with
  | none => rfl
  | some p =>
      obtain ⟨tr, raw0⟩ := p
      unfold accRunT accRunOC accTailT accTailOC
      rw [toOC_bind0, hF.posIn0]; congr 1; funext p0
      rw [toOC_obind0, hF.decodeIn]; congr 1; funext x; obtain ⟨inSeg, root, end0⟩ := x
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      rw [toOC_bind0, hF.bindRoot]; congr 1; funext tr'
      rw [toOC_obind0, hF.inC]; congr 1; funext y; obtain ⟨tr', recs, pending, bRoot⟩ := y
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext c
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      rw [toOC_bind0, hF.posInEnd]; congr 1; funext p1
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      rw [toOC_obind0, toOC_ofoldMT _ _ (toOC_blockStepT hF R B segs (R.state tr))]; congr 1; funext z
      obtain ⟨tr', c⟩ := z
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext rawO
      rw [toOC_bind0, hF.posOut0]; congr 1; funext p2
      rw [toOC_obind0, hF.decodeOut]; congr 1; funext x; obtain ⟨outSeg, proof, endO⟩ := x
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      rw [toOC_obind0, hF.outC]; congr 1; funext y; obtain ⟨tr, recs, ic⟩ := y
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext c
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext _
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext c
      refine toOC_obind0 _ _ |>.trans ?_; congr 1; funext wc
      rw [toOC_obind0, hF.joint]; congr 1; funext tr
      rw [toOC_bind0, hF.posOutEnd]; rfl

theorem rlog_acceptT (G : QB L → Dig) {XT : StepsT S L} (hN : StepsNoFresh G XT)
    (R : PureR S) (B : PureB S) (E : Entry S) (l : ℕ) (segs : List S.Bytes) :
    rlog G (acceptT R B XT E l segs) = [] := by
  unfold acceptT
  cases entryChecks R E l segs with
  | none => rfl
  | some p =>
      obtain ⟨tr, raw0⟩ := p
      unfold accRunT accTailT
      refine rlog_bind0 G _ _ (hN.posIn0 _) fun _ => rlog_obind0 G _ _ (hN.decodeIn _ _ _) fun x => ?_
      obtain ⟨inSeg, root, end0⟩ := x
      refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
        rlog_bind0 G _ _ (hN.bindRoot _ _ _) fun _ => rlog_obind0 G _ _ (hN.inC _ _) fun y => ?_
      obtain ⟨tr', recs, pending, bRoot⟩ := y
      refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
        rlog_bind0 G _ _ (hN.posInEnd _) fun _ => rlog_obind0 G _ _ rfl fun _ =>
        rlog_obind0 G _ _ (rlog_ofoldMT G _ (rlog_blockStepT G hN R B segs (R.state tr)) _ _) fun z => ?_
      obtain ⟨tr', c⟩ := z
      refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
        rlog_bind0 G _ _ (hN.posOut0 _) fun _ => rlog_obind0 G _ _ (hN.decodeOut _ _ _) fun x => ?_
      obtain ⟨outSeg, proof, endO⟩ := x
      refine rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ (hN.outC _ _) fun y => ?_
      obtain ⟨tr, recs, ic⟩ := y
      exact rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ rfl fun _ =>
        rlog_obind0 G _ _ rfl fun _ => rlog_obind0 G _ _ (hN.joint _ _ _ _) fun _ =>
        rlog_bind0 G _ _ (hN.posOutEnd _) fun _ => rfl

end Accept

/-! ## 5. Deployed receipt verifier twin (`verifyT`) -/

section DeployedV

variable {PublicBlock : Type} {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

def inDecPs (cL depthAH depthTok offTok : ℕ) (lvTok : List (Array Dig)) (ie : InEmitI) : ℕ → List ℕ
  | 0 => expPs cL (2 ^ 12) ie.inCI.offM ie.inCI.lvM ie.posM 12
  | 1 => expPs cL (2 ^ depthAH) ie.inCI.offA ie.inCI.lvA ie.posA depthAH
  | 2 => expPs cL (2 ^ depthAH) ie.inCI.offH ie.inCI.lvH ie.posH depthAH
  | _ => expPs cL (2 ^ depthTok) offTok lvTok ie.posT depthTok

def outDecPs (cL depthOutAH : ℕ) (oe : OutEmitI) : ℕ → List ℕ
  | 0 => expPs cL (2 ^ 12) oe.outCI.offM oe.outCI.lvM oe.posM 12
  | 1 => expPs cL (2 ^ depthOutAH) oe.outCI.offA oe.outCI.lvA oe.posA depthOutAH
  | _ => expPs cL (2 ^ depthOutAH) oe.outCI.offH oe.outCI.lvH oe.posH depthOutAH

def vDecFrameT (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (cL : ℕ) (trI : TraceI)
    (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    TOC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)) :=
  if V.layoutOk k = true then
    if hk : k < blocks then
      bind0 (decodeBlockT lo V.maskTag (Pb k).geom true ⟨k, hk⟩ binding start bytes
          (expPs cL (2 ^ 12) (trI.blkE k).blkI.offM (trI.blkE k).blkI.lvM (trI.blkE k).posM 12)) fun x =>
        ret (match x.toOption with
          | some (dec, ending) => some ((jCoreOf dec, some dec.tower), ending)
          | none => none)
    else ret none
  else ret none

/-- **The deployed receipt verifier's pure-reask steps (`QLVerify.vStepsOC`).** -/
def vStepsT (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) : StepsT (Layout PublicBlock) L where
  posIn0 t := reaskOnly [trI.inE.cPos0, trI.inE.cPos0 + 1] (posOC t)
  posInEnd t := reaskOnly [trI.inE.cPosEnd, trI.inE.cPosEnd + 1] (posOC t)
  posBlk0 k t := reaskOnly [(trI.blkE k).cPos0, (trI.blkE k).cPos0 + 1] (posOC t)
  posBlkEnd k t := reaskOnly [(trI.blkE k).cPosEnd, (trI.blkE k).cPosEnd + 1] (posOC t)
  posOut0 t := reaskOnly [trI.outE.cPos0, trI.outE.cPos0 + 1] (posOC t)
  posOutEnd t := reaskOnly [trI.outE.cPosEnd, trI.outE.cPosEnd + 1] (posOC t)
  decodeIn b d s := decodeInT lo V.maskTag (InWire.jInStageGeom V.input)
    (inDecPs cL depthAH depthTok offTok lvTok trI.inE) V.tokenRoot b d s
  bindRoot b r t := reaskOnly ((List.range (jBindOps (V.stmtDigest b) r).length).map (trI.inE.cBind + ·))
    (jOpsOC t (jBindOps (V.stmtDigest b) r))
  decodeFrame k b d s := vDecFrameT lo V Pb cL trI k b d s
  absorbStage k t := reaskOnly ((List.range (jStageOps k (V.blockDigest k)).length).map ((trI.blkE k).cStage + ·))
    (jOpsOC t (jStageOps k (V.blockDigest k)))
  decodeOut b d s := decodeOutT lo V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
    OutWire.shield3bOutJointGeo (outDecPs cL depthOutAH trI.outE) b d s
  absorbA k fr t := reaskOnly ((List.range 6).map ((trI.blkE k).blkI.offRootA + ·)) (absSrcOC labA fr.1.aRoot jSrcAV2 t)
  absorbM k fr t := reaskOnly [(trI.blkE k).blkI.offRootA + 6] (absMOC fr.1.maskRoot t)
  challenges k t := reaskOnly [(trI.blkE k).blkI.offSq1, (trI.blkE k).blkI.offSq2, (trI.blkE k).blkI.offSq3] (chalOC t)
  absorbH k fr t := reaskOnly ((List.range 6).map ((trI.blkE k).blkI.offRootH + ·)) (absSrcOC labH fr.1.hRoot jSrcHV2 t)
  slots k _ fr ch t := bind0 (vLoopReaskT (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t
      (trI.blkE k).blkI.slotIs) fun x => ret (match x with | .ok (_, acc, ios, t') => some (t', ios, acc) | .error _ => none)
  maskVerify k fr acc t :=
    if (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals then
      bind0 (reaskOnly (maskList cL (trI.blkE k).blkI.offM (trI.blkE k).blkI.lvM (trI.blkE k).blkI.offMaskP
          (trI.blkE k).blkI.endMaskP fr.1.maskOpen)
        (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t)) fun x => ret x.toOption
    else ret none
  tower k a h sc pf t := againOf (verifyOfInfo lo V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)
    (jCfgV2 V.blockKey V.nttLog) sc.1 t a h sc.2.1 sc.2.2 pf (trI.blkE k).blkI.bInfo) (trI.blkE k).blkI.bInfo.2.2
  inC s t := bind0 (incVerifyT lo V.input itag ilr iq ielr ieq cL depthAH depthTok offTok lvTok trI.inE.inCI
    V.tokenRoot s t) fun x => ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2, s.bRoot))
  outC s t := bind0 (outcVerifyT lo V.output otag olr oq cL depthOutAH trI.outE.outCI s t)
    fun x => ret ((x.toOption).map fun r => (r.2, r.1.1, r.1.2))
  joint root wc pf t := jointAttT lo V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog) t root wc pf
    trI.outE.jInfo

theorem vStepsT_forgets (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) :
    StepsForgets (vStepsT lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok lvTok trI)
      (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag) where
  posIn0 _ := toOC_reaskOnly _ _
  posInEnd _ := toOC_reaskOnly _ _
  posBlk0 _ _ := toOC_reaskOnly _ _
  posBlkEnd _ _ := toOC_reaskOnly _ _
  posOut0 _ := toOC_reaskOnly _ _
  posOutEnd _ := toOC_reaskOnly _ _
  decodeIn _ _ _ := toOC_decodeInT lo _ _ _ _ _ _ _
  bindRoot _ _ _ := toOC_reaskOnly _ _
  decodeFrame k b d s := by
    unfold vStepsT vStepsOC vDecFrameT vDecFrameOC
    dsimp only
    split_ifs
    · rw [toOC_bind0, toOC_decodeBlockT]; rfl
    · rfl
    · rfl
  absorbStage _ _ := toOC_reaskOnly _ _
  decodeOut _ _ _ := toOC_decodeOutT lo _ _ _ _ _ _ _
  absorbA _ _ _ := toOC_reaskOnly _ _
  absorbM _ _ _ := toOC_reaskOnly _ _
  challenges _ _ := toOC_reaskOnly _ _
  absorbH _ _ _ := toOC_reaskOnly _ _
  slots _ _ _ _ _ := by rw [vStepsT, vStepsOC]; dsimp only; rw [toOC_bind0, toOC_vLoopReaskT]; rfl
  maskVerify k fr acc t := by
    unfold vStepsT vStepsOC; dsimp only
    split_ifs
    · rw [toOC_bind0, toOC_reaskOnly]; rfl
    · rfl
  tower _ _ _ _ _ _ := (toOC_againOf _ _).trans (toOC_towerVerifyT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  inC _ _ := by rw [vStepsT, vStepsOC]; dsimp only; rw [toOC_bind0, toOC_incVerifyT]; rfl
  outC _ _ := by rw [vStepsT, vStepsOC]; dsimp only; rw [toOC_bind0, toOC_outcVerifyT]; rfl
  joint _ _ _ _ := toOC_jointAttT lo _ _ _ _ _ _ _

theorem vStepsT_noFresh (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) :
    StepsNoFresh G
      (vStepsT lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok lvTok trI) where
  posIn0 _ := rlog_reaskOnly G _ _
  posInEnd _ := rlog_reaskOnly G _ _
  posBlk0 _ _ := rlog_reaskOnly G _ _
  posBlkEnd _ _ := rlog_reaskOnly G _ _
  posOut0 _ := rlog_reaskOnly G _ _
  posOutEnd _ := rlog_reaskOnly G _ _
  decodeIn _ _ _ := rlog_decodeInT lo G _ _ _ _ _ _ _
  bindRoot _ _ _ := rlog_reaskOnly G _ _
  decodeFrame k b d s := by
    unfold vStepsT vDecFrameT; dsimp only
    split_ifs
    · exact rlog_bind0 G _ _ (rlog_decodeBlockT lo G _ _ _ _ _ _ _ _) (fun _ => rfl)
    · rfl
    · rfl
  absorbStage _ _ := rlog_reaskOnly G _ _
  decodeOut _ _ _ := rlog_decodeOutT lo G _ _ _ _ _ _ _
  absorbA _ _ _ := rlog_reaskOnly G _ _
  absorbM _ _ _ := rlog_reaskOnly G _ _
  challenges _ _ := rlog_reaskOnly G _ _
  absorbH _ _ _ := rlog_reaskOnly G _ _
  slots _ _ _ _ _ := rlog_bind0 G _ _ (rlog_vLoopReaskT G _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => rfl)
  maskVerify k fr acc t := by
    unfold vStepsT; dsimp only
    split_ifs
    · exact rlog_bind0 G _ _ (rlog_reaskOnly G _ _) (fun _ => rfl)
    · rfl
  tower _ _ _ _ _ _ := rlog_againOf G _ _
  inC _ _ := rlog_bind0 G _ _ (rlog_incVerifyT lo G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => rfl)
  outC _ _ := rlog_bind0 G _ _ (rlog_outcVerifyT lo G _ _ _ _ _ _ _ _ _) (fun _ => rfl)
  joint _ _ _ _ := rlog_jointAttT lo G _ _ _ _ _ _ _

/-- **The deployed receipt verifier twin (`QLVerify.verifyOC`), with zero fresh queries.** -/
def verifyT (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) (frames : List (List UInt8)) : TOC (QB L) Dig (Option Unit) :=
  acceptT (vPureR V) (vPureB Pb)
    (vStepsT lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok lvTok trI)
    V.entry blocks frames

/-- **`verifyT` forgets to `QLVerify.verifyOC`, with no premise.** -/
theorem toOC_verifyT (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) (frames : List (List UInt8)) :
    toOC (verifyT lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok lvTok trI frames) =
      verifyOC lo V Pb itag ilr iq ielr ieq otag olr oq btag frames :=
  toOC_acceptT (vStepsT_forgets lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok
    lvTok trI) (vPureR V) (vPureB Pb) V.entry blocks frames

/-- **`verifyT` asks zero fresh queries on every oracle, with no premise.** -/
theorem rlog_verifyT (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag) (cL depthAH depthTok depthOutAH offTok : ℕ)
    (lvTok : List (Array Dig)) (trI : TraceI) (frames : List (List UInt8)) :
    rlog G (verifyT lo V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok lvTok trI
      frames) = [] :=
  rlog_acceptT G (vStepsT_noFresh lo G V Pb itag ilr iq ielr ieq otag olr oq btag cL depthAH depthTok depthOutAH offTok
    lvTok trI) (vPureR V) (vPureB Pb) V.entry blocks frames

end DeployedV

/-! ## 6. Non-vacuity: empty `ofoldMT` + unbuilt-rulings refusal control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Entry QLVAcc.uSig
  premises e := e = QLVAcc.ncEntry
  honestAccepts e :=
    (∀ (G : QB 64 → Dig) (f : ℕ → ℕ → TOC (QB 64) Dig (Option ℕ)) (b : ℕ),
      (ofoldMT f b []).run G = some b ∧ rlog G (ofoldMT f b []) = []) ∧
    ∀ (G : QB 64 → Dig) (R : PureR QLVAcc.uSig) (B : PureB QLVAcc.uSig) (XT : StepsT QLVAcc.uSig 64) l segs,
      (acceptT R B XT e l segs).run G = none ∧ rlog G (acceptT R B XT e l segs) = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨QLVAcc.ncEntry, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Verify
