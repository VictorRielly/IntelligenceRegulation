/-
The shared query-log model of the honest prover, part 36: the receipt verifier's three frame readers by queries.

The verifier re-run at the end of the release (`LeafRuleRun.verifiedPublicViewR`) first reads the 28 frames. Each
reader is pure except for the retained-opening expansion (`LeafRuleProver.expandR lr`, by queries
`QLFront.expandOCR`). This file:

* the byte-reader layer `RdOC` (`qvLift`, `qvBnd`, with `qvBnd_run`: the run of an OC reader is the `Rd` reader of the
  runs), and **`qvRestore`** (`J.Blk.rdRestore` with the expansion by queries);
* **`qvJDecode`** (`J.Blk.jDecode`, the block frame reader) and **`decodeBlockOC`** (`decodeInstalledJBlockR lr`);
* **`decOpensOC`** (`J.Run.jDecOpens`), **`decodeInOC`** (`decodeInstalledJInR lr`, through `J.Run.decodeJointIn`);
* **`decodeOutOC`** (`OutWire.decodeJointOut` at the reader `expandOutR lr`, through `decodeJOutEndpoint`);
* budgets: each reader asks only its expansions' queries (`qvRestore_bounded`, `decOpensOC_bounded`, ...).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a restore of an empty byte list with a clear part refuses with no query
(`ncRestore_trunc`, the failure control), and the restore of a well-formed record runs the expansion on its compact
bytes (`ncRestore_runs`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVDec

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (JFrame rdRestore rdMaskTower rdJBody jDecode jValidates rdJHeader jLimit)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInWireGeomOk jInWirePrefix jInWireLimit)
open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOut decodeJOutEndpoint jOutRetainedRead jOutColumnsLimit
  jOutWireGeomOk jOutWirePrefix jOutWireLimit)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR expandOCR_run expandOCR_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupReadR decodeInstalledJInR decodeInstalledJInBytesR
  decodeInstalledJBlockR)
open ZK60.B6b.TowerExec (JointGeo jointWireLen)

/-! ## 1. Byte readers by queries -/

section Rd

variable {L : ℕ} {α β : Type}

/-- A byte reader by queries. -/
abbrev RdOC (L : ℕ) (α : Type) : Type := List UInt8 → OC (QB L) Dig (Except String (α × List UInt8))

/-- A pure reader, asking nothing. -/
def qvLift (r : Rd α) : RdOC L α := fun bs => .ret (r bs)

/-- One reader by queries, then the next on what is left. -/
def qvBnd (r : RdOC L α) (f : α → RdOC L β) : RdOC L β := fun bs =>
  (r bs).bind fun x => match x with
    | .ok (a, rest) => f a rest
    | .error e => .ret (.error e)

theorem qvLift_run (G : QB L → Dig) (r : Rd α) (bs : List UInt8) : (qvLift (L := L) r bs).run G = r bs := rfl

theorem qvBnd_run (G : QB L → Dig) (r : RdOC L α) (f : α → RdOC L β) (bs : List UInt8) :
    (qvBnd r f bs).run G = Rd.bnd (fun bs => (r bs).run G) (fun a bs => (f a bs).run G) bs := by
  unfold qvBnd Rd.bnd
  rw [OC.run_bind]
  dsimp only
  rcases (r bs).run G with e | ⟨a, rest⟩ <;> rfl

theorem qvLift_bounded (r : Rd α) (bs : List UInt8) : (qvLift (L := L) r bs).Bounded 0 := trivial

theorem qvBnd_bounded {r : RdOC L α} {f : α → RdOC L β} {a b : ℕ} (hr : ∀ bs, (r bs).Bounded a)
    (hf : ∀ x bs, (f x bs).Bounded b) (bs : List UInt8) : (qvBnd r f bs).Bounded (a + b) :=
  OC.Bounded.bind (hr bs) fun x => by
    rcases x with e | ⟨x, rest⟩
    · exact ret_bounded (I := QB L) (O := Dig) _ b
    · exact hf x rest

/-- **`rdRestore` by queries**: the clear part, the compact length and bytes (pure), then the expansion. -/
def qvRestore (clear : ℕ) (limit : Except String ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) : RdOC L (List UInt8) := fun bs =>
  match limit with
  | .error e => .ret (.error e)
  | .ok lim =>
    qvBnd (qvLift (rdBytes clear)) (fun c => qvBnd (qvLift ZK60.J.Blk.rdU32) fun n =>
      qvBnd (qvLift (Rd.guard (lim < n) "compact opening exceeds geometry")) fun _ =>
      qvBnd (qvLift (rdBytes n)) fun w rest =>
        (eOC w).bind fun r => .ret (match r with
          | .ok recs => .ok (c ++ recs, rest)
          | .error e => .error e)) bs

theorem qvRestore_run (G : QB L → Dig) (clear : ℕ) (limit : Except String ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (e : List UInt8 → Except String (List UInt8))
    (hE : ∀ w, (eOC w).run G = e w) (bs : List UInt8) :
    (qvRestore clear limit eOC bs).run G = rdRestore clear limit e bs := by
  unfold qvRestore rdRestore
  cases limit with
  | error x => rfl
  | ok lim =>
    simp only [qvBnd_run, qvLift_run, OC.run_bind, hE]
    rfl

theorem qvRestore_bounded (clear : ℕ) (limit : Except String ℕ)
    (eOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (b : ℕ) (hE : ∀ w, (eOC w).Bounded b)
    (bs : List UInt8) : (qvRestore clear limit eOC bs).Bounded b := by
  unfold qvRestore
  cases limit with
  | error x => trivial
  | ok lim =>
    dsimp only
    refine OC.Bounded.mono (qvBnd_bounded (fun _ => qvLift_bounded _ _) (fun _ _ => qvBnd_bounded
      (fun _ => qvLift_bounded _ _) (fun _ _ => qvBnd_bounded (fun _ => qvLift_bounded _ _)
      (fun _ _ => qvBnd_bounded (fun _ => qvLift_bounded _ _) (fun w rest =>
        OC.Bounded.bind (hE w) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) _) _) _) bs) (by omega)

end Rd

/-! ## 2. The block frame reader -/

section Block

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The pure rest of `rdMaskTower` after `M`'s restore. -/
def mtPost (g : Geom) (maxTower : ℕ) (mb : List UInt8) : Rd (Block.MaskOpening × List UInt8) :=
  match rdMask g mb with
  | .error e => Rd.fail e
  | .ok (m, mrest) =>
    Rd.bnd ZK60.J.Blk.rdU32 fun len => Rd.bnd (Rd.guard (len = 0 ∨ maxTower < len) "compact A/H opening exceeds limit")
      fun _ => Rd.bnd (rdBytes len) fun tw =>
      Rd.bnd (Rd.guard (mrest ≠ []) "compact opening disagrees with native geometry") fun _ => Rd.ret (m, tw)

/-- `rdJBody` by queries, at an expansion computation `eOC` (root, compact bytes). -/
def qvJBody (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) : RdOC L (JFrame × Dig) :=
  qvBnd (qvLift (rdJHeader total index bindg start)) fun _ =>
  qvBnd (qvLift rdDig) fun a => qvBnd (qvLift rdDig) fun h => qvBnd (qvLift rdDig) fun m =>
  qvBnd (qvLift (rdSlots (g.slots.zip g.terms))) fun slots =>
  qvBnd (qvBnd (qvRestore (2 * g.maskVec * 16) mLimit (eOC m)) fun mb => qvLift (mtPost g maxTower mb)) fun mt =>
  qvBnd (qvLift rdDig) fun e => qvLift (Rd.ret (⟨a, h, m, slots, mt.1, mt.2⟩, e))

theorem qvJBody_run (G : QB L → Dig) (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (e : Dig → List UInt8 → Except String (List UInt8)) (hE : ∀ m w, (eOC m w).run G = e m w)
    (maxTower : ℕ) (bs : List UInt8) :
    (qvJBody g total index bindg start mLimit eOC maxTower bs).run G
      = rdJBody g total index bindg start mLimit e maxTower bs := by
  unfold qvJBody rdJBody rdMaskTower
  simp only [qvBnd_run, qvLift_run, qvRestore_run G _ _ _ _ (hE _)]
  rfl

theorem qvJBody_bounded (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (b : ℕ) (hE : ∀ m w, (eOC m w).Bounded b)
    (maxTower : ℕ) (bs : List UInt8) : (qvJBody g total index bindg start mLimit eOC maxTower bs).Bounded b := by
  unfold qvJBody
  have h0 : ∀ {γ : Type} (r : Rd γ), ∀ bs, (qvLift (L := L) r bs).Bounded 0 := fun r bs => qvLift_bounded r bs
  refine OC.Bounded.mono (qvBnd_bounded (h0 _) (fun _ _ => qvBnd_bounded (h0 _) (fun a _ => qvBnd_bounded (h0 _)
    (fun h _ => qvBnd_bounded (h0 _) (fun m _ => qvBnd_bounded (h0 _) (fun slots _ => qvBnd_bounded
    (qvBnd_bounded (qvRestore_bounded _ _ _ b (hE m)) (fun _ _ => h0 _ _))
    (fun mt _ => qvBnd_bounded (h0 _) (fun _ _ => h0 _ _) _) _) _) _) _) _) bs) (by omega)

/-- **`jDecode` by queries** (the block frame reader at an expansion computation). -/
def qvJDecode (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (bytes : List UInt8) :
    OC (QB L) Dig (Except String (JFrame × Dig)) :=
  match limit with
  | .error e => .ret (.error e)
  | .ok lim =>
    if lim < bytes.length then .ret (.error "joint classifier block exceeds expected extent")
    else (qvJBody g total index bindg start mLimit eOC maxTower bytes).bind fun x => .ret (match x with
      | .error e => .error e
      | .ok (r, rest) =>
        if rest ≠ [] then .error "trailing joint classifier block bytes"
        else if jValidates g maxTower r.1 then .ok r else .error "joint compact block opening shape")

theorem qvJDecode_run (G : QB L → Dig) (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (e : Dig → List UInt8 → Except String (List UInt8)) (hE : ∀ m w, (eOC m w).run G = e m w)
    (maxTower : ℕ) (bytes : List UInt8) :
    (qvJDecode g limit total index bindg start mLimit eOC maxTower bytes).run G
      = jDecode g limit total index bindg start mLimit e maxTower bytes := by
  unfold qvJDecode jDecode
  cases limit with
  | error x => rfl
  | ok lim =>
    dsimp only
    rw [apply_ite (OC.run G)]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    rw [OC.run_bind, qvJBody_run G g total index bindg start mLimit eOC e hE]
    rfl

theorem qvJDecode_bounded (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (eOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (b : ℕ)
    (hE : ∀ m w, (eOC m w).Bounded b) (maxTower : ℕ) (bytes : List UInt8) :
    (qvJDecode g limit total index bindg start mLimit eOC maxTower bytes).Bounded b := by
  unfold qvJDecode
  cases limit with
  | error x => trivial
  | ok lim =>
    dsimp only
    split
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (qvJBody_bounded g total index bindg start mLimit eOC b hE maxTower
        bytes) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) (by omega)

/-- **`decodeInstalledJBlockR lr` by queries.** -/
def decodeBlockOC (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig) (bytes : List UInt8) :
    OC (QB L) Dig (Except String (JFrame × Dig)) :=
  qvJDecode g (jLimit g blocks (k.val + 1) rev2 blockTowerCap) segments (k.val + 1) binding start
    (retainedMaskExtent g) (expandOCR lo tag (maskColumns g)) blockTowerCap bytes

theorem decodeBlockOC_run (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks)
    (binding start : Dig) (bytes : List UInt8) :
    (decodeBlockOC lo tag g rev2 k binding start bytes).run G
      = decodeInstalledJBlockR lr (liftH G) tag g rev2 k binding start bytes := by
  unfold decodeBlockOC decodeInstalledJBlockR
  exact qvJDecode_run G _ _ _ _ _ _ _ _ _ (fun m w => expandOCR_run lo G tag (maskColumns g) m w) _ bytes

/-- The block reader's budget: one expansion of `M`. -/
def decBlkB (bd : ℕ) (g : Geom) : ℕ := (bd + (maskColumns g).depth) * (maskColumns g).count

theorem decodeBlockOC_bounded (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : (decodeBlockOC lo tag g rev2 k binding start bytes).Bounded (decBlkB lo.bd g) :=
  qvJDecode_bounded _ _ _ _ _ _ _ _ _ (fun m w => expandOCR_bounded lo tag (maskColumns g) m w) _ bytes

end Block

/-! ## 3. The IN-C and OUT-C readers -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`jDecOpens` by queries**, at an opening-reader computation. -/
def decOpensOC (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) :
    ℕ → List (List UInt8) → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))
  | _, [], raw => .ret (.ok ([], raw))
  | i, k :: ks, raw =>
    ebind (opOC i k raw) fun p => ebind (decOpensOC opOC (i + 1) ks p.2) fun q => .ret (.ok (p.1 ++ q.1, q.2))

theorem decOpensOC_run (G : QB L → Dig)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hO : ∀ i k raw, (opOC i k raw).run G = opDec i k raw) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8), (decOpensOC opOC i ks raw).run G = jDecOpens opDec i ks raw
  | _, [], raw => rfl
  | i, k :: ks, raw => by
    rw [decOpensOC, jDecOpens, ebind_run, hO]
    cases opDec i k raw with
    | error e => rfl
    | ok p =>
      show OC.run G (ebind _ _) = _
      rw [ebind_run, decOpensOC_run G opOC opDec hO (i + 1) ks p.2]
      simp only [Bind.bind, Except.bind]
      cases jDecOpens opDec (i + 1) ks p.2 with
      | error e => rfl
      | ok q => rfl

/-- Summed per-index budget of the openings `i, i + 1, …`. -/
def opsB (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => b i + opsB b (i + 1) n

theorem decOpensOC_bounded
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hO : ∀ i k raw, (opOC i k raw).Bounded (b i)) :
    ∀ (i : ℕ) (ks : List (List UInt8)) (raw : List UInt8), (decOpensOC opOC i ks raw).Bounded (opsB b i ks.length)
  | _, [], raw => trivial
  | i, k :: ks, raw => by
    rw [decOpensOC]
    refine OC.Bounded.mono (ebind_bounded (hO i k raw) fun p => ebind_bounded (decOpensOC_bounded opOC b hO (i + 1) ks
      p.2) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) ?_
    simp only [List.length_cons, opsB]
    omega

/-- **`groupReadR lr` by queries.** -/
def groupReadOCR (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  match groupAt g i with
  | none => .ret (.error "unexpected IN-C retained group")
  | some d =>
    match digOf? key with
    | none => .ret (.error "invalid retained root extent")
    | some root => qvRestore d.clear (groupBound d) (expandOCR lo tag d.columns root) raw

theorem groupReadOCR_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOCR lo tag g i key raw).run G = groupReadR lr (liftH G) tag g i key raw := by
  unfold groupReadOCR groupReadR
  cases groupAt g i with
  | none => rfl
  | some d =>
    simp only [Bind.bind, Except.bind]
    cases digOf? key with
    | none => rfl
    | some root => exact qvRestore_run G _ _ _ _ (fun w => expandOCR_run lo G tag d.columns root w) raw

/-- One IN-C group's budget: its expansion (zero for an index with no group). -/
def grpB (bd : ℕ) (g : StageGeom) (i : ℕ) : ℕ :=
  match groupAt g i with
  | none => 0
  | some d => (bd + d.columns.depth) * d.columns.count

theorem groupReadOCR_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    (groupReadOCR lo tag g i key raw).Bounded (grpB lo.bd g i) := by
  unfold groupReadOCR grpB
  cases groupAt g i with
  | none => trivial
  | some d =>
    dsimp only
    cases digOf? key with
    | none => trivial
    | some root => exact qvRestore_bounded _ _ _ _ (fun w => expandOCR_bounded lo tag d.columns root w) raw

/-- **`decodeJointIn` by queries**, at an opening-reader computation. -/
def decJointInOC (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming binding start : Dig) (bytes : List UInt8) : OC (QB L) Dig (Except String (StageSeg × Dig × Dig)) :=
  if geomOk = false then .ret (.error "joint endpoint geometry does not match installed stage") else
  if limit < bytes.length then .ret (.error "joint endpoint exceeds its geometry") else
  ebind (.ret (ZK60.J.Blk.rdJHeader (ZK60.J.blocks + 2) 0 binding start bytes)) fun hr =>
  ebind (.ret (jTake 32 hr.2)) fun p0 =>
  ebind (.ret (jDigOf p0.1)) fun jroot =>
  ebind (.ret (jTake (pfx - ZK60.J.Blk.runHeader) p0.2)) fun p1 =>
  ebind (.ret (jTake 32 p1.1)) fun pa =>
  ebind (.ret (jTake 32 pa.2)) fun ph =>
  ebind (.ret (jTake 32 ph.2)) fun pm =>
  ebind (decOpensOC opOC 0 [pm.1, pa.1, ph.1, incoming.toList] p1.2) fun po =>
  .ret (jTake segTrailer po.2 >>= fun pt =>
    if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
    decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (p1.1 ++ (po.1 ++ pt.1))) >>= fun r =>
    .ok (r.1, jroot, r.2))

theorem decJointInOC_run (G : QB L → Dig) (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hO : ∀ i k raw, (opOC i k raw).run G = opDec i k raw) (incoming binding start : Dig) (bytes : List UInt8) :
    (decJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes).run G
      = decodeJointIn g geomOk pfx limit segTrailer opDec incoming binding start bytes := by
  unfold decJointInOC decodeJointIn
  rw [apply_ite (OC.run G)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [apply_ite (OC.run G)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [ebind_run, OC.run, decOpensOC_run G opOC opDec hO]
  rfl

theorem decJointInOC_bounded (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hO : ∀ i k raw, (opOC i k raw).Bounded (b i)) (incoming binding start : Dig) (bytes : List UInt8) :
    (decJointInOC g geomOk pfx limit segTrailer opOC incoming binding start bytes).Bounded (opsB b 0 4) := by
  unfold decJointInOC
  split
  · trivial
  split
  · trivial
  have h0 : ∀ {γ δ : Type} (x : Except String γ) (k : γ → OC (QB L) Dig (Except String δ)) (n : ℕ),
      (∀ y, (k y).Bounded n) → (ebind (.ret x) k).Bounded n := fun x k n hk => by
    rcases x with e | y
    · trivial
    · exact hk y
  refine h0 _ _ _ fun hr => h0 _ _ _ fun p0 => h0 _ _ _ fun jroot => h0 _ _ _ fun p1 => h0 _ _ _ fun pa =>
    h0 _ _ _ fun ph => h0 _ _ _ fun pm => ?_
  exact OC.Bounded.mono (ebind_bounded (decOpensOC_bounded opOC b hO 0 _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) (by simp)

/-- **`decodeInstalledJInBytesR lr` by queries** (the IN-C reader of the run's `decodeIn`). -/
def decodeInOC (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × Dig × Dig)) :=
  (decJointInOC g (jInWireGeomOk g) (jInWirePrefix g) (jInWireLimit g) 32 (groupReadOCR lo tag g) incoming binding
    start bytes).bind fun r => .ret r.toOption

theorem decodeInOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8)
    (binding start : Dig) :
    (decodeInOC lo tag g incoming bytes binding start).run G
      = decodeInstalledJInBytesR lr (liftH G) tag g incoming bytes binding start := by
  unfold decodeInOC decodeInstalledJInBytesR decodeInstalledJInR
  rw [OC.run_bind, decJointInOC_run G _ _ _ _ _ _ _ (groupReadOCR_run lo G tag g)]
  rfl

theorem decodeInOC_bounded (tag : MTag) (g : StageGeom) (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    (decodeInOC lo tag g incoming bytes binding start).Bounded (opsB (grpB lo.bd g) 0 4 + 0) :=
  OC.Bounded.bind (decJointInOC_bounded _ _ _ _ _ _ _ (groupReadOCR_bounded lo tag g) _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0

/-- **`jOutRetainedRead` by queries**, at a group-expansion computation. -/
def outReadOC (g : StageGeom) (eOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (i : ℕ) (key raw : List UInt8) : OC (QB L) Dig (Except String (List UInt8 × List UInt8)) :=
  match i with
  | 0 => qvRestore (2 * g.g.maskVec * 16) (jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath) (eOC 0 key) raw
  | 1 => qvRestore ((g.g.aGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path)
      (eOC 1 key) raw
  | 2 => qvRestore ((g.g.hGroups + 1) * g.g.blk.vec * 16) (jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path)
      (eOC 2 key) raw
  | _ => .ret (.error "unexpected OUT-C retained group")

theorem outReadOC_run (G : QB L → Dig) (g : StageGeom)
    (eOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (e : ℕ → List UInt8 → List UInt8 → Except String (List UInt8)) (hE : ∀ i key w, (eOC i key w).run G = e i key w)
    (i : ℕ) (key raw : List UInt8) : (outReadOC g eOC i key raw).run G = jOutRetainedRead g e i key raw := by
  match i with
  | 0 => exact qvRestore_run G _ _ _ _ (hE 0 key) raw
  | 1 => exact qvRestore_run G _ _ _ _ (hE 1 key) raw
  | 2 => exact qvRestore_run G _ _ _ _ (hE 2 key) raw
  | n + 3 => rfl

/-- **`expandOutR lr` by queries.** -/
def expandOutOCR (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match outColumns g i with
  | none => .ret (.error "unexpected OUT-C retained group")
  | some d =>
    match digOf? key with
    | none => .ret (.error "invalid retained root extent")
    | some root => expandOCR lo tag d root compact

theorem expandOutOCR_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    (expandOutOCR lo tag g i key compact).run G = expandOutR lr (liftH G) tag g i key compact := by
  unfold expandOutOCR expandOutR
  cases outColumns g i with
  | none => rfl
  | some d =>
    simp only [Bind.bind, Except.bind]
    cases digOf? key with
    | none => rfl
    | some root => exact expandOCR_run lo G tag d root compact

/-- One OUT-C group's budget. -/
def outGrpB (bd : ℕ) (g : StageGeom) (i : ℕ) : ℕ :=
  match outColumns g i with
  | none => 0
  | some d => (bd + d.depth) * d.count

theorem expandOutOCR_bounded (tag : MTag) (g : StageGeom) (i : ℕ) (key compact : List UInt8) :
    (expandOutOCR lo tag g i key compact).Bounded (outGrpB lo.bd g i) := by
  unfold expandOutOCR outGrpB
  cases outColumns g i with
  | none => trivial
  | some d =>
    dsimp only
    cases digOf? key with
    | none => trivial
    | some root => exact expandOCR_bounded lo tag d root compact

theorem outReadOC_bounded (g : StageGeom)
    (eOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (b : ℕ → ℕ)
    (hE : ∀ i key w, (eOC i key w).Bounded (b i)) (i : ℕ) (key raw : List UInt8) :
    (outReadOC g eOC i key raw).Bounded (b i) := by
  match i with
  | 0 => exact qvRestore_bounded _ _ _ _ (hE 0 key) raw
  | 1 => exact qvRestore_bounded _ _ _ _ (hE 1 key) raw
  | 2 => exact qvRestore_bounded _ _ _ _ (hE 2 key) raw
  | n + 3 => trivial

/-- **`decodeJOutEndpoint` by queries**, at an opening-reader computation (the proof reader is pure). -/
def decJOutOC {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8) :
    OC (QB L) Dig (Except String (StageSeg × Proof × Dig)) :=
  if geomOk = false then .ret (.error "joint endpoint geometry does not match installed stage") else
  if limit < bytes.length then .ret (.error "joint endpoint exceeds its geometry") else
  ebind (.ret (ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start bytes)) fun hr =>
  ebind (.ret (jTake (pfx - ZK60.J.Blk.runHeader) hr.2)) fun body =>
  ebind (.ret (jTake 32 body.1)) fun pa =>
  ebind (.ret (jTake 32 pa.2)) fun ph =>
  ebind (.ret (jTake 32 ph.2)) fun pm =>
  ebind (decOpensOC opOC 0 [pm.1, pa.1, ph.1] body.2) fun po =>
  .ret (jTake jointSize po.2 >>= fun att =>
    proofDec att.1 >>= fun proof =>
    jTake segTrailer att.2 >>= fun pt =>
    if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
    decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (body.1 ++ (po.1 ++ pt.1))) >>= fun r =>
    .ok (r.1, proof, r.2))

theorem decJOutOC_run {Proof : Type} (G : QB L → Dig) (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hO : ∀ i k raw, (opOC i k raw).run G = opDec i k raw) (proofDec : List UInt8 → Except String Proof)
    (binding start : Dig) (bytes : List UInt8) :
    (decJOutOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes).run G
      = decodeJOutEndpoint g geomOk pfx limit jointSize segTrailer opDec proofDec binding start bytes := by
  unfold decJOutOC decodeJOutEndpoint
  rw [apply_ite (OC.run G)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [apply_ite (OC.run G)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [ebind_run, OC.run, decOpensOC_run G opOC opDec hO]
  rfl

theorem decJOutOC_bounded {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit jointSize segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))) (b : ℕ → ℕ)
    (hO : ∀ i k raw, (opOC i k raw).Bounded (b i)) (proofDec : List UInt8 → Except String Proof)
    (binding start : Dig) (bytes : List UInt8) :
    (decJOutOC g geomOk pfx limit jointSize segTrailer opOC proofDec binding start bytes).Bounded (opsB b 0 3) := by
  unfold decJOutOC
  split
  · trivial
  split
  · trivial
  have h0 : ∀ {γ δ : Type} (x : Except String γ) (k : γ → OC (QB L) Dig (Except String δ)) (n : ℕ),
      (∀ y, (k y).Bounded n) → (ebind (.ret x) k).Bounded n := fun x k n hk => by
    rcases x with e | y
    · trivial
    · exact hk y
  refine h0 _ _ _ fun hr => h0 _ _ _ fun body => h0 _ _ _ fun pa => h0 _ _ _ fun ph => h0 _ _ _ fun pm => ?_
  exact OC.Bounded.mono (ebind_bounded (decOpensOC_bounded opOC b hO 0 _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) (by simp)

/-- **The OUT-C reader of the run's `decodeOut`** (`decodeJointOut` at `expandOutR lr`, then `toOption`). -/
def decodeOutOC (tag : MTag) (g : StageGeom) (J : JointGeo) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)) :=
  (decJOutOC g (jOutWireGeomOk g) (jOutWirePrefix g) (jOutWireLimit g J) (jointWireLen J) 32
    (outReadOC g (expandOutOCR lo tag g)) (decodeJAttachment J) binding start bytes).bind fun r => .ret r.toOption

theorem decodeOutOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (bytes : List UInt8)
    (binding start : Dig) :
    (decodeOutOC lo tag g J bytes binding start).run G
      = (decodeJointOut g J (expandOutR lr (liftH G) tag g) binding start bytes).toOption := by
  unfold decodeOutOC decodeJointOut
  rw [OC.run_bind, decJOutOC_run G _ _ _ _ _ _ _ _ (outReadOC_run G g _ _ (expandOutOCR_run lo G tag g))]
  rfl

theorem decodeOutOC_bounded (tag : MTag) (g : StageGeom) (J : JointGeo) (bytes : List UInt8) (binding start : Dig) :
    (decodeOutOC lo tag g J bytes binding start).Bounded (opsB (outGrpB lo.bd g) 0 3 + 0) :=
  OC.Bounded.bind (decJOutOC_bounded _ _ _ _ _ _ _ _ (outReadOC_bounded g _ _ (expandOutOCR_bounded lo tag g)) _ _ _ _)
    fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Stage

/-! ## 4. Non-vacuity -/

/-- **Failure control.** A restore with a nonempty clear part on no bytes refuses, with no query. -/
theorem ncRestore_trunc (eOC : List UInt8 → OC (QB 256) Dig (Except String (List UInt8))) (G : QB 256 → Dig) :
    (qvRestore 1 (.ok 8) eOC []).run G = .error truncMsg := by
  rw [qvRestore_run G 1 (.ok 8) eOC (fun w => (eOC w).run G) (fun _ => rfl)]
  rfl

/-- **Fixture.** On a well-formed record (no clear part, length `1`, one compact byte) the restore returns the
expansion's output on that byte. -/
theorem ncRestore_runs (G : QB 256 → Dig) :
    (qvRestore 0 (.ok 8) (fun w => .ret (.ok (w ++ w))) [1, 0, 0, 0, 7]).run G = .ok ([7, 7], []) := by
  rw [qvRestore_run G 0 (.ok 8) _ (fun w => .ok (w ++ w)) (fun _ => rfl)]
  decide

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 256 → Dig
  premises G := G = fun _ => zeroDig
  honestAccepts G := (qvRestore 0 (.ok 8) (fun w => .ret (.ok (w ++ w))) [1, 0, 0, 0, 7]).run G = .ok ([7, 7], [])
    ∧ (qvRestore 1 (.ok 8) (fun w => .ret (.ok w)) []).run G ≠ .ok ([], [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, rfl, ncRestore_runs _, by rw [ncRestore_trunc]; exact fun h => by cases h⟩

end ZK60.Lib.SegmentRun.JPrivacy.QLVDec
