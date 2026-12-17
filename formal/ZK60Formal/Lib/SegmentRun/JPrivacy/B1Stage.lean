/-
Route (b1), D110, item 2c, step 5 (part 1): stage twins of the start, the block tower opener and the attachment.

* **`startT`** (twin of `QLTrace.startOC`: the joint source commitment fresh; it returns, next to the start state, the
  committed source and its log offset), `fgt_startT` (it forgets to `startOC`, no premise), `honest_startT`,
  **`startT_some`** (on success: the fresh log is the source tree's log, the stored levels are the tree's run, the
  shape is the joint source shape, the row count is its lane count, the offset is the start count);
* **`towerOpenT`** (twin of `QLBlock.towerOpenOC`: the block producer twin `B1Block.produceBlockTowerT` on the stored A
  and H trees; it returns the producer's `BInfo`), `fgt_towerOpenT`, **`honest_towerOpenT`**,
  `rlog_towerOpenT_le`;
* **`attachT`** (twin of `QLAttach.attachOC`: the joint producer twin `B1Joint.produceJointTowerT`), `fgt_attachT`,
  **`honest_attachT`**, `rlog_attachT_le`.

Fixture: a refused tower opener (no stored A tree) asks nothing and returns no position information; failure
control: its result is an error, not bytes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Joint
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Stage

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo BlockCfg SiteJ Shp)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC jointCommitOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceBlockTowerOC blockPB produceJointTowerOC jointPB
  produceJointTowerOC_bounded produceBlockTowerOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (bG towerOpenOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAttach (attachOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTrace (startOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (rlog_length_le_fgt b1_rlog_ret b1_run_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (LeafCnt commitSourceOC_some)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (BInfo produceBlockTowerT fgt_produceBlockTowerT honest_produceBlockTowerT)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo produceJointTowerT fgt_produceJointTowerT honest_produceJointTowerT)

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-! ## 1. The start -/

section Start

/-- **The start's twin**: the joint source commitment fresh; it returns the committed source and its log offset. -/
def startT (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) (c : ℕ) :
    TOC (QB L) Dig (Option (WireRun.RunState Committed × (Committed × ℕ))) :=
  obindC (ofOC (jointCommitOC lo C.towerTags C.jointKey C.nttLog s.joint (p.filled filler))) c fun src _ =>
    ret (some (Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩, (src, c)))

/-- **The start's twin forgets to the start**, with no premise. -/
theorem fgt_startT (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr) (p : PreparedPairSource)
    (filler : Fin pairFillerCount → Fp) (c : ℕ) :
    fgt (Option.map Prod.fst) (startT lo C s binding t p filler c) = startOC lo C s binding t p filler := by
  unfold startT startOC
  rw [fgt_obindC_eq (K := fun src => .ret (some (Bookends.freshJState binding t ⟨src, src.oracle.root, p, filler⟩)))
    rfl _ c _ (toOC_ofOC _) fun _ _ => rfl]
  unfold obind
  congr 1
  funext r
  cases r <;> rfl

theorem honest_startT (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (c : ℕ) (log : List (QB L)) :
    Honest Gr (startT lo C s binding t p filler c) log := by
  unfold startT
  rw [honest_obindC]
  exact ⟨honest_ofOC Gr _ log, fun _ _ => trivial⟩

/-- **The start on success**: its fresh log is the joint source tree's log, the stored levels are the tree's run, the
shape is the joint source shape with its lane count of rows, and the returned offset is the start count. -/
theorem startT_some (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) (c : ℕ)
    (x : WireRun.RunState Committed × (Committed × ℕ)) (h : (startT lo C s binding t p filler c).run Gr = some x) :
    rlog Gr (startT lo C s binding t p filler c) =
        OC.queries Gr (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
          (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src x.2.1.oracle.rows x.2.1.oracle.salts) ∧
      x.2.1.oracle.tree = (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
          (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src x.2.1.oracle.rows x.2.1.oracle.salts).run Gr ∧
      x.2.1.oracle.shape = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src ∧
      x.2.1.oracle.rows.length = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes ∧ x.2.2 = c := by
  unfold startT at h ⊢
  rw [run_obindC, run_ofOC] at h
  rw [rlog_obindC, run_ofOC, rlog_ofOC]
  cases hs : (jointCommitOC lo C.towerTags C.jointKey C.nttLog s.joint (p.filled filler)).run Gr with
  | none =>
    rw [hs] at h
    exact absurd h (by simp)
  | some src =>
    rw [hs, Option.bind_some, b1_run_ret] at h
    rw [Option.map_some, Option.getD_some, b1_rlog_ret, List.append_nil]
    have hx := Option.some.inj h
    subst hx
    obtain ⟨hq, ht, hsh, hr⟩ := commitSourceOC_some lo Gr C.towerTags _ _ _ src hs
    exact ⟨hq, ht, hsh, hr, rfl⟩

end Start

/-! ## 2. The block tower opener -/

section Open

/-- **The tower opener's twin**: the block producer twin on the stored A and H trees; it returns the producer's
position information. -/
def towerOpenT (C : NativeConfig) (ms : NativeBlockSample) (ca ch : Option Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (offA offH cL c : ℕ) :
    TOC (QB L) Dig (Except String (List UInt8) × Option BInfo) :=
  match ca, ch with
  | some a, some h =>
    if a.oracle.root ≠ ar ∨ h.oracle.root ≠ hr then ret (.error "joint block source root differs from header", none)
    else if claims.a.map Prod.snd ≠ va ∨ claims.h.map Prod.snd ≠ vh then
      ret (.error "joint block source values differ from slot claims", none)
    else bindC (produceBlockTowerT lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) a h claims t ms.tower offA offH
        cL c) c fun o _ =>
      ret (match o with
        | some out => (.ok out.1.1, some out.2)
        | none => (.error "joint block witness tower refused", none))
  | _, _ => ret (.error "joint block sources unavailable at the actual draws", none)

/-- **The tower opener's twin forgets to the tower opener**, with no premise. -/
theorem fgt_towerOpenT (C : NativeConfig) (ms : NativeBlockSample) (ca ch : Option Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (offA offH cL c : ℕ) :
    fgt Prod.fst (towerOpenT lo C ms ca ch ar hr claims va vh t offA offH cL c) =
      towerOpenOC lo C ms ca ch ar hr claims va vh t := by
  unfold towerOpenT towerOpenOC
  rcases ca with _ | a <;> rcases ch with _ | h
  · rfl
  · rfl
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · rfl
    · rw [fgt_bindC_eq (G := fun o => .ret (match o with
          | some out => ((.ok out.1.1, some out.2) : Except String (List UInt8) × Option BInfo)
          | none => (.error "joint block witness tower refused", none)).1) _ c _ fun _ _ => rfl]
      rw [← fgt_produceBlockTowerT lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) a h claims t ms.tower offA offH
        cL c]
      unfold fgt
      rw [b1_oc_bind_assoc]
      congr 1
      funext o
      cases o <;> rfl

/-- **The tower opener's twin is honest** on stored A and H trees committed earlier at `Gr`, under the block
producer twin's premises. -/
theorem honest_towerOpenT (Gr : QB L → Dig) (C : NativeConfig) (ms : NativeBlockSample) (a h : Committed)
    (ar hr : Dig) (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (offA offH cL N c : ℕ) (log : List (QB L))
    (hc : log.length = c)
    (hdA : a.oracle.tree = (treeOC lo (C.towerTags (bG C).a.role) (bG C).a a.oracle.rows a.oracle.salts).run Gr)
    (hdH : h.oracle.tree = (treeOC lo (C.towerTags (bG C).h.role) (bG C).h h.oracle.rows h.oracle.salts).run Gr)
    (hrA : a.oracle.rows.length = (bG C).a.lanes) (hrH : h.oracle.rows.length = (bG C).h.lanes)
    (hlogA : ∀ x q, (OC.queries Gr (treeOC lo (C.towerTags (bG C).a.role) (bG C).a a.oracle.rows
      a.oracle.salts))[x]? = some q → log[offA + x]? = some q)
    (hlogH : ∀ x q, (OC.queries Gr (treeOC lo (C.towerTags (bG C).h.role) (bG C).h h.oracle.rows
      h.oracle.salts))[x]? = some q → log[offH + x]? = some q)
    (hLC : LeafCnt lo Gr cL N) (hNA : (bG C).a.lanes ≤ N) (hNH : (bG C).h.lanes ≤ N) (hN2 : (bG C).w2.lanes ≤ N)
    (hN3 : (jCfgV2 C.blockKey C.nttLog).later.w3.lanes ≤ N) (hN4 : (jCfgV2 C.blockKey C.nttLog).later.w4.lanes ≤ N)
    (hNM : ((jCfgV2 C.blockKey C.nttLog).later.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hd : (jCfgV2 C.blockKey C.nttLog).later.w2.codeLog ≤ 64 ∧ (jCfgV2 C.blockKey C.nttLog).later.w3.codeLog ≤ 64 ∧
      (jCfgV2 C.blockKey C.nttLog).later.w4.codeLog ≤ 64) :
    Honest Gr (towerOpenT lo C ms (some a) (some h) ar hr claims va vh t offA offH cL c) log := by
  unfold towerOpenT
  dsimp only
  split_ifs
  · trivial
  · trivial
  · rw [honest_bindC]
    exact ⟨honest_produceBlockTowerT lo Gr C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) a h claims t ms.tower offA
      offH cL N c log hc hdA hdH hrA hrH hlogA hlogH hLC hNA hNH hN2 hN3 hN4 hNM h64 hd, trivial⟩

theorem rlog_towerOpenT_le (Gr : QB L → Dig) (C : NativeConfig) (ms : NativeBlockSample) (ca ch : Option Committed)
    (ar hr : Dig) (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (offA offH cL c n : ℕ)
    (hn : va.length + vh.length = n) :
    (rlog Gr (towerOpenT lo C ms ca ch ar hr claims va vh t offA offH cL c)).length ≤
      QLBlockC.blockPBn lo.bd (bG C) (jCfgV2 C.blockKey C.nttLog) n + 0 :=
  rlog_length_le_fgt Gr _ _ _ (fgt_towerOpenT lo C ms ca ch ar hr claims va vh t offA offH cL c)
    (QLBlockC.towerOpenOC_bounded lo C ms ca ch ar hr claims va vh t n hn)

end Open

/-! ## 3. The attachment -/

section Attach

/-- **The attachment's twin**: the joint producer twin on the stored joint source tree. -/
def attachT (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ) (t : Tr) (offS cL c : ℕ) :
    TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)) :=
  produceJointTowerT lo C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog) src w t s.joint.switch offS
    cL c

/-- **The attachment's twin forgets to the attachment**, with no premise. -/
theorem fgt_attachT (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ) (t : Tr)
    (offS cL c : ℕ) : fgt (Option.map Prod.fst) (attachT lo C s src w t offS cL c) = attachOC lo C s src w t :=
  fgt_produceJointTowerT lo _ _ _ _ _ _ offS cL c

/-- **The attachment's twin is honest** on the joint source committed earlier at `Gr`, under the joint producer
twin's premises. -/
theorem honest_attachT (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ)
    (t : Tr) (offS cL N c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hdS : src.oracle.tree = (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.role)
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows src.oracle.salts).run Gr)
    (hrS : src.oracle.rows.length = (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes)
    (hlogS : ∀ x q, (OC.queries Gr (treeOC lo (C.towerTags (InstalledProducer.attachmentCfg C.jointKey
      C.nttLog).geo.src.role) (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src src.oracle.rows
      src.oracle.salts))[x]? = some q → log[offS + x]? = some q)
    (hLC : LeafCnt lo Gr cL N) (hNS : (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.lanes ≤ N)
    (hN2 : (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w2.lanes ≤ N)
    (hN3 : (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w3.lanes ≤ N)
    (hN4 : (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w4.lanes ≤ N)
    (hNM : ((InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w4.withRole .baseMask).lanes ≤ N)
    (h64 : 64 ≤ L)
    (hd : (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.src.codeLog ≤ 64 ∧
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w2.codeLog ≤ 64 ∧
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w3.codeLog ≤ 64 ∧
      (InstalledProducer.attachmentCfg C.jointKey C.nttLog).geo.later.w4.codeLog ≤ 64) :
    Honest Gr (attachT lo C s src w t offS cL c) log :=
  honest_produceJointTowerT lo Gr _ _ src w t _ offS cL N c log hc hdS hrS hlogS hLC hNS hN2 hN3 hN4 hNM h64 hd

theorem rlog_attachT_le (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample) (src : Committed) (w : List SiteJ)
    (t : Tr) (offS cL c : ℕ) :
    (rlog Gr (attachT lo C s src w t offS cL c)).length ≤
      jointPB lo.bd (InstalledProducer.attachmentCfg C.jointKey C.nttLog) w :=
  rlog_length_le_fgt Gr _ _ _ (fgt_produceJointTowerT lo _ _ _ _ _ _ offS cL c)
    (produceJointTowerOC_bounded lo _ _ _ _ _ _)

end Attach

/-! ## 4. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: with no stored A tree the opener's twin refuses at once: no query, no position information. -/
theorem b1st_refused (Gr : QB 64 → Dig) (C : NativeConfig) (ms : NativeBlockSample) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) :
    (towerOpenT (QLTree.lrV2OC (L := 64)) C ms none none ar hr claims va vh t 0 0 1 0).run Gr =
      (.error "joint block sources unavailable at the actual draws", none) ∧
      rlog Gr (towerOpenT (QLTree.lrV2OC (L := 64)) C ms none none ar hr claims va vh t 0 0 1 0) = [] :=
  ⟨rfl, rfl⟩

/-- **Failure control**: the refused opener's result is an error, not bytes. -/
theorem b1st_not_ok (Gr : QB 64 → Dig) (C : NativeConfig) (ms : NativeBlockSample) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (b : List UInt8) :
    ((towerOpenT (QLTree.lrV2OC (L := 64)) C ms none none ar hr claims va vh t 0 0 1 0).run Gr).1 ≠ .ok b := by
  rw [(b1st_refused Gr C ms ar hr claims va vh t).1]
  intro h
  cases h

/-- **Non-vacuity**: at the start count `0`, a refused tower opener's twin asks nothing and carries no position
information on every oracle and configuration; the failure control: its result is not bytes. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises c := c = 0
  honestAccepts c := ∀ (Gr : QB 64 → Dig) (C : NativeConfig) (ms : NativeBlockSample) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr),
    rlog Gr (towerOpenT (QLTree.lrV2OC (L := 64)) C ms none none ar hr claims va vh t 0 0 1 c) = [] ∧
      ∀ b, ((towerOpenT (QLTree.lrV2OC (L := 64)) C ms none none ar hr claims va vh t 0 0 1 c).run Gr).1 ≠ .ok b

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun Gr C ms ar hr claims va vh t =>
    ⟨(b1st_refused Gr C ms ar hr claims va vh t).2, b1st_not_ok Gr C ms ar hr claims va vh t⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Stage
