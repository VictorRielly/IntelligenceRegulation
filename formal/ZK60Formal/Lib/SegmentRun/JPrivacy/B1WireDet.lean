/-
Route (b1), D110: zero-query wire encoder injectivity (`encodeInJPure_inj`, `encodeJOutPure_inj`,
`encodeBlockTower_inj`), opaque-`PProg` `ptAt` combinators, primitive transcript and salted Merkle tree
`ptAt` determinism, and stage subprogram `ptAt` determinism (`scProve`, `slotProve`, `ownedSlots`,
`zkBMask`, `openingAudit`, `openMAH`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1WireDet

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding trChallengeFp2Keyed_res trChallengeFp2VecKeyed_res trSqueezeVecKeyed_res trAbsorbVecsFixed_res scProveFixedProg_ptLen slotProveFixedProg_ptLen trAbsorbVecsFixed_ptLen zkBMaskFixedProg_ptLen openingAuditFixedProg_ptLen
open ZK60.Circuit (GF gP)
open ZK60.HonestClassify (WProver SlotData slotN)
open ZK60.HonestOpen (Table MTable mCol ofOCol polyWords qPoly pPoly)
open ZK60.B6b.TowerExec (Shp Trans LaterGeo JointGeo Col Opened LaterP BaseCol BaseP LaterTail FoldP
  FirstGeo OldCol FirstRungP towerMagic)
open ZK60.J (blocks sites Lane Stage pushAll)
open ZK60.J.Blk (JFrame runHeader)
open ZK60.J.Run (jTake labJStmt labJRoot)
open ZK60.ProtocolClassify (ClsHdrW ClsStmt abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData physicalRows encodeCoeffRow)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open ZK60.Lib.SegmentRun.JHonest.InWire (Group groupAt groupBound jInWireGeomOk jInWirePrefix jInWireLimit inEnvelope)
open ZK60.Lib.SegmentRun.JHonest.OutWire (jOutColumnsLimit jOutWireGeomOk jOutWirePrefix jOutWireLimit encodeInstalledJOut)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (ownSlotData checkSelected sourcePlane)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStRouteX jStTail)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre eiPost)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity encFp2s_length
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep hiding nonVacuitySpec nonVacuity
open private packCandidate nativeTake from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open private towerColOf from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerOps

/-! ## 1. Pure Wire Encoder Injectivity (`encodeInJPure`, `encodeJOutPure`, `encodeBlockTower`) -/

section WireInj

private theorem jOutColumnsLimit_valW {c r d e : ℕ} (h : jOutColumnsLimit c r d = .ok e) :
    e = c * (8 + r * 8 + 32 + d * 32) := by
  unfold jOutColumnsLimit at h
  dsimp only at h
  split_ifs at h
  cases h
  ring

private theorem jTake_appendW {n : ℕ} {a b : List UInt8} (ha : a.length = n) :
    jTake n (a ++ b) = .ok (a, b) := by
  unfold jTake
  rw [List.length_append, ha]
  have hle : n ≤ n + b.length := by omega
  rw [ite_eq_left hle, ← ha, List.take_left, List.drop_left]

private theorem nativeTake_appendW {n : ℕ} {a b : List UInt8} (ha : a.length = n) :
    nativeTake n (a ++ b) = .ok (a, b) := by
  unfold nativeTake rdBytes
  rw [← ha, List.take_left, List.drop_left, ite_eq_left rfl]

/-- Injectivity of `List.flatMap encFp2s` on equal-length lists of equal-length `Fp2` vectors. -/
theorem flatMap_encFp2s_inj {vec : ℕ} :
    ∀ {xs ys : List (List Fp2)}, xs.length = ys.length →
      (∀ v ∈ xs, v.length = vec) → (∀ v ∈ ys, v.length = vec) →
      xs.flatMap encFp2s = ys.flatMap encFp2s → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xr, y :: yr, hlen, hx, hy, heq => by
    rw [List.flatMap_cons, List.flatMap_cons] at heq
    have hx0 := hx x List.mem_cons_self
    have hy0 := hy y List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.append_inj heq (by rw [encFp2s_length, encFp2s_length, hx0, hy0])
    rw [encFp2s_inj (hx0.trans hy0.symm) h1,
      flatMap_encFp2s_inj (Nat.succ.inj hlen) (fun v hv => hx v (List.mem_cons_of_mem _ hv))
        (fun v hv => hy v (List.mem_cons_of_mem _ hv)) h2]
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _ => by cases hlen

/-- Clear-prefix injectivity for `MaskOpening` (`encFp2s q ++ encFp2s prox`). -/
theorem encMask_clear_inj {vec : ℕ} {m₁ m₂ : Block.MaskOpening}
    (hq₁ : m₁.q.length = vec) (hq₂ : m₂.q.length = vec)
    (hp₁ : m₁.prox.length = vec) (hp₂ : m₂.prox.length = vec)
    (h : encFp2s m₁.q ++ encFp2s m₁.prox = encFp2s m₂.q ++ encFp2s m₂.prox) :
    m₁.q = m₂.q ∧ m₁.prox = m₂.prox := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [encFp2s_length, encFp2s_length, hq₁, hq₂])
  exact ⟨encFp2s_inj (hq₁.trans hq₂.symm) h1, encFp2s_inj (hp₁.trans hp₂.symm) h2⟩

/-- Clear-prefix injectivity for `OpeningZk` (`groupVecs.flatMap encFp2s ++ encFp2s proxVec`). -/
theorem encHiding_clear_inj {groups vec : ℕ} {o₁ o₂ : Block.OpeningZk}
    (hg₁ : o₁.groupVecs.length = groups) (hg₂ : o₂.groupVecs.length = groups)
    (hv₁ : ∀ v ∈ o₁.groupVecs, v.length = vec) (hv₂ : ∀ v ∈ o₂.groupVecs, v.length = vec)
    (hp₁ : o₁.proxVec.length = vec) (hp₂ : o₂.proxVec.length = vec)
    (h : o₁.groupVecs.flatMap encFp2s ++ encFp2s o₁.proxVec = o₂.groupVecs.flatMap encFp2s ++ encFp2s o₂.proxVec) :
    o₁.groupVecs = o₂.groupVecs ∧ o₁.proxVec = o₂.proxVec := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [flatMap_encFp2s_length hg₁ hv₁, flatMap_encFp2s_length hg₂ hv₂])
  exact ⟨flatMap_encFp2s_inj (hg₁.trans hg₂.symm) hv₁ hv₂ h1, encFp2s_inj (hp₁.trans hp₂.symm) h2⟩

/-- Helper lifting `packCandidate_inj_payloads` directly to `List Column` (`encColumn`). -/
theorem packCandidate_encColumns_inj (D : Columns) (extent : ℕ)
    (hlim : jOutColumnsLimit D.count D.rows D.depth = .ok extent)
    {cols₁ cols₂ : List Column} {c : List UInt8}
    (hl₁ : cols₁.length = D.count) (hl₂ : cols₂.length = D.count)
    (hw₁ : ∀ x ∈ cols₁, x.j < 2 ^ D.depth ∧ x.col.length = D.rows ∧ x.path.length = D.depth)
    (hw₂ : ∀ x ∈ cols₂, x.j < 2 ^ D.depth ∧ x.col.length = D.rows ∧ x.path.length = D.depth)
    (hpos : cols₁.map Column.j = cols₂.map Column.j)
    (hcon₁ : ∀ a ∈ cols₁, ∀ b ∈ cols₁, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hcon₂ : ∀ a ∈ cols₂, ∀ b ∈ cols₂, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (h1 : packCandidate D (cols₁.flatMap encColumn) = .ok c)
    (h2 : packCandidate D (cols₂.flatMap encColumn) = .ok c) :
    ∀ a ∈ cols₁, ∀ b ∈ cols₂, a.j = b.j → a.col = b.col ∧ a.salt = b.salt := by
  let items₁ := cols₁.map fun x => (x.j, x.col.flatMap Fp.toBytes ++ x.salt.toList, x.path)
  let items₂ := cols₂.map fun x => (x.j, x.col.flatMap Fp.toBytes ++ x.salt.toList, x.path)
  have hfl₁ : cols₁.flatMap encColumn = items₁.flatMap encRec := by
    simp only [items₁, List.flatMap_map]; exact List.flatMap_congr fun x _ => encColumn_eq_encRec x
  have hfl₂ : cols₂.flatMap encColumn = items₂.flatMap encRec := by
    simp only [items₂, List.flatMap_map]; exact List.flatMap_congr fun x _ => encColumn_eq_encRec x
  have hinj := packCandidate_inj_payloads D extent hlim items₁ items₂
    (by simp [items₁, hl₁]) (by simp [items₂, hl₂])
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hw := hw₁ q hq
      exact ⟨hw.1, by rw [List.length_append, flatMap_fp_toBytes_length, hw.2.1, q.salt.toList_length], hw.2.2⟩)
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hw := hw₂ q hq
      exact ⟨hw.1, by rw [List.length_append, flatMap_fp_toBytes_length, hw.2.1, q.salt.toList_length], hw.2.2⟩)
    (by simpa [items₁, items₂, List.map_map, Function.comp_def] using hpos)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hc, hs⟩ := hcon₁ a ha b hb hxy; rw [hc, hs])
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hc, hs⟩ := hcon₂ a ha b hb hxy; rw [hc, hs])
    c (hfl₁ ▸ h1) (hfl₂ ▸ h2)
  intro a ha b hb hab
  have hpay := hinj _ (List.mem_map.mpr ⟨a, ha, rfl⟩) _ (List.mem_map.mpr ⟨b, hb, rfl⟩) hab
  have hca := (hw₁ a ha).2.1
  have hcb := (hw₂ b hb).2.1
  obtain ⟨hc, hs⟩ := List.append_inj hpay (by rw [flatMap_fp_toBytes_length, flatMap_fp_toBytes_length, hca, hcb])
  exact ⟨flatMap_fp_toBytes_inj (hca.trans hcb.symm) hc, dig_toList_inj hs⟩

/-- Extract exact `(clear, compact)` structure from `groupPackPure d (clear ++ cols.flatMap encColumn) = .ok bs`. -/
theorem groupPackPure_ok_decomp (d : Group) (extent : ℕ) (hlim : groupBound d = .ok extent)
    {clear : List UInt8} (hcl : clear.length = d.clear)
    {cols : List Column} {bs : List UInt8}
    (h : groupPackPure d (clear ++ cols.flatMap encColumn) = .ok bs) :
    ∃ c : List UInt8, c.length < 2 ^ 32 ∧
      packCandidate d.columns (cols.flatMap encColumn) = .ok c ∧
      bs = clear ++ leBytes 4 c.length ++ c := by
  unfold groupPackPure gpPre at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hlim, jTake_appendW hcl] at h
  split_ifs at h with hne
  cases hrd : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth (cols.flatMap encColumn) with
  | error e => rw [hrd] at h; cases h
  | ok fr =>
    rw [hrd] at h; dsimp only at h
    cases hpk : packCandidate d.columns (cols.flatMap encColumn) with
    | error e => rw [hpk] at h; cases h
    | ok c =>
      rw [hpk] at h; dsimp only at h
      split_ifs at h with hsz
      exact ⟨c, by omega, rfl, (Except.ok.inj h).symm⟩

/-- Extract exact `(clear, compact)` structure from `packOutPure g i (clear ++ cols.flatMap encColumn) = .ok bs`. -/
theorem packOutPure_ok_decomp (g : StageGeom) (i : ℕ) (d : Columns) (extent clearLen : ℕ)
    (hcol : outColumns g i = some d) (hlim : jOutColumnsLimit d.count d.rows d.depth = .ok extent)
    (hclr : clearLen = outClearLen g i) (hi : i < 3)
    {clear : List UInt8} (hcl : clear.length = clearLen)
    {cols : List Column} {bs : List UInt8}
    (h : packOutPure g i (clear ++ cols.flatMap encColumn) = .ok bs) :
    ∃ c : List UInt8, c.length < 2 ^ 32 ∧
      packCandidate d (cols.flatMap encColumn) = .ok c ∧
      bs = clear ++ leBytes 4 c.length ++ c := by
  have hpo : poPre g i (clear ++ cols.flatMap encColumn) =
      if (cols.flatMap encColumn).length ≠ extent then .error "native opening length"
      else .ok (d, clear, cols.flatMap encColumn) := by
    unfold poPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hcol, hlim]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with hi0 | hi1 | hi2
    · have hcl' : clear.length = 2 * g.g.maskVec * 16 := by rw [hcl, hclr, hi0]; rfl
      rw [hi0]; simp only [nativeTake_appendW hcl']
    · have hcl' : clear.length = (g.g.aGroups + 1) * g.g.blk.vec * 16 := by rw [hcl, hclr, hi1]; rfl
      rw [hi1]; simp only [nativeTake_appendW hcl']
    · have hcl' : clear.length = (g.g.hGroups + 1) * g.g.blk.vec * 16 := by rw [hcl, hclr, hi2]; rfl
      rw [hi2]; simp only [nativeTake_appendW hcl']
  unfold packOutPure at h
  rw [hpo] at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split_ifs at h with hne
  dsimp only at h
  cases hpk : packCandidate d (cols.flatMap encColumn) with
  | error e => rw [hpk] at h; cases h
  | ok c =>
    rw [hpk] at h; dsimp only at h
    split_ifs at h with hsz
    exact ⟨c, by omega, rfl, (Except.ok.inj h).symm⟩

/-- **Full injectivity of `encodeInJPure`** on well-shaped IN-C segments at identical opened positions:
recovers `root`, `aRoot`, `hRoot`, `maskRoot`, all `slots`, all clear vectors (`q, prox, groupVecs, proxVec`),
and all opened `(col, salt)` for `M`, `A`, `H`, and `ep` (`te`)! -/
theorem encodeInJPure_inj (g : StageGeom) (ed : Dim) (epRows : ℕ)
    (hgeom : jInWireGeomOk g = true) (hmag : g.magic.length = 8)
    (hgt : g.g.slots.length = g.g.terms.length) (hhasB : g.hasB = false)
    (hcloses : g.closes = [(ed, 1, epRows)])
    (hmdom : g.g.maskDom = 2 ^ g.g.maskPath) (hbenc : g.g.blk.encCols = 2 ^ g.g.blk.path)
    (heenc : ed.encCols = 2 ^ ed.path)
    (e0 e1 e2 e3 : ℕ)
    (hb0 : jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0)
    (hb1 : jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1)
    (hb2 : jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2)
    (hb3 : jOutColumnsLimit ed.checks epRows ed.path = .ok e3)
    {r₁ r₂ b₁ b₂ s₁ s₂ en₁ en₂ : Dig}
    {seg₁ seg₂ : StageSeg} {cl₁ cl₂ : Block.OpeningZk} {bs : List UInt8}
    {posM posA posH posT : List ℕ}
    (hbr₁ : seg₁.bRoot = none) (hbr₂ : seg₂.bRoot = none)
    (hcl₁ : seg₁.closes = [cl₁]) (hcl₂ : seg₂.closes = [cl₂])
    (hsl₁ : seg₁.core.slots.length = g.g.slots.length) (hsl₂ : seg₂.core.slots.length = g.g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < seg₁.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₁.core.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < seg₂.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₂.core.slots[j])
    (hM₁ : MaskOpenShape g.g seg₁.core.maskOpen posM) (hM₂ : MaskOpenShape g.g seg₂.core.maskOpen posM)
    (hA₁ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₁.core.aOpen posA)
    (hA₂ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₂.core.aOpen posA)
    (hH₁ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₁.core.hOpen posH)
    (hH₂ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₂.core.hOpen posH)
    (hT₁ : OpenZkShape ed 1 epRows cl₁ posT) (hT₂ : OpenZkShape ed 1 epRows cl₂ posT)
    (hconM₁ : ∀ a ∈ seg₁.core.maskOpen.columns, ∀ b ∈ seg₁.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconM₂ : ∀ a ∈ seg₂.core.maskOpen.columns, ∀ b ∈ seg₂.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconA₁ : ∀ a ∈ seg₁.core.aOpen.columns, ∀ b ∈ seg₁.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconA₂ : ∀ a ∈ seg₂.core.aOpen.columns, ∀ b ∈ seg₂.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconH₁ : ∀ a ∈ seg₁.core.hOpen.columns, ∀ b ∈ seg₁.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconH₂ : ∀ a ∈ seg₂.core.hOpen.columns, ∀ b ∈ seg₂.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconT₁ : ∀ a ∈ cl₁.columns, ∀ b ∈ cl₁.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconT₂ : ∀ a ∈ cl₂.columns, ∀ b ∈ cl₂.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (he₁ : encodeInJPure g seg₁ r₁ b₁ s₁ en₁ = .ok bs)
    (he₂ : encodeInJPure g seg₂ r₂ b₂ s₂ en₂ = .ok bs) :
    r₁ = r₂ ∧
    seg₁.core.aRoot = seg₂.core.aRoot ∧
    seg₁.core.hRoot = seg₂.core.hRoot ∧
    seg₁.core.maskRoot = seg₂.core.maskRoot ∧
    seg₁.core.slots = seg₂.core.slots ∧
    (seg₁.core.maskOpen.q = seg₂.core.maskOpen.q ∧ seg₁.core.maskOpen.prox = seg₂.core.maskOpen.prox ∧
      ∀ a ∈ seg₁.core.maskOpen.columns, ∀ b ∈ seg₂.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    (seg₁.core.aOpen.groupVecs = seg₂.core.aOpen.groupVecs ∧ seg₁.core.aOpen.proxVec = seg₂.core.aOpen.proxVec ∧
      ∀ a ∈ seg₁.core.aOpen.columns, ∀ b ∈ seg₂.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    (seg₁.core.hOpen.groupVecs = seg₂.core.hOpen.groupVecs ∧ seg₁.core.hOpen.proxVec = seg₂.core.hOpen.proxVec ∧
      ∀ a ∈ seg₁.core.hOpen.columns, ∀ b ∈ seg₂.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    (cl₁.groupVecs = cl₂.groupVecs ∧ cl₁.proxVec = cl₂.proxVec ∧
      ∀ a ∈ cl₁.columns, ∀ b ∈ cl₂.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) := by
  have hClF₁ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₁.closes := by
    rw [hcloses, hcl₁]; exact .cons ⟨posT, hT₁⟩ .nil
  have hClF₂ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₂.closes := by
    rw [hcloses, hcl₂]; exact .cons ⟨posT, hT₂⟩ .nil
  have hval₁ := validateStageWireShape_of_shapes g seg₁ hgt hmdom hsl₁ hsh₁ (by rw [hbr₁, hhasB]; rfl) hM₁ hA₁ hH₁ hClF₁
  have hval₂ := validateStageWireShape_of_shapes g seg₂ hgt hmdom hsl₂ hsh₂ (by rw [hbr₂, hhasB]; rfl) hM₂ hA₂ hH₂ hClF₂
  obtain ⟨hhL₁, hbL₁, hsp₁, hl₁⟩ := encStage_split g b₁ s₁ en₁ seg₁ hmag hgt hhasB hbr₁ hsl₁ hsh₁ hM₁ hA₁ hH₁ hClF₁
  obtain ⟨hhL₂, hbL₂, hsp₂, hl₂⟩ := encStage_split g b₂ s₂ en₂ seg₂ hmag hgt hhasB hbr₂ hsl₂ hsh₂ hM₂ hA₂ hH₂ hClF₂
  have hpfx : jInWirePrefix g - runHeader = 3 * 32 + g.g.slotsLen := by unfold jInWirePrefix; omega
  have hei₁ : eiPre g seg₁ b₁ s₁ en₁ = .ok (
      g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList,
      seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot,
      encMask seg₁.core.maskOpen ++ encHiding seg₁.core.aOpen ++ encHiding seg₁.core.hOpen ++ encHiding cl₁ ++ en₁.toList) := by
    unfold eiPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval₁, hl₁, ne_eq, not_true_eq_false]
    rw [hsp₁, List.append_assoc, List.append_assoc, jTake_appendW hhL₁, hpfx]
    dsimp only; rw [jTake_appendW hbL₁, hcl₁, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hei₂ : eiPre g seg₂ b₂ s₂ en₂ = .ok (
      g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList,
      seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot,
      encMask seg₂.core.maskOpen ++ encHiding seg₂.core.aOpen ++ encHiding seg₂.core.hOpen ++ encHiding cl₂ ++ en₂.toList) := by
    unfold eiPre
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval₂, hl₂, ne_eq, not_true_eq_false]
    rw [hsp₂, List.append_assoc, List.append_assoc, jTake_appendW hhL₂, hpfx]
    dsimp only; rw [jTake_appendW hbL₂, hcl₂, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen0 : ∀ m, MaskOpenShape g.g m posM → (encMask m).length = 2 * g.g.maskVec * 16 + e0 := fun m hm => by
    rw [encMask_length_of_shape hm, jOutColumnsLimit_valW hb0]; unfold Geom.maskLen; ring
  have hlen1 : ∀ o, OpenZkShape g.g.blk g.g.aGroups g.g.aRows o posA →
      (encHiding o).length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + e1 := fun o ho => by
    rw [encHiding_length_of_shape ho, jOutColumnsLimit_valW hb1]; unfold Dim.openingLen; ring
  have hlen2 : ∀ o, OpenZkShape g.g.blk g.g.hGroups g.g.hRows o posH →
      (encHiding o).length = (g.g.hGroups + 1) * g.g.blk.vec * 16 + e2 := fun o ho => by
    rw [encHiding_length_of_shape ho, jOutColumnsLimit_valW hb2]; unfold Dim.openingLen; ring
  have hlen3 : ∀ o, OpenZkShape ed 1 epRows o posT →
      (encHiding o).length = (1 + 1) * ed.vec * 16 + e3 := fun o ho => by
    rw [encHiding_length_of_shape ho, jOutColumnsLimit_valW hb3]; unfold Dim.openingLen; ring
  let d0 : Group := ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩
  let d1 : Group := ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩
  let d2 : Group := ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩
  let d3 : Group := ⟨(1 + 1) * ed.vec * 16, ⟨ed.checks, epRows, ed.path⟩⟩
  have hga3 : groupAt g 3 = some d3 := by unfold groupAt; rw [hcloses]; rfl
  have hwg0₁ : wgPre g 0 (encMask seg₁.core.maskOpen ++ (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)))) =
      .ok (d0, encMask seg₁.core.maskOpen, encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList))) := by
    unfold wgPre groupAt groupBound; simp only [d0, Bind.bind, Except.bind, Pure.pure, Except.pure, hb0, jTake_appendW (hlen0 _ hM₁)]
  have hwg0₂ : wgPre g 0 (encMask seg₂.core.maskOpen ++ (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)))) =
      .ok (d0, encMask seg₂.core.maskOpen, encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList))) := by
    unfold wgPre groupAt groupBound; simp only [d0, Bind.bind, Except.bind, Pure.pure, Except.pure, hb0, jTake_appendW (hlen0 _ hM₂)]
  have hwg1₁ : wgPre g 1 (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList))) =
      .ok (d1, encHiding seg₁.core.aOpen, encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)) := by
    unfold wgPre groupAt groupBound; simp only [d1, Bind.bind, Except.bind, Pure.pure, Except.pure, hb1, jTake_appendW (hlen1 _ hA₁)]
  have hwg1₂ : wgPre g 1 (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList))) =
      .ok (d1, encHiding seg₂.core.aOpen, encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)) := by
    unfold wgPre groupAt groupBound; simp only [d1, Bind.bind, Except.bind, Pure.pure, Except.pure, hb1, jTake_appendW (hlen1 _ hA₂)]
  have hwg2₁ : wgPre g 2 (encHiding seg₁.core.hOpen ++ (encHiding cl₁ ++ en₁.toList)) =
      .ok (d2, encHiding seg₁.core.hOpen, encHiding cl₁ ++ en₁.toList) := by
    unfold wgPre groupAt groupBound; simp only [d2, Bind.bind, Except.bind, Pure.pure, Except.pure, hb2, jTake_appendW (hlen2 _ hH₁)]
  have hwg2₂ : wgPre g 2 (encHiding seg₂.core.hOpen ++ (encHiding cl₂ ++ en₂.toList)) =
      .ok (d2, encHiding seg₂.core.hOpen, encHiding cl₂ ++ en₂.toList) := by
    unfold wgPre groupAt groupBound; simp only [d2, Bind.bind, Except.bind, Pure.pure, Except.pure, hb2, jTake_appendW (hlen2 _ hH₂)]
  have hwg3₁ : wgPre g 3 (encHiding cl₁ ++ en₁.toList) = .ok (d3, encHiding cl₁, en₁.toList) := by
    unfold wgPre groupBound; rw [hga3]; simp only [d3, Bind.bind, Except.bind, Pure.pure, Except.pure, hb3, jTake_appendW (hlen3 _ hT₁)]
  have hwg3₂ : wgPre g 3 (encHiding cl₂ ++ en₂.toList) = .ok (d3, encHiding cl₂, en₂.toList) := by
    unfold wgPre groupBound; rw [hga3]; simp only [d3, Bind.bind, Except.bind, Pure.pure, Except.pure, hb3, jTake_appendW (hlen3 _ hT₂)]
  have hencM : ∀ m, encMask m = (encFp2s m.q ++ encFp2s m.prox) ++ m.columns.flatMap encColumn := fun m => by
    unfold encMask; simp [List.append_assoc]
  have hencH : ∀ o, encHiding o = (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec) ++ o.columns.flatMap encColumn := fun o => by
    unfold encHiding; simp [List.append_assoc]
  unfold encodeInJPure at he₁ he₂
  rw [hei₁] at he₁; rw [hei₂] at he₂
  simp only [Bind.bind, Except.bind, List.append_assoc] at he₁ he₂
  unfold writeGroupsPure at he₁ he₂
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hwg0₁, hwg0₂] at he₁ he₂
  cases hp0₁ : groupPackPure d0 (encMask seg₁.core.maskOpen) with
  | error _ => rw [hp0₁] at he₁; cases he₁
  | ok p0₁ =>
    rw [hp0₁] at he₁; dsimp only at he₁
    cases hp0₂ : groupPackPure d0 (encMask seg₂.core.maskOpen) with
    | error _ => rw [hp0₂] at he₂; cases he₂
    | ok p0₂ =>
      rw [hp0₂] at he₂; dsimp only at he₂
      unfold writeGroupsPure at he₁ he₂
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hwg1₁, hwg1₂] at he₁ he₂
      cases hp1₁ : groupPackPure d1 (encHiding seg₁.core.aOpen) with
      | error _ => rw [hp1₁] at he₁; cases he₁
      | ok p1₁ =>
        rw [hp1₁] at he₁; dsimp only at he₁
        cases hp1₂ : groupPackPure d1 (encHiding seg₂.core.aOpen) with
        | error _ => rw [hp1₂] at he₂; cases he₂
        | ok p1₂ =>
          rw [hp1₂] at he₂; dsimp only at he₂
          unfold writeGroupsPure at he₁ he₂
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hwg2₁, hwg2₂] at he₁ he₂
          cases hp2₁ : groupPackPure d2 (encHiding seg₁.core.hOpen) with
          | error _ => rw [hp2₁] at he₁; cases he₁
          | ok p2₁ =>
            rw [hp2₁] at he₁; dsimp only at he₁
            cases hp2₂ : groupPackPure d2 (encHiding seg₂.core.hOpen) with
            | error _ => rw [hp2₂] at he₂; cases he₂
            | ok p2₂ =>
              rw [hp2₂] at he₂; dsimp only at he₂
              unfold writeGroupsPure at he₁ he₂
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hwg3₁, hwg3₂] at he₁ he₂
              cases hp3₁ : groupPackPure d3 (encHiding cl₁) with
              | error _ => rw [hp3₁] at he₁; cases he₁
              | ok p3₁ =>
                rw [hp3₁] at he₁; dsimp only at he₁
                cases hp3₂ : groupPackPure d3 (encHiding cl₂) with
                | error _ => rw [hp3₂] at he₂; cases he₂
                | ok p3₂ =>
                  rw [hp3₂] at he₂; dsimp only at he₂
                  unfold writeGroupsPure eiPost inEnvelope at he₁ he₂
                  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, List.append_nil] at he₁ he₂
                  have ht1 : jTake 32 en₁.toList = .ok (en₁.toList, []) := by
                    simpa using jTake_appendW (b := []) en₁.toList_length
                  have ht2 : jTake 32 en₂.toList = .ok (en₂.toList, []) := by
                    simpa using jTake_appendW (b := []) en₂.toList_length
                  rw [ht1] at he₁; rw [ht2] at he₂
                  dsimp only at he₁ he₂
                  split_ifs at he₁ with hlim1
                  split_ifs at he₂ with hlim2
                  have hbs := (Except.ok.inj he₁).trans (Except.ok.inj he₂).symm
                  simp only [List.append_assoc] at hbs
                  have hh1 : (g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList).length = runHeader := hhL₁
                  have hh2 : (g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList).length = runHeader := hhL₂
                  have hbs' : (g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList) ++
                      (r₁.toList ++ (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot) ++
                        (p0₁ ++ (p1₁ ++ (p2₁ ++ (p3₁ ++ en₁.toList))))) =
                      (g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList) ++
                      (r₂.toList ++ (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot) ++
                        (p0₂ ++ (p1₂ ++ (p2₂ ++ (p3₂ ++ en₂.toList))))) := by
                    simpa only [List.append_assoc] using hbs
                  obtain ⟨_, hAfterHdr⟩ := List.append_inj hbs' (hh1.trans hh2.symm)
                  simp only [List.append_assoc] at hAfterHdr
                  obtain ⟨hrEq, hAfterRoot⟩ := List.append_inj hAfterHdr (by rw [r₁.toList_length, r₂.toList_length])
                  obtain ⟨haR, h1⟩ := List.append_inj hAfterRoot (by rw [seg₁.core.aRoot.toList_length, seg₂.core.aRoot.toList_length])
                  obtain ⟨hhR, h2⟩ := List.append_inj h1 (by rw [seg₁.core.hRoot.toList_length, seg₂.core.hRoot.toList_length])
                  obtain ⟨hmR, h3⟩ := List.append_inj h2 (by rw [seg₁.core.maskRoot.toList_length, seg₂.core.maskRoot.toList_length])
                  have hslLenEq : (seg₁.core.slots.flatMap encSlot).length = (seg₂.core.slots.flatMap encSlot).length := by
                    rw [flatMap_encSlot_length (g.g.slots.zip g.g.terms) seg₁.core.slots (by simp [hsl₁, hgt]) hsh₁,
                      flatMap_encSlot_length (g.g.slots.zip g.g.terms) seg₂.core.slots (by simp [hsl₂, hgt]) hsh₂]
                  obtain ⟨hSlBytes, hRet⟩ := List.append_inj h3 hslLenEq
                  have hslotsEq : seg₁.core.slots = seg₂.core.slots := by
                    have hzipL : (g.g.slots.zip g.g.terms).length = g.g.slots.length := by simp [hgt]
                    refine encSlots_inj (g.g.slots.zip g.g.terms) (hsl₁.trans hzipL.symm) (hsl₂.trans hzipL.symm) ?_ ?_ hSlBytes
                    · intro x hx
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                      have hj1 : j < (g.g.slots.zip g.g.terms).length := by simp at hj; omega
                      have hj2 : j < seg₁.core.slots.length := by simp at hj; omega
                      simpa [List.getElem_zip, SlotProofShape] using hsh₁ j hj2
                    · intro x hx
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                      have hj1 : j < (g.g.slots.zip g.g.terms).length := by simp at hj; omega
                      have hj2 : j < seg₂.core.slots.length := by simp at hj; omega
                      simpa [List.getElem_zip, SlotProofShape] using hsh₂ j hj2
                  -- Decompose the 4 packed groups
                  have hclM₁ : (encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox).length = d0.clear := by
                    rw [List.length_append, encFp2s_length, encFp2s_length, hM₁.1, hM₁.2.1]; dsimp [d0]; ring
                  have hclM₂ : (encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox).length = d0.clear := by
                    rw [List.length_append, encFp2s_length, encFp2s_length, hM₂.1, hM₂.2.1]; dsimp [d0]; ring
                  have hclA₁ : (seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec).length = d1.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hA₁.1 hA₁.2.1, encFp2s_length, hA₁.2.2.1]; dsimp [d1]; ring
                  have hclA₂ : (seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec).length = d1.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hA₂.1 hA₂.2.1, encFp2s_length, hA₂.2.2.1]; dsimp [d1]; ring
                  have hclH₁ : (seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec).length = d2.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hH₁.1 hH₁.2.1, encFp2s_length, hH₁.2.2.1]; dsimp [d2]; ring
                  have hclH₂ : (seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec).length = d2.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hH₂.1 hH₂.2.1, encFp2s_length, hH₂.2.2.1]; dsimp [d2]; ring
                  have hclT₁ : (cl₁.groupVecs.flatMap encFp2s ++ encFp2s cl₁.proxVec).length = d3.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hT₁.1 hT₁.2.1, encFp2s_length, hT₁.2.2.1]; dsimp [d3]; ring
                  have hclT₂ : (cl₂.groupVecs.flatMap encFp2s ++ encFp2s cl₂.proxVec).length = d3.clear := by
                    rw [List.length_append, flatMap_encFp2s_length hT₂.1 hT₂.2.1, encFp2s_length, hT₂.2.2.1]; dsimp [d3]; ring
                  obtain ⟨c0₁, hc0₁, hpk0₁, hp0₁Eq⟩ := groupPackPure_ok_decomp d0 e0 hb0 hclM₁ (hencM _ ▸ hp0₁)
                  obtain ⟨c0₂, hc0₂, hpk0₂, hp0₂Eq⟩ := groupPackPure_ok_decomp d0 e0 hb0 hclM₂ (hencM _ ▸ hp0₂)
                  obtain ⟨c1₁, hc1₁, hpk1₁, hp1₁Eq⟩ := groupPackPure_ok_decomp d1 e1 hb1 hclA₁ (hencH _ ▸ hp1₁)
                  obtain ⟨c1₂, hc1₂, hpk1₂, hp1₂Eq⟩ := groupPackPure_ok_decomp d1 e1 hb1 hclA₂ (hencH _ ▸ hp1₂)
                  obtain ⟨c2₁, hc2₁, hpk2₁, hp2₁Eq⟩ := groupPackPure_ok_decomp d2 e2 hb2 hclH₁ (hencH _ ▸ hp2₁)
                  obtain ⟨c2₂, hc2₂, hpk2₂, hp2₂Eq⟩ := groupPackPure_ok_decomp d2 e2 hb2 hclH₂ (hencH _ ▸ hp2₂)
                  obtain ⟨c3₁, hc3₁, hpk3₁, hp3₁Eq⟩ := groupPackPure_ok_decomp d3 e3 hb3 hclT₁ (hencH _ ▸ hp3₁)
                  obtain ⟨c3₂, hc3₂, hpk3₂, hp3₂Eq⟩ := groupPackPure_ok_decomp d3 e3 hb3 hclT₂ (hencH _ ▸ hp3₂)
                  rw [hp0₁Eq, hp0₂Eq] at hRet
                  obtain ⟨hMClr, hMcEq, hRet1⟩ := packedGroup_append_inj (hclM₁.trans hclM₂.symm) hc0₁ hc0₂ hRet
                  rw [hp1₁Eq, hp1₂Eq] at hRet1
                  obtain ⟨hAClr, hAcEq, hRet2⟩ := packedGroup_append_inj (hclA₁.trans hclA₂.symm) hc1₁ hc1₂ hRet1
                  rw [hp2₁Eq, hp2₂Eq] at hRet2
                  obtain ⟨hHClr, hHcEq, hRet3⟩ := packedGroup_append_inj (hclH₁.trans hclH₂.symm) hc2₁ hc2₂ hRet2
                  rw [hp3₁Eq, hp3₂Eq] at hRet3
                  obtain ⟨hTClr, hTcEq, _⟩ := packedGroup_append_inj (hclT₁.trans hclT₂.symm) hc3₁ hc3₂ hRet3
                  obtain ⟨hMq, hMp⟩ := encMask_clear_inj hM₁.1 hM₂.1 hM₁.2.1 hM₂.2.1 hMClr
                  obtain ⟨hAg, hAp⟩ := encHiding_clear_inj hA₁.1 hA₂.1 hA₁.2.1 hA₂.2.1 hA₁.2.2.1 hA₂.2.2.1 hAClr
                  obtain ⟨hHg, hHp⟩ := encHiding_clear_inj hH₁.1 hH₂.1 hH₁.2.1 hH₂.2.1 hH₁.2.2.1 hH₂.2.2.1 hHClr
                  obtain ⟨hTg, hTp⟩ := encHiding_clear_inj hT₁.1 hT₂.1 hT₁.2.1 hT₂.2.1 hT₁.2.2.1 hT₂.2.2.1 hTClr
                  refine ⟨dig_toList_inj hrEq, dig_toList_inj haR, dig_toList_inj hhR, dig_toList_inj hmR, hslotsEq,
                    ⟨hMq, hMp, packCandidate_encColumns_inj d0.columns e0 hb0 hM₁.2.2.1 hM₂.2.2.1
                      (fun c hc => ⟨(hM₁.2.2.2.2 c hc).1, (hM₁.2.2.2.2 c hc).2.1, (hM₁.2.2.2.2 c hc).2.2.1⟩)
                      (fun c hc => ⟨(hM₂.2.2.2.2 c hc).1, (hM₂.2.2.2.2 c hc).2.1, (hM₂.2.2.2.2 c hc).2.2.1⟩)
                      (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm) hconM₁ hconM₂ hpk0₁ (hMcEq ▸ hpk0₂)⟩,
                    ⟨hAg, hAp, packCandidate_encColumns_inj d1.columns e1 hb1 hA₁.2.2.2.1 hA₂.2.2.2.1
                      (fun c hc => ⟨hbenc ▸ (hA₁.2.2.2.2.2 c hc).1, (hA₁.2.2.2.2.2 c hc).2.1, (hA₁.2.2.2.2.2 c hc).2.2.1⟩)
                      (fun c hc => ⟨hbenc ▸ (hA₂.2.2.2.2.2 c hc).1, (hA₂.2.2.2.2.2 c hc).2.1, (hA₂.2.2.2.2.2 c hc).2.2.1⟩)
                      (hA₁.2.2.2.2.1.trans hA₂.2.2.2.2.1.symm) hconA₁ hconA₂ hpk1₁ (hAcEq ▸ hpk1₂)⟩,
                    ⟨hHg, hHp, packCandidate_encColumns_inj d2.columns e2 hb2 hH₁.2.2.2.1 hH₂.2.2.2.1
                      (fun c hc => ⟨hbenc ▸ (hH₁.2.2.2.2.2 c hc).1, (hH₁.2.2.2.2.2 c hc).2.1, (hH₁.2.2.2.2.2 c hc).2.2.1⟩)
                      (fun c hc => ⟨hbenc ▸ (hH₂.2.2.2.2.2 c hc).1, (hH₂.2.2.2.2.2 c hc).2.1, (hH₂.2.2.2.2.2 c hc).2.2.1⟩)
                      (hH₁.2.2.2.2.1.trans hH₂.2.2.2.2.1.symm) hconH₁ hconH₂ hpk2₁ (hHcEq ▸ hpk2₂)⟩,
                    ⟨hTg, hTp, packCandidate_encColumns_inj d3.columns e3 hb3 hT₁.2.2.2.1 hT₂.2.2.2.1
                      (fun c hc => ⟨heenc ▸ (hT₁.2.2.2.2.2 c hc).1, (hT₁.2.2.2.2.2 c hc).2.1, (hT₁.2.2.2.2.2 c hc).2.2.1⟩)
                      (fun c hc => ⟨heenc ▸ (hT₂.2.2.2.2.2 c hc).1, (hT₂.2.2.2.2.2 c hc).2.1, (hT₂.2.2.2.2.2 c hc).2.2.1⟩)
                      (hT₁.2.2.2.2.1.trans hT₂.2.2.2.2.1.symm) hconT₁ hconT₂ hpk3₁ (hTcEq ▸ hpk3₂)⟩⟩

/-- **Full injectivity of `encodeJOutPure`** on well-shaped OUT-C segments at identical opened positions:
recovers `aRoot`, `hRoot`, `maskRoot`, all `slots`, all clear vectors and opened `(col, salt)` for `M`, `A`, `H`,
AND exact `jointBytes`! -/
theorem encodeJOutPure_inj (g : StageGeom) (J : JointGeo)
    (hgeom : jOutWireGeomOk g = true) (hmag : g.magic.length = 8)
    (hgt : g.g.slots.length = g.g.terms.length) (hhasB : g.hasB = false)
    (hcloses : g.closes = [])
    (hbenc : g.g.blk.encCols = 2 ^ g.g.blk.path)
    (e0 e1 e2 : ℕ)
    (hb0 : jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath = .ok e0)
    (hb1 : jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path = .ok e1)
    (hb2 : jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path = .ok e2)
    {b₁ b₂ s₁ s₂ en₁ en₂ : Dig}
    {seg₁ seg₂ : StageSeg} {jb₁ jb₂ bs : List UInt8}
    {posM posA posH : List ℕ}
    (hbr₁ : seg₁.bRoot = none) (hbr₂ : seg₂.bRoot = none)
    (hcl₁ : seg₁.closes = []) (hcl₂ : seg₂.closes = [])
    (hsl₁ : seg₁.core.slots.length = g.g.slots.length) (hsl₂ : seg₂.core.slots.length = g.g.slots.length)
    (hsh₁ : ∀ (j : ℕ) (hj : j < seg₁.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₁.core.slots[j])
    (hsh₂ : ∀ (j : ℕ) (hj : j < seg₂.core.slots.length), SlotProofShape ((g.g.slots.zip g.g.terms)[j]'(by simp [hgt]; omega)) seg₂.core.slots[j])
    (hM₁ : MaskOpenShape g.g seg₁.core.maskOpen posM) (hM₂ : MaskOpenShape g.g seg₂.core.maskOpen posM)
    (hA₁ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₁.core.aOpen posA)
    (hA₂ : OpenZkShape g.g.blk g.g.aGroups g.g.aRows seg₂.core.aOpen posA)
    (hH₁ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₁.core.hOpen posH)
    (hH₂ : OpenZkShape g.g.blk g.g.hGroups g.g.hRows seg₂.core.hOpen posH)
    (hconM₁ : ∀ a ∈ seg₁.core.maskOpen.columns, ∀ b ∈ seg₁.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconM₂ : ∀ a ∈ seg₂.core.maskOpen.columns, ∀ b ∈ seg₂.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconA₁ : ∀ a ∈ seg₁.core.aOpen.columns, ∀ b ∈ seg₁.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconA₂ : ∀ a ∈ seg₂.core.aOpen.columns, ∀ b ∈ seg₂.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconH₁ : ∀ a ∈ seg₁.core.hOpen.columns, ∀ b ∈ seg₁.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (hconH₂ : ∀ a ∈ seg₂.core.hOpen.columns, ∀ b ∈ seg₂.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt)
    (he₁ : encodeJOutPure g J seg₁ jb₁ b₁ s₁ en₁ = .ok bs)
    (he₂ : encodeJOutPure g J seg₂ jb₂ b₂ s₂ en₂ = .ok bs) :
    seg₁.core.aRoot = seg₂.core.aRoot ∧
    seg₁.core.hRoot = seg₂.core.hRoot ∧
    seg₁.core.maskRoot = seg₂.core.maskRoot ∧
    seg₁.core.slots = seg₂.core.slots ∧
    (seg₁.core.maskOpen.q = seg₂.core.maskOpen.q ∧ seg₁.core.maskOpen.prox = seg₂.core.maskOpen.prox ∧
      ∀ a ∈ seg₁.core.maskOpen.columns, ∀ b ∈ seg₂.core.maskOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    (seg₁.core.aOpen.groupVecs = seg₂.core.aOpen.groupVecs ∧ seg₁.core.aOpen.proxVec = seg₂.core.aOpen.proxVec ∧
      ∀ a ∈ seg₁.core.aOpen.columns, ∀ b ∈ seg₂.core.aOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    (seg₁.core.hOpen.groupVecs = seg₂.core.hOpen.groupVecs ∧ seg₁.core.hOpen.proxVec = seg₂.core.hOpen.proxVec ∧
      ∀ a ∈ seg₁.core.hOpen.columns, ∀ b ∈ seg₂.core.hOpen.columns, a.j = b.j → a.col = b.col ∧ a.salt = b.salt) ∧
    jb₁ = jb₂ := by
  have hClF₁ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₁.closes := by
    rw [hcloses, hcl₁]; exact .nil
  have hClF₂ : List.Forall₂ (fun c o => ∃ pos, OpenZkShape c.1 c.2.1 c.2.2 o pos) g.closes seg₂.closes := by
    rw [hcloses, hcl₂]; exact .nil
  obtain ⟨hhL₁, hbL₁, hsp₁, hl₁⟩ := encStage_split g b₁ s₁ en₁ seg₁ hmag hgt hhasB hbr₁ hsl₁ hsh₁ hM₁ hA₁ hH₁ hClF₁
  obtain ⟨hhL₂, hbL₂, hsp₂, hl₂⟩ := encStage_split g b₂ s₂ en₂ seg₂ hmag hgt hhasB hbr₂ hsl₂ hsh₂ hM₂ hA₂ hH₂ hClF₂
  have hpfx : jOutWirePrefix g = runHeader + (3 * 32 + g.g.slotsLen) := by unfold jOutWirePrefix; omega
  have hleadL₁ : ((g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList) ++
      (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)).length =
      jOutWirePrefix g := by rw [List.length_append, hhL₁, hbL₁, hpfx]
  have hleadL₂ : ((g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList) ++
      (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)).length =
      jOutWirePrefix g := by rw [List.length_append, hhL₂, hbL₂, hpfx]
  have hsp₁' : encStage g b₁ s₁ seg₁ en₁ =
      ((g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList) ++
        (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot)) ++
      (encMask seg₁.core.maskOpen ++ (encHiding seg₁.core.aOpen ++ (encHiding seg₁.core.hOpen ++ en₁.toList))) := by
    rw [hsp₁, hcl₁, List.flatMap_nil, List.append_nil]; simp only [List.append_assoc]
  have hsp₂' : encStage g b₂ s₂ seg₂ en₂ =
      ((g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList) ++
        (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot)) ++
      (encMask seg₂.core.maskOpen ++ (encHiding seg₂.core.aOpen ++ (encHiding seg₂.core.hOpen ++ en₂.toList))) := by
    rw [hsp₂, hcl₂, List.flatMap_nil, List.append_nil]; simp only [List.append_assoc]
  have hencM : ∀ m, encMask m = (encFp2s m.q ++ encFp2s m.prox) ++ m.columns.flatMap encColumn := fun m => by
    unfold encMask; simp [List.append_assoc]
  have hencH : ∀ o, encHiding o = (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec) ++ o.columns.flatMap encColumn := fun o => by
    unfold encHiding; simp [List.append_assoc]
  unfold encodeJOutPure encodeInstalledJOut at he₁ he₂
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hgeom, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hbr₁, hbr₂, hcl₁, hcl₂, Option.isSome_none, List.isEmpty_nil, Bool.or_self, hl₁, hl₂, ne_eq, not_true_eq_false] at he₁ he₂
  split_ifs at he₁ with hjb₁
  split_ifs at he₂ with hjb₂
  rw [hsp₁', jTake_appendW hleadL₁] at he₁
  rw [hsp₂', jTake_appendW hleadL₂] at he₂
  dsimp only at he₁ he₂
  rw [jTake_appendW (encMask_length_of_shape hM₁)] at he₁
  rw [jTake_appendW (encMask_length_of_shape hM₂)] at he₂
  dsimp only at he₁ he₂
  cases hcm₁ : packOutPure g 0 (encMask seg₁.core.maskOpen) with
  | error _ => rw [hcm₁] at he₁; cases he₁
  | ok cm₁ =>
    rw [hcm₁] at he₁; dsimp only at he₁
    cases hcm₂ : packOutPure g 0 (encMask seg₂.core.maskOpen) with
    | error _ => rw [hcm₂] at he₂; cases he₂
    | ok cm₂ =>
      rw [hcm₂] at he₂; dsimp only at he₂
      rw [jTake_appendW (encHiding_length_of_shape hA₁)] at he₁
      rw [jTake_appendW (encHiding_length_of_shape hA₂)] at he₂
      dsimp only at he₁ he₂
      cases hca₁ : packOutPure g 1 (encHiding seg₁.core.aOpen) with
      | error _ => rw [hca₁] at he₁; cases he₁
      | ok ca₁ =>
        rw [hca₁] at he₁; dsimp only at he₁
        cases hca₂ : packOutPure g 1 (encHiding seg₂.core.aOpen) with
        | error _ => rw [hca₂] at he₂; cases he₂
        | ok ca₂ =>
          rw [hca₂] at he₂; dsimp only at he₂
          rw [jTake_appendW (encHiding_length_of_shape hH₁)] at he₁
          rw [jTake_appendW (encHiding_length_of_shape hH₂)] at he₂
          dsimp only at he₁ he₂
          cases hch₁ : packOutPure g 2 (encHiding seg₁.core.hOpen) with
          | error _ => rw [hch₁] at he₁; cases he₁
          | ok ch₁ =>
            rw [hch₁] at he₁; dsimp only at he₁
            cases hch₂ : packOutPure g 2 (encHiding seg₂.core.hOpen) with
            | error _ => rw [hch₂] at he₂; cases he₂
            | ok ch₂ =>
              rw [hch₂] at he₂; dsimp only at he₂
              have ht1 : jTake 32 en₁.toList = .ok (en₁.toList, []) := by
                simpa using jTake_appendW (b := []) en₁.toList_length
              have ht2 : jTake 32 en₂.toList = .ok (en₂.toList, []) := by
                simpa using jTake_appendW (b := []) en₂.toList_length
              rw [ht1] at he₁; rw [ht2] at he₂
              dsimp only at he₁ he₂
              split_ifs at he₁ with hlim1
              split_ifs at he₂ with hlim2
              have hbs := (Except.ok.inj he₁).trans (Except.ok.inj he₂).symm
              have hbs' : (g.magic ++ b₁.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₁.toList) ++
                  (seg₁.core.aRoot.toList ++ seg₁.core.hRoot.toList ++ seg₁.core.maskRoot.toList ++ seg₁.core.slots.flatMap encSlot ++
                    (cm₁ ++ (ca₁ ++ (ch₁ ++ (jb₁ ++ en₁.toList))))) =
                  (g.magic ++ b₂.toList ++ le64 (UInt64.ofNat g.total) ++ le64 (UInt64.ofNat g.index) ++ s₂.toList) ++
                  (seg₂.core.aRoot.toList ++ seg₂.core.hRoot.toList ++ seg₂.core.maskRoot.toList ++ seg₂.core.slots.flatMap encSlot ++
                    (cm₂ ++ (ca₂ ++ (ch₂ ++ (jb₂ ++ en₂.toList))))) := by
                simpa only [List.append_assoc] using hbs
              obtain ⟨_, hAfterHdr⟩ := List.append_inj hbs' (hhL₁.trans hhL₂.symm)
              simp only [List.append_assoc] at hAfterHdr
              obtain ⟨haR, h1⟩ := List.append_inj hAfterHdr (by rw [seg₁.core.aRoot.toList_length, seg₂.core.aRoot.toList_length])
              obtain ⟨hhR, h2⟩ := List.append_inj h1 (by rw [seg₁.core.hRoot.toList_length, seg₂.core.hRoot.toList_length])
              obtain ⟨hmR, h3⟩ := List.append_inj h2 (by rw [seg₁.core.maskRoot.toList_length, seg₂.core.maskRoot.toList_length])
              have hslLenEq : (seg₁.core.slots.flatMap encSlot).length = (seg₂.core.slots.flatMap encSlot).length := by
                rw [flatMap_encSlot_length (g.g.slots.zip g.g.terms) seg₁.core.slots (by simp [hsl₁, hgt]) hsh₁,
                  flatMap_encSlot_length (g.g.slots.zip g.g.terms) seg₂.core.slots (by simp [hsl₂, hgt]) hsh₂]
              obtain ⟨hSlBytes, hRet⟩ := List.append_inj h3 hslLenEq
              have hslotsEq : seg₁.core.slots = seg₂.core.slots := by
                have hzipL : (g.g.slots.zip g.g.terms).length = g.g.slots.length := by simp [hgt]
                refine encSlots_inj (g.g.slots.zip g.g.terms) (hsl₁.trans hzipL.symm) (hsl₂.trans hzipL.symm) ?_ ?_ hSlBytes
                · intro x hx
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                  have hj1 : j < (g.g.slots.zip g.g.terms).length := by simp at hj; omega
                  have hj2 : j < seg₁.core.slots.length := by simp at hj; omega
                  simpa [List.getElem_zip, SlotProofShape] using hsh₁ j hj2
                · intro x hx
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                  have hj1 : j < (g.g.slots.zip g.g.terms).length := by simp at hj; omega
                  have hj2 : j < seg₂.core.slots.length := by simp at hj; omega
                  simpa [List.getElem_zip, SlotProofShape] using hsh₂ j hj2
              have hclM₁ : (encFp2s seg₁.core.maskOpen.q ++ encFp2s seg₁.core.maskOpen.prox).length = outClearLen g 0 := by
                rw [List.length_append, encFp2s_length, encFp2s_length, hM₁.1, hM₁.2.1]; simp only [outClearLen]; ring
              have hclM₂ : (encFp2s seg₂.core.maskOpen.q ++ encFp2s seg₂.core.maskOpen.prox).length = outClearLen g 0 := by
                rw [List.length_append, encFp2s_length, encFp2s_length, hM₂.1, hM₂.2.1]; simp only [outClearLen]; ring
              have hclA₁ : (seg₁.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.aOpen.proxVec).length = outClearLen g 1 := by
                rw [List.length_append, flatMap_encFp2s_length hA₁.1 hA₁.2.1, encFp2s_length, hA₁.2.2.1]; simp only [outClearLen]; ring
              have hclA₂ : (seg₂.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.aOpen.proxVec).length = outClearLen g 1 := by
                rw [List.length_append, flatMap_encFp2s_length hA₂.1 hA₂.2.1, encFp2s_length, hA₂.2.2.1]; simp only [outClearLen]; ring
              have hclH₁ : (seg₁.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₁.core.hOpen.proxVec).length = outClearLen g 2 := by
                rw [List.length_append, flatMap_encFp2s_length hH₁.1 hH₁.2.1, encFp2s_length, hH₁.2.2.1]; simp only [outClearLen]; ring
              have hclH₂ : (seg₂.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s seg₂.core.hOpen.proxVec).length = outClearLen g 2 := by
                rw [List.length_append, flatMap_encFp2s_length hH₂.1 hH₂.2.1, encFp2s_length, hH₂.2.2.1]; simp only [outClearLen]; ring
              obtain ⟨c0₁, hc0₁, hpk0₁, hcm₁Eq⟩ := packOutPure_ok_decomp g 0 ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ e0 _ rfl hb0 rfl (by decide) hclM₁ (hencM _ ▸ hcm₁)
              obtain ⟨c0₂, hc0₂, hpk0₂, hcm₂Eq⟩ := packOutPure_ok_decomp g 0 ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ e0 _ rfl hb0 rfl (by decide) hclM₂ (hencM _ ▸ hcm₂)
              obtain ⟨c1₁, hc1₁, hpk1₁, hca₁Eq⟩ := packOutPure_ok_decomp g 1 ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ e1 _ rfl hb1 rfl (by decide) hclA₁ (hencH _ ▸ hca₁)
              obtain ⟨c1₂, hc1₂, hpk1₂, hca₂Eq⟩ := packOutPure_ok_decomp g 1 ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ e1 _ rfl hb1 rfl (by decide) hclA₂ (hencH _ ▸ hca₂)
              obtain ⟨c2₁, hc2₁, hpk2₁, hch₁Eq⟩ := packOutPure_ok_decomp g 2 ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ e2 _ rfl hb2 rfl (by decide) hclH₁ (hencH _ ▸ hch₁)
              obtain ⟨c2₂, hc2₂, hpk2₂, hch₂Eq⟩ := packOutPure_ok_decomp g 2 ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ e2 _ rfl hb2 rfl (by decide) hclH₂ (hencH _ ▸ hch₂)
              rw [hcm₁Eq, hcm₂Eq] at hRet
              obtain ⟨hMClr, hMcEq, hRet1⟩ := packedGroup_append_inj (hclM₁.trans hclM₂.symm) hc0₁ hc0₂ hRet
              rw [hca₁Eq, hca₂Eq] at hRet1
              obtain ⟨hAClr, hAcEq, hRet2⟩ := packedGroup_append_inj (hclA₁.trans hclA₂.symm) hc1₁ hc1₂ hRet1
              rw [hch₁Eq, hch₂Eq] at hRet2
              obtain ⟨hHClr, hHcEq, hRet3⟩ := packedGroup_append_inj (hclH₁.trans hclH₂.symm) hc2₁ hc2₂ hRet2
              have hjbLenEq : jb₁.length = jb₂.length := by
                have h1' : jb₁.length = ZK60.B6b.TowerExec.jointWireLen J := by omega
                have h2' : jb₂.length = ZK60.B6b.TowerExec.jointWireLen J := by omega
                exact h1'.trans h2'.symm
              obtain ⟨hjbEq, _⟩ := List.append_inj hRet3 hjbLenEq
              obtain ⟨hMq, hMp⟩ := encMask_clear_inj hM₁.1 hM₂.1 hM₁.2.1 hM₂.2.1 hMClr
              obtain ⟨hAg, hAp⟩ := encHiding_clear_inj hA₁.1 hA₂.1 hA₁.2.1 hA₂.2.1 hA₁.2.2.1 hA₂.2.2.1 hAClr
              obtain ⟨hHg, hHp⟩ := encHiding_clear_inj hH₁.1 hH₂.1 hH₁.2.1 hH₂.2.1 hH₁.2.2.1 hH₂.2.2.1 hHClr
              refine ⟨dig_toList_inj haR, dig_toList_inj hhR, dig_toList_inj hmR, hslotsEq,
                ⟨hMq, hMp, packCandidate_encColumns_inj ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ e0 hb0 hM₁.2.2.1 hM₂.2.2.1
                  (fun c hc => ⟨(hM₁.2.2.2.2 c hc).1, (hM₁.2.2.2.2 c hc).2.1, (hM₁.2.2.2.2 c hc).2.2.1⟩)
                  (fun c hc => ⟨(hM₂.2.2.2.2 c hc).1, (hM₂.2.2.2.2 c hc).2.1, (hM₂.2.2.2.2 c hc).2.2.1⟩)
                  (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm) hconM₁ hconM₂ hpk0₁ (hMcEq ▸ hpk0₂)⟩,
                ⟨hAg, hAp, packCandidate_encColumns_inj ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩ e1 hb1 hA₁.2.2.2.1 hA₂.2.2.2.1
                  (fun c hc => ⟨hbenc ▸ (hA₁.2.2.2.2.2 c hc).1, (hA₁.2.2.2.2.2 c hc).2.1, (hA₁.2.2.2.2.2 c hc).2.2.1⟩)
                  (fun c hc => ⟨hbenc ▸ (hA₂.2.2.2.2.2 c hc).1, (hA₂.2.2.2.2.2 c hc).2.1, (hA₂.2.2.2.2.2 c hc).2.2.1⟩)
                  (hA₁.2.2.2.2.1.trans hA₂.2.2.2.2.1.symm) hconA₁ hconA₂ hpk1₁ (hAcEq ▸ hpk1₂)⟩,
                ⟨hHg, hHp, packCandidate_encColumns_inj ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩ e2 hb2 hH₁.2.2.2.1 hH₂.2.2.2.1
                  (fun c hc => ⟨hbenc ▸ (hH₁.2.2.2.2.2 c hc).1, (hH₁.2.2.2.2.2 c hc).2.1, (hH₁.2.2.2.2.2 c hc).2.2.1⟩)
                  (fun c hc => ⟨hbenc ▸ (hH₂.2.2.2.2.2 c hc).1, (hH₂.2.2.2.2.2 c hc).2.1, (hH₂.2.2.2.2.2 c hc).2.2.1⟩)
                  (hH₁.2.2.2.2.1.trans hH₂.2.2.2.2.1.symm) hconH₁ hconH₂ hpk2₁ (hHcEq ▸ hpk2₂)⟩,
                hjbEq⟩

/-- **Full injectivity of block tower bytes (`towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix suf`)**:
recovers `firstP` (`w2Root`, `fold`, opened `(a, h)` cols) AND `suf` (`second`, `third`, `base`). -/
theorem encodeBlockTower_inj (G : FirstGeo) (L : LaterGeo) (sizeA sizeH : ℕ)
    (hlimA : jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog = .ok sizeA)
    (hlimH : jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog = .ok sizeH)
    {p₁ p₂ : FirstRungP} {bEnc₁ bEnc₂ : List UInt8} {suf₁ suf₂ : LaterTail}
    (hb₁ : firstEncodePure G p₁ = some bEnc₁) (hb₂ : firstEncodePure G p₂ = some bEnc₂)
    (hbLt₁ : bEnc₁.length < 2 ^ 32) (hbLt₂ : bEnc₂.length < 2 ^ 32)
    (hpos : p₁.cols.map OldCol.pos = p₂.cols.map OldCol.pos)
    (hconA₁ : ∀ x ∈ p₁.cols, ∀ y ∈ p₁.cols, x.pos = y.pos → x.a.words = y.a.words ∧ x.a.salt = y.a.salt)
    (hconA₂ : ∀ x ∈ p₂.cols, ∀ y ∈ p₂.cols, x.pos = y.pos → x.a.words = y.a.words ∧ x.a.salt = y.a.salt)
    (hconH₁ : ∀ x ∈ p₁.cols, ∀ y ∈ p₁.cols, x.pos = y.pos → x.h.words = y.h.words ∧ x.h.salt = y.h.salt)
    (hconH₂ : ∀ x ∈ p₂.cols, ∀ y ∈ p₂.cols, x.pos = y.pos → x.h.words = y.h.words ∧ x.h.salt = y.h.salt)
    (hs₁ : TailShape L suf₁) (hs₂ : TailShape L suf₂)
    (heq : towerMagic ++ leBytes 4 bEnc₁.length ++ bEnc₁ ++ encodeSuffix suf₁ =
           towerMagic ++ leBytes 4 bEnc₂.length ++ bEnc₂ ++ encodeSuffix suf₂) :
    p₁.w2Root = p₂.w2Root ∧ p₁.fold = p₂.fold ∧
    (∀ x ∈ p₁.cols, ∀ y ∈ p₂.cols, x.pos = y.pos →
      x.a.words = y.a.words ∧ x.a.salt = y.a.salt ∧ x.h.words = y.h.words ∧ x.h.salt = y.h.salt) ∧
    suf₁ = suf₂ := by
  simp only [List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  obtain ⟨hlEq, h2⟩ := List.append_inj h1 (by rw [leBytes_length, leBytes_length])
  have hlenEq : bEnc₁.length = bEnc₂.length := leBytes_inj 4 hbLt₁ hbLt₂ hlEq
  obtain ⟨hbEq, hsufEq⟩ := List.append_inj h2 hlenEq
  obtain ⟨hw2, hfld, hcols⟩ := firstEncodePure_inj G sizeA sizeH hlimA hlimH
    hb₁ (hbEq ▸ hb₂) hpos hconA₁ hconA₂ hconH₁ hconH₂
  exact ⟨hw2, hfld, hcols, encodeSuffix_inj L hs₁ hs₂ hsufEq⟩

end WireInj

/-! ## 2. Opaque-`PProg` `ptAt` Combinators, Transcript & Salted Merkle Tree `ptAt` Determinism -/

section PtAtDetCore

variable {Q D α β : Type}

theorem ptAt_ret_eq (H : Q → D) (v : ℕ → D) (a : α) (base j : ℕ) :
    (PProg.ret a : PProg Q D α).ptAt H v base j = none := rfl

theorem ptAt_ret_congr (H : Q → D) (v : ℕ → D) (a b : α) (base j : ℕ) :
    (PProg.ret a : PProg Q D α).ptAt H v base j = (PProg.ret b : PProg Q D α).ptAt H v base j := rfl

theorem ptAt_dep_eq (H : Q → D) (v : ℕ → D) (q : Q) (k : D → PProg Q D α) (base j : ℕ) :
    (PProg.dep q k).ptAt H v base j = (k (H q)).ptAt H v base j := rfl

theorem ptAt_of_lt (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (base j : ℕ), j < base → p.ptAt H v base j = none
  | .ret _, _, _, _ => rfl
  | .dep _ k, base, j, hlt => ptAt_of_lt H v (k (H _)) base j hlt
  | .pt _ k, base, j, hlt => by
    unfold PProg.ptAt
    rw [ite_eq_right (by omega)]
    exact ptAt_of_lt H v (k (v base)) (base + 1) j (by omega)

theorem ptAt_of_ge (H : Q → D) (v : ℕ → D) :
    ∀ (p : PProg Q D α) (n base j : ℕ), p.PtLen n → base + n ≤ j → p.ptAt H v base j = none
  | .ret _, n, base, j, hn, _ => rfl
  | .dep _ k, n, base, j, hn, hge => ptAt_of_ge H v (k (H _)) n base j (hn (H _)) hge
  | .pt _ k, n, base, j, ⟨m, hm, hk⟩, hge => by
    unfold PProg.ptAt
    rw [ite_eq_right (by omega)]
    exact ptAt_of_ge H v (k (v base)) m (base + 1) j (hk (v base)) (by omega)

/-- Opaque `ptAt_andThen_right` parameterized by an explicit result equality `hr` and explicit midpoint `bMid`. -/
theorem ptAt_andThen_right_of (H : Q → D) (v : ℕ → D)
    {p : PProg Q D α} {f : α → PProg Q D β} {n base bMid j : ℕ}
    (hp : p.PtLen n) (hb : base + n = bMid) (hge : bMid ≤ j)
    {r : α} (hr : r = p.res H v base) :
    (p.andThen f).ptAt H v base j = (f r).ptAt H v bMid j := by
  subst hb
  rw [PProg.ptAt_andThen_right H v p f n base j hp hge, ← hr]

/-- Master opaque-`PProg` `ptAt` congruence combinator for `.andThen`: zero unfolding of `p₁, p₂, f₁, f₂`! -/
theorem ptAt_andThen_congr_pred (H : Q → D) (v : ℕ → D) (P : ℕ → Prop)
    {p₁ : PProg Q D α} {p₂ : PProg Q D β} {γ : Type}
    {f₁ : α → PProg Q D γ} {f₂ : β → PProg Q D γ}
    {n base bMid j : ℕ} (hb : base + n = bMid)
    (hp₁ : p₁.PtLen n) (hp₂ : p₂.PtLen n)
    {r₁ : α} (hr₁ : r₁ = p₁.res H v base)
    {r₂ : β} (hr₂ : r₂ = p₂.res H v base)
    (hL : j < bMid → P j → p₁.ptAt H v base j = p₂.ptAt H v base j)
    (hR : bMid ≤ j → P j → (f₁ r₁).ptAt H v bMid j = (f₂ r₂).ptAt H v bMid j)
    (hP : P j) :
    (p₁.andThen f₁).ptAt H v base j = (p₂.andThen f₂).ptAt H v base j := by
  by_cases hj : j < bMid
  · rw [PProg.ptAt_andThen_left H v p₁ f₁ n base j hp₁ (hb ▸ hj),
        PProg.ptAt_andThen_left H v p₂ f₂ n base j hp₂ (hb ▸ hj)]
    exact hL hj hP
  · have hge : bMid ≤ j := Nat.le_of_not_lt hj
    rw [ptAt_andThen_right_of H v hp₁ hb hge hr₁,
        ptAt_andThen_right_of H v hp₂ hb hge hr₂]
    exact hR hge hP

/-- Same-predicate special case with `P := fun _ => True` (all indices). -/
theorem ptAt_andThen_congr (H : Q → D) (v : ℕ → D)
    {p₁ : PProg Q D α} {p₂ : PProg Q D β} {γ : Type}
    {f₁ : α → PProg Q D γ} {f₂ : β → PProg Q D γ}
    {n base bMid j : ℕ} (hb : base + n = bMid)
    (hp₁ : p₁.PtLen n) (hp₂ : p₂.PtLen n)
    {r₁ : α} (hr₁ : r₁ = p₁.res H v base)
    {r₂ : β} (hr₂ : r₂ = p₂.res H v base)
    (hL : j < bMid → p₁.ptAt H v base j = p₂.ptAt H v base j)
    (hR : bMid ≤ j → (f₁ r₁).ptAt H v bMid j = (f₂ r₂).ptAt H v bMid j) :
    (p₁.andThen f₁).ptAt H v base j = (p₂.andThen f₂).ptAt H v base j :=
  ptAt_andThen_congr_pred H v (fun _ => True) hb hp₁ hp₂ hr₁ hr₂ (fun h _ => hL h) (fun h _ => hR h) trivial

/-! ### Primitive Transcript `ptAt` Determinism -/

theorem trAbsorbKeyed_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state)
    (label : List UInt8) (hlab : label.length ≤ 64) {d₁ d₂ : List UInt8} (hd : d₁ = d₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (trAbsorbKeyed Lq hL20 key t₁ label hlab d₁).ptAt H v base j =
      (trAbsorbKeyed Lq hL20 key t₂ label hlab d₂).ptAt H v base j := by
  subst hd
  unfold trAbsorbKeyed PProg.ptAt
  split_ifs
  · exact congrArg some (Prod.ext rfl (Subtype.ext (by dsimp only; rw [hst])))
  · rfl

theorem trAbsorbFp2Keyed_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state)
    (label : List UInt8) (hlab : label.length ≤ 64) {vs₁ vs₂ : List Fp2} (hvs : vs₁ = vs₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (trAbsorbFp2Keyed Lq hL20 key t₁ label hlab vs₁).ptAt H v base j =
      (trAbsorbFp2Keyed Lq hL20 key t₂ label hlab vs₂).ptAt H v base j := by
  subst hvs; exact trAbsorbKeyed_ptAt_det Lq hL20 key hst label hlab rfl H v base j

theorem trSqueezeKeyed_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (trSqueezeKeyed Lq h47 key t₁).ptAt H v base j =
      (trSqueezeKeyed Lq h47 key t₂).ptAt H v base j := by
  unfold trSqueezeKeyed PProg.ptAt
  split_ifs
  · exact congrArg some (Prod.ext rfl (Subtype.ext (by dsimp only; rw [hst, hctr])))
  · rfl

theorem trChallengeFp2Keyed_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (trChallengeFp2Keyed Lq h47 key t₁).ptAt H v base j =
      (trChallengeFp2Keyed Lq h47 key t₂).ptAt H v base j := by
  unfold trChallengeFp2Keyed
  exact ptAt_andThen_congr H v rfl
    (trSqueezeKeyed_ptLen Lq h47 key t₁) (trSqueezeKeyed_ptLen Lq h47 key t₂) rfl rfl
    (fun _ => trSqueezeKeyed_ptAt_det Lq h47 key hst hctr H v base j) (fun _ => rfl)

theorem trSqueezeVecKeyed_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) {t₁ t₂ : Tr}, t₁.state = t₂.state → t₁.counter = t₂.counter → ∀ base j,
      (trSqueezeVecKeyed Lq h47 key n t₁).ptAt H v base j =
        (trSqueezeVecKeyed Lq h47 key n t₂).ptAt H v base j
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, t₁, t₂, hst, hctr, base, j => by
    unfold trSqueezeVecKeyed
    refine ptAt_andThen_congr H v rfl
      (trSqueezeKeyed_ptLen Lq h47 key t₁) (trSqueezeKeyed_ptLen Lq h47 key t₂)
      (show (v base, (⟨v base, t₁.counter + 1, key⟩ : Tr)) = (trSqueezeKeyed Lq h47 key t₁).res H v base from rfl)
      (show (v base, (⟨v base, t₂.counter + 1, key⟩ : Tr)) = (trSqueezeKeyed Lq h47 key t₂).res H v base from rfl)
      (fun _ => trSqueezeKeyed_ptAt_det Lq h47 key hst hctr H v base j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trSqueezeVecKeyed_ptLen Lq h47 key n _) (trSqueezeVecKeyed_ptLen Lq h47 key n _) rfl rfl
      (fun _ => by dsimp only; rw [hctr])
      (fun _ => rfl)

theorem trChallengeFp2VecKeyed_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) {t₁ t₂ : Tr}, t₁.state = t₂.state → t₁.counter = t₂.counter → ∀ base j,
      (trChallengeFp2VecKeyed Lq h47 key n t₁).ptAt H v base j =
        (trChallengeFp2VecKeyed Lq h47 key n t₂).ptAt H v base j
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, t₁, t₂, hst, hctr, base, j => by
    unfold trChallengeFp2VecKeyed
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2Keyed_ptLen Lq h47 key t₁) (trChallengeFp2Keyed_ptLen Lq h47 key t₂)
      (B1PackRes.trChallengeFp2Keyed_res Lq h47 key t₁ H v base).symm
      (B1PackRes.trChallengeFp2Keyed_res Lq h47 key t₂ H v base).symm
      (fun _ => trChallengeFp2Keyed_ptAt_det Lq h47 key hst hctr H v base j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2VecKeyed_ptLen Lq h47 key n _) (trChallengeFp2VecKeyed_ptLen Lq h47 key n _) rfl rfl
      (fun _ => by dsimp only; rw [hctr])
      (fun _ => rfl)

theorem posTagKeyed_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (key : Option Dig)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (posTagKeyed Lq h47 key t₁).ptAt H v base j =
      (posTagKeyed Lq h47 key t₂).ptAt H v base j := by
  unfold posTagKeyed
  refine ptAt_andThen_congr H v rfl
    (trChallengeFp2Keyed_ptLen Lq h47 key t₁) (trChallengeFp2Keyed_ptLen Lq h47 key t₂)
    (B1PackRes.trChallengeFp2Keyed_res Lq h47 key t₁ H v base).symm
    (B1PackRes.trChallengeFp2Keyed_res Lq h47 key t₂ H v base).symm
    (fun _ => trChallengeFp2Keyed_ptAt_det Lq h47 key hst hctr H v base j) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trChallengeFp2Keyed_ptLen Lq h47 key _) (trChallengeFp2Keyed_ptLen Lq h47 key _) rfl rfl
    (fun _ => by dsimp only; rw [hctr])
    (fun _ => rfl)

theorem trAbsOpsFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ {t₁ t₂ : Tr} (ops₁ ops₂ : List (List UInt8 × List UInt8))
      (hlab₁ : ∀ p ∈ ops₁, p.1.length ≤ 64) (hlab₂ : ∀ p ∈ ops₂, p.1.length ≤ 64),
      t₁.state = t₂.state → ops₁ = ops₂ → ∀ base j,
      (trAbsOpsFixedProg Lq hL20 tk t₁ ops₁ hlab₁).ptAt H v base j =
        (trAbsOpsFixedProg Lq hL20 tk t₂ ops₂ hlab₂).ptAt H v base j
  | _, _, [], [], _, _, _, _, _, _ => rfl
  | t₁, t₂, (l, d) :: rest, _ :: _, hlab₁, hlab₂, hst, hops, base, j => by
    cases hops
    unfold trAbsOpsFixedProg
    exact ptAt_andThen_congr H v rfl
      (trAbsorbKeyed_ptLen Lq hL20 tk.key t₁ l _ d) (trAbsorbKeyed_ptLen Lq hL20 tk.key t₂ l _ d) rfl rfl
      (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 tk.key hst l _ rfl H v base j)
      (fun _ => trAbsOpsFixedProg_ptAt_det Lq hL20 tk H v rest rest _ _
        (by rw [trAbsorbKeyed_res, trAbsorbKeyed_res]) rfl (base + 1) j)
  | _, _, [], _ :: _, _, _, _, hops, _, _ => by cases hops
  | _, _, _ :: _, [], _, _, _, hops, _, _ => by cases hops

theorem trAbsorbVecsFixed_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) {vs₁ vs₂ : List (List Fp2)} {t₁ t₂ : Tr},
      vs₁ = vs₂ → t₁.state = t₂.state → ∀ base j,
      (trAbsorbVecsFixed Lq hL20 key n vs₁ t₁).ptAt H v base j =
        (trAbsorbVecsFixed Lq hL20 key n vs₂ t₂).ptAt H v base j
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, vs₁, vs₂, t₁, t₂, hvs, hst, base, j => by
    subst hvs
    unfold trAbsorbVecsFixed
    exact ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key t₁ pcsVecLabel _ _) (trAbsorbFp2Keyed_ptLen Lq hL20 key t₂ pcsVecLabel _ _) rfl rfl
      (fun _ => trAbsorbFp2Keyed_ptAt_det Lq hL20 key hst pcsVecLabel _ rfl H v base j)
      (fun _ => trAbsorbVecsFixed_ptAt_det Lq hL20 key H v n rfl
        (by rw [trAbsorbFp2Keyed_res, trAbsorbFp2Keyed_res]) (base + 1) j)

theorem chIdxFixedProg_ptAt_det (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (chIdxFixedProg Lq h47 tk n bound t₁).ptAt H v base j =
      (chIdxFixedProg Lq h47 tk n bound t₂).ptAt H v base j := by
  unfold chIdxFixedProg
  exact ptAt_andThen_congr H v rfl
    (trSqueezeVecKeyed_ptLen Lq h47 tk.key ((n + 3) / 4) t₁)
    (trSqueezeVecKeyed_ptLen Lq h47 tk.key ((n + 3) / 4) t₂) rfl rfl
    (fun _ => trSqueezeVecKeyed_ptAt_det Lq h47 tk.key H v ((n + 3) / 4) hst hctr base j)
    (fun _ => rfl)

theorem drawsFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (n : ℕ)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (label : List UInt8) (hlab : label.length ≤ 64)
    (tgt₁ tgt₂ : Fp2) (gens₁ gens₂ : List (ℕ × Fp2 × Fp2))
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (drawsFixedProg Lq hL20 tk n t₁ label hlab tgt₁ gens₁).ptAt H v base j =
      (drawsFixedProg Lq hL20 tk n t₂ label hlab tgt₂ gens₂).ptAt H v base j := by
  unfold drawsFixedProg
  refine ptAt_andThen_congr H v rfl
    (trAbsorbKeyed_ptLen Lq hL20 tk.key t₁ label hlab _)
    (trAbsorbKeyed_ptLen Lq hL20 tk.key t₂ label hlab _) rfl rfl
    (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 tk.key hst label hlab rfl H v base j) (fun _ => ?_)
  refine ptAt_andThen_congr H v rfl
    (trChallengeFp2VecKeyed_ptLen Lq (by omega) tk.key (1 + 2 * n) _)
    (trChallengeFp2VecKeyed_ptLen Lq (by omega) tk.key (1 + 2 * n) _) rfl rfl
    (fun _ => trChallengeFp2VecKeyed_ptAt_det Lq (by omega) tk.key H v (1 + 2 * n)
      (by rw [trAbsorbKeyed_res, trAbsorbKeyed_res])
      (by rw [trAbsorbKeyed_res, trAbsorbKeyed_res]; dsimp only; exact hctr) (base + 1) j)
    (fun _ => rfl)

theorem jBindOpsFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state)
    {sd₁ sd₂ root₁ root₂ : Dig} (hsd : sd₁ = sd₂) (hr : root₁ = root₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (jBindOpsFixedProg Lq hL20 t₁ sd₁ root₁).ptAt H v base j =
      (jBindOpsFixedProg Lq hL20 t₂ sd₂ root₂).ptAt H v base j := by
  subst hsd hr
  unfold jBindOpsFixedProg
  exact ptAt_andThen_congr H v rfl
    (trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t₁ labJStmt _ sd₁.toList)
    (trAbsorbKeyed_ptLen Lq hL20 JTrTag.stage.key t₂ labJStmt _ sd₁.toList)
    (trAbsorbKeyed_res Lq hL20 JTrTag.stage.key t₁ labJStmt _ sd₁.toList H v base).symm
    (trAbsorbKeyed_res Lq hL20 JTrTag.stage.key t₂ labJStmt _ sd₁.toList H v base).symm
    (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 JTrTag.stage.key hst labJStmt _ rfl H v base j)
    (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 JTrTag.stage.key rfl labJRoot _ rfl H v (base + 1) j)

theorem jHdrFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (domain : List UInt8) (w : ClsHdrW)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + w.shape.length ≤ Lq)
    {r₁ r₂ : Dig} (hr : r₁ = r₂) {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ) :
    (jHdrFixedProg Lq hL20 domain w hdom hsh r₁ v₁).ptAt H v base j =
      (jHdrFixedProg Lq hL20 domain w hdom hsh r₂ v₂).ptAt H v base j := by
  subst hr hv; rfl

/-! ### Salted Merkle Tree `ptAt` Determinism (`commitTableFixedProg` & `commitTowerTreeFixedProg`) -/

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem saltedMerkleFixedProg_ptAt_det (Lq : ℕ) (h64 : 64 ≤ Lq) (tag : MTag) (d : ℕ)
    (col₁ col₂ : Fin (2 ^ d) → List UInt8) (salt₁ salt₂ : Fin (2 ^ d) → Dig)
    (hfit₁ : ∀ p, ((salt₁ p).toList ++ col₁ p).length ≤ Lq)
    (hfit₂ : ∀ p, ((salt₂ p).toList ++ col₂ p).length ≤ Lq)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hLeaf : ∀ (p : Fin (2 ^ d)), j = base + p.val → col₁ p = col₂ p ∧ salt₁ p = salt₂ p) :
    (saltedMerkleFixedProg Lq h64 tag d col₁ salt₁ hfit₁).ptAt H v base j =
      (saltedMerkleFixedProg Lq h64 tag d col₂ salt₂ hfit₂).ptAt H v base j := by
  by_cases hlt : j < base
  · rw [ptAt_of_lt H v _ base j hlt, ptAt_of_lt H v _ base j hlt]
  · by_cases hge : base + (2 ^ d + (2 ^ d - 1)) ≤ j
    · rw [ptAt_of_ge H v _ _ base j (saltedMerkleFixedProg_ptLen Lq h64 tag d col₁ salt₁ hfit₁) hge,
          ptAt_of_ge H v _ _ base j (saltedMerkleFixedProg_ptLen Lq h64 tag d col₂ salt₂ hfit₂) hge]
    · by_cases hlf : j < base + 2 ^ d
      · let p : Fin (2 ^ d) := ⟨j - base, by omega⟩
        have hjEq : j = base + p.val := by dsimp only [p]; omega
        obtain ⟨hc, hs⟩ := hLeaf p hjEq
        rw [hjEq, saltedMerkleFixedProg_ptAt_leaf Lq h64 tag d col₁ salt₁ hfit₁ H v base p,
            saltedMerkleFixedProg_ptAt_leaf Lq h64 tag d col₂ salt₂ hfit₂ H v base p]
        exact congrArg some (Prod.ext rfl (Subtype.ext (by dsimp only; rw [hc, hs])))
      · let m : ℕ := j - (base + 2 ^ d)
        have hm : m < 2 ^ d - 1 := by omega
        have hjEq : j = base + 2 ^ d + m := by dsimp only [m]; omega
        rw [hjEq, saltedMerkleFixedProg_ptAt_node Lq h64 tag d col₁ salt₁ hfit₁ H v base m hm,
            saltedMerkleFixedProg_ptAt_node Lq h64 tag d col₂ salt₂ hfit₂ H v base m hm]

theorem commitTableFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (T₁ T₂ : Table)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hLeaf : ∀ (p : Fin (2 ^ jTreeDepth tid)), j = base + p.val →
      T₁.cols p.val = T₂.cols p.val ∧ jLeafSalt cs₁ ⟨tid, p⟩ = jLeafSalt cs₂ ⟨tid, p⟩) :
    (commitTableFixedProg Lq hL20 cs₁ tid T₁).ptAt H v base j =
      (commitTableFixedProg Lq hL20 cs₂ tid T₂).ptAt H v base j := by
  unfold commitTableFixedProg
  exact saltedMerkleFixedProg_ptAt_det Lq (by omega) jV2StageTag (jTreeDepth tid) _ _ _ _ _ _ H v base j
    fun p hp => by obtain ⟨hc, hs⟩ := hLeaf p hp; exact ⟨by rw [hc], hs⟩

theorem commitTowerTreeFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (tid : JTreeId) (s : Shp) (uW : ℕ)
    (src₁ src₂ : SourceRows) (salts₁ salts₂ : ℕ → Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base j : ℕ)
    (hLeaf : ∀ (p : Fin (2 ^ jTreeDepth tid)), j = base + p.val →
      (((physicalRows s uW src₁).map fun r => encodeCoeffRow s r.1 r.2).map fun row => vget row p.val) =
      (((physicalRows s uW src₂).map fun r => encodeCoeffRow s r.1 r.2).map fun row => vget row p.val) ∧
      jLeafSalt cs₁ ⟨tid, p⟩ = jLeafSalt cs₂ ⟨tid, p⟩) :
    (commitTowerTreeFixedProg Lq hL20 cs₁ tid s uW src₁ salts₁).ptAt H v base j =
      (commitTowerTreeFixedProg Lq hL20 cs₂ tid s uW src₂ salts₂).ptAt H v base j := by
  unfold commitTowerTreeFixedProg
  refine ptAt_andThen_congr H v rfl
    (saltedMerkleFixedProg_ptLen Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _)
    (saltedMerkleFixedProg_ptLen Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _) rfl rfl
    (fun _ => saltedMerkleFixedProg_ptAt_det Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _ _ _ _ H v base j
      fun p hp => by
        obtain ⟨hw, hs⟩ := hLeaf p hp
        exact ⟨by unfold towerColOf; dsimp only; rw [hw], hs⟩)
    (fun _ => rfl)

end PtAtDetCore

/-! ## 3. Stage Subprogram `ptAt` Determinism (`scProve`, `slotProve`, `ownedSlots`, `zkBMask`, `openingAudit`, `openMAH`) -/

section StageSubprogDet

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- `scProveFixedProg` `ptAt` determinism when `active = true`: equal returned round polynomials (`sp.rounds`)
determine EVERY transcript query! -/
theorem scProveFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (n : ℕ) (strat₁ strat₂ : WProver n) {t₁ t₂ : Tr} (base : ℕ),
      t₁.state = t₂.state → t₁.counter = t₂.counter →
      ((scProveFixedProg Lq hL20 key n true strat₁ t₁).res H v base).1 =
        ((scProveFixedProg Lq hL20 key n true strat₂ t₂).res H v base).1 →
      ∀ j, (scProveFixedProg Lq hL20 key n true strat₁ t₁).ptAt H v base j =
        (scProveFixedProg Lq hL20 key n true strat₂ t₂).ptAt H v base j
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, strat₁, strat₂, t₁, t₂, base, hst, hctr, hrds, j => by
    have hev : ∀ (strat : WProver (n + 1)) (t : Tr),
        ((scProveFixedProg Lq hL20 key (n + 1) true strat t).res H v base).1 =
          strat.1 :: ((scProveFixedProg Lq hL20 key n true (strat.2 (challengeFp2Of (v (base + 1))))
            ⟨v (base + 1), t.counter + 1, key⟩).res H v (base + 2)).1 := fun strat t => by
      conv_lhs => unfold scProveFixedProg
      rw [PProg.res_andThen H v _ _ 1 base (trAbsorbFp2Keyed_ptLen Lq hL20 key t scLabel _ _),
          trAbsorbFp2Keyed_res Lq hL20 key t scLabel _ _ H v base,
          PProg.res_andThen H v _ _ 1 (base + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _),
          B1PackRes.trChallengeFp2Keyed_res Lq (by omega) key _ H v (base + 1),
          PProg.res_andThen H v _ _ (2 * n) (base + 1 + 1) (B1PackRes.scProveFixedProg_ptLen Lq hL20 key n true _ _)]
      simp only [PProg.res, ↓reduceIte]
    rw [hev strat₁ t₁, hev strat₂ t₂] at hrds
    obtain ⟨hhead, htail⟩ := List.cons.inj hrds
    unfold scProveFixedProg
    simp only [↓reduceIte]
    refine ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key t₁ scLabel _ _)
      (trAbsorbFp2Keyed_ptLen Lq hL20 key t₂ scLabel _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key t₁ scLabel _ _ H v base).symm
      (trAbsorbFp2Keyed_res Lq hL20 key t₂ scLabel _ _ H v base).symm
      (fun _ => trAbsorbFp2Keyed_ptAt_det Lq hL20 key hst scLabel _ hhead H v base j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2Keyed_ptLen Lq (by omega) key _)
      (trChallengeFp2Keyed_ptLen Lq (by omega) key _)
      (B1PackRes.trChallengeFp2Keyed_res Lq (by omega) key _ H v (base + 1)).symm
      (B1PackRes.trChallengeFp2Keyed_res Lq (by omega) key _ H v (base + 1)).symm
      (fun _ => by rw [hctr]) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (B1PackRes.scProveFixedProg_ptLen Lq hL20 key n true _ _)
      (B1PackRes.scProveFixedProg_ptLen Lq hL20 key n true _ _) rfl rfl
      (fun _ => by
        have h2 : base + 1 + 1 = base + 2 := by omega
        rw [h2]; dsimp only
        exact scProveFixedProg_ptAt_det Lq hL20 key H v n _ _ (base + 2)
          (t₁ := ⟨v (base + 1), t₁.counter + 1, key⟩) (t₂ := ⟨v (base + 1), t₂.counter + 1, key⟩)
          rfl (congrArg (fun c : UInt64 => c + 1) hctr) htail j)
      (fun _ => rfl)

private theorem slotProveFixedProg_res_some_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (t tDr t2 t3 t4 : Tr) (drVec : List Fp2) (cVal : Fp2)
    (hDr : (trChallengeFp2VecKeyed Lq (by omega) key (P.draws s) t).res H v base = (drVec, tDr))
    (ht2 : t2 = ⟨v (base + P.draws s), tDr.counter, key⟩)
    (hcVal : cVal = challengeFp2Of (v (base + P.draws s + 1)))
    (ht3 : t3 = ⟨v (base + P.draws s + 1), t2.counter + 1, key⟩)
    (ht4 : t4 = ⟨v (base + P.draws s + 1 + 1), t3.counter, key⟩)
    {sp : SlotProof} {rec_ : SlotRec} {acc' : Acc} {t' : Tr}
    (hr : (slotProveFixedProg Lq hL20 key P D s true hist acc t).res H v base = (some (sp, rec_, acc'), t')) :
    ∃ (df : _) (rds : List (List Fp2)) (rhoFull : List Fp2) (scTr : Tr) (cl : Fp2) (vals : List Fp2),
      P.define s hist drVec = .ok df ∧
      cVal.isZero = false ∧
      (scProveFixedProg Lq hL20 key (slotN P s) true (D.strat s hist acc df cVal) t4).res H v (base + P.draws s + 1 + 1 + 1) =
        (rds, rhoFull, scTr) ∧
      ((rhoFull.drop (Exec.Block.slotShape P s).1).any fun x => x.isZero || decide (x = Fp2.one)) = false ∧
      Exec.Block.slotDefChecks P s acc df = .ok () ∧
      Exec.Block.hostedSum acc.scalars (D.scalar s hist acc df cVal) df.hosted = .ok cl ∧
      Exec.Block.tabVals (Exec.Block.oneMinusProd (rhoFull.drop (Exec.Block.slotShape P s).1))
        (rhoFull.take (Exec.Block.slotShape P s).1) (D.terms s hist acc df cVal rhoFull) df.tabs 0 = .ok vals ∧
      sp = ⟨D.scalar s hist acc df cVal, rds, D.terms s hist acc df cVal rhoFull⟩ ∧
      rec_ = ⟨drVec, cVal, D.scalar s hist acc df cVal, cl,
        rhoFull.take (Exec.Block.slotShape P s).1, rhoFull.drop (Exec.Block.slotShape P s).1,
        D.terms s hist acc df cVal rhoFull, scFinalExec rds rhoFull cl⟩ ∧
      acc' = Exec.Block.slotAcc P s acc df cVal (D.scalar s hist acc df cVal)
        (((scFinalExec rds rhoFull cl).sub (df.poly vals)).mul cVal.inv) rhoFull (D.terms s hist acc df cVal rhoFull) ∧
      t' = ⟨v (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s), scTr.counter, key⟩ := by
  unfold slotProveFixedProg at hr
  rw [PProg.res_andThen H v _ _ (P.draws s) base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (P.draws s) t), hDr] at hr
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s) (trAbsorbKeyed_ptLen Lq hL20 key tDr labPbSlot _ _),
      trAbsorbKeyed_res Lq hL20 key tDr labPbSlot _ _ H v (base + P.draws s), ← ht2] at hr
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) key t2),
      trChallengeFp2Keyed_res Lq (by omega) key t2 H v (base + P.draws s + 1), ← hcVal, ← ht3] at hr
  simp only [Bool.true_and, ↓reduceIte] at hr
  cases hdef : P.define s hist drVec with
  | error e =>
    rw [hdef] at hr
    rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key t3 labPbScalar _ _),
        trAbsorbFp2Keyed_res Lq hL20 key t3 labPbScalar _ _ H v (base + P.draws s + 1 + 1),
        PProg.res_andThen H v _ _ (2 * slotN P s) (base + P.draws s + 1 + 1 + 1) (scProveFixedProg_ptLen Lq hL20 key (slotN P s) _ _ _),
        PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ labPbTerm _ _)] at hr
    cases hr
  | ok df =>
    rw [hdef] at hr
    cases hc : cVal.isZero with
    | true =>
      rw [hc] at hr; simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hr
      rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key t3 labPbScalar _ _),
          trAbsorbFp2Keyed_res Lq hL20 key t3 labPbScalar _ _ H v (base + P.draws s + 1 + 1),
          PProg.res_andThen H v _ _ (2 * slotN P s) (base + P.draws s + 1 + 1 + 1) (scProveFixedProg_ptLen Lq hL20 key (slotN P s) _ _ _),
          PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ labPbTerm _ _)] at hr
      cases hr
    | false =>
      rw [hc] at hr; simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
      rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key t3 labPbScalar _ _),
          trAbsorbFp2Keyed_res Lq hL20 key t3 labPbScalar _ _ H v (base + P.draws s + 1 + 1), ← ht4] at hr
      rw [PProg.res_andThen H v _ _ (2 * slotN P s) (base + P.draws s + 1 + 1 + 1) (scProveFixedProg_ptLen Lq hL20 key (slotN P s) _ _ _)] at hr
      cases hscr : (scProveFixedProg Lq hL20 key (slotN P s) true (D.strat s hist acc df cVal) t4).res H v (base + P.draws s + 1 + 1 + 1) with
      | mk rds p =>
        obtain ⟨rhoFull, scTr⟩ := p
        rw [hscr] at hr; dsimp only at hr
        cases hes : (rhoFull.drop (Exec.Block.slotShape P s).1).any (fun x => x.isZero || decide (x = Fp2.one)) with
        | true =>
          rw [hes] at hr; simp only [↓reduceIte] at hr
          rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr labPbTerm _ _)] at hr
          cases hr
        | false =>
          rw [hes] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          cases hdc : Exec.Block.slotDefChecks P s acc df with
          | error _ =>
            rw [hdc] at hr; dsimp only at hr
            rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr labPbTerm _ _)] at hr
            cases hr
          | ok _ =>
            rw [hdc] at hr; dsimp only at hr
            cases hhs : Exec.Block.hostedSum acc.scalars (D.scalar s hist acc df cVal) df.hosted with
            | error _ =>
              rw [hhs] at hr; dsimp only at hr
              rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr labPbTerm _ _)] at hr
              cases hr
            | ok cl =>
              rw [hhs] at hr; dsimp only at hr
              cases htv : Exec.Block.tabVals (Exec.Block.oneMinusProd (rhoFull.drop (Exec.Block.slotShape P s).1))
                  (rhoFull.take (Exec.Block.slotShape P s).1) (D.terms s hist acc df cVal rhoFull) df.tabs 0 with
              | error _ =>
                rw [htv] at hr; dsimp only at hr
                rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr labPbTerm _ _)] at hr
                cases hr
              | ok vals =>
                rw [htv] at hr; dsimp only at hr
                rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr labPbTerm _ _),
                    trAbsorbFp2Keyed_res Lq hL20 key scTr labPbTerm _ _ H v (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s)] at hr
                dsimp only [PProg.res] at hr
                obtain ⟨hopt, ht'⟩ := Prod.mk.inj hr
                have ⟨hsp, hra⟩ := Prod.mk.inj (Option.some.inj hopt)
                have ⟨hrec, hacc⟩ := Prod.mk.inj hra
                exact ⟨df, rds, rhoFull, scTr, cl, vals, rfl, rfl, hscr, hes, hdc, hhs, htv,
                  hsp.symm, hrec.symm, hacc.symm, ht'.symm⟩

/-- `slotProveFixedProg` `ptAt` + output `(rec_, acc', t')` determinism when both return `some` with equal `SlotProof`! -/
theorem slotProveFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D₁ D₂ : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {sp₁ sp₂ : SlotProof} {rec₁ rec₂ : SlotRec} {acc₁' acc₂' : Acc} {t₁' t₂' : Tr}
    (hr₁ : (slotProveFixedProg Lq hL20 key P D₁ s true hist acc t₁).res H v base = (some (sp₁, rec₁, acc₁'), t₁'))
    (hr₂ : (slotProveFixedProg Lq hL20 key P D₂ s true hist acc t₂).res H v base = (some (sp₂, rec₂, acc₂'), t₂'))
    (hsp : sp₁ = sp₂) :
    rec₁ = rec₂ ∧ acc₁' = acc₂' ∧ t₁' = t₂' ∧
    ∀ j, (slotProveFixedProg Lq hL20 key P D₁ s true hist acc t₁).ptAt H v base j =
      (slotProveFixedProg Lq hL20 key P D₂ s true hist acc t₂).ptAt H v base j := by
  subst hsp
  let drVec := (List.range (P.draws s)).map (fun k => challengeFp2Of (v (base + k)))
  let tDr₁ : Tr := if P.draws s = 0 then t₁ else ⟨v (base + P.draws s - 1), t₁.counter + UInt64.ofNat (P.draws s), key⟩
  let tDr₂ : Tr := if P.draws s = 0 then t₂ else ⟨v (base + P.draws s - 1), t₂.counter + UInt64.ofNat (P.draws s), key⟩
  have hDr₁ : (trChallengeFp2VecKeyed Lq (by omega) key (P.draws s) t₁).res H v base = (drVec, tDr₁) :=
    trChallengeFp2VecKeyed_res Lq (by omega) key H v (P.draws s) t₁ base
  have hDr₂ : (trChallengeFp2VecKeyed Lq (by omega) key (P.draws s) t₂).res H v base = (drVec, tDr₂) :=
    trChallengeFp2VecKeyed_res Lq (by omega) key H v (P.draws s) t₂ base
  have htDrSt : tDr₁.state = tDr₂.state := by dsimp only [tDr₁, tDr₂]; split_ifs <;> simp [hst]
  have htDrCtr : tDr₁.counter = tDr₂.counter := by dsimp only [tDr₁, tDr₂]; split_ifs <;> simp [hctr]
  let b1 := base + P.draws s
  let b2 := b1 + 1
  let b3 := b2 + 1
  let b4 := b3 + 1
  let b5 := b4 + 2 * slotN P s
  let t2₁ : Tr := ⟨v b1, tDr₁.counter, key⟩
  let t2₂ : Tr := ⟨v b1, tDr₂.counter, key⟩
  let cVal : Fp2 := challengeFp2Of (v b2)
  let t3₁ : Tr := ⟨v b2, t2₁.counter + 1, key⟩
  let t3₂ : Tr := ⟨v b2, t2₂.counter + 1, key⟩
  let t4₁ : Tr := ⟨v b3, t3₁.counter, key⟩
  let t4₂ : Tr := ⟨v b3, t3₂.counter, key⟩
  obtain ⟨df₁, rds₁, rho₁, scTr₁, cl₁, vals₁, hdef₁, hc, hscr₁, hes₁, hdc₁, hhs₁, htv₁, hsp₁, hrec₁, hacc₁, ht'₁⟩ :=
    slotProveFixedProg_res_some_det Lq hL20 key P D₁ s hist acc H v base t₁ tDr₁ t2₁ t3₁ t4₁ drVec cVal hDr₁ rfl rfl rfl rfl hr₁
  obtain ⟨df₂, rds₂, rho₂, scTr₂, cl₂, vals₂, hdef₂, _, hscr₂, hes₂, hdc₂, hhs₂, htv₂, hsp₂, hrec₂, hacc₂, ht'₂⟩ :=
    slotProveFixedProg_res_some_det Lq hL20 key P D₂ s hist acc H v base t₂ tDr₂ t2₂ t3₂ t4₂ drVec cVal hDr₂ rfl rfl rfl rfl hr₂
  have hdfEq : df₁ = df₂ := Except.ok.inj (hdef₁.symm.trans hdef₂)
  subst hdfEq
  have hscSh₁ := scProveFixedProg_res_shape Lq hL20 key H v (slotN P s) true (D₁.strat s hist acc df₁ cVal) t4₁ b4
  have hscSh₂ := scProveFixedProg_res_shape Lq hL20 key H v (slotN P s) true (D₂.strat s hist acc df₁ cVal) t4₂ b4
  rw [hscr₁] at hscSh₁; rw [hscr₂] at hscSh₂
  dsimp only at hscSh₁ hscSh₂
  have hrhoEq : rho₁ = rho₂ := hscSh₁.2.1.trans hscSh₂.2.1.symm
  subst hrhoEq
  have hscCtrEq : scTr₁.counter = scTr₂.counter := by
    rw [hscSh₁.2.2.1, hscSh₂.2.2.1]
    cases hn : slotN P s <;> simp only [Nat.succ_ne_zero, ↓reduceIte, t4₁, t4₂, t3₁, t3₂, t2₁, t2₂, htDrCtr]
  have hscStEq : scTr₁.state = scTr₂.state := by
    rw [hscSh₁.2.2.1, hscSh₂.2.2.1]
    cases hn : slotN P s <;> simp only [Nat.succ_ne_zero, ↓reduceIte, t4₁, t4₂]
  have hspEq : (⟨D₁.scalar s hist acc df₁ cVal, rds₁, D₁.terms s hist acc df₁ cVal rho₁⟩ : SlotProof) =
      ⟨D₂.scalar s hist acc df₁ cVal, rds₂, D₂.terms s hist acc df₁ cVal rho₁⟩ := hsp₁.symm.trans hsp₂
  have hscEq : D₁.scalar s hist acc df₁ cVal = D₂.scalar s hist acc df₁ cVal := congrArg SlotProof.scalar hspEq
  have hrdEq : rds₁ = rds₂ := congrArg SlotProof.rounds hspEq
  have htmEq : D₁.terms s hist acc df₁ cVal rho₁ = D₂.terms s hist acc df₁ cVal rho₁ := congrArg SlotProof.terms hspEq
  have hhs₁' := hhs₁
  rw [hscEq] at hhs₁'
  have hclEq : cl₁ = cl₂ := Except.ok.inj (hhs₁'.symm.trans hhs₂)
  have htv₁' := htv₁
  rw [htmEq] at htv₁'
  have hvalsEq : vals₁ = vals₂ := Except.ok.inj (htv₁'.symm.trans htv₂)
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · rw [hrec₁, hrec₂, hscEq, hclEq, htmEq, hrdEq]
  · rw [hacc₁, hacc₂, hscEq, hclEq, htmEq, hrdEq, hvalsEq]
  · rw [ht'₁, ht'₂, hscCtrEq]
  · unfold slotProveFixedProg
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (P.draws s) t₁)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (P.draws s) t₂) hDr₁.symm hDr₂.symm
      (fun _ => trChallengeFp2VecKeyed_ptAt_det Lq (by omega) key H v (P.draws s) hst hctr base j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trAbsorbKeyed_ptLen Lq hL20 key tDr₁ labPbSlot _ _)
      (trAbsorbKeyed_ptLen Lq hL20 key tDr₂ labPbSlot _ _)
      (trAbsorbKeyed_res Lq hL20 key tDr₁ labPbSlot _ _ H v b1).symm
      (trAbsorbKeyed_res Lq hL20 key tDr₂ labPbSlot _ _ H v b1).symm
      (fun _ => trAbsorbKeyed_ptAt_det Lq hL20 key htDrSt labPbSlot _ rfl H v b1 j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2Keyed_ptLen Lq (by omega) key t2₁)
      (trChallengeFp2Keyed_ptLen Lq (by omega) key t2₂)
      (trChallengeFp2Keyed_res Lq (by omega) key t2₁ H v b2).symm
      (trChallengeFp2Keyed_res Lq (by omega) key t2₂ H v b2).symm
      (fun _ => by rw [htDrCtr]) (fun _ => ?_)
    dsimp only
    rw [hdef₁, hc]
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    refine ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key t3₁ labPbScalar _ _)
      (trAbsorbFp2Keyed_ptLen Lq hL20 key t3₂ labPbScalar _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key t3₁ labPbScalar _ _ H v b3).symm
      (trAbsorbFp2Keyed_res Lq hL20 key t3₂ labPbScalar _ _ H v b3).symm
      (fun _ => trAbsorbFp2Keyed_ptAt_det Lq hL20 key (t₁ := t3₁) (t₂ := t3₂) rfl labPbScalar _ (by rw [hscEq]) H v b3 j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (scProveFixedProg_ptLen Lq hL20 key (slotN P s) true _ t4₁)
      (scProveFixedProg_ptLen Lq hL20 key (slotN P s) true _ t4₂)
      hscr₁.symm hscr₂.symm
      (fun _ => scProveFixedProg_ptAt_det Lq hL20 key H v (slotN P s) _ _ (t₁ := t4₁) (t₂ := t4₂) b4 rfl
        (by dsimp [t4₁, t4₂, t3₁, t3₂, t2₁, t2₂]; rw [htDrCtr])
        (by rw [hscr₁, hscr₂]; exact hrdEq) j)
      (fun _ => ?_)
    dsimp only
    rw [hes₁, hdc₁, hhs₁, hhs₂, htv₁, htv₂]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr₁ labPbTerm _ _)
      (trAbsorbFp2Keyed_ptLen Lq hL20 key scTr₂ labPbTerm _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key scTr₁ labPbTerm _ _ H v b5).symm
      (trAbsorbFp2Keyed_res Lq hL20 key scTr₂ labPbTerm _ _ H v b5).symm
      (fun _ => trAbsorbFp2Keyed_ptAt_det Lq hL20 key hscStEq labPbTerm _ htmEq H v b5 j)
      (fun _ => rfl)

/-- Observable cursor state determined purely by emitted `SlotProof`s and `v` (independent of private pair values). -/
structure CursorDetEq (c₁ c₂ : SlotCursor) : Prop where
  recs : c₁.recs = c₂.recs
  acc : c₁.acc = c₂.acc
  emitted : c₁.emitted = c₂.emitted
  tr : c₁.tr = c₂.tr
  census : c₁.census = c₂.census
  pairNext : c₁.pairs.next = c₂.pairs.next

theorem ownedSlotStepProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D₁ D₂ : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) {cur₁ cur₂ : SlotCursor} (hcur : CursorDetEq cur₁ cur₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {sp₁ sp₂ : SlotProof} {cur₁' cur₂' : SlotCursor} {tr₁' tr₂' : Tr}
    (hr₁ : (ownedSlotStepProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha s true cur₁).res H v base = (some (sp₁, cur₁'), tr₁'))
    (hr₂ : (ownedSlotStepProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha s true cur₂).res H v base = (some (sp₂, cur₂'), tr₂'))
    (hsp : sp₁ = sp₂) :
    CursorDetEq cur₁' cur₂' ∧ tr₁' = tr₂' ∧
    ∀ j, (ownedSlotStepProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha s true cur₁).ptAt H v base j =
      (ownedSlotStepProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha s true cur₂).ptAt H v base j := by
  subst hsp
  unfold ownedSlotStepProg at hr₁ hr₂ ⊢
  dsimp only at hr₁ hr₂ ⊢
  let Ps := atLog P (elog s)
  let pi₁ := match sel s with | none => none | some ln => Option.map (fun pn : _ × _ => (ln, pn.1, sourcePlane prep₁ cur₁.pairs.next)) (cur₁.pairs.take stage ln)
  let pi₂ := match sel s with | none => none | some ln => Option.map (fun pn : _ × _ => (ln, pn.1, sourcePlane prep₂ cur₂.pairs.next)) (cur₂.pairs.take stage ln)
  let act₁ := true && match sel s with | none => true | some _ => pi₁.isSome
  let act₂ := true && match sel s with | none => true | some _ => pi₂.isSome
  let sd₁ := match pi₁ with | none => D₁ s Fp2.zero | some (ln, pr, pl) => ownSlotData Ps (D₁ s) ln pl pr
  let sd₂ := match pi₂ with | none => D₂ s Fp2.zero | some (ln, pr, pl) => ownSlotData Ps (D₂ s) ln pl pr
  change ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₁ s act₁ (histOf beta gamma alpha cur₁.recs) cur₁.acc cur₁.tr).andThen
    fun r => PProg.ret (if act₁ = true then ownedSlotPost Ps (sel s) stage prep₁ s cur₁ beta gamma alpha r else none, r.2)).res H v base = _ at hr₁
  change ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₂ s act₂ (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).andThen
    fun r => PProg.ret (if act₂ = true then ownedSlotPost Ps (sel s) stage prep₂ s cur₂ beta gamma alpha r else none, r.2)).res H v base = _ at hr₂
  change _ ∧ _ ∧ ∀ j, ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₁ s act₁ (histOf beta gamma alpha cur₁.recs) cur₁.acc cur₁.tr).andThen
    fun r => PProg.ret (if act₁ = true then ownedSlotPost Ps (sel s) stage prep₁ s cur₁ beta gamma alpha r else none, r.2)).ptAt H v base j =
    ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₂ s act₂ (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).andThen
    fun r => PProg.ret (if act₂ = true then ownedSlotPost Ps (sel s) stage prep₂ s cur₂ beta gamma alpha r else none, r.2)).ptAt H v base j
  rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base (slotProveFixedProg_ptLen Lq hL20 JTrTag.stage.key Ps sd₁ s act₁ _ cur₁.acc cur₁.tr)] at hr₁
  rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base (slotProveFixedProg_ptLen Lq hL20 JTrTag.stage.key Ps sd₂ s act₂ _ cur₂.acc cur₂.tr)] at hr₂
  dsimp only [PProg.res] at hr₁ hr₂
  obtain ⟨hp₁, ht₁'⟩ := Prod.mk.inj hr₁
  obtain ⟨hp₂, ht₂'⟩ := Prod.mk.inj hr₂
  have ha₁ : act₁ = true := by cases h : act₁ <;> simp [h] at hp₁ ⊢
  have ha₂ : act₂ = true := by cases h : act₂ <;> simp [h] at hp₂ ⊢
  rw [ha₁] at hp₁ ht₁' ⊢; rw [ha₂] at hp₂ ht₂' ⊢
  simp only [↓reduceIte] at hp₁ hp₂
  unfold ownedSlotPost at hp₁ hp₂
  cases hsr₁ : ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₁ s true (histOf beta gamma alpha cur₁.recs) cur₁.acc cur₁.tr).res H v base).1 with
  | none => rw [hsr₁] at hp₁; cases hp₁
  | some p1 =>
    cases hsr₂ : ((slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₂ s true (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).res H v base).1 with
    | none => rw [hsr₂] at hp₂; cases hp₂
    | some p2 =>
      obtain ⟨sp1, rec1, acc1⟩ := p1
      obtain ⟨sp2, rec2, acc2⟩ := p2
      rw [hsr₁] at hp₁; rw [hsr₂] at hp₂; dsimp only at hp₁ hp₂
      have hsp12 : sp1 = sp2 := by
        have hx : ∀ (cur : SlotCursor) (prep : PreparedPairSource) (sp0 : SlotProof) (rec0 : SlotRec) (acc0 : Acc) (tr0 : Tr)
            (spOut : SlotProof) (curOut : SlotCursor),
            (match jStRouteX Ps (sel s) s (histOf beta gamma alpha cur.recs) rec0.draws with
             | .error _ => none
             | .ok _ => match jStTail Ps (sel s) s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp0, rec0, acc0, tr0)) with
               | .error _ => none
               | .ok r => match sel s with
                 | none => some (appendSlot cur r cur.pairs cur.census)
                 | some lane => match cur.pairs.take stage lane with
                   | none => none
                   | some (pair, next) => match checkSelected Ps (sourcePlane prep cur.pairs.next) pair lane s (histOf beta gamma alpha cur.recs) r with
                     | .error _ => none
                     | .ok _ => match pushAll cur.census stage r.2.2.2.1 with
                       | none => none
                       | some c' => some (appendSlot cur r next c')) = some (spOut, curOut) →
            spOut = sp0 := by
          intro cur prep sp0 rec0 acc0 tr0 spOut curOut hm
          cases hr0 : jStRouteX Ps (sel s) s (histOf beta gamma alpha cur.recs) rec0.draws with
          | error _ => rw [hr0] at hm; cases hm
          | ok _ =>
            rw [hr0] at hm; dsimp only at hm
            cases htl : jStTail Ps (sel s) s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp0, rec0, acc0, tr0)) with
            | error _ => rw [htl] at hm; cases hm
            | ok r =>
              have hr1Eq : r.1 = sp0 := by
                unfold jStTail at htl; dsimp only at htl
                split at htl
                · cases htl
                · split at htl
                  · cases htl
                  · exact (congrArg Prod.fst (Except.ok.inj htl)).symm
              rw [htl] at hm; dsimp only at hm
              cases hsel : sel s with
              | none =>
                rw [hsel] at hm; dsimp only at hm
                have := Prod.mk.inj (Option.some.inj hm)
                exact (this.1.symm.trans hr1Eq)
              | some lane =>
                rw [hsel] at hm; dsimp only at hm
                cases htk : cur.pairs.take stage lane with
                | none => rw [htk] at hm; cases hm
                | some pn =>
                  rw [htk] at hm; dsimp only at hm
                  cases hcs : checkSelected Ps (sourcePlane prep cur.pairs.next) pn.1 lane s (histOf beta gamma alpha cur.recs) r with
                  | error _ => rw [hcs] at hm; cases hm
                  | ok _ =>
                    rw [hcs] at hm; dsimp only at hm
                    cases hpa : pushAll cur.census stage r.2.2.2.1 with
                    | none => rw [hpa] at hm; cases hm
                    | some c' =>
                      rw [hpa] at hm; dsimp only at hm
                      have := Prod.mk.inj (Option.some.inj hm)
                      exact (this.1.symm.trans hr1Eq)
        exact (hx cur₁ prep₁ sp1 rec1 acc1 tr₁' sp₁ cur₁' (ht₁' ▸ hp₁)).symm.trans
          (hx cur₂ prep₂ sp2 rec2 acc2 tr₂' sp₁ cur₂' (ht₂' ▸ hp₂))
      have hres₁ : (slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₁ s true (histOf beta gamma alpha cur₁.recs) cur₁.acc cur₁.tr).res H v base =
          (some (sp1, rec1, acc1), tr₁') := Prod.ext hsr₁ ht₁'
      have hres₂ : (slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₂ s true (histOf beta gamma alpha cur₁.recs) cur₁.acc cur₂.tr).res H v base =
          (some (sp2, rec2, acc2), tr₂') := by
        rw [hcur.recs, hcur.acc]; exact Prod.ext hsr₂ ht₂'
      obtain ⟨hrecEq, haccEq, htrEq, hptEq⟩ :=
        slotProveFixedProg_ptAt_det Lq hL20 JTrTag.stage.key Ps sd₁ sd₂ s
          (histOf beta gamma alpha cur₁.recs) cur₁.acc (congrArg Tr.state hcur.tr) (congrArg Tr.counter hcur.tr)
          H v base hres₁ hres₂ hsp12
      refine ⟨?_, htrEq, fun j => ?_⟩
      · rw [ht₁'] at hp₁; rw [ht₂'] at hp₂
        rw [← hcur.recs, ← hcur.acc, ← hrecEq, ← haccEq, ← htrEq, ← hsp12] at hp₂
        cases hrt : jStRouteX Ps (sel s) s (histOf beta gamma alpha cur₁.recs) rec1.draws with
        | error _ => rw [hrt] at hp₁; cases hp₁
        | ok _ =>
          rw [hrt] at hp₁ hp₂; dsimp only at hp₁ hp₂
          cases htl : jStTail Ps (sel s) s (histOf beta gamma alpha cur₁.recs) cur₁.acc (.ok (sp1, rec1, acc1, tr₁')) with
          | error _ => rw [htl] at hp₁; cases hp₁
          | ok r =>
            rw [htl] at hp₁ hp₂; dsimp only at hp₁ hp₂
            cases hsel : sel s with
            | none =>
              rw [hsel] at hp₁ hp₂; dsimp only [appendSlot] at hp₁ hp₂
              obtain ⟨_, hc1⟩ := Prod.mk.inj (Option.some.inj hp₁)
              obtain ⟨_, hc2⟩ := Prod.mk.inj (Option.some.inj hp₂)
              subst hc1 hc2
              exact ⟨by rw [hcur.recs], rfl, by rw [hcur.emitted], rfl, hcur.census, hcur.pairNext⟩
            | some lane =>
              rw [hsel] at hp₁ hp₂; dsimp only at hp₁ hp₂
              cases htk₁ : cur₁.pairs.take stage lane with
              | none => rw [htk₁] at hp₁; cases hp₁
              | some pn₁ =>
                rw [htk₁] at hp₁; dsimp only at hp₁
                cases htk₂ : cur₂.pairs.take stage lane with
                | none => rw [htk₂] at hp₂; cases hp₂
                | some pn₂ =>
                  rw [htk₂] at hp₂; dsimp only at hp₂
                  cases hcs₁ : checkSelected Ps (sourcePlane prep₁ cur₁.pairs.next) pn₁.1 lane s (histOf beta gamma alpha cur₁.recs) r with
                  | error _ => rw [hcs₁] at hp₁; cases hp₁
                  | ok _ =>
                    rw [hcs₁] at hp₁; dsimp only at hp₁
                    cases hcs₂ : checkSelected Ps (sourcePlane prep₂ cur₂.pairs.next) pn₂.1 lane s (histOf beta gamma alpha cur₁.recs) r with
                    | error _ => rw [hcs₂] at hp₂; cases hp₂
                    | ok _ =>
                      rw [hcs₂] at hp₂; dsimp only at hp₂
                      rw [← hcur.census] at hp₂
                      cases hpa : pushAll cur₁.census stage r.2.2.2.1 with
                      | none => rw [hpa] at hp₁; cases hp₁
                      | some c' =>
                        rw [hpa] at hp₁ hp₂; dsimp only [appendSlot] at hp₁ hp₂
                        obtain ⟨_, hc1⟩ := Prod.mk.inj (Option.some.inj hp₁)
                        obtain ⟨_, hc2⟩ := Prod.mk.inj (Option.some.inj hp₂)
                        subst hc1 hc2
                        have hnextEq : pn₁.2.next = pn₂.2.next := by
                          unfold LivePairs.take at htk₁ htk₂
                          rw [← hcur.pairNext] at htk₂
                          cases hpt : J.pairTake cur₁.pairs.next stage lane with
                          | none => simp [hpt] at htk₁
                          | some nxt =>
                            cases hu₁ : cur₁.pairs.unread with
                            | nil => simp [hpt, hu₁] at htk₁
                            | cons _ _ =>
                              cases hu₂ : cur₂.pairs.unread with
                              | nil => simp [hpt, hu₂] at htk₂
                              | cons _ _ =>
                                simp only [hpt, hu₁, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at htk₁
                                simp only [hpt, hu₂, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at htk₂
                                rw [← htk₁, ← htk₂]
                        exact ⟨by rw [hcur.recs], rfl, by rw [hcur.emitted], rfl, rfl, hnextEq⟩
      · have hres₂' : (slotProveFixedProg Lq hL20 JTrTag.stage.key Ps sd₂ s true (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).res H v base =
            (some (sp2, rec2, acc2), tr₂') := Prod.ext hsr₂ ht₂'
        refine ptAt_andThen_congr H v rfl
          (slotProveFixedProg_ptLen Lq hL20 JTrTag.stage.key Ps sd₁ s true _ cur₁.acc cur₁.tr)
          (slotProveFixedProg_ptLen Lq hL20 JTrTag.stage.key Ps sd₂ s true _ cur₂.acc cur₂.tr)
          hres₁.symm hres₂'.symm
          (fun _ => ?_) (fun _ => ptAt_ret_congr H v _ _ _ _)
        rw [← hcur.recs, ← hcur.acc]
        exact hptEq j

/-- `ownedSlotsFixedProg` `ptAt` + final `CursorDetEq` determinism across `m` consecutive slots! -/
theorem ownedSlotsFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D₁ D₂ : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (m s base : ℕ) {cur₁ cur₂ : SlotCursor}, CursorDetEq cur₁ cur₂ →
      ∀ {sps₁ sps₂ : List SlotProof} {cur₁' cur₂' : SlotCursor} {tr₁' tr₂' : Tr},
        (ownedSlotsFixedProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m true s cur₁).res H v base = (some (sps₁, cur₁'), tr₁') →
        (ownedSlotsFixedProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m true s cur₂).res H v base = (some (sps₂, cur₂'), tr₂') →
        sps₁ = sps₂ →
        CursorDetEq cur₁' cur₂' ∧ tr₁' = tr₂' ∧
        ∀ j, (ownedSlotsFixedProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m true s cur₁).ptAt H v base j =
          (ownedSlotsFixedProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m true s cur₂).ptAt H v base j
  | 0, _, _, cur₁, cur₂, hcur, _, _, _, _, _, _, hr₁, hr₂, _ => by
    unfold ownedSlotsFixedProg at hr₁ hr₂ ⊢
    simp only [↓reduceIte, PProg.res, Prod.mk.injEq, Option.some.injEq] at hr₁ hr₂
    rcases hr₁ with ⟨⟨_, rfl⟩, rfl⟩
    rcases hr₂ with ⟨⟨_, rfl⟩, rfl⟩
    exact ⟨hcur, hcur.tr, fun _ => rfl⟩
  | m + 1, s, base, cur₁, cur₂, hcur, sps₁, sps₂, cur₁', cur₂', tr₁', tr₂', hr₁, hr₂, hsps => by
    subst hsps
    have hpt1 := ownedSlotStepProg_ptLen Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha s true cur₁
    have hpt2 := ownedSlotStepProg_ptLen Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha s true cur₂
    unfold ownedSlotsFixedProg at hr₁ hr₂
    rw [PProg.res_andThen H v _ _ (slotFixedLen (atLog P (elog s)) s) base hpt1] at hr₁
    rw [PProg.res_andThen H v _ _ (slotFixedLen (atLog P (elog s)) s) base hpt2] at hr₂
    cases hs1 : (ownedSlotStepProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha s true cur₁).res H v base with
    | mk o1 t1 =>
      cases hs2 : (ownedSlotStepProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha s true cur₂).res H v base with
      | mk o2 t2 =>
        rw [hs1] at hr₁; rw [hs2] at hr₂; dsimp only at hr₁ hr₂
        cases o1 with
        | none =>
          dsimp only at hr₁
          rw [PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) m) _
            (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m false (s + 1) _)] at hr₁
          cases hr₁
        | some p1 =>
          cases o2 with
          | none =>
            dsimp only at hr₂
            rw [PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) m) _
              (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m false (s + 1) _)] at hr₂
            cases hr₂
          | some p2 =>
            obtain ⟨sp1, mid1⟩ := p1
            obtain ⟨sp2, mid2⟩ := p2
            dsimp only at hr₁ hr₂
            rw [PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) m) _
              (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m true (s + 1) mid1)] at hr₁
            rw [PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) m) _
              (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m true (s + 1) mid2)] at hr₂
            cases htl1 : (ownedSlotsFixedProg Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m true (s + 1) mid1).res H v (base + slotFixedLen (atLog P (elog s)) s) with
            | mk ro1 rt1 =>
              cases htl2 : (ownedSlotsFixedProg Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m true (s + 1) mid2).res H v (base + slotFixedLen (atLog P (elog s)) s) with
              | mk ro2 rt2 =>
                rw [htl1] at hr₁; rw [htl2] at hr₂; dsimp only [PProg.res] at hr₁ hr₂
                cases ro1 with
                | none => cases hr₁
                | some q1 =>
                  cases ro2 with
                  | none => cases hr₂
                  | some q2 =>
                    obtain ⟨tl1, f1⟩ := q1
                    obtain ⟨tl2, f2⟩ := q2
                    dsimp only at hr₁ hr₂
                    obtain ⟨h1, rfl⟩ := Prod.mk.inj hr₁
                    obtain ⟨h2, rfl⟩ := Prod.mk.inj hr₂
                    obtain ⟨hs1Eq, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
                    obtain ⟨hs2Eq, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
                    obtain ⟨hspEq, htlEq⟩ := List.cons.inj (hs1Eq.trans hs2Eq.symm)
                    obtain ⟨hmid, _, hstepPt⟩ :=
                      ownedSlotStepProg_ptAt_det Lq hL20 P elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha s hcur H v base hs1 hs2 hspEq
                    obtain ⟨hfin, htrFin, htlPt⟩ :=
                      ownedSlotsFixedProg_ptAt_det Lq hL20 P elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha H v
                        m (s + 1) (base + slotFixedLen (atLog P (elog s)) s) hmid htl1 htl2 htlEq
                    refine ⟨hfin, htrFin, fun j => ?_⟩
                    unfold ownedSlotsFixedProg
                    refine ptAt_andThen_congr H v rfl hpt1 hpt2 hs1.symm hs2.symm
                      (fun _ => hstepPt j) (fun _ => ?_)
                    dsimp only
                    exact ptAt_andThen_congr H v rfl
                      (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₁ prep₁ stage beta gamma alpha m true (s + 1) mid1)
                      (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D₂ prep₂ stage beta gamma alpha m true (s + 1) mid2) htl1.symm htl2.symm
                      (fun _ => htlPt j) (fun _ => rfl)

/-- `zkBMaskFixedProg` `ptAt` + opened column provenance when `active = true`. -/
theorem zkBMaskFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (M₁ M₂ : MTable) (S : ℕ) (tree₁ tree₂ : MerkleLevels 12)
    (fs₁ fs₂ : List Exec.Block.MaskFunctional)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {mo₁ mo₂ : Exec.Block.MaskOpening} {t₁' t₂' : Tr}
    (hr₁ : (zkBMaskFixedProg Lq hL20 key U hbij true M₁ S tree₁ fs₁ t₁).res H v base = (mo₁, t₁'))
    (hr₂ : (zkBMaskFixedProg Lq hL20 key U hbij true M₂ S tree₂ fs₂ t₂).res H v base = (mo₂, t₂'))
    (hq : mo₁.q = mo₂.q) (hp : mo₁.prox = mo₂.prox) :
    t₁' = t₂' ∧
    mo₁.columns.map Column.j = idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (base + 1 + 1 + (2 * S + 2) + 1 + i)) ∧
    mo₂.columns.map Column.j = idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (base + 1 + 1 + (2 * S + 2) + 1 + i)) ∧
    (∀ c ∈ mo₁.columns, c.col = mCol S (cosetPt (rootFp 12)) M₁ c.j ∧ c.salt = M₁.salts c.j) ∧
    (∀ c ∈ mo₂.columns, c.col = mCol S (cosetPt (rootFp 12)) M₂ c.j ∧ c.salt = M₂.salts c.j) ∧
    ∀ j, (zkBMaskFixedProg Lq hL20 key U hbij true M₁ S tree₁ fs₁ t₁).ptAt H v base j =
      (zkBMaskFixedProg Lq hL20 key U hbij true M₂ S tree₂ fs₂ t₂).ptAt H v base j := by
  have hev : ∀ (M : MTable) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr),
      (zkBMaskFixedProg Lq hL20 key U hbij true M S tree fs t).res H v base =
        let th := challengeFp2Of (v base)
        let qw := polyWords U hbij (qPoly U (algebraMap GF K (rootFp 9).toGF) M S (fs.map toMF) (th.toK U))
        let rs := (List.range (2 * S + 2)).map fun k => challengeFp2Of (v (base + 1 + 1 + k))
        let pw := polyWords U hbij (pPoly U M S rs)
        let sq := (List.range ((mQ + 3) / 4)).map fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)
        let cols := (idxOf mDom mQ sq).map fun j => ofOCol (j, mCol S (cosetPt (rootFp 12)) M j, M.salts j, tree.pathD j)
        (⟨qw, pw, cols⟩, ⟨v (base + 1 + 1 + (2 * S + 2) + 1 + (mQ + 3) / 4 - 1),
          t.counter + 1 + UInt64.ofNat (2 * S + 2) + UInt64.ofNat ((mQ + 3) / 4), key⟩) := fun M tree fs t => by
    unfold zkBMaskFixedProg
    rw [PProg.res_andThen H v _ _ 1 base (trChallengeFp2Keyed_ptLen Lq (by omega) key t),
        trChallengeFp2Keyed_res Lq (by omega) key t H v base]
    simp only [↓reduceIte]
    rw [PProg.res_andThen H v _ _ 1 (base + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskQLabel _ _),
        trAbsorbFp2Keyed_res Lq hL20 key _ maskQLabel _ _ H v (base + 1)]
    rw [PProg.res_andThen H v _ _ (2 * S + 2) (base + 1 + 1) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) _),
        trChallengeFp2VecKeyed_res Lq (by omega) key H v (2 * S + 2) _ (base + 1 + 1)]
    have h2S : 2 * S + 2 ≠ 0 := by omega
    have hmQ' : (mQ + 3) / 4 ≠ 0 := by decide
    simp only [h2S, ↓reduceIte]
    rw [PProg.res_andThen H v _ _ 1 (base + 1 + 1 + (2 * S + 2)) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskProxLabel _ _),
        trAbsorbFp2Keyed_res Lq hL20 key _ maskProxLabel _ _ H v (base + 1 + 1 + (2 * S + 2))]
    rw [PProg.res_andThen H v _ _ ((mQ + 3) / 4) (base + 1 + 1 + (2 * S + 2) + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) _),
        trSqueezeVecKeyed_res Lq (by omega) key H v ((mQ + 3) / 4) _ (base + 1 + 1 + (2 * S + 2) + 1)]
    simp only [hmQ', ↓reduceIte, PProg.res]
  rw [hev M₁ tree₁ fs₁ t₁] at hr₁; rw [hev M₂ tree₂ fs₂ t₂] at hr₂
  obtain ⟨hmo₁, ht'₁⟩ := Prod.mk.inj hr₁
  obtain ⟨hmo₂, ht'₂⟩ := Prod.mk.inj hr₂
  have hqw : polyWords U hbij (qPoly U (algebraMap GF K (rootFp 9).toGF) M₁ S (fs₁.map toMF) ((challengeFp2Of (v base)).toK U)) =
      polyWords U hbij (qPoly U (algebraMap GF K (rootFp 9).toGF) M₂ S (fs₂.map toMF) ((challengeFp2Of (v base)).toK U)) := by
    have h1 := congrArg Block.MaskOpening.q hmo₁
    have h2 := congrArg Block.MaskOpening.q hmo₂
    exact h1.trans (hq.trans h2.symm)
  have hpw : polyWords U hbij (pPoly U M₁ S ((List.range (2 * S + 2)).map fun k => challengeFp2Of (v (base + 1 + 1 + k)))) =
      polyWords U hbij (pPoly U M₂ S ((List.range (2 * S + 2)).map fun k => challengeFp2Of (v (base + 1 + 1 + k)))) := by
    have h1 := congrArg Block.MaskOpening.prox hmo₁
    have h2 := congrArg Block.MaskOpening.prox hmo₂
    exact h1.trans (hp.trans h2.symm)
  refine ⟨by rw [← ht'₁, ← ht'₂, hctr], ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [← hmo₁]; simp [List.map_map, Function.comp_def, ofOCol]
  · rw [← hmo₂]; simp [List.map_map, Function.comp_def, ofOCol]
  · intro c hc; rw [← hmo₁] at hc; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, rfl⟩
  · intro c hc; rw [← hmo₂] at hc; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, rfl⟩
  · unfold zkBMaskFixedProg
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2Keyed_ptLen Lq (by omega) key t₁) (trChallengeFp2Keyed_ptLen Lq (by omega) key t₂)
      (trChallengeFp2Keyed_res Lq (by omega) key t₁ H v base).symm
      (trChallengeFp2Keyed_res Lq (by omega) key t₂ H v base).symm
      (fun _ => trChallengeFp2Keyed_ptAt_det Lq (by omega) key hst hctr H v base j) (fun _ => ?_)
    simp only [↓reduceIte]
    refine ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskQLabel _ _) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskQLabel _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key _ maskQLabel _ _ H v (base + 1)).symm
      (trAbsorbFp2Keyed_res Lq hL20 key _ maskQLabel _ _ H v (base + 1)).symm
      (fun _ => by rw [hctr, hqw]) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) _)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) _)
      (trChallengeFp2VecKeyed_res Lq (by omega) key H v (2 * S + 2) _ (base + 1 + 1)).symm
      (trChallengeFp2VecKeyed_res Lq (by omega) key H v (2 * S + 2) _ (base + 1 + 1)).symm
      (fun _ => by dsimp only; rw [hctr])
      (fun _ => ?_)
    have h2S : 2 * S + 2 ≠ 0 := by omega
    simp only [h2S, ↓reduceIte]
    refine ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskProxLabel _ _) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ maskProxLabel _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key _ maskProxLabel _ _ H v (base + 1 + 1 + (2 * S + 2))).symm
      (trAbsorbFp2Keyed_res Lq hL20 key _ maskProxLabel _ _ H v (base + 1 + 1 + (2 * S + 2))).symm
      (fun _ => by rw [hctr, hpw])
      (fun _ => ?_)
    exact ptAt_andThen_congr H v rfl
      (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) _)
      (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) _)
      (trSqueezeVecKeyed_res Lq (by omega) key H v ((mQ + 3) / 4) _ (base + 1 + 1 + (2 * S + 2) + 1)).symm
      (trSqueezeVecKeyed_res Lq (by omega) key H v ((mQ + 3) / 4) _ (base + 1 + 1 + (2 * S + 2) + 1)).symm
      (fun _ => by rw [hctr])
      (fun _ => ptAt_ret_congr H v _ _ _ _)

/-- `openingAuditFixedProg` `ptAt` + opened column provenance when both return `some`. -/
theorem openingAuditFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (hnQ : 0 < prm.nQ)
    (g : OpenGeom) (T₁ T₂ : Table) (tree₁ tree₂ : MerkleLevels depth)
    (act₁ act₂ hdr₁ hdr₂ : Bool) (cl₁ cl₂ : List Exec.Block.ZClaim)
    {t₁ t₂ : Tr} (hst : t₁.state = t₂.state) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {oz₁ oz₂ : Exec.Block.OpeningZk} {t₁' t₂' : Tr}
    (hr₁ : (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree₁ act₁ hdr₁ cl₁ t₁).res H v base = (some oz₁, t₁'))
    (hr₂ : (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree₂ act₂ hdr₂ cl₂ t₂).res H v base = (some oz₂, t₂'))
    (hgv : oz₁.groupVecs = oz₂.groupVecs) (hpv : oz₁.proxVec = oz₂.proxVec) :
    t₁' = t₂' ∧
    oz₁.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + nClaims + rows + nGroups + 1 + i)) ∧
    oz₂.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + nClaims + rows + nGroups + 1 + i)) ∧
    (∀ c ∈ oz₁.columns, c.col = T₁.cols c.j ∧ c.salt = T₁.salts c.j) ∧
    (∀ c ∈ oz₂.columns, c.col = T₂.cols c.j ∧ c.salt = T₂.salts c.j) ∧
    ∀ j, (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree₁ act₁ hdr₁ cl₁ t₁).ptAt H v base j =
      (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree₂ act₂ hdr₂ cl₂ t₂).ptAt H v base j := by
  have hqPos : (prm.nQ + 3) / 4 ≠ 0 := by omega
  let lamsVec := (List.range nClaims).map fun k => challengeFp2Of (v (base + k))
  let proxVec := (List.range rows).map fun k => challengeFp2Of (v (base + nClaims + k))
  let sqVec := (List.range ((prm.nQ + 3) / 4)).map fun k => v (base + nClaims + rows + nGroups + 1 + k)
  let tL₁ : Tr := if nClaims = 0 then t₁ else ⟨v (base + nClaims - 1), t₁.counter + UInt64.ofNat nClaims, key⟩
  let tL₂ : Tr := if nClaims = 0 then t₂ else ⟨v (base + nClaims - 1), t₂.counter + UInt64.ofNat nClaims, key⟩
  let tP₁ : Tr := if rows = 0 then tL₁ else ⟨v (base + nClaims + rows - 1), tL₁.counter + UInt64.ofNat rows, key⟩
  let tP₂ : Tr := if rows = 0 then tL₂ else ⟨v (base + nClaims + rows - 1), tL₂.counter + UInt64.ofNat rows, key⟩
  have htLSt : tL₁.state = tL₂.state := by dsimp [tL₁, tL₂]; split_ifs <;> simp [hst]
  have htLCtr : tL₁.counter = tL₂.counter := by dsimp [tL₁, tL₂]; split_ifs <;> simp [hctr]
  have htPSt : tP₁.state = tP₂.state := by dsimp [tP₁, tP₂]; split_ifs <;> simp [htLSt]
  have htPCtr : tP₁.counter = tP₂.counter := by dsimp [tP₁, tP₂]; split_ifs <;> simp [htLCtr]
  have hev : ∀ (T : Table) (tree : MerkleLevels depth) (act hdr : Bool) (cl : List Exec.Block.ZClaim) (t tL tP : Tr),
      (trChallengeFp2VecKeyed Lq (by omega) key nClaims t).res H v base = (lamsVec, tL) →
      (trChallengeFp2VecKeyed Lq (by omega) key rows tL).res H v (base + nClaims) = (proxVec, tP) →
      (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree act hdr cl t).res H v base =
        let gs := ZK60.HonestOpen.pGroups prm T (cl.map toZClaim)
        let preOk := act && hdr && decide ((gs.map (fun x => x.2.length)).sum = nClaims) && decide (gs.length = nGroups)
        let auditPass := preOk && openingAuditOk lamsVec proxVec g.rows g.prox
        let vecs := if auditPass then (groupRhosAux rows gs lamsVec).map (fun rho => ZK60.HonestOpen.combVec (prm.n + prm.qPad) rho T.rows) else []
        let prox := if auditPass then ZK60.HonestOpen.combVec (prm.n + prm.qPad) proxVec T.rows else []
        let cols := (idxOf prm.nn prm.nQ sqVec).map fun j => ofOCol (j, T.cols j, T.salts j, tree.pathD j)
        (if auditPass then some ⟨vecs, prox, cols⟩ else none,
         ⟨v (base + nClaims + rows + nGroups + 1 + (prm.nQ + 3) / 4 - 1),
          tP.counter + UInt64.ofNat ((prm.nQ + 3) / 4), key⟩) := fun T tree act hdr cl t tL tP hL hP => by
    unfold openingAuditFixedProg
    rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t), hL]
    rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows tL), hP]
    rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ tP),
        trAbsorbVecsFixed_res Lq hL20 key H v nGroups _ tP (base + nClaims + rows)]
    rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ pcsProxLabel _ _),
        trAbsorbFp2Keyed_res Lq hL20 key _ pcsProxLabel _ _ H v (base + nClaims + rows + nGroups)]
    rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
          (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _),
        trSqueezeVecKeyed_res Lq (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)]
    have hctrP : (if nGroups = 0 then tP else ⟨v (base + nClaims + rows + nGroups - 1), tP.counter, key⟩).counter = tP.counter := by
      split_ifs <;> rfl
    simp only [hqPos, ↓reduceIte, PProg.res, hctrP]
    rfl
  have hL₁ := trChallengeFp2VecKeyed_res Lq (by omega) key H v nClaims t₁ base
  have hL₂ := trChallengeFp2VecKeyed_res Lq (by omega) key H v nClaims t₂ base
  have hP₁ := trChallengeFp2VecKeyed_res Lq (by omega) key H v rows tL₁ (base + nClaims)
  have hP₂ := trChallengeFp2VecKeyed_res Lq (by omega) key H v rows tL₂ (base + nClaims)
  rw [hev T₁ tree₁ act₁ hdr₁ cl₁ t₁ tL₁ tP₁ hL₁ hP₁] at hr₁
  rw [hev T₂ tree₂ act₂ hdr₂ cl₂ t₂ tL₂ tP₂ hL₂ hP₂] at hr₂
  dsimp only at hr₁ hr₂
  obtain ⟨ho₁, ht'₁⟩ := Prod.mk.inj hr₁
  obtain ⟨ho₂, ht'₂⟩ := Prod.mk.inj hr₂
  set ap₁ := act₁ && hdr₁ && decide (((ZK60.HonestOpen.pGroups prm T₁ (cl₁.map toZClaim)).map (fun x => x.2.length)).sum = nClaims) &&
    decide ((ZK60.HonestOpen.pGroups prm T₁ (cl₁.map toZClaim)).length = nGroups) && openingAuditOk lamsVec proxVec g.rows g.prox
  set ap₂ := act₂ && hdr₂ && decide (((ZK60.HonestOpen.pGroups prm T₂ (cl₂.map toZClaim)).map (fun x => x.2.length)).sum = nClaims) &&
    decide ((ZK60.HonestOpen.pGroups prm T₂ (cl₂.map toZClaim)).length = nGroups) && openingAuditOk lamsVec proxVec g.rows g.prox
  have hap₁ : ap₁ = true := by cases h : ap₁ <;> simp [h] at ho₁ ⊢
  have hap₂ : ap₂ = true := by cases h : ap₂ <;> simp [h] at ho₂ ⊢
  rw [hap₁] at ho₁; rw [hap₂] at ho₂
  simp only [↓reduceIte, Option.some.injEq] at ho₁ ho₂
  have hvEq : (if ap₁ = true then (groupRhosAux rows (ZK60.HonestOpen.pGroups prm T₁ (cl₁.map toZClaim)) lamsVec).map
        (fun rho => ZK60.HonestOpen.combVec (prm.n + prm.qPad) rho T₁.rows) else []) =
      (if ap₂ = true then (groupRhosAux rows (ZK60.HonestOpen.pGroups prm T₂ (cl₂.map toZClaim)) lamsVec).map
        (fun rho => ZK60.HonestOpen.combVec (prm.n + prm.qPad) rho T₂.rows) else []) := by
    rw [hap₁, hap₂]; simp only [↓reduceIte]
    exact (congrArg Block.OpeningZk.groupVecs ho₁).trans (hgv.trans (congrArg Block.OpeningZk.groupVecs ho₂).symm)
  have hpEq : (if ap₁ = true then ZK60.HonestOpen.combVec (prm.n + prm.qPad) proxVec T₁.rows else []) =
      (if ap₂ = true then ZK60.HonestOpen.combVec (prm.n + prm.qPad) proxVec T₂.rows else []) := by
    rw [hap₁, hap₂]; simp only [↓reduceIte]
    exact (congrArg Block.OpeningZk.proxVec ho₁).trans (hpv.trans (congrArg Block.OpeningZk.proxVec ho₂).symm)
  refine ⟨by rw [← ht'₁, ← ht'₂, htPCtr], ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [← ho₁]; simp [List.map_map, Function.comp_def, ofOCol, sqVec]
  · rw [← ho₂]; simp [List.map_map, Function.comp_def, ofOCol, sqVec]
  · intro c hc; rw [← ho₁] at hc; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, rfl⟩
  · intro c hc; rw [← ho₂] at hc; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, rfl⟩
  · unfold openingAuditFixedProg
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t₁)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t₂) hL₁.symm hL₂.symm
      (fun _ => trChallengeFp2VecKeyed_ptAt_det Lq (by omega) key H v nClaims hst hctr base j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows tL₁)
      (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows tL₂) hP₁.symm hP₂.symm
      (fun _ => trChallengeFp2VecKeyed_ptAt_det Lq (by omega) key H v rows htLSt htLCtr (base + nClaims) j) (fun _ => ?_)
    refine ptAt_andThen_congr H v rfl
      (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ tP₁)
      (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ tP₂)
      (trAbsorbVecsFixed_res Lq hL20 key H v nGroups _ tP₁ (base + nClaims + rows)).symm
      (trAbsorbVecsFixed_res Lq hL20 key H v nGroups _ tP₂ (base + nClaims + rows)).symm
      (fun _ => trAbsorbVecsFixed_ptAt_det Lq hL20 key H v nGroups hvEq htPSt (base + nClaims + rows) j) (fun _ => ?_)
    have ht1St : (if nGroups = 0 then tP₁ else ⟨v (base + nClaims + rows + nGroups - 1), tP₁.counter, key⟩).state =
        (if nGroups = 0 then tP₂ else ⟨v (base + nClaims + rows + nGroups - 1), tP₂.counter, key⟩).state := by
      split_ifs <;> simp [htPSt]
    have ht1Ctr : (if nGroups = 0 then tP₁ else ⟨v (base + nClaims + rows + nGroups - 1), tP₁.counter, key⟩).counter =
        (if nGroups = 0 then tP₂ else ⟨v (base + nClaims + rows + nGroups - 1), tP₂.counter, key⟩).counter := by
      split_ifs <;> simp [htPCtr]
    refine ptAt_andThen_congr H v rfl
      (trAbsorbFp2Keyed_ptLen Lq hL20 key _ pcsProxLabel _ _)
      (trAbsorbFp2Keyed_ptLen Lq hL20 key _ pcsProxLabel _ _)
      (trAbsorbFp2Keyed_res Lq hL20 key _ pcsProxLabel _ _ H v (base + nClaims + rows + nGroups)).symm
      (trAbsorbFp2Keyed_res Lq hL20 key _ pcsProxLabel _ _ H v (base + nClaims + rows + nGroups)).symm
      (fun _ => trAbsorbFp2Keyed_ptAt_det Lq hL20 key ht1St pcsProxLabel _ hpEq H v (base + nClaims + rows + nGroups) j) (fun _ => ?_)
    exact ptAt_andThen_congr H v rfl
      (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)
      (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)
      (trSqueezeVecKeyed_res Lq (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)).symm
      (trSqueezeVecKeyed_res Lq (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)).symm
      (fun _ => by rw [ht1Ctr]) (fun _ => ptAt_ret_congr H v _ _ _ _)

private theorem openingAuditFixedProg_res_some_active (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (act hdr : Bool) (cl : List Exec.Block.ZClaim) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {oz : Exec.Block.OpeningZk} {t' : Tr}
    (hr : (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree act hdr cl t).res H v base = (some oz, t')) :
    act = true := by
  cases act with
  | true => rfl
  | false =>
    unfold openingAuditFixedProg at hr
    rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t),
        PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows _),
        PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ _),
        PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ pcsProxLabel _ _),
        PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
          (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)] at hr
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, PProg.res] at hr
    cases hr

/-- Combined `openMAHFixedProg` `ptAt` + opened column provenance when both return `some`. -/
theorem openMAHFixedProg_ptAt_det (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ) (hnQ : 0 < prm.nQ)
    (gA gH : OpenGeom) (M₁ M₂ : MTable) (TA₁ TA₂ TH₁ TH₂ : Table)
    (treeM₁ treeM₂ : MerkleLevels 12) (treeA₁ treeA₂ treeH₁ treeH₂ : MerkleLevels depth)
    (nFunc : ℕ) (isOut : Bool) (logup : Exec.Block.ZClaim)
    {cur₁ cur₂ : SlotCursor} (htr : cur₁.tr = cur₂.tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    {o₁ o₂ : OwnedEndpoints.Opened} {tr₁' tr₂' : Tr}
    (hr₁ : (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₁ TA₁ TH₁ treeM₁ treeA₁ treeH₁ nFunc isOut logup true cur₁).res H v base = (some o₁, tr₁'))
    (hr₂ : (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₂ TA₂ TH₂ treeM₂ treeA₂ treeH₂ nFunc isOut logup true cur₂).res H v base = (some o₂, tr₂'))
    (hMq : o₁.maskProof.q = o₂.maskProof.q) (hMp : o₁.maskProof.prox = o₂.maskProof.prox)
    (hAg : o₁.aProof.groupVecs = o₂.aProof.groupVecs) (hAp : o₁.aProof.proxVec = o₂.aProof.proxVec)
    (hHg : o₁.hProof.groupVecs = o₂.hProof.groupVecs) (hHp : o₁.hProof.proxVec = o₂.hProof.proxVec) :
    tr₁' = tr₂' ∧
    o₁.maskProof.columns.map Column.j = idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (base + 1 + 1 + (2 * S + 2) + 1 + i)) ∧
    o₂.maskProof.columns.map Column.j = idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map fun i => v (base + 1 + 1 + (2 * S + 2) + 1 + i)) ∧
    (∀ c ∈ o₁.maskProof.columns, c.col = mCol S (cosetPt (rootFp 12)) M₁ c.j ∧ c.salt = M₁.salts c.j) ∧
    (∀ c ∈ o₂.maskProof.columns, c.col = mCol S (cosetPt (rootFp 12)) M₂ c.j ∧ c.salt = M₂.salts c.j) ∧
    o₁.aProof.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + zkBMaskFixedLen S + nClaimsA + rowsA + nGroupsA + 1 + i)) ∧
    o₂.aProof.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + zkBMaskFixedLen S + nClaimsA + rowsA + nGroupsA + 1 + i)) ∧
    (∀ c ∈ o₁.aProof.columns, c.col = TA₁.cols c.j ∧ c.salt = TA₁.salts c.j) ∧
    (∀ c ∈ o₂.aProof.columns, c.col = TA₂.cols c.j ∧ c.salt = TA₂.salts c.j) ∧
    o₁.hProof.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ + nClaimsH + rowsH + nGroupsH + 1 + i)) ∧
    o₂.hProof.columns.map Column.j = idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map fun i => v (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ + nClaimsH + rowsH + nGroupsH + 1 + i)) ∧
    (∀ c ∈ o₁.hProof.columns, c.col = TH₁.cols c.j ∧ c.salt = TH₁.salts c.j) ∧
    (∀ c ∈ o₂.hProof.columns, c.col = TH₂.cols c.j ∧ c.salt = TH₂.salts c.j) ∧
    ∀ j, (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₁ TA₁ TH₁ treeM₁ treeA₁ treeH₁ nFunc isOut logup true cur₁).ptAt H v base j =
      (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₂ TA₂ TH₂ treeM₂ treeA₂ treeH₂ nFunc isOut logup true cur₂).ptAt H v base j := by
  let bA := base + zkBMaskFixedLen S
  let bH := bA + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ
  let mOk₁ := true && decide ((cur₁.acc.fs ++ cur₁.acc.hostFs).length = nFunc)
  let mOk₂ := true && decide ((cur₂.acc.fs ++ cur₂.acc.hostFs).length = nFunc)
  let aOk₁ := mOk₁ && !(isOut && !cur₁.acc.claims.out.isEmpty)
  let aOk₂ := mOk₂ && !(isOut && !cur₂.acc.claims.out.isEmpty)
  unfold openMAHFixedProg at hr₁ hr₂
  dsimp only at hr₁ hr₂
  rw [PProg.res_andThen H v _ _ (zkBMaskFixedLen S) base (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij mOk₁ M₁ S treeM₁ _ cur₁.tr)] at hr₁
  rw [PProg.res_andThen H v _ _ (zkBMaskFixedLen S) base (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij mOk₂ M₂ S treeM₂ _ cur₂.tr)] at hr₂
  cases hrM₁ : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij mOk₁ M₁ S treeM₁ (cur₁.acc.fs ++ cur₁.acc.hostFs) cur₁.tr).res H v base with
  | mk m₁ tm₁ =>
    cases hrM₂ : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij mOk₂ M₂ S treeM₂ (cur₂.acc.fs ++ cur₂.acc.hostFs) cur₂.tr).res H v base with
    | mk m₂ tm₂ =>
      rw [hrM₁] at hr₁; rw [hrM₂] at hr₂; dsimp only at hr₁ hr₂
      rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) bA
        (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁ aOk₁ _ _ tm₁)] at hr₁
      rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) bA
        (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ aOk₂ _ _ tm₂)] at hr₂
      cases hrA₁ : (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁
          aOk₁ (openingHdrOk gA prm.logCols cur₁.acc.claims.a) cur₁.acc.claims.a tm₁).res H v bA with
      | mk oa₁ ta₁ =>
        cases hrA₂ : (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂
            aOk₂ (openingHdrOk gA prm.logCols cur₂.acc.claims.a) cur₂.acc.claims.a tm₂).res H v bA with
        | mk oa₂ ta₂ =>
          rw [hrA₁] at hr₁; rw [hrA₂] at hr₂; dsimp only at hr₁ hr₂
          rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ) bH
            (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH₁ oa₁.isSome _ _ ta₁)] at hr₁
          rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ) bH
            (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH₂ oa₂.isSome _ _ ta₂)] at hr₂
          cases hrH₁ : (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH₁
              oa₁.isSome (openingHdrOk gH prm.logCols (cur₁.acc.claims.h ++ [logup])) (cur₁.acc.claims.h ++ [logup]) ta₁).res H v bH with
          | mk oh₁ th₁ =>
            cases hrH₂ : (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH₂
                oa₂.isSome (openingHdrOk gH prm.logCols (cur₂.acc.claims.h ++ [logup])) (cur₂.acc.claims.h ++ [logup]) ta₂).res H v bH with
            | mk oh₂ th₂ =>
              rw [hrH₁] at hr₁; rw [hrH₂] at hr₂; dsimp only [PProg.res] at hr₁ hr₂
              cases oa₁ with | none => cases hr₁ | some a₁ =>
              cases oh₁ with | none => cases hr₁ | some h₁ =>
              cases oa₂ with | none => cases hr₂ | some a₂ =>
              cases oh₂ with | none => cases hr₂ | some h₂ =>
              obtain ⟨ho₁, rfl⟩ := Prod.mk.inj hr₁
              obtain ⟨ho₂, rfl⟩ := Prod.mk.inj hr₂
              have ho1Eq := Option.some.inj ho₁; subst ho1Eq
              have ho2Eq := Option.some.inj ho₂; subst ho2Eq
              have haOk₁ : aOk₁ = true := openingAuditFixedProg_res_some_active Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁ aOk₁ _ _ tm₁ H v bA hrA₁
              have haOk₂ : aOk₂ = true := openingAuditFixedProg_res_some_active Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ aOk₂ _ _ tm₂ H v bA hrA₂
              have hmOk₁ : mOk₁ = true := (Bool.and_eq_true _ _).mp haOk₁ |>.1
              have hmOk₂ : mOk₂ = true := (Bool.and_eq_true _ _).mp haOk₂ |>.1
              have hrM₁' : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij true M₁ S treeM₁ (cur₁.acc.fs ++ cur₁.acc.hostFs) cur₁.tr).res H v base = (m₁, tm₁) := by
                rw [← hmOk₁]; exact hrM₁
              have hrM₂' : (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij true M₂ S treeM₂ (cur₂.acc.fs ++ cur₂.acc.hostFs) cur₂.tr).res H v base = (m₂, tm₂) := by
                rw [← hmOk₂]; exact hrM₂
              obtain ⟨htmEq, hMpos₁, hMpos₂, hMc₁, hMc₂, hMPt⟩ :=
                zkBMaskFixedProg_ptAt_det Lq hL20 JTrTag.stage.key U hbij M₁ M₂ S treeM₁ treeM₂ _ _
                  (congrArg Tr.state htr) (congrArg Tr.counter htr) H v base hrM₁' hrM₂' hMq hMp
              obtain ⟨htaEq, hApos₁, hApos₂, hAc₁, hAc₂, hAPt⟩ :=
                openingAuditFixedProg_ptAt_det Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA hnQ gA
                  TA₁ TA₂ treeA₁ treeA₂ _ _ _ _ _ _ (congrArg Tr.state htmEq) (congrArg Tr.counter htmEq) H v bA hrA₁ hrA₂ hAg hAp
              obtain ⟨hthEq, hHpos₁, hHpos₂, hHc₁, hHc₂, hHPt⟩ :=
                openingAuditFixedProg_ptAt_det Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH hnQ gH
                  TH₁ TH₂ treeH₁ treeH₂ _ _ _ _ _ _ (congrArg Tr.state htaEq) (congrArg Tr.counter htaEq) H v bH hrH₁ hrH₂ hHg hHp
              refine ⟨hthEq, hMpos₁, hMpos₂, hMc₁, hMc₂, hApos₁, hApos₂, hAc₁, hAc₂, hHpos₁, hHpos₂, hHc₁, hHc₂, fun j => ?_⟩
              unfold openMAHFixedProg
              dsimp only
              refine ptAt_andThen_congr H v rfl
                (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij mOk₁ M₁ S treeM₁ _ cur₁.tr)
                (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij mOk₂ M₂ S treeM₂ _ cur₂.tr)
                hrM₁.symm hrM₂.symm (fun _ => by rw [show (true && decide ((cur₁.acc.fs ++ cur₁.acc.hostFs).length = nFunc)) = true from hmOk₁,
                  show (true && decide ((cur₂.acc.fs ++ cur₂.acc.hostFs).length = nFunc)) = true from hmOk₂]; exact hMPt j) (fun _ => ?_)
              refine ptAt_andThen_congr H v rfl
                (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁ aOk₁ _ _ tm₁)
                (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ aOk₂ _ _ tm₂)
                hrA₁.symm hrA₂.symm (fun _ => hAPt j) (fun _ => ?_)
              exact ptAt_andThen_congr H v rfl
                (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH₁ (some a₁).isSome _ _ ta₁)
                (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH₂ (some a₂).isSome _ _ ta₂)
                hrH₁.symm hrH₂.symm (fun _ => hHPt j) (fun _ => ptAt_ret_congr H v _ _ _ _)

end StageSubprogDet

/-! ## 4. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def fxTr (b : UInt8) (c : UInt64) : Tr :=
  ⟨⟨List.replicate 32 b, by simp⟩, c, JTrTag.stage.key⟩

theorem b1WireDet_fixture :
    ((trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, 8]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 =
      (trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 9) [1, 2, 3] (by decide) [7, 8]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) ∧
    ((trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, 8]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 ≠
      (trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, 9]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) := by
  refine ⟨trAbsorbKeyed_ptAt_det (2 ^ 20) le_rfl JTrTag.stage.key rfl [1, 2, 3] (by decide) rfl _ _ 0 0, ?_⟩
  intro h
  have h1 := Option.some.inj h
  have h2 := congrArg (fun q : QB (2 ^ 20) => q.2.1) h1
  exact absurd h2 (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := UInt8
  premises b := b = 8
  honestAccepts b :=
    ((trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, b]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 =
      (trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 9) [1, 2, 3] (by decide) [7, b]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0) ∧
    ((trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, b]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0 ≠
      (trAbsorbKeyed (2 ^ 20) le_rfl JTrTag.stage.key (fxTr 1 0) [1, 2, 3] (by decide) [7, 9]).ptAt
        (fun _ => zeroDig) (fun _ => zeroDig) 0 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : UInt8), rfl, b1WireDet_fixture⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1WireDet
