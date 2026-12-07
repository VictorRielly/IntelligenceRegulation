/-
Tower completeness at any Merkle leaf rule, part 15: `TowerBlockWire` with the leaf generic.

On the prover's honest A/H openings (both committed by `commitRowsWithR lr`), the leaf-generic first-opening
writer `firstEncodeR lr` returns bytes below `2^32` that `firstDecodeR lr` reads back to the same rung
(`blockWire_completeR`): both `packR lr` calls succeed on the honest trees and each `expandR lr` restores them.

Each statement and proof here is its `TowerBlockWire` original's, with the leaf spine replaced by the privacy lane's
leaf-generic twins (`LeafRuleExec`, `LeafRuleProver`: `authenticateR lr`, `commitRowsWithR lr`, `replayR lr`, ...) and
the earlier tower lemmas by their twins (suffix `R`); declarations that do not mention the leaf are reused from
`TowerBlockWire` unchanged.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockWire
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockTreeR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBlockExtentR
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWireR

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBlockWireR

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWire hiding nonVacuitySpec nonVacuity

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.TowerSpecR
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.TowerCommitR
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR expectedCompactR)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockCol (openAH AHGeoOk)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTree (header_length)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTreeR (honest_treeR honest_packR)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockExtentR (payloadExtent_tailR)
open ZK60.Lib.SegmentRun.JHonest.TowerWire
open ZK60.Lib.SegmentRun.JHonest.TowerWireR
open private plainRecord foldBytes wellSized geometry from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire
open private encBody encFold from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. Records and columns -/

/-- A consistent tree's column as an opened `Col`. -/
def colOfTR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} (T : ConsistentTreeR lr H tag D) (q : ℕ) : Col :=
  ⟨(T.colOf q).col, (T.colOf q).salt, (T.colOf q).path⟩

theorem plainRecord_colR {lr : LeafRule} {H : HIn → Dig} {tag : MTag} {D : Columns} (T : ConsistentTreeR lr H tag D)
    (q : ℕ)
    (hj : (T.colOf q).j = q) : plainRecord q (colOfTR T q) = encColumn (T.colOf q) := by
  unfold plainRecord encColumn colOfTR
  rw [hj]
  simp only [List.append_assoc]

/-- **The prover's openings at the positions are the honest trees' columns.** -/
theorem cols_of_openAHR (ca ch : Committed) {lr : LeafRule} {H : HIn → Dig} {ta th : MTag} {DA DH : Columns}
    (TA : ConsistentTreeR lr H ta DA) (TH : ConsistentTreeR lr H th DH) (dom : ℕ)
    (hA : ∀ q < dom, (TA.colOf q).j = q ∧ opening ca.oracle q = some (colOfTR TA q))
    (hH : ∀ q < dom, (TH.colOf q).j = q ∧ opening ch.oracle q = some (colOfTR TH q)) :
    ∀ (pos : List ℕ) (cols : List OldCol), (∀ q ∈ pos, q < dom) → pos.mapM (openAH ca ch) = some cols →
      cols = pos.map fun q => ⟨q, colOfTR TA q, colOfTR TH q⟩
  | [], cols, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    rw [← h]
    rfl
  | q :: pos, cols, hq, h => by
    have hq0 := hq q List.mem_cons_self
    rw [List.mapM_cons] at h
    simp only [openAH, (hA q hq0).2, (hH q hq0).2, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨rest, hrest, rfl⟩ : ∃ rest, pos.mapM (openAH ca ch) = some rest ∧ cols = ⟨q, colOfTR TA q, colOfTR TH q⟩ :: rest := by
      cases hm : pos.mapM (openAH ca ch) with
      | none => simp [hm] at h
      | some rest => exact ⟨rest, rfl, by simp [hm] at h; exact h.symm⟩
    rw [cols_of_openAHR ca ch TA TH dom hA hH pos rest (fun q' h' => hq q' (List.mem_cons_of_mem _ h')) hrest,
      List.map_cons]

/-! ## 3. The wire round trip -/

theorem wellSized_ofR (s : Shp) (root : Dig) (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (q : ℕ) (c : Col)
    (h : authenticateR lr H tags s root q c = true) : wellSized s q c = true := by
  obtain ⟨hq, h1, h2, h3⟩ := colOk_of_authR (lr := lr) H tags s root q c h
  unfold wellSized
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hq, h1, h2⟩, fun w hw => UInt64.lt_iff_toNat_lt.mpr (h3 w hw)⟩

/-- **The block's compact first-rung wire is complete on honest openings**: at in-range positions (one per check) with
the prover's honest A/H openings and a canonical fold of `k` rounds, `encode` returns bytes below `2^32`, and `decode`
reads the same rung back from them. -/
theorem blockWire_completeR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (limA limH : ℕ)
    (GW : BlockWireGeoOk G limA limH) (ca ch : Committed) (sa sh : ℕ → Dig) (uA uH : ℕ)
    (hca : commitRowsWithR lr H tags G.a uA ca.source sa = some ca.oracle)
    (hch : commitRowsWithR lr H tags G.h uH ch.source sh = some ch.oracle)
    (pos : List ℕ) (hlen : pos.length = G.a.checks) (hpos : ∀ q ∈ pos, q < G.a.domain)
    (cols : List OldCol) (hcols : pos.mapM (openAH ca ch) = some cols)
    (w2 : Dig) (f : FoldP) (hm : canon f.maskSum = true) (hr : ∀ m ∈ f.rounds, canon m.1 = true ∧ canon m.2 = true)
    (hk : f.rounds.length = G.k) :
    ∃ b, firstEncodeR lr H tags G ca.oracle.root ch.oracle.root ⟨w2, f, cols⟩ = some b ∧ b.length < 2 ^ 32 ∧
      firstDecodeR lr H tags G ca.oracle.root ch.oracle.root b = some ⟨w2, f, cols⟩ := by
  have AG := GW.ah
  have hdomH : G.h.domain = G.a.domain := by
    show 2 ^ G.h.codeLog = 2 ^ G.a.codeLog
    rw [AG.codeLog]
  obtain ⟨TA, hrA, hoA⟩ := honest_treeR (lr := lr) H tags G.a uA ca.source sa ca.oracle hca
  obtain ⟨TH, hrH, hoH⟩ := honest_treeR (lr := lr) H tags G.h uH ch.source sh ch.oracle hch
  have hA : ∀ q < G.a.domain, (TA.colOf q).j = q ∧ opening ca.oracle q = some (colOfTR TA q) :=
    fun q hq => hoA q hq
  have hH : ∀ q < G.a.domain, (TH.colOf q).j = q ∧ opening ch.oracle q = some (colOfTR TH q) :=
    fun q hq => hoH q (by rw [hdomH]; exact hq)
  have hcolsE := cols_of_openAHR ca ch TA TH G.a.domain hA hH pos cols hpos hcols
  subst hcolsE
  -- the native records
  have hnatA : (pos.map fun q => (⟨q, colOfTR TA q, colOfTR TH q⟩ : OldCol)).flatMap (fun o => plainRecord o.pos o.a) =
      (pos.map TA.colOf).flatMap encColumn := by
    rw [List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    exact plainRecord_colR TA q (hA q (hpos q hq)).1
  have hnatH : (pos.map fun q => (⟨q, colOfTR TA q, colOfTR TH q⟩ : OldCol)).flatMap (fun o => plainRecord o.pos o.h) =
      (pos.map TH.colOf).flatMap encColumn := by
    rw [List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    exact plainRecord_colR TH q (hH q (hpos q hq)).1
  -- the packs
  have hBA : ∀ i ∈ pos, i < 2 ^ G.a.codeLog := hpos
  have hBH : ∀ i ∈ pos, i < 2 ^ G.h.codeLog := fun i hi => by rw [← AG.codeLog]; exact hpos i hi
  obtain ⟨tA, hpA, hlA, hxA, htA⟩ := honest_packR TA pos GW.okA hlen hBA
  obtain ⟨tH, hpH, hlH, hxH, htH⟩ := honest_packR TH pos GW.okH (by rw [hlen, AG.checks]) hBH
  rw [hrA] at hpA hxA
  rw [hrH] at hpH hxH
  set hdr := pos.flatMap (le64 ∘ UInt64.ofNat) with hhdr
  have hhl : hdr.length = G.a.checks * 8 := by rw [header_length, hlen, mul_comm]
  -- the extents
  have heA : BlockFirstWire.payloadExtent G.a pos = tA.length := by
    rw [htA]; exact payloadExtent_tailR TA pos hBA G.a rfl rfl
  have heH : BlockFirstWire.payloadExtent G.h pos = tH.length := by
    rw [htH]; exact payloadExtent_tailR TH pos hBH G.h rfl rfl
  -- the opened columns authenticateR lr
  have hauth : ∀ q ∈ pos, authenticateR lr H tags G.a ca.oracle.root q (colOfTR TA q) = true ∧
      authenticateR lr H tags G.h ch.oracle.root q (colOfTR TH q) = true := by
    intro q hq
    obtain ⟨c1, ho1, ha1, -⟩ := honest_openingR (lr := lr) H tags G.a uA ca.source sa ca.oracle q hca (hpos q hq)
    obtain ⟨c2, ho2, ha2, -⟩ := honest_openingR (lr := lr) H tags G.h uH ch.source sh ch.oracle q hch
      (by rw [hdomH]; exact hpos q hq)
    rw [(hA q (hpos q hq)).2] at ho1
    rw [(hH q (hpos q hq)).2] at ho2
    rw [Option.some.inj ho1, Option.some.inj ho2]
    exact ⟨ha1, ha2⟩
  set b := BlockFirstWire.magic ++ w2.toList ++ foldBytes f ++ (hdr ++ tA) ++ tH with hb
  have hbl : b.length < 2 ^ 32 := by
    have h1 := GW.len
    have hw2 : (List.Vector.toList w2).length = 32 := w2.2
    rw [hb, List.length_append, List.length_append, List.length_append, List.length_append, magic_length,
      foldBytes_length, hk, hw2]
    have : tH.length ≤ limH := le_trans (by rw [List.length_append]; omega) hlH
    omega
  refine ⟨b, ?_, hbl, ?_⟩
  · -- encode
    unfold firstEncodeR
    have hg1 : (guard (G.a.checks = G.h.checks ∧ (pos.map fun q => (⟨q, colOfTR TA q, colOfTR TH q⟩ : OldCol)).length =
        G.a.checks ∧ f.rounds.length = G.k) : Option Unit) = some () := by
      rw [guard, if_pos ⟨AG.checks, by rw [List.length_map, hlen], hk⟩]; rfl
    have hg2 : (guard ((canon f.maskSum && f.rounds.all (fun (a, b) => canon a && canon b)) = true) : Option Unit) =
        some () := by
      rw [guard, if_pos]
      · rfl
      · rw [hm, Bool.true_and, List.all_eq_true]
        intro m hm'
        obtain ⟨h1, h2⟩ := hr m hm'
        simp [h1, h2]
    have hg3 : (guard ((pos.map fun q => (⟨q, colOfTR TA q, colOfTR TH q⟩ : OldCol)).all
        (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h) = true) : Option Unit) = some () := by
      rw [guard, if_pos]
      · rfl
      · rw [List.all_eq_true]
        intro o ho
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
        obtain ⟨h1, h2⟩ := hauth q hq
        simp [wellSized_ofR (lr := lr) G.a _ H tags q _ h1, wellSized_ofR (lr := lr) G.h _ H tags q _ h2]
    have hg4 : (guard ((hdr ++ tA).take (G.a.checks * 8) = (hdr ++ tH).take (G.a.checks * 8)) : Option Unit) =
        some () := by
      rw [guard, if_pos]
      · rfl
      · rw [List.take_left' hhl, List.take_left' hhl]
    simp only [Option.bind_eq_bind]
    rw [hg1]
    simp only [Option.bind_some]
    rw [hg2]
    simp only [Option.bind_some]
    rw [hg3]
    simp only [Option.bind_some]
    show ((packR lr H (tags G.a.role) ⟨G.a.checks, G.a.lanes, G.a.codeLog⟩ ca.oracle.root _).toOption.bind _) = _
    rw [hnatA, hpA]
    simp only [Except.toOption, Option.bind_some]
    show ((packR lr H (tags G.h.role) ⟨G.h.checks, G.h.lanes, G.h.codeLog⟩ ch.oracle.root _).toOption.bind _) = _
    rw [hnatH, hpH]
    simp only [Except.toOption, Option.bind_some]
    rw [hg4]
    simp only [Option.bind_some]
    rw [List.drop_left' hhl]
  · -- decode
    set cols' := pos.map fun q => (⟨q, colOfTR TA q, colOfTR TH q⟩ : OldCol) with hcols'
    have hcl : cols'.length = G.a.checks := by rw [List.length_map, hlen]
    have hclA : G.a.cols.depth ≤ 64 := GW.cl
    have hclH : G.h.cols.depth ≤ 64 := by show G.h.codeLog ≤ 64; rw [← AG.codeLog]; exact GW.cl
    have hbR : b = BlockFirstWire.magic ++ (w2.toList ++ (foldBytes f ++ (hdr ++ (tA ++ tH)))) := by
      rw [hb]; simp only [List.append_assoc]
    have r1 := rdTake_app BlockFirstWire.magic (w2.toList ++ (foldBytes f ++ (hdr ++ (tA ++ tH))))
    rw [magic_length] at r1
    have r2 := rdDig_app w2 (foldBytes f ++ (hdr ++ (tA ++ tH)))
    have r3 : rdFold G.k (foldBytes f ++ (hdr ++ (tA ++ tH))) = some (f, hdr ++ (tA ++ tH)) := by
      have := rdFold_enc f hm hr (hdr ++ (tA ++ tH))
      rw [hk] at this
      exact this
    have r4 := rdTake_app hdr (tA ++ tH)
    rw [hhl] at r4
    have r5 : rdMany (rdIndex G.a.cols) G.a.checks hdr = some (pos, []) := by
      have := rdManyO_enc (rdIndex G.a.cols) (le64 ∘ UInt64.ofNat) (fun q => q < 2 ^ G.a.cols.depth)
        (fun x hx r => rdIndex_enc G.a.cols x hx hclA r) pos (fun q hq => hpos q hq) []
      rw [List.append_nil, hlen] at this
      exact this
    have r6 := rdTake_app tA tH
    rw [← heA] at r6
    have r7 := rdTake_app tH []
    rw [List.append_nil, ← heH] at r7
    have hWA : ∀ o ∈ cols'.map (fun o => (⟨o.pos, o.a⟩ : Opened)), o.pos < 2 ^ G.a.cols.depth ∧ WColOk G.a.cols o.col := by
      intro o ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
      exact colOk_of_authR (lr := lr) H tags G.a _ q _ (hauth q hq).1
    have hWH : ∀ o ∈ cols'.map (fun o => (⟨o.pos, o.h⟩ : Opened)), o.pos < 2 ^ G.h.cols.depth ∧ WColOk G.h.cols o.col := by
      intro o ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
      exact colOk_of_authR (lr := lr) H tags G.h _ q _ (hauth q hq).2
    have r8 : rdMany (rdOpened G.a.cols) G.a.checks ((pos.map TA.colOf).flatMap encColumn) =
        some (cols'.map (fun o => (⟨o.pos, o.a⟩ : Opened)), []) := by
      have := rdManyO_enc (rdOpened G.a.cols) (fun o : Opened => plainRecord o.pos o.col)
        (fun o => o.pos < 2 ^ G.a.cols.depth ∧ WColOk G.a.cols o.col)
        (fun x hx r => rdOpened_plain G.a.cols x.pos x.col hx.1 hclA hx.2 r) _ hWA []
      rw [List.append_nil, List.length_map, hcl, List.flatMap_map] at this
      rw [← hnatA]
      exact this
    have r9 : rdMany (rdOpened G.h.cols) G.h.checks ((pos.map TH.colOf).flatMap encColumn) =
        some (cols'.map (fun o => (⟨o.pos, o.h⟩ : Opened)), []) := by
      have := rdManyO_enc (rdOpened G.h.cols) (fun o : Opened => plainRecord o.pos o.col)
        (fun o => o.pos < 2 ^ G.h.cols.depth ∧ WColOk G.h.cols o.col)
        (fun x hx r => rdOpened_plain G.h.cols x.pos x.col hx.1 hclH hx.2 r) _ hWH []
      rw [List.append_nil, List.length_map, hcl, AG.checks, List.flatMap_map] at this
      rw [← hnatH]
      exact this
    have hpA : (cols'.map (fun o => (⟨o.pos, o.a⟩ : Opened))).map Opened.pos = pos := by
      rw [hcols', List.map_map, List.map_map]
      exact List.map_id' pos
    have hpH : (cols'.map (fun o => (⟨o.pos, o.h⟩ : Opened))).map Opened.pos = pos := by
      rw [hcols', List.map_map, List.map_map]
      exact List.map_id' pos
    have hg0 : (guard (G.a.checks = G.h.checks) : Option Unit) = some () := by rw [guard, if_pos AG.checks]; rfl
    have hgm : (guard (BlockFirstWire.magic = BlockFirstWire.magic) : Option Unit) = some () := by
      rw [guard, if_pos rfl]; rfl
    have hgn : (guard (([] : List UInt8) = []) : Option Unit) = some () := by rw [guard, if_pos rfl]; rfl
    have hgl : (guard (([] : List UInt8) = [] ∧ ([] : List UInt8) = []) : Option Unit) = some () := by
      rw [guard, if_pos ⟨rfl, rfl⟩]; rfl
    have hgp : (guard ((cols'.map (fun o => (⟨o.pos, o.a⟩ : Opened))).map Opened.pos = pos ∧
        (cols'.map (fun o => (⟨o.pos, o.h⟩ : Opened))).map Opened.pos = pos) : Option Unit) = some () := by
      rw [guard, if_pos ⟨hpA, hpH⟩]; rfl
    unfold firstDecodeR
    rw [hbR]
    simp only [Option.bind_eq_bind]
    rw [hg0]
    dsimp only [Option.bind_some]
    rw [r1]
    dsimp only [Option.bind_some]
    rw [hgm]
    dsimp only [Option.bind_some]
    rw [r2]
    dsimp only [Option.bind_some]
    rw [r3]
    dsimp only [Option.bind_some]
    rw [r4]
    dsimp only [Option.bind_some]
    rw [r5]
    dsimp only [Option.bind_some]
    rw [hgn]
    dsimp only [Option.bind_some]
    rw [r6]
    dsimp only [Option.bind_some]
    rw [r7]
    dsimp only [Option.bind_some]
    rw [hgn]
    dsimp only [Option.bind_some]
    show ((expandR lr H (tags G.a.role) ⟨G.a.checks, G.a.lanes, G.a.codeLog⟩ ca.oracle.root (hdr ++ tA)).toOption.bind _) = _
    rw [hxA]
    dsimp only [Except.toOption, Option.bind_some]
    show ((expandR lr H (tags G.h.role) ⟨G.h.checks, G.h.lanes, G.h.codeLog⟩ ch.oracle.root (hdr ++ tH)).toOption.bind _) = _
    rw [hxH]
    dsimp only [Except.toOption, Option.bind_some]
    rw [r8]
    dsimp only [Option.bind_some]
    rw [r9]
    dsimp only [Option.bind_some]
    rw [hgl]
    dsimp only [Option.bind_some]
    rw [hgp]
    dsimp only [Option.bind_some]
    rw [zipWith_old]

/-! ## Non-vacuity: this module adds no new premise; its premises are those of `TowerBlockWire`,
whose witness is re-exported -/

def nonVacuitySpec : NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JHonest.TowerBlockWire.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JHonest.TowerBlockWire.nonVacuity

end ZK60.Lib.SegmentRun.JHonest.TowerBlockWireR
