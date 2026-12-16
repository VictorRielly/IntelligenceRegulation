/-
Route (b1), D110: the verifier re-run decodes the prover's own first rung (an assembly input of item 2c).

The block producer (`QLTowerB.produceBlockTowerOC`) encodes its first rung (`QLFirstW.firstEncodeOC`) and hands the
bytes to the block verifier, whose decode (`QLFirstW.firstDecodeOC`) must return the same rung for the verifier re-run's
later parts (the first-rung replay, the chain) to re-ask what the prover asked. Here, on honest openings:

* `firstEncodeR_packR` (the encoder's success, with both packs' results), `expand_of_packR` (a successful pack's
  expansion restores the native records);
* `wColOk_of_wellSized`, `decodeTail_plain` (the native records read back as the opened columns);
* **`firstDecodeOC_enc`**: the decode of the encoder's bytes returns the encoder's rung, at every oracle.

Fixture: the size guard on a one-word column; failure control: a column whose path is one level short fails it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1PackWire

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Enc

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire (magic)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (rdManyO_enc WColOk)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockWire (rdOpened_plain zipWith_old)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR expandR firstEncodeR)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstEncodeOC_run firstDecodeOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (hcW)
open ZK60.Lib.SegmentRun.JPrivacy.B1Pack (packCandidate_hcW packCandidate_of_packR limit_of_packCandidate)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackWire (hcT hcW_split decodeHeader_hcW flatMap_records sizes_of_wellSized
  codeLog_le_of_limit)
open private packCandidate from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private geometry plainRecord foldBytes wellSized decodeHeader decodeTail
  from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable {L : ℕ}

/-! ## 1. The encoder's success, with the packs -/

/-- A successful pack's expansion restores the native records. -/
theorem expand_of_packR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native a : List UInt8) (h : packR lr H tag D root native = .ok a) : expandR lr H tag D root a = .ok native := by
  unfold packR at h
  cases hc : packCandidate D native with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc] at h
    simp only [Bind.bind, Except.bind] at h
    cases hx : expandR lr H tag D root c with
    | error e => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      dsimp only at h
      split at h
      · rename_i hr
        cases h
        rw [hx, hr]
      · cases h

/-- **The encoder's success**, with both packs' results. -/
theorem firstEncodeR_packR (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) (b : List UInt8) (h : firstEncodeR lr H tags G aRoot hRoot p = some b) :
    (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k) ∧
      (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b)) = true ∧
      (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true ∧
      ∃ a hb, packR lr H (tags G.a.role) (geometry G.a) aRoot (p.cols.flatMap fun o => plainRecord o.pos o.a) = .ok a ∧
        packR lr H (tags G.h.role) (geometry G.h) hRoot (p.cols.flatMap fun o => plainRecord o.pos o.h) = .ok hb ∧
        a.take (G.a.checks * 8) = hb.take (G.a.checks * 8) ∧
        b = magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ hb.drop (G.a.checks * 8) := by
  unfold firstEncodeR at h
  by_cases g1 : G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k
  swap
  · simp [g1, guard] at h
  by_cases g2 : (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b)) = true
  swap
  · simp [g1, g2, guard] at h
  by_cases g3 : (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true
  swap
  · simp only [guard, if_pos g1, if_pos g2] at h
    simp [g3] at h
  refine ⟨g1, g2, g3, ?_⟩
  simp only [guard, if_pos g1, if_pos g2, if_pos g3, Option.bind_eq_bind] at h
  cases hA : packR lr H (tags G.a.role) (geometry G.a) aRoot (p.cols.flatMap fun o => plainRecord o.pos o.a) with
  | error e => simp [hA, Except.toOption] at h
  | ok a =>
    cases hH : packR lr H (tags G.h.role) (geometry G.h) hRoot (p.cols.flatMap fun o => plainRecord o.pos o.h) with
    | error e => simp [hA, hH, Except.toOption] at h
    | ok hb =>
      by_cases g4 : a.take (G.a.checks * 8) = hb.take (G.a.checks * 8)
      · simp only [hA, hH, Except.toOption, g4, Option.bind_some, if_true] at h
        exact ⟨a, hb, rfl, rfl, g4, by simpa using h.symm⟩
      · simp [hA, hH, Except.toOption, g4] at h

/-! ## 2. The native records read back -/

theorem wColOk_of_wellSized (s : Shp) (pos : ℕ) (col : Col) (hw : wellSized s pos col = true) :
    pos < 2 ^ s.cols.depth ∧ WColOk s.cols col := by
  unfold wellSized at hw
  rw [Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hw.1
  exact ⟨h1, h2, h3, fun w hw' => UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (hw.2 w hw'))⟩

/-- **The native records read back as the opened columns.** -/
theorem decodeTail_plain (G : FirstGeo) (hc : G.a.checks = G.h.checks) (hcl : G.a.codeLog ≤ 64)
    (hch : G.h.codeLog ≤ 64) (w2 : Dig) (f : FoldP) (cols : List OldCol) (hlen : cols.length = G.a.checks)
    (hws : ∀ o ∈ cols, wellSized G.a o.pos o.a = true ∧ wellSized G.h o.pos o.h = true) :
    decodeTail G w2 f (cols.map (·.pos)) (cols.flatMap fun o => plainRecord o.pos o.a)
      (cols.flatMap fun o => plainRecord o.pos o.h) = some ⟨w2, f, cols⟩ := by
  have hWA : ∀ o ∈ cols.map (fun o => (⟨o.pos, o.a⟩ : Opened)), o.pos < 2 ^ G.a.cols.depth ∧ WColOk G.a.cols o.col := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact wColOk_of_wellSized G.a o'.pos o'.a (hws o' ho').1
  have hWH : ∀ o ∈ cols.map (fun o => (⟨o.pos, o.h⟩ : Opened)), o.pos < 2 ^ G.h.cols.depth ∧ WColOk G.h.cols o.col := by
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    exact wColOk_of_wellSized G.h o'.pos o'.h (hws o' ho').2
  have r8 : rdMany (rdOpened G.a.cols) G.a.checks (cols.flatMap fun o => plainRecord o.pos o.a) =
      some (cols.map (fun o => (⟨o.pos, o.a⟩ : Opened)), []) := by
    have := rdManyO_enc (rdOpened G.a.cols) (fun o : Opened => plainRecord o.pos o.col)
      (fun o => o.pos < 2 ^ G.a.cols.depth ∧ WColOk G.a.cols o.col)
      (fun x hx r => rdOpened_plain G.a.cols x.pos x.col hx.1 hcl hx.2 r) _ hWA []
    rw [List.append_nil, List.length_map, hlen, List.flatMap_map] at this
    exact this
  have r9 : rdMany (rdOpened G.h.cols) G.h.checks (cols.flatMap fun o => plainRecord o.pos o.h) =
      some (cols.map (fun o => (⟨o.pos, o.h⟩ : Opened)), []) := by
    have := rdManyO_enc (rdOpened G.h.cols) (fun o : Opened => plainRecord o.pos o.col)
      (fun o => o.pos < 2 ^ G.h.cols.depth ∧ WColOk G.h.cols o.col)
      (fun x hx r => rdOpened_plain G.h.cols x.pos x.col hx.1 hch hx.2 r) _ hWH []
    rw [List.append_nil, List.length_map, hlen, hc, List.flatMap_map] at this
    exact this
  have hpA : (cols.map (fun o => (⟨o.pos, o.a⟩ : Opened))).map Opened.pos = cols.map (·.pos) := by
    rw [List.map_map]; rfl
  have hpH : (cols.map (fun o => (⟨o.pos, o.h⟩ : Opened))).map Opened.pos = cols.map (·.pos) := by
    rw [List.map_map]; rfl
  have hgl : (guard (([] : List UInt8) = [] ∧ ([] : List UInt8) = []) : Option Unit) = some () := by
    rw [guard, if_pos ⟨rfl, rfl⟩]; rfl
  have hgp : (guard ((cols.map (fun o => (⟨o.pos, o.a⟩ : Opened))).map Opened.pos = cols.map (·.pos) ∧
      (cols.map (fun o => (⟨o.pos, o.h⟩ : Opened))).map Opened.pos = cols.map (·.pos)) : Option Unit) = some () := by
    rw [guard, if_pos ⟨hpA, hpH⟩]; rfl
  unfold decodeTail
  simp only [Option.bind_eq_bind]
  rw [r8]
  dsimp only [Option.bind_some]
  rw [r9]
  dsimp only [Option.bind_some]
  rw [hgl]
  dsimp only [Option.bind_some]
  rw [hgp]
  dsimp only [Option.bind_some]
  rw [zipWith_old]

/-! ## 3. The decode of the encoder's bytes -/

section Dec

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- **The verifier re-run decodes the prover's own first rung**: on honest openings of the A and the H tree (any
stored levels), when the encoder succeeded, the decode of its bytes returns the encoder's rung. -/
theorem firstDecodeOC_enc (G : QB L → Dig) (tags : Role → MTag) (Gf : FirstGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) (b : List UInt8) (henc : (firstEncodeOC lo tags Gf aRoot hRoot p).run G = some b)
    (encA encH : List (Array Fp)) (saltsA saltsH : ℕ → Dig) (lvA lvH : List (Array Dig))
    (hrA : encA.length = Gf.a.lanes) (hrH : encH.length = Gf.h.lanes)
    (hok : ∀ o ∈ p.cols, OpenOk encA saltsA Gf.a lvA o.pos o.a ∧ OpenOk encH saltsH Gf.h lvH o.pos o.h) :
    (firstDecodeOC lo tags Gf aRoot hRoot b).run G = some p := by
  rw [firstEncodeOC_run] at henc
  obtain ⟨g1, g2, g3, a, hh, hpA, hpH, -, hbeq⟩ := firstEncodeR_packR lr (liftH G) tags Gf aRoot hRoot p b henc
  have hcA := packCandidate_of_packR lr _ _ _ _ _ a hpA
  have hcH := packCandidate_of_packR lr _ _ _ _ _ hh hpH
  have hxA := expand_of_packR lr _ _ _ _ _ a hpA
  have hxH := expand_of_packR lr _ _ _ _ _ hh hpH
  obtain ⟨limA, hLimA⟩ := limit_of_packCandidate _ _ _ hcA
  obtain ⟨limH, hLimH⟩ := limit_of_packCandidate _ _ _ hcH
  have hLimA' : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit Gf.a.checks Gf.a.lanes Gf.a.codeLog =
      .ok limA := hLimA
  have hLimH' : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit Gf.h.checks Gf.h.lanes Gf.h.codeLog =
      .ok limH := hLimH
  rw [List.all_eq_true] at g3
  have hws : ∀ o ∈ p.cols, wellSized Gf.a o.pos o.a = true ∧ wellSized Gf.h o.pos o.h = true := fun o ho =>
    Bool.and_eq_true _ _ ▸ g3 o ho
  set ps := p.cols.map (·.pos) with hps
  have hpsA : (p.cols.map fun o => (o.pos, o.a)).map Prod.fst = ps := by rw [List.map_map]; rfl
  have hpsH : (p.cols.map fun o => (o.pos, o.h)).map Prod.fst = ps := by rw [List.map_map]; rfl
  have hcA' := packCandidate_hcW encA saltsA Gf.a lvA limA hLimA' hrA (p.cols.map fun o => (o.pos, o.a))
    (by rw [List.length_map]; exact g1.2.1) fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hok o ho).1, sizes_of_wellSized _ _ _ (hws o ho).1⟩
  have hcH' := packCandidate_hcW encH saltsH Gf.h lvH limH hLimH' hrH (p.cols.map fun o => (o.pos, o.h))
    (by rw [List.length_map, g1.2.1, g1.1]) fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hok o ho).2, sizes_of_wellSized _ _ _ (hws o ho).2⟩
  rw [← flatMap_records, hpsA, hcA] at hcA'
  rw [← flatMap_records, hpsH, hcH] at hcH'
  cases hcA'
  cases hcH'
  have hm : canon p.fold.maskSum = true := (Bool.and_eq_true _ _ ▸ g2).1
  have hr : ∀ m ∈ p.fold.rounds, canon m.1 = true ∧ canon m.2 = true := by
    intro m hm'
    have h2 := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ g2).2 m hm'
    obtain ⟨x, y⟩ := m
    exact Bool.and_eq_true _ _ ▸ h2
  have hB : ∀ q ∈ ps, q < Gf.a.domain := fun q hq => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    exact (hok o ho).1.1
  have hlen : ps.length = Gf.a.checks := by rw [hps, List.length_map]; exact g1.2.1
  have hcl := codeLog_le_of_limit Gf.a limA hLimA'
  have hch := codeLog_le_of_limit Gf.h limH hLimH'
  have hdr := decodeHeader_hcW Gf g1.1 hcl p.w2Root p.fold hm hr g1.2.2 ps hlen hB
    encA encH saltsA saltsH lvA lvH hrA hrH
  rw [← hbeq] at hdr
  unfold firstDecodeOC
  rw [hdr]
  dsimp only
  rw [OC.run_bind, expandOCR_run, ← hcW_split, hxA]
  dsimp only [Except.toOption]
  rw [OC.run_bind, expandOCR_run, ← hcW_split, hxH]
  dsimp only [Except.toOption]
  show decodeTail Gf p.w2Root p.fold ps _ _ = some p
  rw [decodeTail_plain Gf g1.1 hcl hch p.w2Root p.fold p.cols g1.2.1 hws]

end Dec

/-! ## 4. Fixture and failure control -/

section NonVac

/-- A one-word column at position `0` of a depth-0 tree. -/
def b1EnCol : Col := ⟨[Fp.new 1], zeroDig, []⟩

/-- The one-lane depth-0 shape. -/
def b1EnShp : Shp := ⟨.a, 1, 1, 0, 1, 0⟩

/-- **Fixture**: the column passes the size guard, so it reads back (`wColOk_of_wellSized`). -/
theorem nv_ws : wellSized b1EnShp 0 b1EnCol = true := by decide +kernel

/-- **Failure control**: a column with one path level too many fails the guard. -/
theorem nv_ws_fail : wellSized b1EnShp 0 ⟨[Fp.new 1], zeroDig, [zeroDig]⟩ = false := by decide +kernel

/-- **Non-vacuity**: the honest column passes the size guard and reads back; the long path fails it. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Col
  premises c := c = b1EnCol
  honestAccepts c := (0 < 2 ^ b1EnShp.cols.depth ∧ WColOk b1EnShp.cols c) ∧
    wellSized b1EnShp 0 ⟨[Fp.new 1], zeroDig, [zeroDig]⟩ = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨b1EnCol, rfl, wColOk_of_wellSized b1EnShp 0 b1EnCol nv_ws, nv_ws_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Enc

