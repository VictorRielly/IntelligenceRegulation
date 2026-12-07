/-
The slot claims of a selected IO slot succeed at the installed definitions (FINDING 3, route (b)).

`HonestSampleDetOk`'s `jSlotClaims` clause asked success at every slot definition, which fails at a selected lane
(`HonestTreeBridge.jSlotClaims_forall_df_false`). The covers use the clause only at the definition the stage's own
`define` returned (`OwnedSlotRefusal.jStSlotProve_refuses`). This module proves it there, for every history and draw
vector, at the three installed stages.

1. `IoRecordable`, `jSlotClaims_ok_of_recordable`: `jSlotClaims` with a selected lane succeeds on a table list whose
   IO private tables hold one slice and have a cube log below `2^32`, whatever `rho`, `es`, `terms` and claims.
2. The slot builder keeps `IoRecordable` (`SBTr`, the builder's Hoare triple of `RunCoverDefine`):
   `incDefQZC_recordable` (IN-C slot 1), `outcDefIO_recordable` (OUT-C slot 0), given the IO cube log below `2^32`.
3. `progW16_io_recordable`: the W16 block program's IO slots (21, 22) evaluate to recordable tables.
4. At J: `inc_sel_claims_ok`, `outc_sel_claims_ok`, `blk_sel_claims_ok`: at a selected slot, every definition the
   installed `define` returns passes `jSlotClaims`. No premise beyond the instance's own `hEmbFold` (IN-C).
5. Non-vacuity; failure fixture: a two-slice IO table is refused and is not `IoRecordable`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base
import ZK60Formal.RunCoverDefine
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.SlotClaimsHonest

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify (SBTr sbTr_bind sbTr_pure rc_pushT_run rc_shape_ok rc_ioT_run sbTr_forIn ex_bind_ok_iff)

/-! ## 1. `jSlotClaims` on recordable tables -/

/-- Every private table on an IO commitment holds exactly one slice and has a cube log below `2^32`. -/
def IoRecordable (tabs : List Tab) : Prop :=
  ∀ p, Tab.priv p ∈ tabs → (ioLane p.cm).isSome = true → (∃ o c, p.slices = [(o, c)]) ∧ p.log < 2 ^ 32

theorem ioRecordable_nil : IoRecordable [] := fun _ h => by cases h

theorem recordOf_some_of (p : Priv) (point : List Fp2) (cd cm value : Fp2)
    (hs : ∃ o c, p.slices = [(o, c)]) (hl : p.log < 2 ^ 32) : ∃ tc, recordOf p point cd cm value = some tc := by
  obtain ⟨o, c, hs⟩ := hs
  simp only [recordOf, ZK60.J.record, hs, List.map_cons, List.map_nil, hl, ↓reduceIte, Option.some.injEq,
    exists_eq']

/-- **`jSlotClaims` succeeds on recordable tables**, for every selected lane, point data and claims. -/
theorem jSlotClaims_ok_of_recordable (P : BlockParams) (lane : Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)), IoRecordable tabs →
      ∃ cl' rs', jSlotClaims P (some lane) rho es terms tabs k cl rs = .ok (cl', rs')
  | [], _, cl, rs, _ => ⟨cl, rs, rfl⟩
  | .priv p :: ts, k, cl, rs, h => by
    have hts : IoRecordable ts := fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hl : ioLane p.cm = some lane
    · obtain ⟨hs, hlog⟩ := h p (List.mem_cons.mpr (Or.inl rfl)) (by rw [hl]; rfl)
      obtain ⟨tc, htc⟩ := recordOf_some_of p (ZK60.Exec.Block.claimPoint p rho) (ZK60.Exec.Block.oneMinusProd es)
        (ZK60.Exec.Block.maskCoef es p.extRound) (terms.getD k Fp2.zero) hs hlog
      obtain ⟨cl', rs', h'⟩ := jSlotClaims_ok_of_recordable P lane rho es terms ts (k + 1) cl (rs ++ [(lane, tc)]) hts
      exact ⟨cl', rs', by simp only [jSlotClaims, hl, ↓reduceIte, htc]; exact h'⟩
    · obtain ⟨cl', rs', h'⟩ := jSlotClaims_ok_of_recordable P lane rho es terms ts (k + 1)
        (cl.push p.cm (buildClaim P p (ZK60.Exec.Block.claimPoint p rho) (ZK60.Exec.Block.oneMinusProd es)
          (ZK60.Exec.Block.maskCoef es p.extRound) (terms.getD k Fp2.zero))) rs hts
      exact ⟨cl', rs', by simp only [jSlotClaims, hl, ↓reduceIte]; exact h'⟩
  | .pub _ :: ts, k, cl, rs, h =>
    jSlotClaims_ok_of_recordable P lane rho es terms ts k cl rs (fun q hq => h q (List.mem_cons_of_mem _ hq))
  | .eq _ _ :: ts, k, cl, rs, h =>
    jSlotClaims_ok_of_recordable P lane rho es terms ts k cl rs (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ## 2. The slot builder keeps the tables recordable -/

/-- The builder's state has recordable tables. -/
def IoInv (b : SBS) : Prop := IoRecordable b.tabs

theorem ioRecordable_snoc {ts : List Tab} {t : Tab} (h : IoRecordable ts)
    (ht : ∀ p, t = .priv p → (ioLane p.cm).isSome = true → (∃ o c, p.slices = [(o, c)]) ∧ p.log < 2 ^ 32) :
    IoRecordable (ts ++ [t]) := by
  intro p hp hio
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp hio
  · exact ht p (List.mem_singleton.mp hp).symm hio

theorem ioTr_pushT (t : Tab)
    (ht : ∀ p, t = .priv p → (ioLane p.cm).isSome = true → (∃ o c, p.slices = [(o, c)]) ∧ p.log < 2 ^ 32) :
    SBTr IoInv (pushT t) (fun _ => IoInv) := by
  intro b a b' hb h
  rw [rc_pushT_run] at h
  have h' := (Prod.mk.inj (Except.ok.inj h)).2
  subst h'
  exact ioRecordable_snoc hb ht

theorem ioTr_eqT (point : List Fp2) (start : ℕ) : SBTr IoInv (eqT point start) (fun _ => IoInv) :=
  ioTr_pushT _ (fun _ h => by cases h)

theorem ioTr_pubT (v : List Fp2) : SBTr IoInv (pubT v) (fun _ => IoInv) :=
  ioTr_pushT _ (fun _ h => by cases h)

theorem ioTr_aSliceT (L : Lay) (slot off log : ℕ) (coords : List Coord) :
    SBTr IoInv (aSliceT L slot off log coords) (fun _ => IoInv) := by
  intro b a b' hb h
  obtain ⟨r, -, rfl⟩ := rc_shape_ok (fun b => L.aSite slot b.ak) (fun b => { b with ak := b.ak + 1 })
    (fun _ r => .priv ⟨.a, [(off, Fp2.one)], log, coords, r, 0⟩) b a b' h
  exact ioRecordable_snoc hb (fun p hp hio => by cases hp; simp [ioLane] at hio)

theorem ioTr_aAtT (L : Lay) (slot plane : ℕ) (coords : List Coord) :
    SBTr IoInv (aAtT L slot plane coords) (fun _ => IoInv) :=
  ioTr_aSliceT L slot _ _ coords

theorem ioTr_aT (L : Lay) (slot plane : ℕ) : SBTr IoInv (aT L slot plane) (fun _ => IoInv) :=
  ioTr_aSliceT L slot _ _ _

theorem ioTr_hT (L : Lay) (slot plane : ℕ) : SBTr IoInv (hT L slot plane) (fun _ => IoInv) := by
  intro b a b' hb h
  obtain ⟨r, -, rfl⟩ := rc_shape_ok (fun b => L.hSite slot b.hk) (fun b => { b with hk := b.hk + 1 })
    (fun _ r => .priv ⟨.h, [((L.hOff plane).1, Fp2.one), ((L.hOff plane).2, fp2U)], L.hLog.getD plane 0,
      rhoC 0 (L.hLog.getD plane 0), r, 0⟩) b a b' h
  exact ioRecordable_snoc hb (fun p hp hio => by cases hp; simp [ioLane] at hio)

theorem ioTr_ioT (cm : Cm) (log : ℕ) (coords : List Coord) (maskRow : ℕ) (hlog : log < 2 ^ 32) :
    SBTr IoInv (ioT cm log coords maskRow) (fun _ => IoInv) := by
  intro b a b' hb h
  rw [rc_ioT_run] at h
  have h' := (Prod.mk.inj (Except.ok.inj h)).2
  subst h'
  exact ioRecordable_snoc hb (fun p hp _ => by cases hp; exact ⟨⟨0, Fp2.one, rfl⟩, hlog⟩)

theorem ioTr_finishT (L : Lay) (slot : ℕ) (poly : List Fp2 → Fp2) (hosted : List (ℕ × Fp2)) :
    SBTr IoInv (finishT L slot poly hosted) (fun df _ => IoRecordable df.tabs) := by
  intro b df b' hb h
  unfold finishT at h
  rw [StateT.run_bind] at h
  obtain ⟨⟨b1, b2⟩, h1, h2⟩ := (ex_bind_ok_iff _ _ _).mp h
  rw [StateT.run_get] at h1
  have e1 : (b, b) = (b1, b2) := Except.ok.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  simp only at h2
  split_ifs at h2 with hc
  · cases h2
  · rw [StateT.run_pure] at h2
    have e2 := (Prod.mk.inj (Except.ok.inj h2)).1
    subst e2
    exact hb

/-- A built definition is recordable when its program keeps the builder's tables recordable. -/
theorem ioRecordable_of_build {m : SBM SlotDef} (hm : SBTr IoInv m (fun df _ => IoRecordable df.tabs))
    {df : SlotDef} (h : build m = .ok df) : IoRecordable df.tabs := by
  unfold build at h
  cases hr : m.run {} with
  | error e =>
    rw [hr] at h
    cases h
  | ok p =>
    rw [hr] at h
    have h' : p.1 = df := Except.ok.inj h
    subst h'
    exact hm {} p.1 p.2 ioRecordable_nil hr

attribute [local irreducible] pushT eqT pubT aSliceT aAtT aT hT ioT finishT

/-- One step of the walk through a slot definition's builder program (the IO cube log bound from the context). -/
macro "io_sb_walk" : tactic => `(tactic| repeat' (first
  | exact ioTr_finishT _ _ _ _
  | exact sbTr_pure _
  | refine sbTr_bind (ioTr_eqT _ _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_pubT _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_aT _ _ _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_aAtT _ _ _ _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_aSliceT _ _ _ _ _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_hT _ _ _) (fun _ => ?_)
  | refine sbTr_bind (ioTr_ioT _ _ _ _ (by assumption)) (fun _ => ?_)
  | refine sbTr_bind (sbTr_forIn _ (fun _ _ => ?_) _ _) (fun _ => ?_)))

/-- **IN-C slot 1 (the query zero-check, the `Out` lane's slot)**: its definitions are recordable. -/
theorem incDefQZC_recordable (I : IncPub) (G : IncGeo) (cx : IncCtx) (dr : List Fp2) (df : SlotDef)
    (hlog : I.bInLog < 2 ^ 32) (h : incDefQZC I G cx dr = .ok df) : IoRecordable df.tabs := by
  unfold incDefQZC at h
  obtain ⟨mu, -, h⟩ := (ex_bind_ok_iff _ _ _).mp h
  obtain ⟨zeta, -, h⟩ := (ex_bind_ok_iff _ _ _).mp h
  exact ioRecordable_of_build (by io_sb_walk) h

/-- **OUT-C slot 0 (the `In` lane's slot)**: its definitions are recordable. -/
theorem outcDefIO_recordable (O : OutcPub) (G : OutcGeo) (dr : List Fp2) (df : SlotDef)
    (hlog : O.bOutLog < 2 ^ 32) (h : outcDefIO O G dr = .ok df) : IoRecordable df.tabs :=
  ioRecordable_of_build (by io_sb_walk) h

/-! ## 3. The W16 block program's IO slots -/

/-- Every IO private table of a symbolic table list has one slice and a cube log below `2^32`. -/
def IoRecS (ts : List TabS) : Prop :=
  ∀ p, TabS.priv p ∈ ts → (ioLane p.cm).isSome = true → p.slices.length = 1 ∧ p.log < 2 ^ 32

private theorem exists_of_length_one {α : Type} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => by cases h
  | _ :: _ :: _, h => by simp at h

theorem ioRecordable_eval (ev : Sym → Fp2) (pub : ℕ → List Fp2) (ts : List TabS) (h : IoRecS ts) :
    IoRecordable (ts.map (TabS.eval ev pub)) := by
  intro q hq hio
  obtain ⟨t, ht, hte⟩ := List.mem_map.mp hq
  cases t with
  | eq _ _ => simp [TabS.eval] at hte
  | pub _ => simp [TabS.eval] at hte
  | priv p =>
    simp only [TabS.eval, Tab.priv.injEq] at hte
    subst hte
    obtain ⟨hl, hlog⟩ := h p ht hio
    obtain ⟨x, hx⟩ := exists_of_length_one hl
    refine ⟨⟨x.1, if x.2 then fp2U else Fp2.one, ?_⟩, hlog⟩
    show p.slices.map _ = _
    rw [hx]
    rfl

theorem ioRecS_numTabs (aB hB ioIn ioOut : ℕ) :
    ∀ (ak hk pk : ℕ) (ts : List TabS), IoRecS ts → IoRecS (DefW16.numTabs aB hB ioIn ioOut ak hk pk ts)
  | _, _, _, [], _ => fun _ hp => by simp [DefW16.numTabs] at hp
  | ak, hk, pk, .priv p :: ts, h => by
    intro q hq hio
    simp only [DefW16.numTabs, List.mem_cons, TabS.priv.injEq] at hq
    rcases hq with rfl | hq
    · exact h p (List.mem_cons.mpr (Or.inl rfl)) hio
    · exact ioRecS_numTabs aB hB ioIn ioOut _ _ pk ts (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq hio
  | ak, hk, pk, .pub _ :: ts, h => by
    intro q hq hio
    simp only [DefW16.numTabs, List.mem_cons, reduceCtorEq, false_or] at hq
    exact ioRecS_numTabs aB hB ioIn ioOut ak hk (pk + 1) ts (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq hio
  | ak, hk, pk, .eq _ _ :: ts, h => by
    intro q hq hio
    simp only [DefW16.numTabs, List.mem_cons, reduceCtorEq, false_or] at hq
    exact ioRecS_numTabs aB hB ioIn ioOut ak hk pk ts (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq hio

theorem ioRecS_numProg (aB hB ioIn ioOut : ℕ) :
    ∀ (ak hk : ℕ) (ss : List SlotS) (s : ℕ), IoRecS (ss.getD s SlotS.empty).tabs →
      IoRecS ((DefW16.numProg aB hB ioIn ioOut ak hk ss).getD s SlotS.empty).tabs
  | _, _, [], _, h => by simpa only [DefW16.numProg] using h
  | ak, hk, x :: ss, 0, h => by
    simp only [DefW16.numProg, List.getD_cons_zero] at h ⊢
    exact ioRecS_numTabs aB hB ioIn ioOut ak hk 0 x.tabs h
  | ak, hk, x :: ss, s + 1, h => by
    simp only [DefW16.numProg, List.getD_cons_succ] at h ⊢
    exact ioRecS_numProg aB hB ioIn ioOut _ _ ss s h

/-- The W16 block program's IO slots (21: `In`, 22: `Out`): one IO table, one slice, the `D` domain's cube log. -/
theorem rawSlot_io_recS (c : DefW16.W16Cfg) (hlog : c.sh.logs .D < 2 ^ 32) (s : ℕ) (hs : s = 21 ∨ s = 22) :
    IoRecS (DefW16.rawSlot c s).tabs := by
  intro p hp hio
  rcases hs with rfl | rfl
  · change TabS.priv p ∈ [TabS.eq _ 0, DefW16.aPlane c _, DefW16.epTab c .inp] at hp
    simp only [DefW16.aPlane, DefW16.aTab, DefW16.epTab, List.mem_cons, TabS.priv.injEq, reduceCtorEq, false_or,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp [ioLane] at hio
    · exact ⟨rfl, hlog⟩
  · change TabS.priv p ∈ [TabS.eq _ 0, DefW16.aPlane c _, DefW16.epTab c .out] at hp
    simp only [DefW16.aPlane, DefW16.aTab, DefW16.epTab, List.mem_cons, TabS.priv.injEq, reduceCtorEq, false_or,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp [ioLane] at hio
    · exact ⟨rfl, hlog⟩

theorem progW16_io_recS (c : DefW16.W16Cfg) (hlog : c.sh.logs .D < 2 ^ 32) (ioIn ioOut s : ℕ)
    (hs : s = 21 ∨ s = 22) : IoRecS ((DefW16.progW16 c ioIn ioOut).getD s SlotS.empty).tabs := by
  unfold DefW16.progW16
  refine ioRecS_numProg _ _ ioIn ioOut 0 0 _ s ?_
  have hlt : s < ZK60.Exec.Slot.W16R2.nSlots := by rcases hs with rfl | rfl <;> decide
  have hget : (DefW16.rawProg c).getD s SlotS.empty = DefW16.rawSlot c s := by
    rw [DefW16.rawProg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    rfl
  rw [hget]
  exact rawSlot_io_recS c hlog s hs

/-! ## 4. At J: every definition the installed `define` returns at a selected slot passes `jSlotClaims` -/

section AtJ

open ZK60.Sound ZK60.Circuit
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base

/-- **IN-C (FINDING 3 at the reachable definition)**: at the selected slot, every definition the installed IN-C
`define` returns (any challenge vector `ch`, IO width `e`, history and draws) passes `jSlotClaims`. -/
theorem inc_sel_claims_ok (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (ch : List Fp2) (e i : ℕ) (lane : Lane) (hsel : jIncSel i = some lane) (hist : Hist) (dr : List Fp2)
    (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch)) e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  refine jSlotClaims_ok_of_recordable Q lane rho es terms df.tabs 0 cl [] ?_
  have hi : i = 1 := by
    by_cases h1 : i = 1
    · exact h1
    · rw [jIncSel, ite_eq_right h1] at hsel
      cases hsel
  subst hi
  have hvi : inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
    unfold inInstanceV cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig
    dsimp only
    rw [hEmb]
  rw [hvi] at hdf
  change StageV.incDefQZC (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp))
      (shdP_incGeo P.inRow) (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch)
      dr = .ok df at hdf
  refine incDefQZC_recordable _ _ _ dr df ?_ hdf
  show Nat.log2 (128 * 4096) < 2 ^ 32
  rw [show 128 * 4096 = 2 ^ 19 by norm_num, Nat.log2_two_pow]
  norm_num

/-- **OUT-C (FINDING 3 at the reachable definition)**: at the selected slot, every definition the installed OUT-C
`define` returns passes `jSlotClaims`. -/
theorem outc_sel_claims_ok (P : NativeWiring.ShieldInstance) (e i : ℕ) (lane : Lane)
    (hsel : jOutcSel i = some lane) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (StageV.atLog (outInstanceV P).bp e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  refine jSlotClaims_ok_of_recordable Q lane rho es terms df.tabs 0 cl [] ?_
  have hi : i = 0 := by
    by_cases h0 : i = 0
    · exact h0
    · rw [jOutcSel, ite_eq_right h0] at hsel
      cases hsel
  subst hi
  change StageV.outcDefIO (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) (shdP_outcGeo P.outRow)
    dr = .ok df at hdf
  refine outcDefIO_recordable _ _ dr df ?_ hdf
  show Nat.log2 (128 * 4096) < 2 ^ 32
  rw [show 128 * 4096 = 2 ^ 19 by norm_num, Nat.log2_two_pow]
  norm_num

/-- The installed block define is the W16 block program's (the case split of `blkDefine_refuses_sites`). -/
theorem blk_define_eq (P : NativeWiring.ShieldInstance) (k : Fin blocks) (i : ℕ) (hist : Hist) (dr : List Fp2) :
    ∃ cnA cnM ioIn ioOut pubs,
      ((cfgAlgs P).middle k).P.define i hist dr =
        defineS (DefW16.progW16 (Join.W16U1.cfgU1 cnA cnM) ioIn ioOut) pubs i hist dr := by
  unfold cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig TowerBackend.blockVerifier
    J.Blk.jParamsV2 J.Run.jPk J.Run.jNoLeg shdU1_Pk0
  dsimp only
  cases h1 : RunShape.ShieldU1.shieldExportU1[min k.val 25]? with
  | none => exact ⟨_, _, _, _, _, rfl⟩
  | some Ly =>
    cases h2 : P.statement.blks[min k.val 25]? with
    | none => exact ⟨_, _, _, _, _, rfl⟩
    | some b =>
      dsimp only
      by_cases hcal : b.cal = shieldCal Ly
      · rw [dite_eq_left hcal]; exact ⟨_, _, _, _, _, rfl⟩
      · rw [dite_eq_right hcal]; exact ⟨_, _, _, _, _, rfl⟩

/-- **Block `k` (FINDING 3 at the reachable definition)**: at a selected IO slot, every definition the installed block
`define` returns passes `jSlotClaims`. -/
theorem blk_sel_claims_ok (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e i : ℕ) (lane : Lane)
    (hsel : selected k.val i = some lane) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (StageV.atLog ((cfgAlgs P).middle k).P e).define i hist dr = .ok df)
    (Q : BlockParams) (rho es terms : List Fp2) (cl : Claims4) :
    ∃ cl' rs', jSlotClaims Q (some lane) rho es terms df.tabs 0 cl [] = .ok (cl', rs') := by
  refine jSlotClaims_ok_of_recordable Q lane rho es terms df.tabs 0 cl [] ?_
  have hs : i = 21 ∨ i = 22 := by
    unfold selected at hsel
    by_cases h1 : i = scIoIn ∧ ((Stage.block k.val).site .input).isSome = true
    · exact Or.inl h1.1
    · rw [ite_eq_right h1] at hsel
      by_cases h2 : i = scIoOut ∧ ((Stage.block k.val).site .output).isSome = true
      · exact Or.inr h2.1
      · rw [ite_eq_right h2] at hsel
        cases hsel
  obtain ⟨cnA, cnM, ioIn, ioOut, pubs, hdefEq⟩ := blk_define_eq P k i hist dr
  change ((cfgAlgs P).middle k).P.define i hist dr = .ok df at hdf
  rw [hdefEq] at hdf
  obtain ⟨-, rfl⟩ := defineS_ok hdf
  exact ioRecordable_eval _ _ _ (progW16_io_recS _
    (show ZK60.Exec.Slot.W16R2.shShieldW16U1.logs .D < 2 ^ 32 by decide) ioIn ioOut i hs)

end AtJ

/-! ## 5. Non-vacuity and failure fixture -/

/-- One `Out` table with one slice. -/
def fxRecOne : List Tab := [.priv ⟨.out, [(0, Fp2.one)], 3, [], 0, 0⟩]

/-- One `Out` table with two slices. -/
def fxRecTwo : List Tab := [.priv ⟨.out, [(0, Fp2.one), (1, Fp2.one)], 3, [], 0, 0⟩]

/-- Failure fixture: the selected lane's table with two slices is refused, and it is not recordable. -/
theorem fxTwo_refused (P : BlockParams) :
    (∃ e, jSlotClaims P (some .output) [] [] [] fxRecTwo 0 {} [] = .error e) ∧ ¬ IoRecordable fxRecTwo := by
  refine ⟨⟨_, rfl⟩, fun h => ?_⟩
  obtain ⟨⟨o, c, hs⟩, -⟩ := h _ (List.mem_cons.mpr (Or.inl rfl)) rfl
  simp at hs

/-- Non-vacuity: a recordable one-slice `Out` table passes `jSlotClaims` at every block parameter set. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises ts := IoRecordable ts
  honestAccepts ts := ∀ P : BlockParams, ∃ cl' rs', jSlotClaims P (some .output) [] [] [] ts 0 {} [] = .ok (cl', rs')

theorem fxOne_recordable : IoRecordable fxRecOne := by
  intro p hp _
  simp only [fxRecOne, List.mem_cons, List.mem_nil_iff, or_false, Tab.priv.injEq] at hp
  subst hp
  exact ⟨⟨0, Fp2.one, rfl⟩, by norm_num⟩

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxRecOne, fxOne_recordable, fun P => jSlotClaims_ok_of_recordable P .output [] [] [] fxRecOne 0 {} [] fxOne_recordable⟩

end ZK60.Lib.SegmentRun.JHonest.SlotClaimsHonest
