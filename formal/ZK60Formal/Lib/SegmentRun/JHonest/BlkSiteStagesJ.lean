/-
Item 4 of the J8 lane record, block `openingInput`, part 2 (at J's block): J's honest block loop's `A` and `H` claim
lists pass the block source map's `siteClaims shieldA` / `siteClaims shieldH`, so the block `openingInput` conjunct of
`CursorJGC.HonestCursorJG3.hBlkDet` holds (with `BlkBalJ.blk_openingInput_of_sites`).

* `recB_ah`, **`numTabs_pushed`** (a numbered slot's pushed `A` / `H` tables sit at consecutive sites from the running
  counts), `preS`, `preS_succ`, **`numProg_slotTabs`** (slot `s` of a numbered program), `preS_congr`, `getD_tabs_congr`.
* `extRoundB`, `extRoundB_numTabs`, `extRoundB_mem`; closed evaluations `rawExt_zero` (extension rounds below the schedule's
  extension counts) and **`preS_total`** (`111` `A` sites, `44` `H` sites); `rawProg_tabs`, `rawExt`.
* `preA`, `preH`, `pushedPrivs_mem`, `blk_slotShape_e`, `blk_defineS_eq`, `blk_logCols`;
  **`blk_slotSiteOk`** (every slot of block `k`, every accepted definition).
* **`blk_sites_J`**, **`blk_openingInput_J`**: premises `ShieldU1Run` (public fact) and the empty start; no new
  probability term.

Non-vacuity: the site counts at slot `23` are the layouts' `111` / `44`; failure control: before slot `22` the `A`
count is `110`, not the layout's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSiteJ
import ZK60Formal.Lib.SegmentRun.JHonest.ValCanonJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkBalJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkGhostJ
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueStagesJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSiteStagesJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Block.DefW16 ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs pushedPrivs_cm)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open private rawSlot_tabs_shieldU1 from ZK60Formal.BlockDefineW16Shield

/-! ## 1. The numbering -/

theorem recB_ah (sel : Option Lane) (p : Priv) (h : p.cm = Cm.a ∨ p.cm = Cm.h) : recB sel p = false := by
  cases sel with
  | none => rfl
  | some ln => rcases h with h | h <;> simp [recB, h, ZK60.J.Blk.ioLane]

/-- **The pushed `A` / `H` tables of a numbered slot sit at consecutive sites** from the running counts. -/
theorem numTabs_pushed (aB hB ioIn ioOut : ℕ) (ev : Sym → Fp2) (pub : ℕ → List Fp2) (sel : Option Lane) :
    ∀ (ts : List TabS) (ak hk pk : ℕ),
      (pushedPrivs sel .a ((numTabs aB hB ioIn ioOut ak hk pk ts).map (TabS.eval ev pub))).map Priv.maskRow =
          (List.range' ak (cmCountS .a ts)).map (fun j => aB + 2 * j) ∧
        (pushedPrivs sel .h ((numTabs aB hB ioIn ioOut ak hk pk ts).map (TabS.eval ev pub))).map Priv.maskRow =
          (List.range' hk (cmCountS .h ts)).map (fun j => hB + 2 * j)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | .eq _ _ :: ts, ak, hk, pk => numTabs_pushed aB hB ioIn ioOut ev pub sel ts ak hk pk
  | .pub _ :: ts, ak, hk, pk => numTabs_pushed aB hB ioIn ioOut ev pub sel ts ak hk (pk + 1)
  | .priv p :: ts, ak, hk, pk => by
    obtain ⟨ih1, ih2⟩ := numTabs_pushed aB hB ioIn ioOut ev pub sel ts (ak + (if p.cm = Cm.a then 1 else 0))
      (hk + (if p.cm = Cm.h then 1 else 0)) pk
    obtain ⟨cm, sl, lg, co, mr, er⟩ := p
    cases cm with
    | a =>
      have hr : recB sel (PrivS.eval ev (setRow aB hB ioIn ioOut ak hk ⟨Cm.a, sl, lg, co, mr, er⟩)) = false :=
        recB_ah sel _ (Or.inl rfl)
      simp only [numTabs, List.map_cons, TabS.eval, pushedPrivs, hr] at ih1 ih2 ⊢
      refine ⟨?_, ?_⟩
      · simp only [cmCountS, ite_true] at ih1 ⊢
        rw [show 1 + cmCountS Cm.a ts = cmCountS Cm.a ts + 1 by omega, List.range'_succ]
        simpa [PrivS.eval, setRow] using ih1
      · simp only [cmCountS] at ih2 ⊢
        simpa [PrivS.eval, setRow] using ih2
    | h =>
      have hr : recB sel (PrivS.eval ev (setRow aB hB ioIn ioOut ak hk ⟨Cm.h, sl, lg, co, mr, er⟩)) = false :=
        recB_ah sel _ (Or.inr rfl)
      simp only [numTabs, List.map_cons, TabS.eval, pushedPrivs, hr] at ih1 ih2 ⊢
      refine ⟨?_, ?_⟩
      · simp only [cmCountS] at ih1 ⊢
        simpa [PrivS.eval, setRow] using ih1
      · simp only [cmCountS, ite_true] at ih2 ⊢
        rw [show 1 + cmCountS Cm.h ts = cmCountS Cm.h ts + 1 by omega, List.range'_succ]
        simpa [PrivS.eval, setRow] using ih2
    | inp =>
      simp only [numTabs, List.map_cons, TabS.eval, pushedPrivs, cmCountS] at ih1 ih2 ⊢
      simpa [PrivS.eval, setRow] using And.intro ih1 ih2
    | out =>
      simp only [numTabs, List.map_cons, TabS.eval, pushedPrivs, cmCountS] at ih1 ih2 ⊢
      simpa [PrivS.eval, setRow] using And.intro ih1 ih2

/-- The running count of `cm` tables before slot `s`. -/
def preS (cm : Cm) (ss : List SlotS) (s : ℕ) : ℕ := ((ss.take s).map (fun t => cmCountS cm t.tabs)).sum

theorem preS_succ (cm : Cm) : ∀ (ss : List SlotS) (s : ℕ),
    preS cm ss (s + 1) = preS cm ss s + cmCountS cm (ss.getD s SlotS.empty).tabs
  | [], _ => by simp [preS, SlotS.empty, cmCountS]
  | t :: ss, 0 => by simp [preS]
  | t :: ss, s + 1 => by
    have ih := preS_succ cm ss s
    unfold preS at ih ⊢
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ] at ih ⊢
    rw [ih]
    omega

/-- **Slot `s` of a numbered program** is the raw slot numbered from the running counts. -/
theorem numProg_slotTabs (aB hB ioIn ioOut : ℕ) : ∀ (ss : List SlotS) (ak hk s : ℕ),
    ((numProg aB hB ioIn ioOut ak hk ss).getD s SlotS.empty).tabs =
      numTabs aB hB ioIn ioOut (ak + preS .a ss s) (hk + preS .h ss s) 0 (ss.getD s SlotS.empty).tabs
  | [], _, _, _ => rfl
  | t :: ss, ak, hk, 0 => by simp [numProg, numSlot, preS]
  | t :: ss, ak, hk, s + 1 => by
    have ih := numProg_slotTabs aB hB ioIn ioOut ss (ak + cmCountS .a t.tabs) (hk + cmCountS .h t.tabs) s
    simp only [numProg, List.getD_cons_succ]
    rw [ih]
    unfold preS
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem preS_congr (cm : Cm) : ∀ (ss₁ ss₂ : List SlotS) (s : ℕ), ss₁.map SlotS.tabs = ss₂.map SlotS.tabs →
    preS cm ss₁ s = preS cm ss₂ s
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, 0, _ => rfl
  | t₁ :: ss₁, t₂ :: ss₂, s + 1, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := preS_congr cm ss₁ ss₂ s h.2
    unfold preS at ih ⊢
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, h.1, ih]

theorem getD_tabs_congr : ∀ (ss₁ ss₂ : List SlotS) (s : ℕ), ss₁.map SlotS.tabs = ss₂.map SlotS.tabs →
    (ss₁.getD s SlotS.empty).tabs = (ss₂.getD s SlotS.empty).tabs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, 0, h => by simp only [List.map_cons, List.cons.injEq] at h; exact h.1
  | _ :: ss₁, _ :: ss₂, s + 1, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact getD_tabs_congr ss₁ ss₂ s h.2

/-! ## 2. The extension rounds -/

/-- Every private table's extension round is below `e`. -/
def extRoundB (e : ℕ) (ts : List TabS) : Bool := ts.all (fun t => match t with | .priv p => decide (p.extRound < e) | _ => true)

theorem extRoundB_numTabs (e aB hB ioIn ioOut : ℕ) : ∀ (ts : List TabS) (ak hk pk : ℕ),
    extRoundB e (numTabs aB hB ioIn ioOut ak hk pk ts) = extRoundB e ts
  | [], _, _, _ => rfl
  | .priv p :: ts, ak, hk, pk => by
    have ih := extRoundB_numTabs e aB hB ioIn ioOut ts (ak + (if p.cm = Cm.a then 1 else 0))
      (hk + (if p.cm = Cm.h then 1 else 0)) pk
    unfold extRoundB at ih ⊢
    simp only [numTabs, List.all_cons, ih]
    rfl
  | .pub _ :: ts, ak, hk, pk => by
    have ih := extRoundB_numTabs e aB hB ioIn ioOut ts ak hk (pk + 1)
    unfold extRoundB at ih ⊢
    simp only [numTabs, List.all_cons, ih]
  | .eq _ _ :: ts, ak, hk, pk => by
    have ih := extRoundB_numTabs e aB hB ioIn ioOut ts ak hk pk
    unfold extRoundB at ih ⊢
    simp only [numTabs, List.all_cons, ih]

theorem extRoundB_mem (e : ℕ) (ev : Sym → Fp2) (pub : ℕ → List Fp2) (ts : List TabS) (h : extRoundB e ts = true) (p : Priv)
    (hp : Tab.priv p ∈ ts.map (TabS.eval ev pub)) : p.extRound < e := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hp
  have htt := List.all_eq_true.mp h t ht
  cases t with
  | eq _ _ => cases he
  | pub _ => cases he
  | priv q =>
    cases he
    simpa [PrivS.eval] using htt

set_option maxRecDepth 16000 in
/-- **The raw block program's extension rounds** are below the schedule's extension counts (closed evaluation). -/
theorem rawExt_zero : (List.range 23).all (fun i =>
    extRoundB (W16R2.shieldSlots.getD i (0, 0, 0)).2.1 ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
/-- **The block's site counts**: `111` `A` sites, `44` `H` sites over the `23` slots (closed evaluation). -/
theorem preS_total : preS .a (rawProg (cfgShieldU1 0 0)) 23 = 111 ∧ preS .h (rawProg (cfgShieldU1 0 0)) 23 = 44 := by
  decide +kernel

theorem rawProg_len (c : W16Cfg) : (rawProg c).length = 23 := by
  unfold rawProg
  rw [List.length_map, List.length_range]

theorem rawProg_tabs (cnA cnM : ℕ) :
    (rawProg (cfgShieldU1 cnA cnM)).map SlotS.tabs = (rawProg (cfgShieldU1 0 0)).map SlotS.tabs := by
  unfold rawProg
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun s _ => rawSlot_tabs_shieldU1 cnA cnM s

theorem rawExt (cnA cnM i : ℕ) :
    extRoundB (W16R2.shieldSlots.getD i (0, 0, 0)).2.1 ((rawProg (cfgShieldU1 cnA cnM)).getD i SlotS.empty).tabs = true := by
  rw [getD_tabs_congr _ _ i (rawProg_tabs cnA cnM)]
  by_cases hi : i < 23
  · exact List.all_eq_true.mp rawExt_zero i (List.mem_range.mpr hi)
  · rw [List.getD_eq_default (rawProg (cfgShieldU1 0 0)) SlotS.empty (by rw [rawProg_len]; omega)]
    rfl

/-! ## 3. At J's block `k` -/

open ZK60.Exec.StageV
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.HonestShieldU1 (shdU1_layer)
open ZK60.ProtocolClassify (shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor proveLoop)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (blkP_eq)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign)
open ZK60.Lib.SegmentRun.JHonest.BlkSiteJ
open ZK60.Lib.SegmentRun.JHonest.BlockSources (shieldA shieldH siteClaims)

/-- The running `A` site count of J's block program before slot `i`. -/
def preA (i : ℕ) : ℕ := preS .a (rawProg (cfgShieldU1 0 0)) i

/-- The running `H` site count of J's block program before slot `i`. -/
def preH (i : ℕ) : ℕ := preS .h (rawProg (cfgShieldU1 0 0)) i

theorem pushedPrivs_mem (sel : Option Lane) (cm : Cm) :
    ∀ (ts : List Tab) (p : Priv), p ∈ pushedPrivs sel cm ts → Tab.priv p ∈ ts
  | [], _, h => by cases h
  | .eq _ _ :: ts, p, h => List.mem_cons_of_mem _ (pushedPrivs_mem sel cm ts p h)
  | .pub _ :: ts, p, h => List.mem_cons_of_mem _ (pushedPrivs_mem sel cm ts p h)
  | .priv q :: ts, p, h => by
    simp only [pushedPrivs, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rw [List.mem_singleton] at h
        subst h
        exact List.mem_cons_self
      · cases h
    · exact List.mem_cons_of_mem _ (pushedPrivs_mem sel cm ts p h)

theorem blk_slotShape_e (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (e i : ℕ) :
    slotShape (atLog ((cfgAlgs P).middle k).P e) i = W16R2.shieldSlots.getD i (0, 0, 0) := by
  show ((cfgAlgs P).middle k).P.geom.slots.getD i (0, 0, 0) = _
  rw [blkP_eq P hR k]
  rfl

theorem blk_defineS_eq (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (e : ℕ) :
    ∃ pubs, (atLog ((cfgAlgs P).middle k).P e).define =
      defineS (progW16 (cfgShieldU1 (shdU1_layer k.val k.isLt).cnA (shdU1_layer k.val k.isLt).cnM) P.ioIn P.ioOut)
        pubs :=
  ⟨_, by show ((cfgAlgs P).middle k).P.define = _; rw [blkP_eq P hR k]; rfl⟩

theorem blk_logCols (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ((cfgAlgs P).middle k).P.logCols = 14 := by
  rw [blkP_eq P hR k]
  rfl

theorem preA_succ (i : ℕ) (cnA cnM : ℕ) :
    preA (i + 1) - preA i = cmCountS .a ((rawProg (cfgShieldU1 cnA cnM)).getD i SlotS.empty).tabs := by
  unfold preA
  rw [preS_succ, getD_tabs_congr _ _ i (rawProg_tabs cnA cnM)]
  omega

theorem preH_succ (i : ℕ) (cnA cnM : ℕ) :
    preH (i + 1) - preH i = cmCountS .h ((rawProg (cfgShieldU1 cnA cnM)).getD i SlotS.empty).tabs := by
  unfold preH
  rw [preS_succ, getD_tabs_congr _ _ i (rawProg_tabs cnA cnM)]
  omega

/-- **J's block slots' site facts** (every slot, every accepted definition). -/
theorem blk_slotSiteOk (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (i : ℕ) :
    SlotSiteOk P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val)
      shieldA shieldH preA preH i := by
  intro hist t df hdf
  obtain ⟨pubs, hpe⟩ := blk_defineS_eq P hR k ((cfgAlgs P).middle k).P.endpointLogN
  rw [hpe] at hdf
  have htabs := congrArg SlotDef.tabs (defineS_ok hdf).2
  have hprog : ((progW16 (cfgShieldU1 (shdU1_layer k.val k.isLt).cnA (shdU1_layer k.val k.isLt).cnM) P.ioIn
      P.ioOut).getD i SlotS.empty).tabs = numTabs 2280 2516 P.ioIn P.ioOut (preA i) (preH i) 0
        ((rawProg (cfgShieldU1 (shdU1_layer k.val k.isLt).cnA (shdU1_layer k.val k.isLt).cnM)).getD i
          SlotS.empty).tabs := by
    unfold progW16
    rw [numProg_slotTabs, (dataRows_shieldU1 _ _).1, (dataRows_shieldU1 _ _).2, Nat.zero_add, Nat.zero_add,
      preS_congr .a _ _ i (rawProg_tabs _ _), preS_congr .h _ _ i (rawProg_tabs _ _)]
    rfl
  dsimp only at htabs
  rw [hprog] at htabs
  have hext : ∀ p, Tab.priv p ∈ df.tabs →
      p.extRound < (slotShape (atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i).2.1 := by
    intro p hp
    rw [blk_slotShape_e P hR k]
    rw [htabs] at hp
    exact extRoundB_mem _ _ _ _ (by rw [extRoundB_numTabs]; exact rawExt _ _ i) p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htabs, (numTabs_pushed 2280 2516 P.ioIn P.ioOut _ _ _ _ _ _ _).1, preA_succ i _ _, List.range'_eq_map_range,
      List.map_map]
    rfl
  · rw [htabs, (numTabs_pushed 2280 2516 P.ioIn P.ioOut _ _ _ _ _ _ _).2, preH_succ i _ _, List.range'_eq_map_range,
      List.map_map]
    rfl
  · intro p hp
    have hm := pushedPrivs_mem _ _ _ p hp
    have hcm := pushedPrivs_cm _ _ _ p hp
    exact ⟨Or.inl hcm, BlkRangeJ.privRange_a p (BlkRangeJ.defineS_range (BlkRangeJ.progW16_range _ _ _ _) hdf p hm) hcm,
      ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.defineS_al (ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.progW16_al _ _ _ _)
        hdf p hm, BlkGhostJ.priv_tabCanon hdf p hm, hext p hm⟩
  · intro p hp
    have hm := pushedPrivs_mem _ _ _ p hp
    have hcm := pushedPrivs_cm _ _ _ p hp
    exact ⟨Or.inr hcm, BlkRangeJ.privRange_h p (BlkRangeJ.defineS_range (BlkRangeJ.progW16_range _ _ _ _) hdf p hm) hcm,
      ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.defineS_al (ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.progW16_al _ _ _ _)
        hdf p hm, BlkGhostJ.priv_tabCanon hdf p hm, hext p hm⟩

/-- **The block site maps accept J's honest block loop's claim lists** (from an empty start). -/
theorem blk_sites_J (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (hR : ShieldU1Run P.statement) (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1)) :
    (∃ sa, siteClaims shieldA cur1.acc.claims.a = some sa) ∧ (∃ sh, siteClaims shieldH cur1.acc.claims.h = some sh) := by
  obtain ⟨iA, lA, iH, lH⟩ := loop_siteAt P.H _ _ _ _ smp.prepared (.block k.val) b g a shieldA shieldH rfl rfl
    (blk_logCols P hR k) preA preH (fun i => by unfold preA; rw [preS_succ]; omega)
    (fun i => by unfold preH; rw [preS_succ]; omega) (blk_slotSiteOk P hR k) 23 0 cur0 cur1 slots
    (by rw [hc0]; exact siteAt_nil _) (by rw [hc0]; rfl) (by rw [hc0]; exact siteAt_nil _) (by rw [hc0]; rfl) hl
  have hD : (cfgAlgs P).blockSlot smp k = ClaimTrueJ.csD ((cfgAlgs P).middle k).P
      (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val) (jBlkAssign smp k)
      (ConcreteSlots.scheduledPlane smp.prepared (.block k.val)) (smp.middle k).mask := by
    funext ix pair
    rfl
  rw [hD] at hl
  obtain ⟨hvA, hvH, -, -⟩ := ValCanonJ.loop_valCanon P.H _ _ _ _ _ _ smp.prepared _ b g a 23 0 cur0 cur1 slots hc0 hl
  exact ⟨siteClaims_of shieldA _ (by rw [lA, Nat.zero_add]; exact preS_total.1) iA hvA,
    siteClaims_of shieldH _ (by rw [lH, Nat.zero_add]; exact preS_total.2) iH hvH⟩

/-- **J's block `openingInput` returns** on the honest block loop's claims (the `hBlkDet` conjunct of
`CursorJGC.HonestCursorJG3`). Premises: `ShieldU1Run` (public fact) and the empty start. -/
theorem blk_openingInput_J (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (hR : ShieldU1Run P.statement) (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1)) :
    ∃ src va vh, OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh) := by
  obtain ⟨⟨sa, ha⟩, ⟨sh, hh⟩⟩ := blk_sites_J P smp hR k b g a cur0 cur1 slots hc0 hl
  exact BlkBalJ.blk_openingInput_of_sites P hR k _ _ sa sh ha hh

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the running site counts after the `23` slots, equal to the layouts' `111` / `44`. Failure
control: after `22` slots the `A` count is `110`, not the layout's (the last slot's site is counted). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ × ℕ
  premises x := x = (preA 23, preH 23)
  honestAccepts x := x.1 = shieldA.count ∧ x.2 = shieldH.count ∧ preA 22 = 110

set_option maxRecDepth 16000 in
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, preS_total.1, preS_total.2, ?_⟩
  unfold preA
  decide +kernel

end ZK60.Lib.SegmentRun.JHonest.BlkSiteStagesJ
