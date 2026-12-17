/-
Route (b1), piece [D], the ordinals of a block's answer-read site claims: at the deployed rule-lr block record,
`ords shieldA (blkSelC ..).ac = List.range 111` and `ords shieldH (blkSelC ..).hc = List.range 44` whenever the block's
source map accepts (`BlkSelOk`). So the census's pair placement (`ZkSDBCen.pairsOf` at the ordinals) is the run's
(site `i`'s pair at ordinal `i`), the fact the run's words need.

* `privC0_lt`, **`ord_built`**: an accepted built claim's ordinal is its table's reserved pair `(maskRow - dataRows) / 2`
  (from `BlkDotJ.oneSite_facts` and `buildClaim_parts`; no challenge or value premise);
* `rowsV` (v1 block record, ANY history and draws: the pushed `A` / `H` tables' rows are the slot's consecutive sites
  from `preA` / `preH`, as in `BlkSiteStagesJ.blk_slotSiteOk`), `cfgR_middle`, `defineR`, `logColsR` (the rule-lr
  record through `BlkSwapRJ`'s single-sided normal forms and symbolic swap), **`rowsR`**;
* `OrdIs`, `OrdInv` (the claims' ordinals strictly increase and stay below a bound), `ordIs_built`, `ordInv_append`,
  **`loopCl_ord`** (through `ZkSDBSel.loopCl`, every slot, accepted or not);
* `sorted_range`, **`ords_range`** (a strictly increasing list of `count` ordinals below `count` that `siteClaims`
  accepted is `range count`);
* **`blkSelAt_ords`**, **`blkSelC_ords`**, **`blkSelOf_ords`** (the deployed reader, premise `BlkSelOk`, which
  `ZkSDBSel.blkSelOf_ok` gives on `jAccepts`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `[0, 1, 2]` is strictly increasing below `3` and is `range 3`; failure
control: `[0, 2]` is strictly increasing below `3` but not `range 2` (the bound `count` is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDBRaw
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSiteStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSwapRJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDBOrd

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Block.DefW16 ZK60.J ZK60.J.Run ZK60.Exec.StageV
open ZK60.HonestShieldU1 (shdU1_layer)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout siteClaims shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (Built pushedPrivs pushedPrivs_cm jSlotClaims_built)
open ZK60.Lib.SegmentRun.JHonest.BlkSiteStagesJ (preA preH preS_succ preS_total blk_defineS_eq blk_logCols
  numProg_slotTabs preS_congr rawProg_tabs numTabs_pushed preA_succ preH_succ)
open ZK60.Lib.SegmentRun.JHonest.BlkSwapRJ (blkPR_nf blkQR_define blkBpR_swap)
open ZK60.Lib.SegmentRun.JHonest.SlotSwapRJ (swapV)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (cfgAlgsRC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSite (ordOf ords mapM_isSome)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (BlkSel BlkSelOk sel_facts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBSel (stepCl loopCl blkClAt blkSelAt blkSelC blkSelOf)
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. The ordinal of an accepted built claim -/

theorem privC0_lt (P : BlockParams) (p : Priv) : privC0 P p < 2 ^ rowLog P p.cm := by
  unfold privC0
  split_ifs
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

/-- **An accepted built claim's ordinal is its table's reserved pair** (row log `14`, legacy log `14`). -/
theorem ord_built (g : SourceLayout) (hg : g.legacyLog = 14) (P : BlockParams) (p : Priv)
    (hrl : rowLog P p.cm = 14) (pt : List Fp2) (cd cm v : Fp2) {o : ℕ} {ts : List TermJ} {x : Fp2}
    (h : oneSite g (buildClaim P p pt cd cm v) = some (o, ts, x)) : o = (p.maskRow - g.dataRows) / 2 := by
  obtain ⟨data, re, im, tss, col, hparts, -, -, -, -, -, hre, -, hfit, -⟩ := BlkDotJ.oneSite_facts g h
  rw [buildClaim_parts] at hparts
  obtain ⟨-, h2⟩ := List.append_inj' hparts rfl
  have hoff : re.offset = p.maskRow * 2 ^ rowLog P p.cm + privC0 P p := by
    rw [← (List.cons.inj h2).1]
  have hc0 := privC0_lt P p
  rw [hrl] at hoff hc0
  have hW : g.legacyWidth = 16384 := by unfold SourceLayout.legacyWidth; rw [hg]; rfl
  have hMW : g.messageWords = g.dataRows * 16384 := by unfold SourceLayout.messageWords; rw [hW]
  rw [hW, hMW, hoff] at hre
  rw [hW] at hfit
  have hpos : 0 < 2 ^ re.logSize := Nat.two_pow_pos _
  rw [show (2 : ℕ) ^ 14 = 16384 from rfl] at hre hc0
  omega

/-! ## 2. The rows of a block slot's pushed tables, any history and draws -/

/-- **v1 block `k`'s slot `i`**: at every accepted definition (any history, any draws) the pushed `A` / `H` tables'
rows are the slot's consecutive sites from `preA i` / `preH i`. -/
theorem rowsV (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (e i : ℕ)
    {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (hdf : (atLog ((cfgAlgs P).middle k).P e).define i hist dr = .ok df) :
    (pushedPrivs (Blk.selected k.val i) .a df.tabs).map Priv.maskRow =
        (List.range (preA (i + 1) - preA i)).map (fun j => shieldA.dataRows + 2 * (preA i + j)) ∧
      (pushedPrivs (Blk.selected k.val i) .h df.tabs).map Priv.maskRow =
        (List.range (preH (i + 1) - preH i)).map (fun j => shieldH.dataRows + 2 * (preH i + j)) := by
  obtain ⟨pubs, hpe⟩ := blk_defineS_eq P hR k e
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
  refine ⟨?_, ?_⟩
  · rw [htabs, (numTabs_pushed 2280 2516 P.ioIn P.ioOut _ _ _ _ _ _ _).1, preA_succ i _ _, List.range'_eq_map_range,
      List.map_map]
    rfl
  · rw [htabs, (numTabs_pushed 2280 2516 P.ioIn P.ioOut _ _ _ _ _ _ _).2, preH_succ i _ _, List.range'_eq_map_range,
      List.map_map]
    rfl

theorem swapV_logCols (Q : BlockParams)
    (m : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
    (c : (HIn → Dig) → Block.Cm → List Block.ZClaim → Tr → Except String Unit)
    (p : (HIn → Dig) → Block.Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) :
    (swapV Q m c p).logCols = Q.logCols := rfl

theorem atLog_logCols (Q : BlockParams) (e : ℕ) : (atLog Q e).logCols = Q.logCols := rfl

/-- The deployed configuration's block record is the corrected producer's (single-sided: both are `jPkR`). -/
theorem cfgR_middle (P : NativeWiring.ShieldInstance) (k : Fin blocks) :
    (shieldConfigR lrV2 P).middle k = ((cfgAlgsRC lrV2 P).middle k).P := by
  rw [blkPR_nf]
  rfl

theorem defineR (P : NativeWiring.ShieldInstance) (k : Fin blocks) (e : ℕ) :
    (atLog ((shieldConfigR lrV2 P).middle k) e).define = (atLog ((cfgAlgs P).middle k).P e).define := by
  rw [cfgR_middle]
  exact blkQR_define lrV2 P k e

theorem logColsR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ((shieldConfigR lrV2 P).middle k).logCols = 14 := by
  rw [cfgR_middle, blkBpR_swap, swapV_logCols]
  exact blk_logCols P hR k

/-- **The deployed (rule-lr) block `k`'s slot `i`**: the rows of `rowsV`. -/
theorem rowsR (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (e i : ℕ)
    {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (hdf : (atLog ((shieldConfigR lrV2 P).middle k) e).define i hist dr = .ok df) :
    (pushedPrivs (Blk.selected k.val i) .a df.tabs).map Priv.maskRow =
        (List.range (preA (i + 1) - preA i)).map (fun j => shieldA.dataRows + 2 * (preA i + j)) ∧
      (pushedPrivs (Blk.selected k.val i) .h df.tabs).map Priv.maskRow =
        (List.range (preH (i + 1) - preH i)).map (fun j => shieldH.dataRows + 2 * (preH i + j)) := by
  rw [defineR] at hdf
  exact rowsV P hR k e i hdf

/-! ## 3. The ordinals through the answer-read loop -/

/-- The claim's ordinal, wherever `oneSite` accepts it, is `o`. -/
def OrdIs (g : SourceLayout) (z : Block.ZClaim) (o : ℕ) : Prop := ∀ r, oneSite g z = some r → r.1 = o

/-- **The claims' ordinals strictly increase and stay below `n`.** -/
def OrdInv (g : SourceLayout) (L : List Block.ZClaim) (n : ℕ) : Prop :=
  ∃ os : List ℕ, List.Forall₂ (OrdIs g) L os ∧ os.Pairwise (· < ·) ∧ ∀ o ∈ os, o < n

theorem ordInv_nil (g : SourceLayout) (n : ℕ) : OrdInv g [] n :=
  ⟨[], .nil, .nil, fun _ h => absurd h List.not_mem_nil⟩

theorem ordInv_mono {g : SourceLayout} {L : List Block.ZClaim} {n n' : ℕ} (h : OrdInv g L n) (hn : n ≤ n') :
    OrdInv g L n' := by
  obtain ⟨os, hF, hP, hlt⟩ := h
  exact ⟨os, hF, hP, fun o ho => lt_of_lt_of_le (hlt o ho) hn⟩

/-- **Built claims of tables at consecutive rows** have consecutive ordinals. -/
theorem ordIs_built (g : SourceLayout) (hg : g.legacyLog = 14) (P : BlockParams) (cm0 : Cm)
    (hrl : rowLog P cm0 = 14) (rho es : List Fp2) {ps : List Priv} {La : List Block.ZClaim}
    (hF : List.Forall₂ (Built P rho es) ps La) :
    ∀ (pre c : ℕ), (∀ p ∈ ps, p.cm = cm0) →
      ps.map Priv.maskRow = (List.range c).map (fun j => g.dataRows + 2 * (pre + j)) →
      List.Forall₂ (OrdIs g) La (List.range' pre c) := by
  induction hF with
  | nil =>
    intro pre c _ hrows
    have hl := congrArg List.length hrows
    simp only [List.map_nil, List.length_nil, List.length_map, List.length_range] at hl
    rw [← hl]
    exact .nil
  | @cons p z ps La hpz _ ih =>
    intro pre c hcm hrows
    cases c with
    | zero => simp at hrows
    | succ c' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map] at hrows
      obtain ⟨h0, htl⟩ := List.cons.inj hrows
      have h0' : p.maskRow = g.dataRows + 2 * (pre + 0) := h0
      rw [List.range'_succ]
      refine .cons ?_ (ih (pre + 1) c' (fun q hq => hcm q (List.mem_cons_of_mem _ hq)) ?_)
      · rintro ⟨o, ts, x⟩ hr
        obtain ⟨v, rfl⟩ := hpz
        have hp := hcm p List.mem_cons_self
        have := ord_built g hg P p (by rw [hp]; exact hrl) _ _ _ v hr
        show o = pre
        rw [this, h0']
        omega
      · rw [htl]
        refine List.map_congr_left fun j _ => ?_
        show g.dataRows + 2 * (pre + (j + 1)) = g.dataRows + 2 * (pre + 1 + j)
        omega

theorem ordInv_append {g : SourceLayout} {L La : List Block.ZClaim} {n c : ℕ} (h : OrdInv g L n)
    (hLa : List.Forall₂ (OrdIs g) La (List.range' n c)) : OrdInv g (L ++ La) (n + c) := by
  obtain ⟨os, hF, hP, hlt⟩ := h
  refine ⟨os ++ List.range' n c, List.rel_append hF hLa, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hP, List.pairwise_lt_range', fun a ha b hb => ?_⟩
    have := hlt a ha
    rw [List.mem_range'_1] at hb
    omega
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · have := hlt o ho
      omega
    · rw [List.mem_range'_1] at ho
      omega

/-- **Through the answer-read loop**: the `A` / `H` claims' ordinals stay strictly increasing below `preA` / `preH`
of the next slot. -/
theorem loopCl_ord (Q : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (hrl : ∀ s, (atLog Q (elog s)).logCols = 14)
    (hrows : ∀ s (hist : Hist) (dr : List Fp2) (df : SlotDef), (atLog Q (elog s)).define s hist dr = .ok df →
      (pushedPrivs (sel s) .a df.tabs).map Priv.maskRow =
          (List.range (preA (s + 1) - preA s)).map (fun j => shieldA.dataRows + 2 * (preA s + j)) ∧
        (pushedPrivs (sel s) .h df.tabs).map Priv.maskRow =
          (List.range (preH (s + 1) - preH s)).map (fun j => shieldH.dataRows + 2 * (preH s + j))) :
    ∀ (m : ℕ) (pre : List (List Fp2)) (b s : ℕ) (cl : Claims4),
      OrdInv shieldA cl.a (preA s) → OrdInv shieldH cl.h (preH s) →
      OrdInv shieldA (loopCl Q elog sel u beta gamma alpha pre b s m cl).a (preA (s + m)) ∧
        OrdInv shieldH (loopCl Q elog sel u beta gamma alpha pre b s m cl).h (preH (s + m))
  | 0, _, _, s, cl, ha, hh => ⟨ha, hh⟩
  | m + 1, pre, b, s, cl, ha, hh => by
    have hmA : preA s ≤ preA (s + 1) := by unfold preA; rw [preS_succ]; omega
    have hmH : preH s ≤ preH (s + 1) := by unfold preH; rw [preS_succ]; omega
    have hstep : OrdInv shieldA (stepCl Q elog sel u beta gamma alpha pre b s cl).a (preA (s + 1)) ∧
        OrdInv shieldH (stepCl Q elog sel u beta gamma alpha pre b s cl).h (preH (s + 1)) := by
      unfold stepCl
      rcases hd : (atLog Q (elog s)).define s ⟨beta, gamma, alpha, pre⟩
          (ZkSD2Def.slotDr Q u b s) with e | df
      · exact ⟨ordInv_mono ha hmA, ordInv_mono hh hmH⟩
      · dsimp only
        rcases hc : ZK60.J.Blk.jSlotClaims (atLog Q (elog s)) (sel s)
            (ZkSDSelAcc.selRhoAt (atLog Q (elog s)) u b s) (ZkSDSelAcc.selEsAt (atLog Q (elog s)) u b s) []
            df.tabs 0 cl [] with e | ⟨cl', rs'⟩
        · exact ⟨ordInv_mono ha hmA, ordInv_mono hh hmH⟩
        · dsimp only
          obtain ⟨La, Lh, hLa, hLh, hsa, hsh⟩ := jSlotClaims_built _ _ _ _ _ df.tabs 0 cl [] cl' rs' hc
          obtain ⟨hrA, hrH⟩ := hrows s _ _ df hd
          have fA := ordIs_built shieldA rfl _ .a (hrl s) _ _ hsa (preA s) _
            (fun p hp => pushedPrivs_cm _ _ _ p hp) hrA
          have fH := ordIs_built shieldH rfl _ .h (hrl s) _ _ hsh (preH s) _
            (fun p hp => pushedPrivs_cm _ _ _ p hp) hrH
          have iA := ordInv_append ha fA
          have iH := ordInv_append hh fH
          rw [Nat.add_sub_cancel' hmA] at iA
          rw [Nat.add_sub_cancel' hmH] at iH
          rw [hLa, hLh]
          exact ⟨iA, iH⟩
    have ih := loopCl_ord Q elog sel u beta gamma alpha hrl hrows m (pre ++ [ZkSD2Def.slotDr Q u b s])
      (b + ZK60.HonestShield.slotFixedLen Q s) (s + 1) _
      hstep.1 hstep.2
    rw [show s + (m + 1) = s + 1 + m by omega]
    exact ih

/-! ## 4. From the ordinals to `range` -/

/-- A strictly increasing list of `n` naturals below `n` is `range n`. -/
theorem sorted_range (os : List ℕ) (n : ℕ) (hP : os.Pairwise (· < ·)) (hl : os.length = n)
    (hlt : ∀ o ∈ os, o < n) : os = List.range n := by
  have hnd : os.Nodup := hP.imp (fun h => Nat.ne_of_lt h)
  have hsub : os ⊆ List.range n := fun o ho => List.mem_range.mpr (hlt o ho)
  obtain ⟨l, hlp, hls⟩ := hnd.subperm hsub
  have hl2 : l = List.range n := hls.eq_of_length_le (by rw [List.length_range, hlp.length_eq, hl])
  rw [hl2] at hlp
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) (hP.imp Nat.le_of_lt)
    (List.pairwise_lt_range.imp Nat.le_of_lt) hlp.symm

theorem siteClaims_some {g : SourceLayout} {cs : List Block.ZClaim}
    {L : List (List TermJ × Fp2)} (h : siteClaims g cs = some L) : ∀ z ∈ cs, ∃ r, oneSite g z = some r := by
  unfold siteClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff,
    Option.some.injEq] at h
  obtain ⟨-, -, mapped, hm, -⟩ := h
  exact mapM_isSome (oneSite g) cs mapped hm

theorem ords_eq {g : SourceLayout} {L : List Block.ZClaim} {os : List ℕ} (hF : List.Forall₂ (OrdIs g) L os)
    (hacc : ∀ z ∈ L, ∃ r, oneSite g z = some r) : ords g L = os := by
  induction hF with
  | nil => rfl
  | @cons z o L os hzo _ ih =>
    obtain ⟨r, hr⟩ := hacc z List.mem_cons_self
    have h1 : ordOf g z = o := by
      unfold ordOf
      rw [hr, ← hzo r hr]
      rfl
    unfold ords at ih ⊢
    rw [List.map_cons, h1, ih (fun y hy => hacc y (List.mem_cons_of_mem _ hy))]

/-- **An accepted site map with strictly increasing ordinals below its count reads the sites in order.** -/
theorem ords_range {g : SourceLayout} {L : List Block.ZClaim} {sa : List (List TermJ × Fp2)}
    (hs : siteClaims g L = some sa) (h : OrdInv g L g.count) : ords g L = List.range g.count := by
  obtain ⟨os, hF, hP, hlt⟩ := h
  rw [ords_eq hF (siteClaims_some hs)]
  exact sorted_range os g.count hP (hF.length_eq ▸ (ZkSDBSite.siteClaims_at hs).1) hlt

/-! ## 5. The deployed block selections -/

/-- **A block selection read from the answers at a record with the deployed rows** reads its sites in order. -/
theorem blkSelAt_ords (Q : BlockParams) (k : Fin blocks) (u : ℕ → Dig) (bga : Fp2 × Fp2 × Fp2) (b : ℕ)
    (hrl : Q.logCols = 14)
    (hrows : ∀ (e s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), (atLog Q e).define s hist dr = .ok df →
      (pushedPrivs (Blk.selected k.val s) .a df.tabs).map Priv.maskRow =
          (List.range (preA (s + 1) - preA s)).map (fun j => shieldA.dataRows + 2 * (preA s + j)) ∧
        (pushedPrivs (Blk.selected k.val s) .h df.tabs).map Priv.maskRow =
          (List.range (preH (s + 1) - preH s)).map (fun j => shieldH.dataRows + 2 * (preH s + j)))
    (hS : BlkSelOk (blkSelAt Q k u bga b)) :
    ords shieldA (blkSelAt Q k u bga b).ac = List.range 111 ∧ ords shieldH (blkSelAt Q k u bga b).hc = List.range 44 := by
  obtain ⟨sa, sh, -, ha, hh, -, -⟩ := sel_facts hS
  have hl := loopCl_ord Q (fun _ => Q.endpointLogN) (Blk.selected k.val) u bga.1 bga.2.1 bga.2.2
    (fun _ => (atLog_logCols Q _).trans hrl) (fun s hist dr df hd => hrows _ s hist dr df hd) 23 [] b 0 {}
    (ordInv_nil _ _) (ordInv_nil _ _)
  have h23A : preA (0 + 23) = shieldA.count := preS_total.1
  have h23H : preH (0 + 23) = shieldH.count := preS_total.2
  rw [h23A, h23H] at hl
  exact ⟨ords_range ha hl.1, ords_range hh hl.2⟩

/-- **The deployed block `k`'s selection at configuration `shieldConfigR lrV2 P`** reads its sites in order. -/
theorem blkSelC_ords (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (u : ℕ → Dig)
    (k : Fin blocks) (hS : BlkSelOk (blkSelC (shieldConfigR lrV2 P) u k)) :
    ords shieldA (blkSelC (shieldConfigR lrV2 P) u k).ac = List.range 111 ∧
      ords shieldH (blkSelC (shieldConfigR lrV2 P) u k).hc = List.range 44 := by
  unfold blkSelC at hS ⊢
  exact blkSelAt_ords _ k u _ _ (logColsR P hR k) (fun e s _ _ _ hd => rowsR P hR k e s hd) hS

/-- **The deployed reader `blkSelOf`** reads its sites in order (premise `BlkSelOk`, from `blkSelOf_ok` on
`jAccepts`). -/
theorem blkSelOf_ords {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
    (cfg : JDeployedConfigS Hdr PB Θ R) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (k : Fin blocks) (hS : BlkSelOk (blkSelOf cfg hx0 v k)) :
    ords shieldA (blkSelOf cfg hx0 v k).ac = List.range 111 ∧ ords shieldH (blkSelOf cfg hx0 v k).hc = List.range 44 :=
  blkSelC_ords (dInstStatic cfg (verdictOf (Classical.choice hx0))) (cfg.hStmt₀.symm ▸ hR) (extend v) k hS

/-! ## 6. Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises os := os.Pairwise (· < ·) ∧ os.length = 3 ∧ ∀ o ∈ os, o < 3
  honestAccepts os := os = List.range 3

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[0, 1, 2], ⟨by decide, rfl, by decide⟩, sorted_range [0, 1, 2] 3 (by decide) rfl (by decide)⟩

/-- **Failure control**: `[0, 2]` is strictly increasing below `3` but is not `range 2` (the bound must be the
count). -/
theorem nonVacuity_discriminates : ([0, 2] : List ℕ).Pairwise (· < ·) ∧ (∀ o ∈ ([0, 2] : List ℕ), o < 3) ∧
    ([0, 2] : List ℕ) ≠ List.range 2 := ⟨by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDBOrd
