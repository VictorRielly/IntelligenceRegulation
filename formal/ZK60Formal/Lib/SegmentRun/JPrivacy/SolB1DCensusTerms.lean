/-
Canonical joint claim terms from the original retained census getter.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCensusRun

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusTerms

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensus (censusReadStep censusReadLoop)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel selTerms)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (loopSel tabOf)

/-- The original projected term table ignores ONLY the selected terminal value.
Even the original record refusal is value independent, so no successful-record premise is needed. -/
theorem census_terms_value (i : ℕ) (s : SiteSel) (v : Fp2) :
    (WideExec.projectSite (i,ZkSDJCen.selTc s v)).terms = selTerms i s := by
  unfold selTerms ZkSDJCen.selTc ZkSDJCen.selRec Blk.recordOf record
  generalize s.1.slices.map (fun sc => (sc.1, Blk.w2 sc.2)) = slices
  cases slices with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => dsimp only; split_ifs <;> rfl
    | cons b rest => rfl

/-- Observe exactly the ordered original joint term tables. -/
def censusTermsOf (cs : Census) : List (List TermJ) := cs.map fun r => (WideExec.projectSite r).terms

/-- A selected slot's public term table at the SAME fixed define history and challenge positions. -/
def censusTermHead (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (stage : Stage)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2)) (base slot : ℕ) : Option (List TermJ) :=
  (sel slot).map fun lane => selTerms ((stage.site lane).getD 0) (loopSel P elog lane u beta gamma alpha pre base slot 0)

/-- Original public term tables in slot order, with the original histories and exact fixed offsets. -/
def censusTermsLoop (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (stage : Stage)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) : List (List Fp2) → ℕ → ℕ → ℕ → List (List TermJ)
  | _,_,_,0 => []
  | pre,base,slot,n + 1 => (censusTermHead P elog sel stage beta gamma alpha u pre base slot).toList ++
      censusTermsLoop P elog sel stage beta gamma alpha u
        (pre ++ [ZkSD2Def.slotDr P u base slot]) (base + slotFixedLen P slot) (slot + 1) n

/-- Every successful proof-word update appends exactly its PUBLIC term table, and preserves the original census invariant. -/
theorem census_step_terms (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (stage : Stage)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2)) (base slot : ℕ)
    (cs cs' : Census) (sp : SlotProof)
    (h : censusReadStep P elog sel stage beta gamma alpha u pre base slot cs sp = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++
      (censusTermHead P elog sel stage beta gamma alpha u pre base slot).toList := by
  unfold censusReadStep at h
  cases hs : sel slot with
  | none =>
    rw [hs] at h
    cases Option.some.inj h
    exact ⟨id,by simp only [censusTermHead,hs,Option.map_none,Option.toList_none,List.append_nil]⟩
  | some lane =>
    rw [hs] at h
    dsimp only at h
    cases hp : selectedPrivate lane 0 (ZkSD2Def.loopDf P elog u beta gamma alpha pre base slot 0).tabs with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨idx,p⟩
      rw [hp] at h
      have hpush : pushOne cs (stage,lane,ZkSDJCen.selTc
          (p,ZkSDSelAcc.selRhoAt (atLog P (elog slot)) u base slot,
            ZkSDSelAcc.selEsAt (atLog P (elog slot)) u base slot) (sp.terms.getD idx Fp2.zero)) = some cs' := h
      obtain ⟨site,hsite,_,happ⟩ := pushOne_eq_some.mp hpush
      refine ⟨fun hc => pushOne_inv hc hpush,?_⟩
      unfold censusTermsOf censusTermHead
      rw [happ,List.map_append,List.map_singleton,census_terms_value,hs,Option.map_some,hsite,Option.getD_some]
      dsimp only [Option.toList]
      congr 2
      unfold loopSel
      simp only [Nat.add_zero,slotsFixedLen]
      rw [ZkSDSelMap.tabOf_eq hp]

/-- Whole original ordered loop: term tables depend only on public readers, and the checked census stays indexed. -/
theorem census_loop_terms (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (stage : Stage)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2)) (base slot : ℕ)
    (cs cs' : Census) (sps : List SlotProof)
    (h : censusReadLoop P elog sel stage beta gamma alpha u pre base slot cs sps = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++
      censusTermsLoop P elog sel stage beta gamma alpha u pre base slot sps.length := by
  induction sps generalizing pre base slot cs cs' with
  | nil =>
    change some cs = some cs' at h
    cases Option.some.inj h
    exact ⟨id,by rw [List.length_nil,censusTermsLoop,List.append_nil]⟩
  | cons sp tail ih =>
    rw [censusReadLoop] at h
    cases hs : censusReadStep P elog sel stage beta gamma alpha u pre base slot cs sp with
    | none => rw [hs] at h; cases h
    | some next =>
      rw [hs] at h
      change censusReadLoop P elog sel stage beta gamma alpha u
        (pre ++ [ZkSD2Def.slotDr P u base slot]) (base + slotFixedLen P slot) (slot + 1) next tail = some cs' at h
      have hc := census_step_terms P elog sel stage beta gamma alpha u pre base slot cs next sp hs
      have ht := ih _ _ _ next cs' h
      refine ⟨fun hcs => ht.1 (hc.1 hcs),?_⟩
      rw [List.length_cons,censusTermsLoop,ht.2,hc.2,List.append_assoc]

/-- One range of the public slot reader gives the same term order as the original recursive loop. -/
theorem census_terms_range (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (stage : Stage)
    (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2)) (base slot n : ℕ) :
    censusTermsLoop P elog sel stage beta gamma alpha u pre base slot n =
      (List.range n).filterMap (fun j => (sel (slot + j)).map fun lane =>
        selTerms ((stage.site lane).getD 0) (loopSel P elog lane u beta gamma alpha pre base slot j)) := by
  induction n generalizing pre base slot with
  | zero => rfl
  | succ n ih =>
    rw [censusTermsLoop,ih,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simp only [Nat.add_zero]
    unfold censusTermHead
    have he : (fun j => (sel (slot + 1 + j)).map fun lane =>
        selTerms ((stage.site lane).getD 0) (loopSel P elog lane u beta gamma alpha
          (pre ++ [ZkSD2Def.slotDr P u base slot]) (base + slotFixedLen P slot) (slot + 1) j)) =
        (fun j => (sel (slot + j)).map fun lane =>
          selTerms ((stage.site lane).getD 0) (loopSel P elog lane u beta gamma alpha pre base slot j)) ∘ Nat.succ := by
      funext j
      simp only [Function.comp_apply,Nat.succ_eq_add_one]
      rw [show slot + (j + 1) = slot + 1 + j by omega]
      cases hl : sel (slot + 1 + j) with
      | none => simp only [Option.map_none]
      | some lane =>
        simp only [Option.map_some]
        rw [ZkSDSelMap.loopSel_succ]
    rw [he]
    cases sel slot <;> rfl

open ZK60.J.Run (jIncSel jOutcSel)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusRun (censusInputWords censusBlockWords censusOutputWords)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (inSel blkSel outSel)

/-- IN's public selected schedule has exactly one selected term table. -/
theorem census_input_schedule {A : Type} (f : ℕ → Lane → A) :
    (List.range 4).filterMap (fun j => (jIncSel j).map (f j)) = [f 1 .output] := rfl

/-- OUT's public selected schedule has exactly one selected term table. -/
theorem census_output_schedule {A : Type} (f : ℕ → Lane → A) :
    (List.range 8).filterMap (fun j => (jOutcSel j).map (f j)) = [f 0 .input] := rfl

/-- Every installed block selects input slot21 then output slot22. -/
theorem census_block_schedule {A : Type} (k : Fin blocks) (f : ℕ → Lane → A) :
    (List.range 23).filterMap (fun j => (Blk.selected k.val j).map (f j)) = [f 21 .input,f 22 .output] := by
  have hs : ∀ j, Blk.selected k.val j = if j = 21 then some .input else if j = 22 then some .output else none := by
    intro j
    unfold Blk.selected
    rw [ZkSDSelMap.site_in_isSome k,ZkSDSelMap.site_out_isSome k]
    simp only [and_true]
    rfl
  simp only [hs]
  rfl

/-- EXACT term order at the input getter, with no retained value in the result. -/
theorem census_input_terms (C : NativeConfig) (u : ℕ → Dig) (cs cs' : Census) (sps : List SlotProof)
    (hlen : sps.length = 4) (h : censusInputWords C u cs sps = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++ [selTerms 0 (inSel C u)] := by
  have ht := census_loop_terms _ _ _ _ _ _ _ u [] _ 0 cs cs' sps h
  rw [hlen,census_terms_range] at ht
  simp only [Nat.zero_add] at ht
  rw [census_input_schedule] at ht
  exact ht

/-- EXACT original two-table order at every block getter. -/
theorem census_block_terms (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) (cs cs' : Census) (sps : List SlotProof)
    (hlen : sps.length = 23) (h : censusBlockWords C u k cs sps = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++
      [selTerms (2 * k.val + 1) (blkSel C u k 21 .input),selTerms (2 * (k.val + 1)) (blkSel C u k 22 .output)] := by
  have ht := census_loop_terms _ _ _ _ _ _ _ u [] _ 0 cs cs' sps h
  rw [hlen,census_terms_range] at ht
  simp only [Nat.zero_add] at ht
  rw [census_block_schedule k] at ht
  have hi : (Stage.block k.val).site .input = some (2 * k.val + 1) := by
    change (if k.val < blocks then _ else none) = _
    rw [ite_eq_left k.isLt]
  have ho : (Stage.block k.val).site .output = some (2 * (k.val + 1)) := by
    change (if k.val < blocks then _ else none) = _
    rw [ite_eq_left k.isLt]
  rw [hi,ho,Option.getD_some,Option.getD_some] at ht
  exact ht

/-- EXACT original final term table at the output getter. -/
theorem census_output_terms (C : NativeConfig) (u : ℕ → Dig) (cs cs' : Census) (sps : List SlotProof)
    (hlen : sps.length = 8) (h : censusOutputWords C u cs sps = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++ [selTerms 53 (outSel C u)] := by
  have ht := census_loop_terms _ _ _ _ _ _ _ u [] _ 0 cs cs' sps h
  rw [hlen,census_terms_range] at ht
  simp only [Nat.zero_add] at ht
  rw [census_output_schedule] at ht
  exact ht

/-- The public block indices used by the original ordered getter. -/
def censusBlockIndices : ℕ → ℕ → List (Fin blocks)
  | 0,_ => []
  | n + 1,start => if hk : start < blocks then ⟨start,hk⟩ :: censusBlockIndices n (start + 1) else []

/-- The two ORIGINAL public term tables at one block. -/
def censusBlockPairTerms (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) : List (List TermJ) :=
  [selTerms (2 * k.val + 1) (blkSel C u k 21 .input),selTerms (2 * (k.val + 1)) (blkSel C u k 22 .output)]

/-- The whole ordered block getter preserves the original invariant and appends exactly the public block term tables. -/
theorem census_blocks_terms (C : NativeConfig) (u : ℕ → Dig) (proofs : Fin blocks → List SlotProof)
    (hlen : ∀ k, (proofs k).length = 23) (n start : ℕ) (cs cs' : Census)
    (h : SolB1DCensusRun.censusBlocks C u proofs n start cs = some cs') :
    (CensusInv cs → CensusInv cs') ∧ censusTermsOf cs' = censusTermsOf cs ++
      (censusBlockIndices n start).flatMap (censusBlockPairTerms C u) := by
  induction n generalizing start cs cs' with
  | zero =>
    change some cs = some cs' at h
    cases Option.some.inj h
    exact ⟨id,by rw [censusBlockIndices,List.flatMap_nil,List.append_nil]⟩
  | succ n ih =>
    rw [SolB1DCensusRun.censusBlocks] at h
    by_cases hk : start < blocks
    · rw [dite_eq_left hk] at h
      cases hs : censusBlockWords C u ⟨start,hk⟩ cs (proofs ⟨start,hk⟩) with
      | none => rw [hs] at h; cases h
      | some next =>
        rw [hs] at h
        change SolB1DCensusRun.censusBlocks C u proofs n (start + 1) next = some cs' at h
        have hc := census_block_terms C u ⟨start,hk⟩ cs next (proofs ⟨start,hk⟩) (hlen _) hs
        have ht := ih (start + 1) next cs' h
        refine ⟨fun hc0 => ht.1 (hc.1 hc0),?_⟩
        rw [censusBlockIndices,dite_eq_left hk,List.flatMap_cons,ht.2,hc.2,List.append_assoc]
        rfl
    · rw [dite_eq_right hk] at h
      cases h

/-- A small closed index check, independent of all protocol data and arrays. -/
theorem census_block_indices_all : censusBlockIndices blocks 0 = List.finRange blocks := by decide +kernel

/-- The actual joint input site index of block `k`. -/
def censusInputSite (k : Fin blocks) : Fin sites := ⟨2 * k.val + 1,by have := k.isLt; change k.val < 26 at this; change _ < 54; omega⟩

/-- The actual joint output site index of block `k`. -/
def censusOutputSite (k : Fin blocks) : Fin sites := ⟨2 * (k.val + 1),by have := k.isLt; change k.val < 26 at this; change _ < 54; omega⟩

/-- The complete original54-site order, checked only on a small closed index list. -/
theorem census_site_indices : List.finRange sites = [⟨0,by decide⟩] ++
    (List.finRange blocks).flatMap (fun k => [censusInputSite k,censusOutputSite k]) ++ [⟨53,by decide⟩] := by decide +kernel

/-- Transport the closed index order to ANY opaque list element, without evaluating protocol readers. -/
theorem census_site_split {A : Type} (f : Fin sites → A) : List.ofFn f = [f ⟨0,by decide⟩] ++
    (List.finRange blocks).flatMap (fun k => [f (censusInputSite k),f (censusOutputSite k)]) ++ [f ⟨53,by decide⟩] := by
  rw [List.ofFn_eq_map,census_site_indices,List.map_append,List.map_append,List.map_flatMap]
  simp only [List.map_cons,List.map_nil]

/-- The canonical input site uses the original input public reader. -/
theorem census_site_input (C : NativeConfig) (u : ℕ → Dig) : ZkSDSelMap.siteSel C u ⟨0,by decide⟩ = inSel C u := by
  unfold ZkSDSelMap.siteSel
  rw [dite_eq_left rfl]

/-- The canonical final site uses the original output public reader. -/
theorem census_site_output (C : NativeConfig) (u : ℕ → Dig) : ZkSDSelMap.siteSel C u ⟨53,by decide⟩ = outSel C u := by
  unfold ZkSDSelMap.siteSel
  rw [dite_eq_right (by decide),dite_eq_left (by rfl)]

/-- Every original block input reader is at its own canonical joint site. -/
theorem census_site_block_input (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) :
    ZkSDSelMap.siteSel C u (censusInputSite k) = blkSel C u k 21 .input := by
  have hk : k.val < 26 := k.isLt
  have h0 : (censusInputSite k).val ≠ 0 := by change 2 * k.val + 1 ≠ 0; omega
  have h53 : (censusInputSite k).val ≠ sites - 1 := by change 2 * k.val + 1 ≠ 53; omega
  unfold ZkSDSelMap.siteSel
  rw [dite_eq_right h0,dite_eq_right h53,ite_eq_left (by change (2 * k.val + 1) % 2 = 1; omega)]
  congr 1
  apply Fin.ext
  simp only [ZkSDSelMap.siteBlk,censusInputSite]
  omega

/-- Every original block output reader is at its own canonical joint site. -/
theorem census_site_block_output (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) :
    ZkSDSelMap.siteSel C u (censusOutputSite k) = blkSel C u k 22 .output := by
  have hk : k.val < 26 := k.isLt
  have h0 : (censusOutputSite k).val ≠ 0 := by change 2 * (k.val + 1) ≠ 0; omega
  have h53 : (censusOutputSite k).val ≠ sites - 1 := by change 2 * (k.val + 1) ≠ 53; omega
  unfold ZkSDSelMap.siteSel
  rw [dite_eq_right h0,dite_eq_right h53,ite_eq_right (by change ¬ (2 * (k.val + 1)) % 2 = 1; omega)]
  congr 1
  apply Fin.ext
  simp only [ZkSDSelMap.siteBlk,censusOutputSite]
  omega

/-- ALL original public term tables, in the canonical54-site order used by the current joint parameters. -/
theorem census_joint_schedule (C : NativeConfig) (u : ℕ → Dig) :
    ZkSDJCen.jTerms (ZkSDSelMap.siteSel C u) = [selTerms 0 (inSel C u)] ++
      (List.finRange blocks).flatMap (censusBlockPairTerms C u) ++ [selTerms 53 (outSel C u)] := by
  unfold ZkSDJCen.jTerms
  rw [census_site_split]
  simp only [census_site_input,census_site_output,census_site_block_input,census_site_block_output]
  rfl

open ZK60.ProtocolClassify (shdP_K abLabShape)
open ZK60.Circuit (GF)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1 inputViewProof outputViewProof blockViewProof)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusRun (censusRetained censusRetainedClaims)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- EVERY successful existing-view getter has the exact current canonical term table.
This holds even for arbitrary retained payload values; there is no selected-table or term-list equation premise. -/
theorem census_retained_terms (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (seg : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec seg) (astQs seg)) (cn : Census)
    (h : censusRetained B hdom hsh hx0 hPins W v vd x1 x2 = some cn) :
    CensusInv cn ∧ censusTermsOf cn = ZkSDJCen.jTerms (ZkSDSelMap.siteSel (incCfg cfg vd) (extend (vJ B W v))) := by
  let C := incCfg cfg vd
  let u := extend (vJ B W v)
  let ips := List.ofFn (inputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨0,by decide⟩))
  let bps := fun k => List.ofFn (blockViewProof B hdom hsh hx0 W v vd x1 k (x2 (blkSeg k)))
  let ops := List.ofFn (outputViewProof B hdom hsh hx0 hPins W v vd x1 (x2 ⟨27,by decide⟩))
  unfold censusRetained at h
  cases hi : censusInputWords C u [] ips with
  | none => rw [hi] at h; cases h
  | some ci =>
    rw [hi] at h
    dsimp only [Bind.bind,Option.bind] at h
    cases hb : SolB1DCensusRun.censusBlocks C u bps blocks 0 ci with
    | none => rw [hb] at h; cases h
    | some cb =>
      rw [hb] at h
      change censusOutputWords C u cb ops = some cn at h
      have hli : ips.length = 4 := List.length_ofFn
      have hlb : ∀ k, (bps k).length = 23 := by
        intro k
        dsimp only [bps]
        rw [List.length_ofFn,ZkSD2BlkG.segOf_ns]
      have hlo : ops.length = 8 := List.length_ofFn
      have hti := census_input_terms C u [] ci ips hli hi
      have htb := census_blocks_terms C u bps hlb blocks 0 ci cb hb
      have hto := census_output_terms C u cb cn ops hlo h
      refine ⟨hto.1 (htb.1 (hti.1 censusInv_nil)),?_⟩
      rw [hto.2,htb.2,hti.2,census_block_indices_all]
      change ([] ++ [selTerms 0 (inSel C u)]) ++ _ ++ _ = _
      rw [List.nil_append,census_joint_schedule]

/-- Original canonical raw limbs remain canonical under the native word decoder. -/
theorem census_word_canon (w : Word2) (hw : canonical w) :
    ZK60.B6b.TowerExec.canon (ZK60.J.Run.fromW2 w) = true := by
  simp only [ZK60.B6b.TowerExec.canon,ZK60.J.Run.fromW2,UInt64.toNat_ofNat',Bool.and_eq_true,decide_eq_true_eq]
  have h1 : w.1 < 2 ^ 64 := lt_trans hw.1 (by norm_num [ZK60.Circuit.gP])
  have h2 : w.2 < 2 ^ 64 := lt_trans hw.2 (by norm_num [ZK60.Circuit.gP])
  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2]
  exact ⟨hw.1,hw.2⟩

/-- The original indexed-census invariant supplies canonical values of all projected claims. -/
theorem census_project_values (cn : Census) (hinv : CensusInv cn) :
    ∀ c ∈ cn.map WideExec.projectSite, ZK60.B6b.TowerExec.canon c.value = true := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  rcases (hinv i hi).1 with ⟨_,_,_,_,_,_,_,_,hv,_⟩
  exact census_word_canon _ hv

/-- A successful current view-only census supplies both the canonical term tables and canonical values
of the EXACT ORIGINAL wide claims; no geometry, term equation, or value constraint is a caller input. -/
theorem census_retained_claim_fields (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (x2 : (seg : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec seg) (astQs seg))
    (h : (censusRetained B hdom hsh hx0 hPins W v vd x1 x2).isSome = true) :
    (censusRetainedClaims B hdom hsh hx0 hPins W v vd x1 x2).map (fun c => c.terms) =
      ZkSDJCen.jTerms (ZkSDSelMap.siteSel (incCfg cfg vd) (extend (vJ B W v))) ∧
    ∀ c ∈ censusRetainedClaims B hdom hsh hx0 hPins W v vd x1 x2, ZK60.B6b.TowerExec.canon c.value = true := by
  obtain ⟨cn,hcn⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hinv,ht⟩ := census_retained_terms B hdom hsh hx0 hPins W v vd x1 x2 cn hcn
  have hl := congrArg List.length ht
  simp only [censusTermsOf,List.length_map,ZkSDJCen.jTerms,List.length_ofFn] at hl
  have hp : WideExec.projectWide cn = some (cn.map WideExec.projectSite) := by
    unfold WideExec.projectWide
    rw [ite_eq_left ⟨hl,(WideExec.censusIsIndexed_iff cn).mpr hinv⟩]
  unfold censusRetainedClaims
  rw [hcn,Option.getD_some,hp,Option.getD_some]
  exact ⟨by simpa only [List.map_map,Function.comp_def,censusTermsOf] using ht,census_project_values cn hinv⟩

/-- A real projected site term table remains sensitive to its original site position. -/
def censusTermFixture (shift : Bool) : Option ℕ :=
  (selTerms (if shift then 2 else 0) ZkSDJCen.nvSel).head?.map (fun t => t.row)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises shift := shift = false
  honestAccepts shift := censusTermFixture shift = some 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨false,rfl,by change censusTermFixture false = some 0; decide +kernel⟩

/-- Moving the SAME selected table to the next data plane changes its original projected row. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  change censusTermFixture true ≠ some 0
  decide +kernel

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensusTerms
