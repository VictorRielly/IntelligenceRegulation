/-
Combined chain, part 1: ONE original block-chain induction carrying source custody, the public frame
context and the public incoming wire tag together.

`cc_chain_inv` is a single induction over the ORIGINAL `jBlkChainFixedProg`, generic in an invariant
`Inv i st ws` on the entered state and incoming tag at block index `i`, given one step law for the
ORIGINAL block stage. Its per-block output is ONE existential (`act`, `bf`, `prev`, `q`) carrying the
invariant, the original stage equation and the emitted frame position together.

`ccInv` instantiates the invariant with ALL THREE facts at once: `sourceCustody`, `contextAt
(publicContext u)` and `ws = ccInTag u i`, where `ccInTag` is the pure public prior tag (block 0: the
input stage end tag at `jInOpenBase + 411`; block `i > 0`: the previous block's end tag at
`jBlkBase + jBlkLen * i - 2`). `cc_step` derives the step law from the existing original stage lemmas
(`block_stage_source`, `block_stage_context`, `block_stage_tag`). `cc_input_tag` derives the input
stage's end tag from its original execution. `cc_stages` builds the start invariant internally from
`StagesOk` (fresh state custody, `head_public_context`, `cc_input_tag`) and returns, for every block,
ONE witness with all three facts.

Control: `cc_encode_start_change`, changing ONLY the wire start of a frame the ORIGINAL encoder
accepts changes or refuses its bytes.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXMF1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC1

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest
open ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.ProtocolClassify
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ProverCommit (OracleData)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (encodeBlockJPure packMaskPure)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (mkStartState jInBase jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFramePublic (frameContext contextAt publicContext)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase)
open ZK60.J.Blk (JFrame jValidates jLimit)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap)
open private jIncFixedProgGen_res_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. The pure public incoming tag and the joint invariant -/

/-- The pure public prior tag entering block index `i`: for `i = 0` the input stage's end tag
position `jInOpenBase + 411`; for `i > 0` the previous block's end tag position
`jBlkBase + jBlkLen * i - 2`. A function of the fixed answers `u` only. -/
def ccInTag (u : ℕ → Dig) (i : ℕ) : Dig :=
  if i = 0 then posTagOfVJ u (jInOpenBase + 411) else posTagOfVJ u (jBlkBase + jBlkLen * i - 2)

theorem cc_in_tag_zero (u : ℕ → Dig) : ccInTag u 0 = posTagOfVJ u (jInOpenBase + 411) := by
  unfold ccInTag
  exact ite_eq_left rfl

theorem cc_in_tag_succ (u : ℕ → Dig) (i : ℕ) :
    ccInTag u (i + 1) = posTagOfVJ u (jBlkBase + jBlkLen * (i + 1) - 2) := by
  unfold ccInTag
  exact ite_eq_right (Nat.succ_ne_zero i)

/-- ALL THREE tracked facts at once: the original source custody, the public immutable frame context,
and the incoming wire tag equal to the pure public prior tag at index `i`. -/
def ccInv (source : PreparedPairSource) (u : ℕ → Dig) (i : ℕ)
    (st : WireRun.RunState Committed) (ws : Dig) : Prop :=
  sourceCustody source st ∧ contextAt (publicContext u) st ∧ ws = ccInTag u i

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ## 2. ONE generic chain induction -/

/-- **Generic combined chain induction.** One induction over the ORIGINAL chain, for ANY invariant
with a step law for the ORIGINAL block stage at its own base `B0 + jBlkLen * k`. The final state and
tag carry the invariant, and EVERY entered block has ONE witness carrying the invariant, the original
stage equation and the emitted frame position. -/
theorem cc_chain_inv {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (B0 : ℕ)
    (Inv : ℕ → WireRun.RunState Committed → Dig → Prop)
    (step : ∀ (k : Fin blocks) (act : Bool) (bf : WireRun.RunState Committed) (prev : Dig)
      (q : WireRun.RunState Committed × Frame × Dig), Inv k.val bf prev →
      ((jBlkFixedProg L hL cs C bad s k act bf prev).res H u (B0 + jBlkLen * k.val)).1 = some q →
      Inv (k.val + 1) q.1 q.2.2) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (p : WireRun.RunState Committed × List Frame × Dig),
      Inv start before ws →
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u (B0 + jBlkLen * start)).1 = some p →
      Inv (start + m) p.1 p.2.2 ∧
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m →
        ∃ (act : Bool) (bf : WireRun.RunState Committed) (prev : Dig) (q : WireRun.RunState Committed × Frame × Dig),
          Inv k.val bf prev ∧
          ((jBlkFixedProg L hL cs C bad s k act bf prev).res H u (B0 + jBlkLen * k.val)).1 = some q ∧
          p.2.1[k.val - start]? = some q.2.1 := by
  induction m with
  | zero =>
    intro start hb active before ws p hinv h
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      refine ⟨hinv,?_⟩
      intro k hlo hhi
      omega
  | succ m ih =>
    intro start hb active before ws p hinv h
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen (B0 + jBlkLen * start)
      (B1StageRunIn.jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize hr : (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res H u
      (B0 + jBlkLen * start) = r at h
    have hbase : B0 + jBlkLen * start + jBlkLen = B0 + jBlkLen * (start + 1) := by
      rw [Nat.mul_succ]
      omega
    rcases r with ⟨_ | ⟨st',f,e⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (B0 + jBlkLen * start + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (B0 + jBlkLen * start + jBlkLen)
        (B1StageRunIn.jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      rw [hbase] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' e).res H u
        (B0 + jBlkLen * (start + 1)) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,e''⟩,t'⟩
      · cases h
      · have hp : p = (st'',f :: fs,e'') := (Option.some.inj h).symm
        have hcur : Inv (start + 1) st' e :=
          step ⟨start,by omega⟩ active before ws (st',f,e) hinv (by rw [hr])
        obtain ⟨hlast,hvisit⟩ := ih (start + 1) (by omega) true st' e (st'',fs,e'') hcur (by rw [hrest])
        refine ⟨?_,?_⟩
        · rw [hp,show start + (m + 1) = start + 1 + m by omega]
          exact hlast
        · intro k hlo hhi
          by_cases hk0 : k.val = start
          · have hk : k = ⟨start,by omega⟩ := Fin.ext hk0
            refine ⟨active,before,ws,(st',f,e),by rw [hk0]; exact hinv,?_,?_⟩
            · rw [hk,hr]
            · rw [hp,hk0,Nat.sub_self]
              rfl
          · obtain ⟨act,bf,prev,q,hbf,hq,hframe⟩ := hvisit k (by omega) (by omega)
            refine ⟨act,bf,prev,q,hbf,hq,?_⟩
            rw [hp,show k.val - start = (k.val - (start + 1)) + 1 by omega]
            exact hframe

/-! ## 3. The step law and the input tag from the ORIGINAL stage programs -/

/-- The ORIGINAL block stage at its own base preserves ALL THREE facts: custody (`block_stage_source`),
public context (`block_stage_context`) and the next public prior tag (`block_stage_tag`). -/
theorem cc_step {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (k : Fin blocks) (act : Bool) (bf : WireRun.RunState Committed)
    (prev : Dig) (q : WireRun.RunState Committed × Frame × Dig)
    (hI : ccInv s.prepared u k.val bf prev)
    (h : ((jBlkFixedProg L hL cs C bad s k act bf prev).res H u (jBlkBase + jBlkLen * k.val)).1 = some q) :
    ccInv s.prepared u (k.val + 1) q.1 q.2.2 := by
  refine ⟨SolB1DSourceRun.block_stage_source hL cs C bad hStg s k act bf prev H u _ q hI.1 h,
    (SolB1DFramePublic.block_stage_context hL cs C bad hStg s k act bf prev H u _ q h).trans hI.2.1,?_⟩
  rw [SolB1DFramePublic.block_stage_tag hL cs C bad hStg s k act bf prev H u _ q h,cc_in_tag_succ]
  apply congrArg (posTagOfVJ u)
  rw [Nat.mul_succ]
  omega

/-- The ORIGINAL input stage's emitted end tag is the public tag at `inputEndBase base + 411`. -/
theorem cc_input_tag {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p) :
    p.2.2 = posTagOfVJ u (inputEndBase base + 411) := by
  obtain ⟨c,hp,sps,o,te,hs,_,_⟩ := inc_stage_witnesses hL cs C hStg s tok active before H u base (by rw [h]; rfl)
  let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1 e.mah.1 e.token.1 e.token.2).1 =
    some p at h
  rw [hs] at h
  have ho := SolB1DFramePublic.input_assemble_context C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps e.cur
    e.mah.1 e.token.1 e.token.2 p h
  rw [ho.2]
  exact SolB1DFramePublic.input_end_tag hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)

/-! ## 4. The actual whole-stage run -/

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic dInstStatic verdictOf)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk)

/-- **Combined chain at the actual run.** From the original whole-stage success alone, the input
stage's output satisfies ALL THREE facts at index 0 (fresh-state custody, `head_public_context`,
`cc_input_tag`), and ONE chain induction gives, for EVERY block, ONE witness `before` / `ws` / `q`
carrying custody, the public context and `ws = ccInTag u k` together with the original stage equation
and the emitted frame position. The final chain state carries the invariant at index `blocks`. -/
theorem cc_stages {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    ccInv s.prepared u 0 d.input.1 d.input.2.2 ∧ ccInv s.prepared u blocks d.block.1 d.block.2.2 ∧
      ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
        (q : WireRun.RunState Committed × Frame × Dig),
        ccInv s.prepared u k.val before ws ∧
        ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
          H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1 := by
  intro s C
  let h := SolB1DRunCuts.headAt hL cfg hdom hsh cs s (verdictOf x) H u
  have hInStg := B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x))
  have hBlkStg := B1StageRunIn.shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x))
  have hstart := SolB1DSourceRun.start_source_custody s h.header h.source
  have hi := SolB1DSourceRun.input_stage_source hL cs C hInStg s h.token true
    (mkStartState s h.header h.source) H u jInBase d.input hstart hd.1
  have hc := (SolB1DFramePublic.input_stage_context hL cs C hInStg s h.token true
    (mkStartState s h.header h.source) H u jInBase d.input hd.1).trans
    (SolB1DFramePublic.head_public_context hL cfg hdom hsh cs s (verdictOf x) H u)
  have ht := cc_input_tag hL cs C hInStg s h.token true (mkStartState s h.header h.source) H u jInBase d.input hd.1
  rw [inputEndBase_global] at ht
  have hI0 : ccInv s.prepared u 0 d.input.1 d.input.2.2 := ⟨hi,hc,ht.trans (cc_in_tag_zero u).symm⟩
  have hch : ((jBlkChainFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s
      0 blocks (by decide) true d.input.1 d.input.2.2).res H u (jBlkBase + jBlkLen * 0)).1 = some d.block := by
    rw [Nat.mul_zero,Nat.add_zero]
    exact hd.2.1
  have hcc := cc_chain_inv hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) hBlkStg s H u jBlkBase
    (ccInv s.prepared u)
    (fun k act bf prev q hI hq => cc_step hL cs C _ hBlkStg s H u k act bf prev q hI hq)
    blocks 0 (by decide) true d.input.1 d.input.2.2 d.block hI0 hch
  refine ⟨hI0,by simpa only [Nat.zero_add] using hcc.1,?_⟩
  intro k
  obtain ⟨act,before,ws,q,hbf,hq,hframe⟩ := hcc.2 k (Nat.zero_le _) (by simpa only [Nat.zero_add] using k.isLt)
  exact ⟨act,before,ws,q,hbf,hq,by simpa only [Nat.sub_zero] using hframe⟩

/-- The conclusion of `cc_stages`, as a predicate on the stage values (for the specification). -/
def ccStagesOk {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
  ccInv s.prepared u 0 d.input.1 d.input.2.2 ∧ ccInv s.prepared u blocks d.block.1 d.block.2.2 ∧
    ∀ k : Fin blocks, ∃ (act : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (q : WireRun.RunState Committed × Frame × Dig),
      ccInv s.prepared u k.val before ws ∧
      ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg (verdictOf x))) s k act before ws).res
        H u (jBlkBase + jBlkLen * k.val)).1 = some q ∧ d.block.2.1[k.val]? = some q.2.1

theorem cc_stages_ok {Hdr PB Theta : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Theta R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    ccStagesOk hL R hR hW hIn hOut cfg dBase x cs H u d :=
  cc_stages hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d hd

/-- The public binding at every combined-chain state is the first public context digest. -/
theorem cc_binding (source : PreparedPairSource) (u : ℕ → Dig) (i : ℕ) (st : WireRun.RunState Committed)
    (ws : Dig) (h : ccInv source u i st ws) : st.binding = (publicContext u).1 :=
  congrArg Prod.fst h.2.1

/-! ## 5. Encoder control: the wire start -/

/-- Changing ONLY the wire start of a frame the ORIGINAL block encoder accepts changes or refuses its
bytes. -/
theorem cc_encode_start_change (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (b s s' e : Dig)
    (bytes : List UInt8) (hs : s' ≠ s) (h : encodeBlockJPure g rev2 k f b s e = .ok bytes) :
    encodeBlockJPure g rev2 k f b s' e ≠ .ok bytes := by
  intro h'
  unfold encodeBlockJPure at h h'
  cases hl : jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error err =>
    rw [hl] at h
    cases h
  | ok limit =>
    rw [hl] at h h'
    simp only [Bind.bind, Except.bind] at h h'
    by_cases hc : (g.slots.length ≠ g.terms.length ||
        !jValidates g blockTowerCap f) = true
    · rw [ite_eq_left hc] at h
      cases h
    · rw [ite_eq_right hc] at h h'
      cases hp : packMaskPure g f.maskOpen with
      | error err =>
        rw [hp] at h
        cases h
      | ok mask =>
        rw [hp] at h h'
        unfold QLEmit.ebPost at h h'
        dsimp only at h h'
        split at h
        · cases h
        split at h'
        · cases h'
        have h1 := Except.ok.inj h
        have h2 := Except.ok.inj h'
        have h12 := h2.trans h1.symm
        simp only [List.append_assoc, List.append_cancel_left_eq] at h12
        have hl1 := (List.append_inj h12 (by simp only [List.Vector.toList_length])).1
        exact hs (List.Vector.toList_injective hl1)

/-! ## 6. Getter control and specification -/

open ZK60.Circuit (GF)
open ZK60.ZKW16
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astQs)

section Control

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)

/-- Getter control: at every block, view and enclosing data, replacing the public incoming tag
`ccInTag u k` by ANY other word changes or refuses the ORIGINAL encoder's bytes. -/
def ccStartControl : Prop :=
  ∀ (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin blocks)
    (x2 : SegL2View GF shdP_K (shdP_L2Spec (blkSeg k)) (astQs (blkSeg k))) (b et : Dig)
    (tow bytes : List UInt8) (ws' : Dig),
    ws' ≠ ccInTag (extend (vJ B W v)) k.val →
    ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 b (ccInTag (extend (vJ B W v)) k.val) et tow = .ok bytes →
    ZkSDXMF1.mfBlockGet B hdom hsh hx0 W v vd x1 k x2 b ws' et tow ≠ .ok bytes

theorem cc_start_control : ccStartControl B hdom hsh hx0 W v vd := by
  intro x1 k x2 b et tow bytes ws' hne h
  unfold ZkSDXMF1.mfBlockGet at h ⊢
  exact cc_encode_start_change _ true k _ b _ ws' et bytes hne h

end Control

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)

/-- REAL accepting deployed vectors: one `Ends` whose original stages satisfy the combined chain
statement (`ccStagesOk`: ONE witness per block with custody, public context and public incoming tag),
for every admitted input, verdict and installed full coin; the wire-start getter control is inside the
specification at the same instance. Component witness; the final Dp NV is separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), (∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        ccStagesOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e.stages) ∧
        ccStartControl B admDom admSh ⟨x⟩ W v vd

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  refine ⟨v, ha, fun vd y cs => ⟨?_, cc_start_control B admDom admSh ⟨admX⟩ W v vd⟩⟩
  obtain ⟨e, he, _⟩ := SolB1DClaimsPin.claimsPin_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd
    ha y cs
  exact ⟨e, he, cc_stages_ok le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
    admRunS_outValid (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig)
    (extend (vJ B W v)) e.stages he.1⟩

/-- The wire-start encoder control, as a standalone statement. -/
theorem nonVacuity_discriminates (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (b s s' e : Dig)
    (bytes : List UInt8) (hs : s' ≠ s) (h : encodeBlockJPure g rev2 k f b s e = .ok bytes) :
    encodeBlockJPure g rev2 k f b s' e ≠ .ok bytes :=
  cc_encode_start_change g rev2 k f b s s' e bytes hs h

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCC1
