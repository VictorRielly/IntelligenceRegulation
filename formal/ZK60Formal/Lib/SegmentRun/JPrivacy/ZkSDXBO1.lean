/-
Output receipt: the ACTUAL piece-[B] model output, the exact accepted frame envelope and the exact
accepted middle-chain length.

1. **All-v raw model bridge** (no acceptance premise). At the ACTUAL `B := ZkSAInst.bPartA .. hPins hdom
   hfit`, for EVERY `W`, answer vector `v`, admissible input `x` and coin `cs`, the model output
   `(B.FM W).out x cs v` is the ORIGINAL whole-run program `jRunFixedProg .. x cs` run at the fixed answers
   `extend (vJ B W v)` (`bo_model_out`, at the default oracle; `bo_model_out_H`, at every oracle;
   `bo_model_out_S`, at the seal's `ZkSAsm.bPartS`). The existence of an admissible input is furnished by
   `x` itself (`bPartA_FM_adm` at `⟨x⟩`); the length cast `BPartA.hk` is removed by the one-sided
   `bo_extend_castV`, and the model is identified by substitution of the `bPartA_FM_adm` equation
   (`bo_model_out_gen`), never by a definitional check across two model records.

2. **Accepted envelope at a GIVEN `e`.** `bo_tail_env` is the generic three-stage envelope over
   `SolB1DRunCuts.TailOps`, with the three frame values as explicit DATA; `bo_run_env` instantiates it at
   the ORIGINAL stage programs (`run_tail`, `actualTailOps`) from `StagesOk`; `bo_ends_out`: an `EndsOk`
   witness `e` at the SAME `x` / `cs` / answers gives
   `(B.FM W).out x cs v = (some (boStmt cfg u (verdictOf x)), .ok (e.stages.input.2.1 ::
   (e.stages.block.2.1 ++ [e.stages.output.2.1])))`, where `boStmt cfg u verdict` uses only the public
   header, the public token root `(levelsOfV u 11 0).getRoot` and the verdict.

3. **Exact chain length.** `bo_chain_length` (one induction over the ORIGINAL `jBlkChainFixedProg`),
   `bo_block_length` (`StagesOk` gives `d.block.2.1.length = blocks`), `bo_ends_length`
   (`e.stages.block.2.1.length = 26`) and `bo_ofFn` (26 frames plus all 26 positions give the
   `List.ofFn` list).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCC2

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBO1

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J (blocks)
open ZK60.ProtocolClassify (ClsStmt abLabShape StgSame)
open ZK60.RunShape (ClassifyRunPublicP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ProverTower (Committed)
open NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS (FSModelD)
open ZK60.Lib.SegmentRun.JPrivacy.B1FSModel (jB1FM)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA bPartA bPartA_FM_adm)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (castV vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts
  (StageValue ChainValue TailOps tailForm tail_res tailCuts tailReceipt blockAfter outputAfter actualTailOps
    headAt run_tail)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Stages StagesOk Ends EndsOk asAdm verdict_asAdm)

/-! ## 1. The all-v raw model bridge at the ACTUAL piece [B] -/

/-- Reading an answer vector through a length cast does not change its extension. -/
theorem bo_extend_castV {n m : ℕ} (h : n = m) (v : Fin n → Dig) : extend (castV h v) = extend v := by
  subst h
  rfl

/-- The output field of the opaque slice model is the program's receipt at the fixed answers (generic in the
program and its slice specification, so neither is ever unfolded). -/
theorem bo_slice_out {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung}
    {tB : Fin blocks → JBlkTailChain} {X Out : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (prog : X → JFullSaltedCoins rJ tJ rB tB → PProg (QB L) Dig Out)
    (depF : (QB L → Dig) → Finset (QB L))
    (hdep_sep : ∀ H H', (∀ z ∈ (depF H : Set (QB L)), H z = H' z) →
      (depF H' : Set (QB L)) = (depF H : Set (QB L)))
    {nT nL nN : ℕ} {stIn : B1SliceCore.JTrTag → TrChainState 0}
    {stOut : B1SliceCore.JTrTag → TrChainState (0 + jRunPts)}
    {trees : FullSaltedCoinsCountBridge.JTreeId → Prop} {sched : ℕ → B1SliceCore.RawPtSpecJ}
    {post : X → (QB L → Dig) → (ℕ → Dig) → Out → Prop}
    (hslice : ∀ x cs, B1SliceCore.SliceSpecJ L (fun H => (depF H : Set (QB L))) cs (prog x cs)
      0 jRunPts nT nL nN stIn stOut trees sched (fun _ _ => True) (post x))
    (vis : (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → Prop)
    (vp : Out → (QB L → Dig) → (Fin jZKShape.pts → Dig) → Fin jZKShape.pts → QB L)
    (hvis : ∀ x cs H v i, vis v i →
      PProg.ptsOf (B1SliceCore.jPadQ L hL) (prog x cs) H v i = vp (PProg.outOf (prog x cs) v) H v i)
    (x : X) (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin jZKShape.pts → Dig) :
    (B1FSModel.modelD_of_slice hL prog depF hdep_sep hslice vis vp hvis).out x cs v =
      (prog x cs).res (fun _ => default) (extend v) 0 :=
  rfl

section Bridge

variable {Hdr PB Θ : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **Generic model bridge.** Any receipt model EQUAL to `jB1FM` (by an equation, not by a definitional
check), read through ANY length cast `hk`, outputs the ORIGINAL whole-run program at the fixed answers. -/
theorem bo_model_out_gen (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (M : FSModelD (QB L) Dig (JAdmInput R) (JFullSaltedCoins rJ tJ rB tB) (Option (ClsStmt Hdr) × Except Unit JFrames))
    (hk : M.k = jZKShape.pts)
    (hM : M = jB1FM L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (v : Fin M.k → Dig) :
    M.out x cs v =
      (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res (fun _ => default) (extend (castV hk v)) 0 := by
  rw [bo_extend_castV hk v]
  subst hM
  exact bo_slice_out hL (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase)
    (B1SliceCore.jDepFinset hL cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (B1SliceCore.jDepFinset_sep hL cfg.domain (cfg.hw cfg.hdr).shape hdom hsh)
    (jRunSliceSpecJ hL R hR hW hIn hOut cfg hdom hsh dBase)
    (B1FSModel.jVis L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB)
    (B1FSModel.jVP L hL R hR hW hIn hOut cfg hdom hsh dBase rJ tJ rB tB)
    (B1FSModel.jB1FM_hvis L hL R hR hW hIn hOut cfg hdom hsh dBase hx0) x cs v

variable (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ L)
  (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
    (cfg.hw cfg.hdr).chunk.length + 84) ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)

/-- **The all-v raw bridge at the ACTUAL `bPartA`**: for EVERY `W`, answer vector `v`, admissible input `x`
and coin `cs`, with no acceptance premise. `hsh` is any proof (in particular the canonical one that
`bPartAdm` passes to `jB1FM`). -/
theorem bo_model_out (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v =
      (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res (fun _ => default)
        (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) 0 :=
  bo_model_out_gen hdom hsh ⟨x⟩ _ ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).hk W)
    (bPartA_FM_adm L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit ⟨x⟩ W) x cs v

/-- The all-v raw bridge at EVERY oracle `H` (the whole-run result does not read the oracle). -/
theorem bo_model_out_H (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) :
    ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v =
      (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H
        (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) 0 :=
  (bo_model_out hPins hdom hfit hsh W v x cs).trans
    (jRunFixedProg_resIndepH hL R hR hW hIn hOut cfg hdom hsh dBase x cs _ H _ 0)

end Bridge

/-- The all-v raw bridge at the seal's piece [B] (`ZkSAsm.bPartS`, the `B` of `DPartA.hdecomp_some`). -/
theorem bo_model_out_S {Hdr PB Θ : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R} {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (hPins : JConfigPinsS R cfg) (hdom : cfg.domain = JDeployedConstsJ.jRunDomainBytes)
    (hp : JRunSoundClosure.FarDepSJ.JHdrPinS cfg.hw)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (W : Unit)
    (v : Fin ((ZkSAsm.bPartS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hp).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) :
    ((ZkSAsm.bPartS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hp).FM W).out x cs v =
      (jRunFixedProg L hL R hR hW hIn hOut cfg (ZkSAsm.hdomS L hL R cfg hdom) hsh dBase x cs).res H
        (extend (vJ (ZkSAsm.bPartS L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hp) W v)) 0 :=
  bo_model_out_H hPins (ZkSAsm.hdomS L hL R cfg hdom) (ZkSAsm.hfitS L hL R cfg hp) hsh W v x cs H

/-! ## 2. The accepted envelope at a GIVEN `e` -/

/-- **The public statement**: the public header, the public token root and the verdict only. -/
def boStmt {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (u : ℕ → Dig) (verdict : ℕ) : ClsStmt Hdr :=
  ⟨cfg.hdr, (levelsOfV u 11 0).getRoot, verdict⟩

/-- **Generic three-stage envelope**: the three frame values `i` / `b` / `o` are explicit DATA; the
three original stage equations at their own bases give the whole receipt. -/
theorem bo_tail_env {Hdr : Type} {L : ℕ} (p : TailOps L) (hdr : Hdr) (root : Dig) (verdict : ℕ)
    (st : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig)
    (base nI nB nO bB bO : ℕ) (hI : p.input.PtLen nI)
    (hB : ∀ act s tag, (p.block act s tag).PtLen nB)
    (hO : ∀ act s tag, (p.output act s tag).PtLen nO)
    (hbB : base + nI = bB) (hbO : base + nI + nB = bO)
    (i : StageValue) (b : ChainValue) (o : StageValue)
    (hi : (p.input.res H v base).1 = some i)
    (hb : ((p.block true i.1 i.2.2).res H v bB).1 = some b)
    (ho : ((p.output true b.1 b.2.2).res H v bO).1 = some o) :
    (tailForm p hdr root verdict st).res H v base =
      (some ⟨hdr, root, verdict⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) := by
  subst hbB hbO
  rw [tail_res p hdr root verdict st H v base nI nB nO hI hB hO]
  let c := tailCuts p st H v base nI nB
  have hi' : c.input.1 = some i := hi
  have hbe : c.block = (p.block true i.1 i.2.2).res H v (base + nI) := by
    change (blockAfter p st c.input).res H v (base + nI) = _
    unfold blockAfter
    rw [hi']
  have hb' : c.block.1 = some b := by
    rw [hbe]
    exact hb
  have hoe : c.output = (p.output true b.1 b.2.2).res H v (base + nI + nB) := by
    change (outputAfter p st c.input c.block).res H v (base + nI + nB) = _
    unfold outputAfter
    rw [hi', hb']
  have ho' : c.output.1 = some o := by
    rw [hoe]
    exact ho
  change (some (⟨hdr, root, verdict⟩ : ClsStmt Hdr), tailReceipt c) = _
  unfold tailReceipt
  rw [hi', hb', ho']

/-- The generic envelope stated directly on the tail combinator `jRunTailProgOf` (any three stage
programs, frame values as DATA). -/
theorem bo_tail_envOf {Hdr : Type} {L : ℕ} (pIn : PProg (QB L) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB L) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB L) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (verdict : ℕ)
    (st : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig)
    (base nI nB nO bB bO : ℕ) (hI : pIn.PtLen nI)
    (hB : ∀ act s tag, (pBlk act s tag).PtLen nB)
    (hO : ∀ act s tag, (pOut act s tag).PtLen nO)
    (hbB : base + nI = bB) (hbO : base + nI + nB = bO)
    (i : StageValue) (b : ChainValue) (o : StageValue)
    (hi : (pIn.res H v base).1 = some i)
    (hb : ((pBlk true i.1 i.2.2).res H v bB).1 = some b)
    (ho : ((pOut true b.1 b.2.2).res H v bO).1 = some o) :
    (jRunTailProgOf L pIn pBlk pOut hdr root verdict st).res H v base =
      (some ⟨hdr, root, verdict⟩, .ok (i.2.1 :: (b.2.1 ++ [o.2.1]))) :=
  bo_tail_env ⟨pIn, pBlk, pOut⟩ hdr root verdict st H v base nI nB nO bB bO hI hB hO hbB hbO i b o hi hb ho

section Env

variable {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung}
  {tB : Fin blocks → JBlkTailChain}

/-- **The accepted envelope of the ORIGINAL whole run** from the original stage equations
(`StagesOk d`): the public statement and the three accepted frame values, in order. -/
theorem bo_run_env {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H u 0 =
      (some (boStmt cfg u (verdictOf x)), .ok (d.input.2.1 :: (d.block.2.1 ++ [d.output.2.1]))) := by
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H u
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
  let st := mkStartState s h.header h.source
  have hr := run_tail hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u
  change (jRunFixedProg L hL R hR hW hIn hOut cfg hdom hsh dBase x cs).res H u 0 =
    (jRunTailProg L hL cs C (shieldBad (dInstStatic cfg (verdictOf x))) s cfg.hdr (verdictOf x)
      h.token st).res H u jInBase at hr
  rw [hr]
  unfold jRunTailProg
  have hi := (jIncSliceSpecJ hL (fun _ => ∅) cs C (shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x)))
    s h.token true st 1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide)).hptLen
  exact bo_tail_envOf _ _ _
    cfg.hdr h.token.getRoot (verdictOf x) st H u jInBase jIncLen (jBlkLen * blocks) jOutcLen jBlkBase jOutBase hi
    (fun act st' tag => (jBlkChainFixedProg_ptLen_resIndepH hL cs C
      (shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x))) (shieldBad (dInstStatic cfg (verdictOf x))) s
      0 blocks (by decide) act st' tag).1)
    (fun act st' tag => (jOutcFixedProg_ptLen_resIndepH hL cs C
      (shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x))) s act st' tag).1)
    (by simp only [jBlkBase]) (by simp only [jOutBase, jBlkBase]) d.input d.block d.output hd.1 hd.2.1 hd.2.2

end Env

/-! ## 3. The exact accepted chain length -/

section Len

variable {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung}
  {tB : Fin blocks → JBlkTailChain}

/-- **One induction over the ORIGINAL chain**: a successful run of `m` blocks emits exactly `m` frames. -/
theorem bo_chain_length {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) QLTopB.cBlkP) (s : NativeSample)
    (H : QB L → Dig) (u : ℕ → Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
      (B0 : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      ((jBlkChainFixedProg L hL cs C bad s start m hb active before ws).res H u B0).1 = some p →
      p.2.1.length = m := by
  induction m with
  | zero =>
    intro start hb active before ws B0 p h
    unfold jBlkChainFixedProg at h
    cases active
    · cases h
    · change some (before,[],ws) = some p at h
      cases Option.some.inj h
      rfl
  | succ m ih =>
    intro start hb active before ws B0 p h
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen B0
      (jBlkFixedProg_ptLen_resIndepH hL cs C hStg bad s ⟨start,by omega⟩ active before ws).1] at h
    generalize (jBlkFixedProg L hL cs C bad s ⟨start,by omega⟩ active before ws).res H u B0 = r at h
    rcases r with ⟨_ | ⟨st',f,e⟩,t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (B0 + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) false _ ws).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (B0 + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg L hL cs C bad s (start + 1) m (by omega) true st' e).res H u
        (B0 + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'',fs,e''⟩,t'⟩
      · cases h
      · have hp : p = (st'',f :: fs,e'') := (Option.some.inj h).symm
        have hfs : fs.length = m := ih (start + 1) (by omega) true st' e (B0 + jBlkLen) (st'',fs,e'') (by rw [hrest])
        rw [hp]
        exact congrArg Nat.succ hfs

/-- **The accepted middle chain has exactly `blocks` frames**, from the original stage equations. -/
theorem bo_block_length {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (d : Stages)
    (hd : StagesOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u d) :
    d.block.2.1.length = blocks :=
  bo_chain_length hL cs (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x)))
    (shieldBad (dInstStatic cfg (verdictOf x))) (shieldConfigR_blk_stgSame (dInstStatic cfg (verdictOf x)))
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs) H u blocks 0 (by decide) true d.input.1 d.input.2.2
    jBlkBase d.block hd.2.1

/-- **The exact accepted middle-chain length, 26**, at any `EndsOk` witness. -/
theorem bo_ends_length {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (u : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u e) :
    e.stages.block.2.1.length = 26 :=
  bo_block_length hL R hR hW hIn hOut cfg hdom hsh dBase x cs H u e.stages he.1

end Len

/-- A list of exactly `blocks` entries whose every position is given is the `List.ofFn` list. -/
theorem bo_ofFn {α : Type} (l : List α) (f : Fin blocks → α) (hlen : l.length = blocks)
    (h : ∀ k : Fin blocks, l[k.val]? = some (f k)) : l = List.ofFn f := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_ofFn]
  by_cases hn : n < blocks
  · rw [dite_eq_left hn]
    exact h ⟨n, hn⟩
  · rw [dite_eq_right hn]
    exact List.getElem?_eq_none (by omega)

/-! ## 4. The accepted envelope of the ACTUAL model output, at a GIVEN `e` -/

section Actual

variable {Hdr PB Θ : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ L)
  (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
    (cfg.hw cfg.hdr).chunk.length + 84) ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)

/-- **The accepted envelope at a GIVEN `e`**: an `EndsOk` witness `e` at the SAME input `x`, coin `cs` and
answers `extend (vJ B W v)` fixes the ACTUAL model output to the public statement and the three accepted
frame values of THAT `e`, in order. -/
theorem bo_ends_out (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H
      (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) e) :
    ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v =
      (some (boStmt cfg (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v))
          (verdictOf x)),
        .ok (e.stages.input.2.1 :: (e.stages.block.2.1 ++ [e.stages.output.2.1]))) :=
  (bo_model_out_H hPins hdom hfit hsh W v x cs H).trans
    (bo_run_env hL R hR hW hIn hOut cfg hdom hsh dBase x cs H _ e.stages he.1)

/-- The same envelope with the verdict read from the classifier (`classifySpecP R x.1 = some verdict`, the
`hx` of `DPartA.hdecomp_some`). -/
theorem bo_ends_out_verdict (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (verdict : ℕ) (x : JAdmInput R) (hx : classifySpecP R x.1 = some verdict)
    (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H
      (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) e) :
    ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v =
      (some (boStmt cfg (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v))
          verdict),
        .ok (e.stages.input.2.1 :: (e.stages.block.2.1 ++ [e.stages.output.2.1]))) := by
  rw [bo_ends_out hPins hdom hfit hsh W v x cs H e he, Option.some.inj ((hvOf x).symm.trans hx)]

/-- **The combined accepted same-`e` predicate**: the ACTUAL model output is the envelope of `e`, and the
middle chain of `e` has exactly 26 frames. -/
def boReady (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends) : Prop :=
  ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v =
      (some (boStmt cfg (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v))
          (verdictOf x)),
        .ok (e.stages.input.2.1 :: (e.stages.block.2.1 ++ [e.stages.output.2.1]))) ∧
    e.stages.block.2.1.length = 26

theorem bo_ready_of (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H
      (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) e) :
    boReady hPins hdom hfit W v x cs e :=
  ⟨bo_ends_out hPins hdom hfit hsh W v x cs H e he, bo_ends_length hL R hR hW hIn hOut cfg hdom hsh dBase x cs H _ e he⟩

/-- **Ready at ONE `e`**: on the accepted branch, ONE `EndsOk` witness carries the complete combined chain
statement (`ZkSDXCC2.ccReady`, all 26 blocks) AND the model-output envelope with the exact length. -/
theorem bo_ready (hx0 : Nonempty (JAdmInput R)) (W : Unit)
    (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig) (vd : ℕ)
    (ha : goodAt (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) hdom hsh hx0 W v)
    (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ∃ e : Ends, EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs (fun _ => zeroDig)
        (extend (vJ (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) W v)) e ∧
      ZkSDXCC2.ccReady (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit) hdom hsh hx0 hPins
        W v vd y cs e ∧
      boReady hPins hdom hfit W v (asAdm y) cs e := by
  obtain ⟨e, he, hc⟩ := ZkSDXCC2.cc_ready (bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit)
    hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hc, bo_ready_of hPins hdom hfit hsh W v (asAdm y) cs _ e he⟩

end Actual

/-! ## 5. Control and non-vacuity -/

/-- The receipt-shape control: an output that is never a refused receipt, carries a statement, and whose
accepted receipt has exactly `1 + 26 + 1 = 28` frames. -/
def boControl {Hdr : Type} (out : Option (ClsStmt Hdr) × Except Unit JFrames) : Prop :=
  out.1.isSome = true ∧ (∀ st, out ≠ (st, .error ())) ∧
    ∀ st (fs : JFrames), fs.length ≠ 28 → out ≠ (st, .ok fs)

/-- The control holds for any output of the accepted envelope shape with a 26-frame middle chain. -/
theorem bo_control_of {Hdr : Type} (stmt : ClsStmt Hdr) (fi fo : Frame) (fb : List Frame) (hb : fb.length = 26) :
    boControl ((some stmt, .ok (fi :: (fb ++ [fo]))) : Option (ClsStmt Hdr) × Except Unit JFrames) := by
  refine ⟨rfl, fun st h => ?_, fun st fs hl h => ?_⟩
  · cases (Prod.mk.inj h).2
  · have h2 := Except.ok.inj (Prod.mk.inj h).2
    rw [← h2, List.length_cons, List.length_append, List.length_singleton, hb] at hl
    exact hl rfl

/-- **The control at the ACTUAL model output** on any `EndsOk` witness: it is never a refused receipt, and
any receipt with a frame count other than 28 differs from it. -/
theorem bo_control {Hdr PB Θ : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R} {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ L)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
      (cfg.hw cfg.hdr).chunk.length + 84) ≤ L)
    (W : Unit) (v : Fin ((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).k → Dig)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (e : Ends)
    (hr : boReady hPins hdom hfit W v x cs e) :
    boControl (((bPartA L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W).out x cs v) := by
  rw [hr.1]
  exact bo_control_of _ _ _ _ hr.2

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh admFit)

/-- REAL accepting deployed vectors at the ACTUAL piece [B] (`bPartA` at `admRunS`, its pins and fits):
for every public draw, rung choice and `W` some answer vector is accepted, and for every admitted input,
verdict and installed full coin ONE `EndsOk` witness carries the combined chain statement and the
model-output envelope with 26 middle frames. The control is INSIDE: at that SAME model output, no refused
receipt and no receipt with a frame count other than 28 is produced. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain) (W : Unit),
    ∃ v : Fin ((bPartA (Hdr := Unit) (PB := Dig) (Θ := Unit) (2 ^ 20) le_rfl admRunS admRunS_shieldU1
        admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB
        CompleteSVJ.jConfigPinsS_adm admDom admFit).FM W).k → Dig,
      goodAt (bPartA (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
        admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit)
        admDom admSh ⟨x⟩ W v ∧
      ∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),
        (∃ e : Ends,
          EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
            (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig)
            (extend (vJ (bPartA (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
              admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom
              admFit) W v)) e ∧
          ZkSDXCC2.ccReady (bPartA (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
            admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom
            admFit) admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e ∧
          boReady CompleteSVJ.jConfigPinsS_adm admDom admFit W v (asAdm y) cs e) ∧
        boControl (((bPartA (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid
          admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom
          admFit).FM W).out (asAdm y) cs v)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB
    (bPartA (2 ^ 20) le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
      (jDeployedConfigS admRunS) dBase rJ tJ rB tB CompleteSVJ.jConfigPinsS_adm admDom admFit) ⟨admX⟩ W
  refine ⟨v, ha, fun vd y cs => ?_⟩
  obtain ⟨e, he, hc, hr⟩ := bo_ready CompleteSVJ.jConfigPinsS_adm admDom admFit admSh ⟨admX⟩ W v vd ha y cs
  exact ⟨⟨e, he, hc, hr⟩, bo_control CompleteSVJ.jConfigPinsS_adm admDom admFit W v (asAdm y) cs e hr⟩

/-- Failure control exercising the envelope: an output of the accepted envelope shape whose middle chain
does NOT have 26 frames fails the receipt-count control (here: an empty middle chain). -/
theorem nonVacuity_discriminates {Hdr : Type} (stmt : ClsStmt Hdr) (fi fo : Frame) :
    ¬ boControl ((some stmt, .ok (fi :: ([] ++ [fo]))) : Option (ClsStmt Hdr) × Except Unit JFrames) := by
  intro h
  exact h.2.2 stmt (fi :: ([] ++ [fo])) (by simp) rfl

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBO1
