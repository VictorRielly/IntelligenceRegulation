/-
Route (b1), D110, piece [D], `D2`: the code's slot checks and `α` / table guards of EVERY segment, derived from
`jAccepts .. v` alone (the agreed answer-vector condition of the [D] lanes, `good v := jAccepts .. v`).

* `chain_some`: an accepted block chain (`B1StageProg.jBlkChainFixedProg`) has every block accepted at its base
  `b + jBlkLen * i`.
* **`jAccepts_checks`**: if `jAccepts .. v`, then at the answers `extend v`, for every admissible input `x` (its
  configuration `C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))`):
  - IN-C: `incAlphaBad (incCtx C.input.pub (incHeadCh .. jInBase)) = false` and its `4` slots pass
    `ZkSD2Acc.SlotChecks` at `jIncP0`'s positions from `incSlotBase .. jInBase`;
  - block `k`: `shieldBad (dInstStatic cfg (verdictOf x)) k (blkBga .. (jBlkBase + jBlkLen * k)) = false` and its
    `23` slots pass the checks at `cBlkP`'s positions;
  - OUT-C: `outcAlphaBad (outcHeadCh .. jOutBase) = false` and its `8` slots pass the checks at `cCfg.output.bp`'s
    positions.
  So no separate condition is added to `good`: each code-checked condition is a consequence of `jAccepts`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the IN-C, block and OUT-C slot bases of the whole run are concrete
numbers below `jRunPts`; failure control (`nonVacuity_discriminates`): IN-C's first slot base differs from block
`0`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Run

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (ptLen_of_sliceSpecJ jHdrFixedProg_ptLen
  jBlkFixedProg_ptLen_resIndepH jBlkChainFixedProg_ptLen_resIndepH jOutcFixedProg_ptLen_resIndepH
  shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (SlotChecks)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg
open private commitTableFixedProg_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ## 1. An accepted block chain -/

/-- **Every block of an accepted chain is accepted**: block `k` (`start ≤ k < start + m`) at its base
`b + jBlkLen * (k - start)`. -/
theorem chain_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (C : NativeConfig)
    (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (H : QB Lq → Dig) (u : ℕ → Dig) (m : ℕ) :
    ∀ (start : ℕ) (hb : start + m ≤ blocks) (active : Bool) (before : WireRun.RunState Committed) (prevTag : Dig)
      (b : ℕ) (p : WireRun.RunState Committed × List Frame × Dig),
      ((jBlkChainFixedProg Lq hL20 cs C bad s start m hb active before prevTag).res H u b).1 = some p →
      ∀ k : Fin blocks, start ≤ k.val → k.val < start + m → ∃ (act : Bool) (bf : WireRun.RunState Committed)
        (ws : Dig) (q : WireRun.RunState Committed × Frame × Dig),
        ((jBlkFixedProg Lq hL20 cs C bad s k act bf ws).res H u (b + jBlkLen * (k.val - start))).1 = some q := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ k hlo hhi; omega
  | succ m ih =>
    intro start hb active before prevTag b p h k hlo hhi
    unfold jBlkChainFixedProg at h
    rw [PProg.res_andThen H u _ _ jBlkLen b
      (jBlkFixedProg_ptLen_resIndepH hL20 cs C hStg bad s ⟨start, by omega⟩ active before prevTag).1] at h
    generalize hr : (jBlkFixedProg Lq hL20 cs C bad s ⟨start, by omega⟩ active before prevTag).res H u b = r at h
    rcases r with ⟨_ | ⟨st', f, e⟩, t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (b + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) false _ prevTag).1] at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (jBlkLen * m) (b + jBlkLen)
        (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hStg bad s (start + 1) m (by omega) true st' e).1] at h
      generalize hrest : (jBlkChainFixedProg Lq hL20 cs C bad s (start + 1) m (by omega) true st' e).res H u
        (b + jBlkLen) = rest at h
      rcases rest with ⟨_ | ⟨st'', fs, e''⟩, t'⟩
      · cases h
      · by_cases hk0 : k.val = start
        · have hk : k = ⟨start, by omega⟩ := Fin.ext hk0
          refine ⟨active, before, prevTag, (st', f, e), ?_⟩
          rw [hk0, Nat.sub_self, Nat.mul_zero, Nat.add_zero, hk, hr]
        · obtain ⟨act, bf, ws, q, hq⟩ := ih (start + 1) (by omega) true st' e (b + jBlkLen) (st'', fs, e'')
            (by rw [hrest]) k (by omega) (by omega)
          refine ⟨act, bf, ws, q, ?_⟩
          rw [show b + jBlkLen * (k.val - start) = b + jBlkLen + jBlkLen * (k.val - (start + 1)) by
            rw [show k.val - start = (k.val - (start + 1)) + 1 by omega, Nat.mul_succ]; omega]
          exact hq

/-! ## 2. The whole run: every stage of an accepted run is accepted -/

/-- The tail combinator at opaque stage programs: acceptance makes every stage's result `some`. -/
theorem tailOf_some {Hdr : Type} {Lq : ℕ} (pIn : PProg (QB Lq) Dig JStageOut)
    (pBlk : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JBlkChainOut)
    (pOut : Bool → WireRun.RunState Committed → Dig → PProg (QB Lq) Dig JStageOut)
    (hdr : Hdr) (root : Dig) (vd : ℕ) (st0 : WireRun.RunState Committed) (H : QB Lq → Dig) (u : ℕ → Dig)
    (hInPt : pIn.PtLen jIncLen) (hBlkPt : ∀ a st ws, (pBlk a st ws).PtLen (jBlkLen * blocks))
    (hOutPt : ∀ a st ws, (pOut a st ws).PtLen jOutcLen)
    (h : ((jRunTailProgOf Lq pIn pBlk pOut hdr root vd st0).res H u jInBase).2.isOk = true) :
    ∃ st1 f1 tag1, (pIn.res H u jInBase).1 = some (st1, f1, tag1) ∧
      ∃ st26 fs tag26, ((pBlk true st1 tag1).res H u jBlkBase).1 = some (st26, fs, tag26) ∧
        ∃ q, ((pOut true st26 tag26).res H u jOutBase).1 = some q := by
  have hbBlk : jInBase + jIncLen = jBlkBase := rfl
  have hbOut : jBlkBase + jBlkLen * blocks = jOutBase := rfl
  unfold jRunTailProgOf at h
  rw [PProg.res_andThen H u pIn _ jIncLen jInBase hInPt, hbBlk] at h
  generalize hrIn : pIn.res H u jInBase = rIn at h
  rcases rIn with ⟨_ | ⟨st1, fIn, tag1⟩, tIn⟩
  · dsimp only at h
    rw [PProg.res_andThen H u _ _ (jBlkLen * blocks) jBlkBase (hBlkPt false _ zeroDig), hbOut] at h
    generalize (pBlk false { st0 with transcript := tIn } zeroDig).res H u jBlkBase = rBl at h
    rw [PProg.res_andThen H u _ _ jOutcLen jOutBase (hOutPt false _ zeroDig)] at h
    generalize (pOut false { st0 with transcript := rBl.2 } zeroDig).res H u jOutBase = rO at h
    cases h
  · dsimp only at h
    rw [PProg.res_andThen H u _ _ (jBlkLen * blocks) jBlkBase (hBlkPt true st1 tag1), hbOut] at h
    generalize hrB : (pBlk true st1 tag1).res H u jBlkBase = rBl at h
    rcases rBl with ⟨_ | ⟨st26, fsB, tag26⟩, tB'⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ jOutcLen jOutBase (hOutPt false _ zeroDig)] at h
      generalize (pOut false { st0 with transcript := tB' } zeroDig).res H u jOutBase = rO at h
      cases h
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ jOutcLen jOutBase (hOutPt true st26 tag26)] at h
      generalize hrO : (pOut true st26 tag26).res H u jOutBase = rO at h
      rcases rO with ⟨_ | q, tO⟩
      · cases h
      · exact ⟨st1, fIn, tag1, rfl, st26, fsB, tag26, by rw [hrB], q, by rw [hrO]⟩

/-- **An accepted whole-run tail has its IN-C stage, every block and its OUT-C stage accepted.** -/
theorem tail_some {Hdr : Type} {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hInStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hBlkStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP) (hOutStg : StgSame C.output.bp cCfg.output.bp)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample) (hdr : Hdr) (vd : ℕ)
    (treeTok : MerkleLevels 11) (st0 : WireRun.RunState Committed) (H : QB Lq → Dig) (u : ℕ → Dig)
    (h : ((jRunTailProg Lq hL20 cs C bad s hdr vd treeTok st0).res H u jInBase).2.isOk = true) :
    (∃ q, ((jIncFixedProg Lq hL20 cs C s treeTok true st0).res H u jInBase).1 = some q) ∧
    (∀ k : Fin blocks, ∃ (act : Bool) (bf : WireRun.RunState Committed) (ws : Dig) (q : WireRun.RunState Committed ×
        Frame × Dig), ((jBlkFixedProg Lq hL20 cs C bad s k act bf ws).res H u (jBlkBase + jBlkLen * k.val)).1 =
          some q) ∧
    (∃ (bf : WireRun.RunState Committed) (ws : Dig) (q : WireRun.RunState Committed × Frame × Dig),
        ((jOutcFixedProg Lq hL20 cs C s true bf ws).res H u jOutBase).1 = some q) := by
  have hInPt : (jIncFixedProg Lq hL20 cs C s treeTok true st0).PtLen jIncLen :=
    ptLen_of_sliceSpecJ (jIncSliceSpecJ hL20 (fun _ => ∅) cs C hInStg s treeTok true st0
      1 0 (by decide) (fun _ => trChainTip 0 1 Nat.zero_lt_one) rfl rfl (by decide))
  unfold jRunTailProg at h
  obtain ⟨st1, f1, tag1, hIn1, st26, fs, tag26, hBl, q, hO⟩ := tailOf_some _ _ _ _ _ _ _ H u hInPt
    (fun a st ws => (jBlkChainFixedProg_ptLen_resIndepH hL20 cs C hBlkStg bad s 0 blocks _ a st ws).1)
    (fun a st ws => (jOutcFixedProg_ptLen_resIndepH hL20 cs C hOutStg s a st ws).1) h
  refine ⟨⟨_, hIn1⟩, fun k => ?_, ⟨st26, tag26, q, hO⟩⟩
  obtain ⟨act, bf, ws, q', hq'⟩ := chain_some hL20 cs C hBlkStg bad s H u blocks 0 _ true st1 tag1
    jBlkBase (st26, fs, tag26) hBl k (Nat.zero_le _) (by omega)
  rw [Nat.sub_zero] at hq'
  exact ⟨act, bf, ws, q', hq'⟩

/-! ## 3. From `jAccepts` -/

/-- **`jAccepts .. v` gives every code-checked slot and guard condition of the run** at the answers `extend v`, for
every admissible input `x` and coins `cs`. -/
theorem jAccepts_checks {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    let u := extend v
    (incAlphaBad (incCtx C.input.pub (incHeadCh (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) u jInBase)) = false ∧
      ∀ j, j < 4 → SlotChecks jIncP0 u
        (incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase + slotsFixedLen jIncP0 0 j) j) ∧
    (∀ k : Fin blocks,
      shieldBad (dInstStatic cfg (verdictOf x)) k
          (blkBga (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
            u (jBlkBase + jBlkLen * k.val)) = false ∧
        ∀ j, j < 23 → SlotChecks cBlkP u
          (blkSlotBase (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
            (.inr (.blkH k)) (jBlkBase + jBlkLen * k.val) + slotsFixedLen cBlkP 0 j) j) ∧
    (outcAlphaBad (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase) = false ∧
      ∀ j, j < 8 → SlotChecks cCfg.output.bp u
        (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase +
          slotsFixedLen cCfg.output.bp 0 j) j) := by
  intro C u
  have hok := (B1ShapeIndep.jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs
    (fun _ => zeroDig) v).mp hacc
  let P0 := dInstStatic cfg (verdictOf x)
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  unfold jRunFixedProg at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inl .te)) 0 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _)] at hok
  rw [PProg.res_andThen _ _ _ _ 7 _ (jHdrFixedProg_ptLen hL20 _ _ hdom hsh _ _)] at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inr .jointSrc)) _
    (B1TowerShape.commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _)] at hok
  have hb : 0 + treePtLen (.inl .te) + 7 + treePtLen (.inr .jointSrc) = jInBase := rfl
  rw [hb] at hok
  obtain ⟨hInS, hBlkS, hOutS⟩ := tail_some hL20 cs C (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0)
    (shieldConfigR_outc_stgSame P0) (shieldBad P0) s cfg.hdr (verdictOf x) _ _ (fun _ => zeroDig) u hok
  refine ⟨?_, fun k => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hInS
    exact jIncGen_some hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_inc_stgSame P0) s _ true _ _ u jInBase hq
  · obtain ⟨act, bf, ws, q, hq⟩ := hBlkS k
    exact jBlkGen_some hL20 cs _ _ _ rfl C (shieldBad P0) (shieldConfigR_blk_stgSame P0) s k act bf ws _ u _ hq
  · obtain ⟨bf, ws, q, hq⟩ := hOutS
    exact jOutcGen_some hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_outc_stgSame P0) s true bf ws _ u jOutBase hq

/-! ## 4. Non-vacuity -/

/-- Premise: the IN-C, block-`0` and OUT-C slot bases of the whole run are below `jRunPts`. Honest: they are three
distinct positions. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase < jRunPts ∧
    outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase < jRunPts
  honestAccepts _ := incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase <
    blkSlotBase (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) jBlkBase ∧
    blkSlotBase (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) jBlkBase <
    outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase

private theorem nv_in_lt : incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase < jRunPts := by
  decide

private theorem nv_out_lt :
    outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase < jRunPts := by
  decide

private theorem nv_in_blk : incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase <
    blkSlotBase (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) jBlkBase := by
  decide

private theorem nv_blk_out :
    blkSlotBase (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) jBlkBase <
    outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase := by
  decide

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨nv_in_lt, nv_out_lt⟩, ⟨nv_in_blk, nv_blk_out⟩⟩

/-- **Failure control**: IN-C's slot base is not block `0`'s. -/
theorem nonVacuity_discriminates :
    incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase ≠
      blkSlotBase (.inr (.blkA ⟨0, by decide⟩)) (.inl (.segM ⟨1, by decide⟩)) (.inr (.blkH ⟨0, by decide⟩)) jBlkBase :=
  Nat.ne_of_lt nv_in_blk

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Run
