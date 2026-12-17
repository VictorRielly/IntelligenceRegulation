/-
The shared query-log model of the honest prover, part 18: the block stage's query budget.

* Length facts: `siteClaims_len` (a layout's accepted claim list has exactly `count` claims),
  `mapBlockClaims_len`, `openingInput_len` (the opener's claim values: `shieldA.count` values of A and
  `shieldH.count + 1` of H, the balance's zero included);
* `towerOpenOC_bounded` and `towerStepOC_bounded`: closed in the claim count `nT`, because each reaches its tower
  computation only after the claims passed `mapShieldClaims` (the opener: after its values equal the opening input's);
* **`blockStageOC_bounded`**: the block stage asks at most `blockSB lo.bd C k` queries on every answer. The budget is
  closed in the configuration: the A, H and M trees each once, the header's `7 + 3 + 6` transcript operations, the
  owned and the verifier's slot loops at the configuration's slot count (`QLBlockB.proveLoopOC_len`), the mask
  opening and check at `S = 23`, the tower producer and the tower step at `nT` claims.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the opening input with no H claim refuses (`ncOpening_refuses`), and a
claim list of the wrong length is refused by `siteClaims` (`ncSite_refuses`); the tower step with no H claim asks
no query (`ncTowerStep_none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlockB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLBlockC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF)
open ZK60.HonestOpen (MTable mTab ofMO)
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo BlockCfg TermJ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC_bounded loopB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceBlockTowerOC_bounded blockPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC_bounded towerVB firstWB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (chainB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (suffixPB)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockStageOC nwCommitAOC_bounded nwCommitHOC_bounded blockSlotsOC
  towerOpenOC towerStepOC bG)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep proveLoopOC_len)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC_bounded jcSlotsB)

/-! ## 1. Claim counts -/

section Len

/-- **A layout's accepted claim list has exactly `count` claims.** -/
theorem siteClaims_len (g : BlockSources.SourceLayout) (cs : List Block.ZClaim) (l : List (List TermJ × Fp2))
    (h : BlockSources.siteClaims g cs = some l) : cs.length = g.count := by
  by_contra hc
  unfold BlockSources.siteClaims at h
  simp only [guard, ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  nomatch h

theorem mapBlockClaims_len (A H : BlockSources.SourceLayout) (ac hc : List Block.ZClaim) (bal : Block.ZClaim)
    (src : BlockSrc) (h : BlockSources.mapBlockClaims A H ac hc bal = some src) :
    ac.length = A.count ∧ hc.length = H.count := by
  unfold BlockSources.mapBlockClaims at h
  cases ha : BlockSources.siteClaims A ac with
  | none =>
    rw [ha] at h
    nomatch h
  | some a =>
    cases hh : BlockSources.siteClaims H hc with
    | none =>
      rw [ha, hh] at h
      nomatch h
    | some b => exact ⟨siteClaims_len A ac a ha, siteClaims_len H hc b hh⟩

/-- The total claim count of J's block opening: A's sites, H's sites and the balance. -/
abbrev nT : ℕ := BlockSources.shieldA.count + (BlockSources.shieldH.count + 1)

/-- **The opener's claim values have `nT` entries** whenever the opening input is accepted. -/
theorem openingInput_len (csA csH : List Block.ZClaim) (v : BlockSrc × List Fp2 × List Fp2)
    (h : openingInput BlockSources.mapShieldClaims csA csH = .ok v) : v.2.1.length + v.2.2.length = nT := by
  unfold openingInput at h
  cases hs : splitLast csH with
  | none =>
    rw [hs] at h
    nomatch h
  | some p =>
    obtain ⟨hs', bal⟩ := p
    rw [hs] at h
    dsimp only at h
    rw [QLBlock.hbE] at h
    by_cases hb : balanceOk bal = true
    · have hb' : (!balanceOk bal) = false := by rw [hb]; rfl
      rw [hb'] at h
      dsimp only at h
      cases hm : BlockSources.mapShieldClaims csA hs' bal with
      | none =>
        rw [hm] at h
        nomatch h
      | some src =>
        rw [hm] at h
        obtain ⟨h1, h2⟩ := mapBlockClaims_len _ _ _ _ _ _ hm
        cases h
        simp only [List.length_map, List.length_append, List.length_singleton, h1, h2]
    · have hb' : (!balanceOk bal) = true := by simpa using hb
      rw [hb'] at h
      nomatch h

end Len

/-! ## 2. The tower opener and the tower step, closed in the claim count -/

section Tow

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- `towerVB` at a claim count. -/
def towerVBn (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (n : ℕ) : ℕ :=
  firstWB bd G + ((8 + n) + (4 + (firstRepB bd G + (chainB bd C.later + (2 + 0)))))

theorem towerVB_eq (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (va vh : List Fp2) :
    towerVB bd G C va vh = towerVBn bd G C (va.length + vh.length) := rfl

/-- `blockPB` at a claim count. -/
def blockPBn (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (n : ℕ) : ℕ :=
  (8 + n) + (4 + ((13 + 4 * (unionShape G).rowVars)
    + ((G.w2.domain * bd + G.w2.domain) + (1 + (G.a.checks + (firstRepB bd G + (suffixPB bd C.later
    + (firstWB bd G + (towerVBn bd G C n + 0)))))))))

theorem blockPB_eq (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (claims : BlockSrc) :
    blockPB bd G C claims = blockPBn bd G C (claims.a.length + claims.h.length) := by
  unfold blockPB blockPBn
  rw [towerVB_eq, List.length_map, List.length_map]

/-- **The tower opener asks at most `blockPBn … n` queries** when the claim values number `n`. -/
theorem towerOpenOC_bounded (C : NativeConfig) (ms : NativeBlockSample) (ca ch : Option Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (n : ℕ) (hn : va.length + vh.length = n) :
    (towerOpenOC lo C ms ca ch ar hr claims va vh t).Bounded
      (blockPBn lo.bd (bG C) (jCfgV2 C.blockKey C.nttLog) n + 0) := by
  unfold towerOpenOC
  split
  · split_ifs with h1 h2
    · trivial
    · trivial
    · have ha : claims.a.map Prod.snd = va := by
        by_contra hx
        exact h2 (Or.inl hx)
      have hh : claims.h.map Prod.snd = vh := by
        by_contra hx
        exact h2 (Or.inr hx)
      have hc : claims.a.length + claims.h.length = n := by
        rw [← hn, ← ha, ← hh, List.length_map, List.length_map]
      rw [← hc, ← blockPB_eq]
      exact OC.Bounded.bind (produceBlockTowerOC_bounded lo _ _ _ _ _ _ _ _) fun _ =>
        ret_bounded (I := QB L) (O := Dig) _ 0
  · trivial

/-- **The tower step asks at most `towerVBn … nT` queries**, on every input: it reaches the tower verifier only after
`mapShieldClaims` accepted the claims. -/
theorem towerStepOC_bounded (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8)
    (t : Tr) : (towerStepOC lo C ar hr ac hc bytes t).Bounded (towerVBn lo.bd (bG C) (jCfgV2 C.blockKey C.nttLog) nT) := by
  unfold towerStepOC
  split
  · trivial
  · next hs bal _ =>
    split_ifs
    · split
      · trivial
      · next sc hm =>
        obtain ⟨h1, h2⟩ := mapBlockClaims_len _ _ _ _ _ _ hm
        have hl : (ac.map Block.ZClaim.value).length + (hs.map Block.ZClaim.value ++ [Fp2.zero]).length = nT := by
          simp only [List.length_map, List.length_append, List.length_singleton, h1, h2]
        rw [← hl, ← towerVB_eq]
        exact towerVerifyOC_bounded lo _ _ _ _ _ _ _ _ _ _
    · trivial

/-- The verifier's slot loop on a header: its slot count's budget. -/
theorem blockSlotsOC_bounded (P : BlockParams) (k : ℕ) (bga : Fp2 × Fp2 × Fp2) (slots : List SlotProof) (tH : Tr) :
    (blockSlotsOC (L := L) P k bga slots tH).Bounded (jcSlotsB P 0 slots.length + 0) :=
  OC.Bounded.bind (jcSlotsLoopOC_bounded P k _ _ _ [] 0 slots {} [] tH) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Tow

/-! ## 3. The block stage's budget -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The block stage's budget**, closed in the configuration (`bd` the leaf rule's queries per leaf). -/
def blockSB (bd : ℕ) (C : NativeConfig) (k : Fin blocks) : ℕ :=
  0 + (((bG C).a.domain * bd + (bG C).a.domain) + ((2 ^ 12 * bd + 2 ^ 12) + (7 + (1 + (1 + (1 +
    (((bG C).h.domain * bd + (bG C).h.domain) + (6 +
    ((loopB (C.middle k) (fun _ => (C.middle k).endpointLogN) (C.middle k).geom.slots.length 0 + 0) +
    ((jcSlotsB (C.middle k) 0 (C.middle k).geom.slots.length + 0) + (0 +
    ((1 + (1 + ((2 * 23 + 2) + (1 + (mQ + 0))))) + (0 + (0 + ((maskVB bd 23 + 0) + (0 +
    ((blockPBn bd (bG C) (jCfgV2 C.blockKey C.nttLog) nT + 0) +
    ((towerVBn bd (bG C) (jCfgV2 C.blockKey C.nttLog) nT + 0) + 0))))))))))))))))))

/-- **The block stage asks at most `blockSB lo.bd C k` queries**, on every input and every answer. -/
theorem blockStageOC_bounded (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (s : NativeSample)
    (k : Fin blocks) (before : WireRun.RunState Committed) :
    (blockStageOC lo U hbij C bad s k before).Bounded (blockSB lo.bd C k) := by
  unfold blockStageOC blockSB
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun _ => ?_
  refine OC.Bounded.bind (nwCommitAOC_bounded lo C _) fun ca => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 7 (by simp [jRootOpsA, srcOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun b => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun g => ?_
  refine OC.Bounded.bind (jcSqOC_bounded _) fun a => ?_
  dsimp only
  split
  · trivial
  refine OC.Bounded.bind (nwCommitHOC_bounded lo C _ _) fun ch => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [jRootOpsH, srcOps])) fun tH => ?_
  refine ebind_bounded_dep (Q := fun ss : List SlotProof × SlotCursor => ss.1.length = (C.middle k).geom.slots.length)
    (OC.Bounded.bind (proveLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0)
    (allRet_bind (proveLoopOC_len _ _ _ _ _ _ _ _ _ _ _ _) fun e he => by
      rcases e with x | v
      · intro w hw
        cases hw
      · intro w hw
        cases hw
        exact he v rfl) fun ss hss => ?_
  refine ebind_bounded (by rw [← hss]; exact blockSlotsOC_bounded _ _ _ _ _) fun native => ?_
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun state => ?_
  split
  · trivial
  refine OC.Bounded.bind (maskProveOC_bounded U hbij _ _ _ _ 23 _ _) fun mp => ?_
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun maskProof => ?_
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun _ => ?_
  refine ebind_bounded (maskFieldOC_bounded lo _ 23 _ _ _ _) fun afterMask => ?_
  refine ebind_bounded_dep (Q := fun sv : BlockSrc × List Fp2 × List Fp2 => sv.2.1.length + sv.2.2.length = nT)
    (ret_bounded (I := QB L) (O := Dig) _ 0) (allRet_ret fun v hv => openingInput_len _ _ v hv) fun sv hsv => ?_
  refine ebind_bounded (towerOpenOC_bounded lo C _ _ _ _ _ _ _ _ _ _ hsv) fun towerBytes => ?_
  refine ebind_bounded (OC.Bounded.bind (towerStepOC_bounded lo C _ _ _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0) fun ending => ?_
  exact ret_bounded (I := QB L) (O := Dig) _ 0

end Stage

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: the opening input with no H claim (no LogUp balance) refuses. -/
theorem ncOpening_refuses (csA : List Block.ZClaim) :
    openingInput BlockSources.mapShieldClaims csA [] = .error "joint block missing LogUp balance" := rfl

/-- **Failure fixture**: a site list of the wrong length is refused. -/
theorem ncSite_refuses : BlockSources.siteClaims BlockSources.shieldA [] = none := by
  unfold BlockSources.siteClaims
  simp only [guard, ite_eq_right_of_eq_false _ _
    (eq_false (by decide : ¬ ([] : List Block.ZClaim).length = BlockSources.shieldA.count))]
  rfl

/-- **Fixture**: the tower step with no H claim asks no query. -/
theorem ncTowerStep_none (C : NativeConfig) (ar hr : Dig) (ac : List Block.ZClaim) (bytes : List UInt8) (t : Tr) :
    towerStepOC (lrV2OC (L := 64)) C ar hr ac [] bytes t = .ret none := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Block.ZClaim
  premises cs := cs.length < BlockSources.shieldA.count
  honestAccepts cs := BlockSources.siteClaims BlockSources.shieldA cs = none
    ∧ openingInput BlockSources.mapShieldClaims cs [] = .error "joint block missing LogUp balance"
    ∧ 0 < nT

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], by show ([] : List Block.ZClaim).length < BlockSources.shieldA.count; decide, ncSite_refuses, ncOpening_refuses [], by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLBlockC
