/-
The shared query-log model of the honest prover, part 16: the block stage of the corrected block prover.

`blockStageOC` is `LeafRuleRunC.ownedBlockProveRC lr` at the native witness algorithms (`LeafRuleRun.algorithmsR`) by
queries, with run EQUAL to it under `liftH` on every input (`blockStageOC_run`; the configuration's hash is replaced by
`liftH G`, and the block parameters' mask check is the rule's, `hM`). The order and sharing:

* the A source tree is committed ONCE (`nwCommitAOC`) and the mask table's tree ONCE (`QLOpen.tableTreeOC`);
* `absorb_source(A)` and `M`, then `β`, `γ`, `α`; **the zero-denominator refusal is tested here, before any H work**
  (the deployed order: `protocol.rs`, the table helpers are built after the draws);
* the H source tree is committed ONCE (`nwCommitHOC`), at the drawn `(β, γ, α)`; `absorb_source(H)`;
* the owned slot loop (`QLSlot.proveLoopOC`), then the verifier's slot loop on the SAME header (`blockSlotsOC`: the
  spine recomputes `jBga`/`jHdr`, equal values);
* the mask opening read from the stored M tree (`QLMask.maskProveOC`; the root check passes by construction), its
  verification (`QLMaskV.maskFieldOC`);
* the tower produced on the STORED A and H trees (`towerOpenOC`: the spine's opener recommits both; equal values),
  then the tower step (`towerStepOC`).

So per block the A, H and M trees are each committed once, the condition of the `qp` budget (record §11.2).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tower opener with no stored A source refuses with no query
(`ncTowerOpen_refuses`), and with both sources stored but a root that differs from the header's also refuses with no
query (`ncTowerOpen_root`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLSlot
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLMaskV
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTowerB
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRunC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLBlock

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (GF)
open ZK60.HonestClassify (SlotData)
open ZK60.HonestOpen (MTable mTab ofMO)
open ZK60.B6b.TowerExec (Role BlockSrc FirstGeo BlockCfg FirstRungP)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample NativeBlockSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (Roots Openers openingInput)
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_bounded tableTree_root tableTree_path)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (commitAOC commitAOC_run commitAOC_bounded commitHOC commitHOC_run
  commitHOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC maskProveOC_run maskProveOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC proveLoopOC_run proveLoopOC_bounded loopB)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (produceBlockTowerOC produceBlockTowerOC_run produceBlockTowerOC_bounded
  blockPB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC towerVerifyOC_run towerVerifyOC_bounded towerVB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerStepR maskFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskRootOfR maskFromR bMaskR maskProveR blockOpenersR
  blockVerifierR rootOfR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (nwCommitAR nwCommitHR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC jcSlotsLoopOC_run jcSlotsLoopOC_bounded jcSlotsB)

/-! ## 1. Pure facts -/

section Pure

/-- `Except`'s bind with pointwise-equal continuations. -/
theorem bind_congrE {ε α β : Type} (A : Except ε α) {f g : α → Except ε β} (h : ∀ a, f a = g a) :
    A.bind f = (A >>= g) := by
  cases A with
  | error e => rfl
  | ok a => exact h a

/-- J's LogUp draws as three squeezes after `absorb_source(A)` and `M`. -/
theorem jBga_sq (H : HIn → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    jBga H J core t =
      ((challengeFp2Of ((runOps H t (jRootOpsA J.srcA core)).squeeze H).1,
        challengeFp2Of (((runOps H t (jRootOpsA J.srcA core)).squeeze H).2.squeeze H).1,
        challengeFp2Of ((((runOps H t (jRootOpsA J.srcA core)).squeeze H).2.squeeze H).2.squeeze H).1),
        ((((runOps H t (jRootOpsA J.srcA core)).squeeze H).2.squeeze H).2.squeeze H).2) := by
  simp only [jBga, jPreA, absorbSource, absorbRoot, Tr.absorbU64, Tr.challengeFp2, jRootOpsA, srcOps,
    List.cons_append, List.nil_append, runOps]

/-- J's header transcript: `absorb_source(H)` after the three squeezes. -/
theorem jHdr_sq (H : HIn → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    jHdr H J core t = runOps H ((((runOps H t (jRootOpsA J.srcA core)).squeeze H).2.squeeze H).2.squeeze H).2
      (jRootOpsH J.srcH core) := by
  rw [jHdr_eq, jRootOps, runOps_append, runOps_append]
  rfl

theorem bind_congrE' {ε α β : Type} {A A' : Except ε α} {f g : α → Except ε β} (hA : A = A') (h : ∀ a, f a = g a) :
    A.bind f = (A' >>= g) := by
  subst hA
  exact bind_congrE A h

theorem hbE {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl

theorem bvR_rev2 (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).revision2 = true := rfl

theorem bvR_tow (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).towerOk = true := rfl

theorem bvR_P (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).P = P := rfl

theorem bvR_srcA (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).srcA = jSrcAV2 := rfl

theorem bvR_srcH (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).srcH = jSrcHV2 := rfl

theorem bvR_srcEval (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (P : BlockParams)
    (rc : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option BlockSrc) :
    (blockVerifierR lr H tags key nttLog P rc).srcEval = rc := rfl

theorem bOpen_mask (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (gs : Fp2 × Fp2 × Fp2 → Option TowerBackend.CommittedAH)
    (mask : Dig → List Block.MaskFunctional → Tr → Except String Block.MaskOpening) (coins : ProverTower.TowerCoins) :
    (blockOpenersR lr H tags key nttLog gs mask coins).mask = mask := rfl

/-- The mask opener at its own table's root opens without refusing. -/
theorem maskFromR_self (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (table : MTable)
    (fs : List Block.MaskFunctional) (t : Tr) :
    maskFromR lr H tag U hbij slots table (maskRootOfR lr H tag slots table) fs t
      = .ok (ofMO (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) table slots (fs.map toMF) t).1) := by
  unfold maskFromR
  rw [if_neg (not_not.mpr rfl)]
  rfl

theorem maskFromR_self' (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (slots : ℕ) (table : MTable) (root : Dig)
    (hr : root = maskRootOfR lr H tag slots table) (fs : List Block.MaskFunctional) (t : Tr) :
    (.ok (ofMO (maskProveR lr H tag U hbij (rootFp 9) (rootFp 12) table slots (fs.map toMF) t).1) :
      Except String Block.MaskOpening) = maskFromR lr H tag U hbij slots table root fs t := by
  subst hr
  exact (maskFromR_self lr H tag U hbij slots table fs t).symm

theorem rootOf_mask (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (slots : ℕ) (table : MTable) :
    rootOfR lr H tag 12 (mTab slots (cosetPt (rootFp 12)) table) = maskRootOfR lr H tag slots table := rfl

private theorem asCore_mask (a h m : Dig) : (asCore a h m).maskRoot = m := rfl

/-- `ite` congruence with both decidability instances unified, not synthesized. -/
theorem ite_congr' {α : Sort _} {b c : Prop} {s : Decidable b} {t : Decidable c} {x y u v : α} (h₁ : b = c)
    (h₂ : c → x = u) (h₃ : ¬c → y = v) : @ite α b s x y = @ite α c t u v := by
  subst h₁
  obtain rfl : s = t := Subsingleton.elim _ _
  split
  · exact h₂ ‹_›
  · exact h₃ ‹_›

end Pure

/-! ## 2. The block's commitments, slot check, tower opener and tower step -/

section Parts

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The block's first-rung geometry. -/
abbrev bG (C : NativeConfig) : FirstGeo := TowerBackend.blockFirstGeometry C.blockKey C.nttLog

/-- **The A source commitment** (`nwCommitAR lr`). -/
def nwCommitAOC (C : NativeConfig) (ms : NativeBlockSample) : OC (QB L) Dig (Option Committed) :=
  match BlockSources.packSource BlockSources.shieldA ms.a with
  | none => .ret none
  | some data => commitAOC lo C.towerTags (bG C) data ms.aPads ms.aSalt

theorem nwCommitAOC_run (G : QB L → Dig) (C : NativeConfig) (ms : NativeBlockSample) :
    (nwCommitAOC lo C ms).run G = nwCommitAR lr { C with H := liftH G } ms := by
  unfold nwCommitAOC nwCommitAR
  cases BlockSources.packSource BlockSources.shieldA ms.a with
  | none => rfl
  | some data =>
    rw [commitAOC_run]
    rfl

theorem nwCommitAOC_bounded (C : NativeConfig) (ms : NativeBlockSample) :
    (nwCommitAOC lo C ms).Bounded ((bG C).a.domain * lo.bd + (bG C).a.domain) := by
  unfold nwCommitAOC
  split
  · trivial
  · exact commitAOC_bounded lo _ _ _ _ _

/-- **The H source commitment at the drawn `(β, γ, α)`** (`nwCommitHR lr`). -/
def nwCommitHOC (C : NativeConfig) (ms : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) : OC (QB L) Dig (Option Committed) :=
  match BlockSources.packSource BlockSources.shieldH (ms.h bga) with
  | none => .ret none
  | some data => commitHOC lo C.towerTags (bG C) data ms.hPads ms.firstU ms.hSalt

theorem nwCommitHOC_run (G : QB L → Dig) (C : NativeConfig) (ms : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) :
    (nwCommitHOC lo C ms bga).run G = nwCommitHR lr { C with H := liftH G } ms bga := by
  unfold nwCommitHOC nwCommitHR
  cases BlockSources.packSource BlockSources.shieldH (ms.h bga) with
  | none => rfl
  | some data =>
    rw [commitHOC_run]
    rfl

theorem nwCommitHOC_bounded (C : NativeConfig) (ms : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) :
    (nwCommitHOC lo C ms bga).Bounded ((bG C).h.domain * lo.bd + (bG C).h.domain) := by
  unfold nwCommitHOC
  split
  · trivial
  · exact commitHOC_bounded lo _ _ _ _ _ _

/-- **The verifier's slot loop on a given header** (`jBlockSlots`, with the header's draws and transcript supplied). -/
def blockSlotsOC (P : BlockParams) (k : ℕ) (bga : Fp2 × Fp2 × Fp2) (slots : List SlotProof) (tH : Tr) :
    OC (QB L) Dig (Except String ((Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jcSlotsLoopOC P k bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] tH).bind fun x => .ret (match x with
    | .ok r => .ok (bga, r)
    | .error e => .error e)

theorem blockSlotsOC_run (G : QB L → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (t : Tr) :
    (blockSlotsOC J.P k (jBga (liftH G) J core t).1 core.slots (jHdr (liftH G) J core t)).run G
      = jBlockSlots (liftH G) J k core t := by
  unfold blockSlotsOC jBlockSlots
  rw [OC.run_bind, jcSlotsLoopOC_run]
  rfl

theorem blockSlotsOC_run' (G : QB L → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ) (core : Core) (t : Tr)
    (P : BlockParams) (bga : Fp2 × Fp2 × Fp2) (sl : List SlotProof) (tH : Tr) (hP : J.P = P)
    (hb : (jBga (liftH G) J core t).1 = bga) (hs : core.slots = sl) (ht : jHdr (liftH G) J core t = tH) :
    (blockSlotsOC (L := L) P k bga sl tH).run G = jBlockSlots (liftH G) J k core t := by
  subst hP hb hs ht
  exact blockSlotsOC_run G J k core t

/-- **The tower opener on the STORED A and H** (`blockOpenersR lr`'s tower, whose sources the spine recommits). -/
def towerOpenOC (C : NativeConfig) (ms : NativeBlockSample) (ca ch : Option Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) : OC (QB L) Dig (Except String (List UInt8)) :=
  match ca, ch with
  | some a, some h =>
    if a.oracle.root ≠ ar ∨ h.oracle.root ≠ hr then .ret (.error "joint block source root differs from header") else
    if claims.a.map Prod.snd ≠ va ∨ claims.h.map Prod.snd ≠ vh then
      .ret (.error "joint block source values differ from slot claims")
    else (produceBlockTowerOC lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) a h claims t ms.tower).bind fun o =>
      .ret (match o with
        | some out => .ok out.1
        | none => .error "joint block witness tower refused")
  | _, _ => .ret (.error "joint block sources unavailable at the actual draws")

theorem towerOpenOC_run (G : QB L → Dig) (C : NativeConfig) (ms : NativeBlockSample) (bga : Fp2 × Fp2 × Fp2)
    (mask : Dig → List Block.MaskFunctional → Tr → Except String Block.MaskOpening) (ar hr : Dig) (claims : BlockSrc)
    (va vh : List Fp2) (t : Tr) :
    (towerOpenOC lo C ms (nwCommitAR lr { C with H := liftH G } ms) (nwCommitHR lr { C with H := liftH G } ms bga)
        ar hr claims va vh t).run G
      = (blockOpenersR lr (liftH G) C.towerTags C.blockKey C.nttLog (fun bga => do
          let ca ← nwCommitAR lr { C with H := liftH G } ms
          let ch ← nwCommitHR lr { C with H := liftH G } ms bga
          some ⟨ca, ch⟩) mask ms.tower).tower bga ar hr claims va vh t := by
  unfold towerOpenOC blockOpenersR
  dsimp only
  cases nwCommitAR lr { C with H := liftH G } ms with
  | none => rfl
  | some a =>
    cases nwCommitHR lr { C with H := liftH G } ms bga with
    | none => rfl
    | some h =>
      have ho : ∀ {α β : Type} (x : α) (f : α → Option β), (some x >>= f) = f x := fun _ _ => rfl
      have hb : ∀ {α β : Type} (x : α) (f : α → Except String β), (Except.ok x >>= f) = f x := fun _ _ => rfl
      rw [ho, ho]
      dsimp only
      rw [hb]
      dsimp only
      rw [apply_ite (OC.run G)]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      rw [apply_ite (OC.run G)]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      rw [OC.run_bind, produceBlockTowerOC_run]
      rfl

/-- **The tower step** (`towerStepR lr` at the block verifier's parameters). -/
def towerStepOC (C : NativeConfig) (ar hr : Dig) (ac hc : List Block.ZClaim) (bytes : List UInt8) (t : Tr) :
    OC (QB L) Dig (Option Tr) :=
  match splitLast hc with
  | none => .ret none
  | some (hs, bal) =>
    if balanceOk bal = true then
      match BlockSources.mapShieldClaims ac hs bal with
      | none => .ret none
      | some sc => towerVerifyOC lo C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) sc t ar hr
          (ac.map Block.ZClaim.value) (hs.map Block.ZClaim.value ++ [Fp2.zero]) bytes
    else .ret none

theorem towerStepOC_run (G : QB L → Dig) (C : NativeConfig) (P : BlockParams) (ar hr : Dig) (ac hc : List Block.ZClaim)
    (bytes : List UInt8) (t : Tr) :
    (towerStepOC lo C ar hr ac hc bytes t).run G
      = towerStepR lr (liftH G) (blockVerifierR lr (liftH G) C.towerTags C.blockKey C.nttLog P
          BlockSources.mapShieldClaims) ar hr ac hc bytes t := by
  unfold towerStepOC towerStepR
  dsimp only [blockVerifierR, jParamsV2]
  have ho : ∀ {α β : Type} (x : α) (f : α → Option β), (some x >>= f) = f x := fun _ _ => rfl
  have hn : ∀ {α β : Type} (f : α → Option β), ((none : Option α) >>= f) = none := fun _ => rfl
  cases splitLast hc with
  | none =>
    rw [hn]
    rfl
  | some p =>
    obtain ⟨hs, bal⟩ := p
    rw [ho]
    dsimp only
    by_cases hb : balanceOk bal = true
    · have hg : ∀ {β : Type} (f : Unit → Option β), (guard (balanceOk bal = true) >>= f) = f () := fun f => by
        simp only [guard, if_pos hb]
        rfl
      rw [if_pos hb, hg]
      cases BlockSources.mapShieldClaims ac hs bal with
      | none =>
        rw [hn]
        rfl
      | some sc =>
        rw [ho, towerVerifyOC_run]
        rfl
    · have hg : ∀ {β : Type} (f : Unit → Option β), (guard (balanceOk bal = true) >>= f) = none := fun f => by
        simp only [guard, if_neg hb]
        rfl
      rw [if_neg hb, hg]
      rfl

end Parts

/-! ## 3. The block stage -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The block stage by queries** (`ownedBlockProveRC lr` at the native witness algorithms). -/
@[irreducible] noncomputable def blockStageOC (C : NativeConfig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) :
    OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)) :=
  ebind (.ret (C.middle k).preChecks) fun _ =>
  (nwCommitAOC lo C (s.middle k)).bind fun ca =>
  (tableTreeOC lo C.stageTag 12 (mTab 23 (cosetPt (rootFp 12)) (s.middle k).mask)).bind fun lvM =>
  let ar := (ca.map fun r => r.oracle.root).getD C.blockKey
  let mr := (readRoot lvM).getD zeroDig
  (jOpsOC before.transcript (jRootOpsA jSrcAV2 (asCore ar ar mr))).bind fun t1 =>
  (jcSqOC t1).bind fun b =>
  (jcSqOC b.2).bind fun g =>
  (jcSqOC g.2).bind fun a =>
  let bga := (challengeFp2Of b.1, challengeFp2Of g.1, challengeFp2Of a.1)
  if bad k bga = true then .ret (.error "joint block table denominator is zero") else
  (nwCommitHOC lo C (s.middle k) bga).bind fun ch =>
  let hr := (ch.map fun r => r.oracle.root).getD C.blockKey
  let core := asCore ar hr mr
  (jOpsOC a.2 (jRootOpsH jSrcHV2 core)).bind fun tH =>
  ebind ((proveLoopOC (C.middle k) (fun _ => (C.middle k).endpointLogN) (selected k.val)
      (fun _ => ConcreteSlots.slotData U hbij (atLog (C.middle k) (C.middle k).endpointLogN) (readBlock U (s.middle k))
        (selected k.val) (ConcreteSlots.scheduledPlane s.prepared (.block k.val)) (s.middle k).mask)
      before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 (C.middle k).geom.slots.length 0
      ⟨[], {}, [], tH, before.owner.pairs, before.joint.census⟩).bind fun x =>
        .ret (liftLocal "joint block owned slot failed" x)) fun ss =>
  ebind (blockSlotsOC (C.middle k) k.val bga ss.1 tH) fun native =>
  ebind (.ret (OwnedEndpoints.readSlots ss.2 native.2)) fun state =>
  if (state.acc.fs ++ state.acc.hostFs).length ≠ (C.middle k).nFunctionals then
    .ret (.error "joint block functional count") else
  (maskProveOC U hbij (rootFp 9) (rootFp 12) lvM (s.middle k).mask 23
    ((state.acc.fs ++ state.acc.hostFs).map toMF) state.tr).bind fun mp =>
  ebind (.ret (.ok (ofMO mp.1) : Except String Block.MaskOpening)) fun maskProof =>
  ebind (.ret (pathsDepth "M" (C.middle k).maskPath 0 maskProof.columns)) fun _ =>
  ebind (maskFieldOC lo C.stageTag 23 core.maskRoot (state.acc.fs ++ state.acc.hostFs) maskProof state.tr)
    fun afterMask =>
  ebind (.ret (openingInput BlockSources.mapShieldClaims state.acc.claims.a
    (state.acc.claims.h ++ [(C.middle k).logupSumClaim]))) fun sv =>
  ebind (towerOpenOC lo C (s.middle k) ca ch core.aRoot core.hRoot sv.1 sv.2.1 sv.2.2 afterMask) fun towerBytes =>
  ebind ((towerStepOC lo C core.aRoot core.hRoot state.acc.claims.a (state.acc.claims.h ++ [(C.middle k).logupSumClaim]) towerBytes
    afterMask).bind fun e => .ret (match e with
      | some t => .ok t
      | none => .error "joint block compact opening did not verify")) fun ending =>
  .ret (if (!state.acc.claims.inp.isEmpty || !state.acc.claims.out.isEmpty) = true then
      .error "joint block has an unhandled boundary claim"
    else .ok (⟨core.aRoot, core.hRoot, core.maskRoot, ss.1, maskProof, towerBytes⟩, state.pairs, state.census,
      ending))

theorem blockStageOC_run (G : QB L → Dig) (C : NativeConfig)
    (hM : ∀ k, (C.middle k).maskVerify = maskFieldR lr C.stageTag 23) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (s : NativeSample) (k : Fin blocks) (before : WireRun.RunState Committed) :
    (blockStageOC lo U hbij C bad s k before).run G
      = ownedBlockProveRC lr (liftH G) bad (algorithmsR lr { C with H := liftH G } U hbij).middle
          ((algorithmsR lr { C with H := liftH G } U hbij).blockRoots s)
          ((algorithmsR lr { C with H := liftH G } U hbij).blockOpen s)
          ((algorithmsR lr { C with H := liftH G } U hbij).blockSlot s) k before := by
  unfold blockStageOC
  simp only [ebind_run, OC.run_bind, OC.run, nwCommitAOC_run, tableTree_root, Option.getD_some, rootOf_mask, jOpsOC_run,
    jcSqOC_run, apply_ite (OC.run G), nwCommitHOC_run, proveLoopOC_run, maskFieldOC_run,
    towerStepOC_run lo G C (C.middle k),
    maskProveOC_run U hbij (rootFp 9) (rootFp 12) G C.stageTag _ (s.middle k).mask 23 _ _
      (fun j hj => tableTree_path lo G C.stageTag 12 _ j hj)]
  unfold ownedBlockProveRC
  dsimp only [algorithmsR]
  have hT1 : ((!(blockVerifierR lr (liftH G) C.towerTags C.blockKey C.nttLog (C.middle k)
      BlockSources.mapShieldClaims).revision2) = true) = False := eq_false fun h => Bool.false_ne_true h
  have hT2 : ((!(blockVerifierR lr (liftH G) C.towerTags C.blockKey C.nttLog (C.middle k)
      BlockSources.mapShieldClaims).towerOk) = true) = False := eq_false fun h => Bool.false_ne_true h
  have hMv : (blockVerifierR lr (liftH G) C.towerTags C.blockKey C.nttLog (C.middle k)
      BlockSources.mapShieldClaims).P.maskVerify = maskFieldR lr C.stageTag 23 := hM k
  rw [ite_eq_right_of_eq_false _ _ hT1]
  refine bind_congrE' rfl fun u => ?_
  rw [ite_eq_right_of_eq_false _ _ hT2, jBga_sq]
  dsimp only
  refine ite_congr' rfl (fun _ => rfl) fun _ => ?_
  refine bind_congrE' (by
    rw [jHdr_sq]
    simp only [jRootOpsA, jRootOpsH, asCore, bvR_srcA, bvR_srcH]
    rfl) fun ss => ?_
  obtain ⟨slots, st⟩ := ss
  dsimp only
  refine bind_congrE' (blockSlotsOC_run' G (blockVerifierR lr (liftH G) C.towerTags C.blockKey C.nttLog (C.middle k)
      BlockSources.mapShieldClaims) _ _ _ _ _ _ _ rfl (by rw [jBga_sq]; simp only [jRootOpsA, asCore, bvR_srcA]) rfl
      (by rw [jHdr_sq]; simp only [jRootOpsA, jRootOpsH, asCore, bvR_srcA, bvR_srcH]))
    fun native => ?_
  refine bind_congrE' rfl fun state => ?_
  refine ite_congr' rfl (fun _ => rfl) fun _ => ?_
  refine bind_congrE' ?_ fun maskProof => ?_
  · rw [bOpen_mask]
    exact maskFromR_self' lr (liftH G) C.stageTag U hbij 23 _ _ (asCore_mask _ _ _) _ _
  refine bind_congrE' rfl fun _ => ?_
  refine bind_congrE' ?_ fun afterMask => ?_
  · rw [hMv, asCore_mask, asCore_mask]
  refine bind_congrE' rfl fun sv => ?_
  obtain ⟨src, va, vh⟩ := sv
  dsimp only
  refine bind_congrE' ?_ fun towerBytes => ?_
  · exact towerOpenOC_run lo G C (s.middle k) _ _ _ _ src va vh afterMask
  simp only [bvR_srcA, bvR_P]
  generalize towerStepR lr (liftH G) _ _ _ _ _ _ _ = e
  cases e with
  | none => rfl
  | some t => exact ite_congr' rfl (fun _ => rfl) (fun _ => rfl)

end Stage

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: with no stored A source the tower opener refuses, with no query. -/
theorem ncTowerOpen_refuses (C : NativeConfig) (ms : NativeBlockSample) (ch : Option Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) :
    towerOpenOC (lrV2OC (L := 64)) C ms none ch ar hr claims va vh t
      = .ret (.error "joint block sources unavailable at the actual draws") := by
  unfold towerOpenOC
  cases ch <;> rfl

/-- **Failure fixture**: both sources stored, but the A root is not the header's: refused, with no query. -/
theorem ncTowerOpen_root (C : NativeConfig) (ms : NativeBlockSample) (a h : Committed) (ar hr : Dig)
    (claims : BlockSrc) (va vh : List Fp2) (t : Tr) (hne : a.oracle.root ≠ ar) :
    towerOpenOC (lrV2OC (L := 64)) C ms (some a) (some h) ar hr claims va vh t
      = .ret (.error "joint block source root differs from header") := by
  unfold towerOpenOC
  dsimp only
  rw [if_pos (Or.inl hne)]

/-- **Fixture**: both sources stored at the header's roots and the claim values matching, the opener runs the tower
producer on the STORED trees (it is not a constant refusal). -/
theorem ncTowerOpen_runs (C : NativeConfig) (ms : NativeBlockSample) (a h : Committed) (claims : BlockSrc) (t : Tr) :
    towerOpenOC (lrV2OC (L := 64)) C ms (some a) (some h) a.oracle.root h.oracle.root claims
      (claims.a.map Prod.snd) (claims.h.map Prod.snd) t
      = (produceBlockTowerOC (lrV2OC (L := 64)) C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) a h claims t
          ms.tower).bind fun o => .ret (match o with
            | some out => .ok out.1
            | none => .error "joint block witness tower refused") := by
  unfold towerOpenOC
  dsimp only
  rw [if_neg (by simp), if_neg (by simp)]

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Committed × Committed
  premises p := p.1.oracle.root ≠ p.2.oracle.root
  honestAccepts p := (∀ (C : NativeConfig) (ms : NativeBlockSample) (claims : BlockSrc) (t : Tr),
      towerOpenOC (lrV2OC (L := 64)) C ms (some p.1) (some p.2) p.1.oracle.root p.2.oracle.root claims
        (claims.a.map Prod.snd) (claims.h.map Prod.snd) t
        = (produceBlockTowerOC (lrV2OC (L := 64)) C.towerTags (bG C) (jCfgV2 C.blockKey C.nttLog) p.1 p.2 claims t
            ms.tower).bind fun o => .ret (match o with
              | some out => .ok out.1
              | none => .error "joint block witness tower refused"))
    ∧ ∀ (C : NativeConfig) (ms : NativeBlockSample) (claims : BlockSrc) (t : Tr),
      towerOpenOC (lrV2OC (L := 64)) C ms (some p.1) (some p.2) p.2.oracle.root p.2.oracle.root claims
        (claims.a.map Prod.snd) (claims.h.map Prod.snd) t
        = .ret (.error "joint block source root differs from header")

/-- Two committed sources with different roots (empty source rows, roots `0…0` and `1…1`). -/
def ncCommittedB (b : UInt8) : Committed :=
  ⟨⟨[], [], []⟩, ⟨⟨.a, 1, 1, 0, 0, 0⟩, ⟨List.replicate 32 b, by simp⟩, [], fun _ => zeroDig, []⟩⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have hne : (ncCommittedB 0).oracle.root ≠ (ncCommittedB 1).oracle.root := by decide
  refine ⟨(ncCommittedB 0, ncCommittedB 1), hne, fun C ms claims t => ncTowerOpen_runs C ms _ _ claims t,
    fun C ms claims t => ncTowerOpen_root C ms _ _ _ _ claims _ _ t (by decide)⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLBlock
