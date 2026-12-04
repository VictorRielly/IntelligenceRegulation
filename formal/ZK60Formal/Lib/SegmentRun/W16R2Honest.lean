/-
First concrete honest adapter: W16R2 classifier input stage. The framed
prover is the actual RunP.inC. Its refusal is transported using the
existing per-segment execution match; its named sites and budget come
from the checked IN-C core instance of SegmentRun. No new global cover.
-/
import ZK60Formal.Lib.SegmentRun.Honest
import ZK60Formal.HonestShieldU1Top

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option quotPrecheck false

open scoped ENNReal BigOperators

namespace ZK60.Lib.SegmentRun.W16R2Honest

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield ZK60.HonestShieldU1
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Exec.Block (BlockParams Cm absorbRoot labH)
open ZK60.Circuit (gP)

/-! Facts for the certified list shape. A local obligation is discharged
only on states actually produced by successfully executing the exact
prefix, including its original statement, possible abort and frames. -/

private theorem ready_of_successful_prefixes {Ω St X Coins Θ : Type}
    {env : Honest.Environment Ω St X Coins} (ω : Ω)
    (ps : List (Honest.Part (Θ := Θ) env)) (s : Honest.State)
    (localAt : ∀ before p after s', ps = before ++ p :: after →
      run ω ((before.map Honest.Part.traced).map TracedSegment.erase) s = .ok s' →
      p.ready ω s') :
    Ready ω ((ps.map Honest.Part.traced).map TracedSegment.erase) s := by
  induction ps generalizing s with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨localAt [] p ps s rfl rfl, ?_⟩
    intro s' hStep
    apply ih s'
    intro before q after z hParts hRun
    exact localAt (p :: before) q after z (congrArg (List.cons p) hParts)
      (by simpa only [List.map_cons, run, hStep] using hRun)

private theorem framed_prefix_of_run_ok {Ω St X Coins Θ : Type}
    {env : Honest.Environment Ω St X Coins} (ω : Ω)
    (ps : List (Honest.Part (Θ := Θ) env)) (s s' : Honest.State)
    (hr : run ω ((ps.map Honest.Part.traced).map TracedSegment.erase) s = .ok s') :
    ∃ bs, proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω)
      ((env).binding ω) (ps.map Honest.Part.prover) s.1 s.2 = .ok (bs, s') := by
  rw [← runTrace_result_erase, Trace.result, Honest.outcome_eq_proveSegs] at hr
  generalize h : proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω)
    ((env).binding ω) (ps.map Honest.Part.prover) s.1 s.2 = out at hr ⊢
  cases out with
  | error e => cases e; simp [Except.map] at hr
  | ok p =>
    obtain ⟨bs, last⟩ := p
    simp only [Except.map, Except.ok.injEq] at hr
    subst last
    exact ⟨bs, rfl⟩

/-! Keep the literal row/depth conversions separate from the opaque
opening data. These are the same field identities used in
HonestShieldU1RunRefusal, isolated from the run fold. -/
private theorem local_incDataAt_bRoot_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).bRoot = C.bRoot := rfl

private theorem local_incDataAt_aRoot_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).aRoot = rootOf H tag (V.pub.lt + lr) C.TA := rfl

private theorem local_incDataAt_maskRoot_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).maskRoot = rootOf H tag 12 (mTab 4 (cosetPt (rootFp 12)) C.M) := rfl

private theorem local_incDataAt_hRoot_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) (ch : List Fp2) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).hRoot ch = rootOf H tag (V.pub.lt + lr) (C.TH ch) := rfl

private theorem local_incDataAt_mOpen_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).mOpen = bMask H tag shdP_U shdP_hbij C.M 4 := rfl

private theorem local_incDataAt_aOpen_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).aOpen = bOpen H tag ⟨V.pub.lt, 2 ^ lr, q, q⟩ (V.pub.lt + lr) C.TA := rfl

private theorem local_incDataAt_hOpen_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).hOpen
      = bOpen H tag ⟨V.pub.lt, 2 ^ lr, q, q⟩ (V.pub.lt + lr)
          (C.TH (incCh H V (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t) t).1) :=
  congrArg (fun ch => bOpen H tag ⟨V.pub.lt, 2 ^ lr, q, q⟩ (V.pub.lt + lr) (C.TH ch))
    (incChOf_data H tag shdP_U shdP_hbij V lr elr q eq C t)

private theorem local_incDataAt_epOpen_u1 {V : IncV} (H : HIn → Dig) (tag : MTag) (lr elr q eq : ℕ) (C : IncTables V) (t : Tr) :
    (incDataAt H tag shdP_U shdP_hbij V lr elr q eq C t).epOpen
      = bOpen H tag ⟨V.pub.epLogN, 2 ^ elr, eq, eq⟩ (V.pub.epLogN + elr) C.TE := rfl

private theorem local_shdU1RunWitness_incDataAt_fields {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (H : HIn → Dig) (c : Coins) (t : Tr) :
    let V := shdVi tag Rp embDigest bInRow
    let D := incDataAt H tag shdP_U shdP_hbij V 2 3 256 256 (W.incTables H c) t
    D.bRoot = rootOf H tag 15 (W.TB 0 c)
      ∧ D.aRoot = rootOf H tag 14 (W.incTA c)
      ∧ D.maskRoot = rootOf H tag 12 (mTab 4 (cosetPt (rootFp 12)) (W.incM c))
      ∧ (∀ ch, D.hRoot ch = rootOf H tag 14 (W.incTH c ch))
      ∧ D.slot = W.incSlot c
      ∧ D.mOpen = bMask H tag shdP_U shdP_hbij (W.incM c) 4
      ∧ D.aOpen = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (W.incTA c)
      ∧ D.hOpen = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (W.incTH c (incCh H V D t).1)
      ∧ D.epOpen = bOpen H tag ⟨8, 8, 256, 256⟩ 11 (shdP_epTable (Hdr := Hdr) tag x (epBase c)) := by
  intro V D
  have hlt : V.pub.lt + 2 = 14 := rfl
  have hprm : (⟨V.pub.lt, 2 ^ 2, 256, 256⟩ : PcsPrm) = ⟨12, 4, 256, 256⟩ := rfl
  have hepD : V.pub.epLogN + 3 = 11 := rfl
  have hepP : (⟨V.pub.epLogN, 2 ^ 3, 256, 256⟩ : PcsPrm) = ⟨8, 8, 256, 256⟩ := rfl
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [local_incDataAt_bRoot_u1]; dsimp only [ShdU1RunWitness.incTables]
  · rw [local_incDataAt_aRoot_u1]; exact congrArg₂ (rootOf H tag) hlt rfl
  · rw [local_incDataAt_maskRoot_u1]; exact congrArg (fun m => rootOf H tag 12 (mTab 4 (cosetPt (rootFp 12)) m)) rfl
  · intro ch; rw [local_incDataAt_hRoot_u1]; exact congrArg₂ (rootOf H tag) hlt rfl
  · rw [local_incDataAt_mOpen_u1]; exact congrArg (fun m => bMask H tag shdP_U shdP_hbij m 4) rfl
  · rw [local_incDataAt_aOpen_u1]
    have h1 := congrArg₂ (fun p d => bOpen H tag p d (W.incTables H c).TA) hprm hlt
    exact h1.trans (congrArg (bOpen H tag ⟨12, 4, 256, 256⟩ 14) rfl)
  · rw [local_incDataAt_hOpen_u1]
    have h1 := congrArg₂ (fun p d => bOpen H tag p d ((W.incTables H c).TH (incCh H V D t).1)) hprm hlt
    exact h1.trans (congrArg (bOpen H tag ⟨12, 4, 256, 256⟩ 14) rfl)
  · rw [local_incDataAt_epOpen_u1]
    have h1 := congrArg₂ (fun p d => bOpen H tag p d (W.incTables H c).TE) hepP hepD
    exact h1.trans (congrArg (bOpen H tag ⟨8, 8, 256, 256⟩ 11) rfl)


section InputStage

variable {Hdr α Coins : Type} [Fintype Coins] [Nonempty Coins]
variable (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig)
variable (domain : List UInt8) (hdom : domain.length ≠ 35)
variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
variable (hIn : Rp.inp.Valid) (hV : Rp.inp.V = 131072)
variable (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
variable (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
variable (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow
  ioIn ioOut checkOpening epBase x)
variable (pre : Coins → TProg α) (mPre : ℕ)
variable (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
variable (hmPre : mPre + 1000 < 2 ^ 64)

local notation "Draw" => ((QB Lq → Dig) × Coins)
local notation "VIn" => (shdVi tag Rp embDigest bInRow)
private noncomputable def profileInPrefix (ω : Draw) : Tr :=
  ((pre ω.2).final (liftH ω.1) (Tr.newKeyed (liftH ω.1) domain key)).1

local notation "prefixAt" => (profileInPrefix Lq key domain pre)

private noncomputable def profileInData (ω : Draw) : IncData VIn :=
  incDataAt (liftH ω.1) tag shdP_U shdP_hbij VIn 2 3 256 256
    (W.incTables (liftH ω.1) ω.2) (prefixAt ω)

local notation "dataAt" => (profileInData Lq key domain tag Rp embDigest bInRow wDigest
  bOutRow ioIn ioOut checkOpening epBase x W pre)

local notation "familyA" => (shdU1_incCollA Lq hLq key domain hdom tag Rp embDigest bInRow
  pre mPre hs hsq hmPre (W.TB 0) W.incTA W.incM W.incTH W.incSlot)
local notation "familyH" => (shdU1_incCollH Lq hLq key domain hdom tag Rp embDigest bInRow
  pre mPre hs hsq hmPre (W.TB 0) W.incTA W.incM W.incTH W.incSlot)
local notation "inEvent" => (incEvent Lq hLq key domain hdom tag Rp hV embDigest bInRow
  pre mPre hs hsq hmPre (W.TB 0) W.incTA W.incM W.incTH W.hrIncA W.hrIncH W.incSlot familyA familyH)

/-- Produce, rather than postulate, the IN-C readiness at its actual prefix.
The opening tables are the old witness projections; the closed-world
opening audits use the existing IN-C arithmetic and group-shape theorem. -/
theorem inCore_ready_of_prefix (hbIn : bInRow = 32 ∨ bInRow = 34)
    (ω : Draw) :
    IncReadyAt Lq key domain tag Rp embDigest bInRow pre (W.TB 0)
      W.incTA W.incM W.incTH W.incSlot familyA familyH ω.1 ω.2 (dataAt ω) (prefixAt ω) := by
  rcases ω with ⟨G, c⟩
  let τ := prefixAt (G,c)
  let D := incDataAt (liftH G) tag shdP_U shdP_hbij VIn 2 3 256 256
    (W.incTables (liftH G) c) τ
  change IncReadyAt Lq key domain tag Rp embDigest bInRow pre (W.TB 0)
    W.incTA W.incM W.incTH W.incSlot familyA familyH G c D τ
  obtain ⟨hB, hA, hM, hH, hD, hMO, hAO, hHO, -⟩ :=
    local_shdU1RunWitness_incDataAt_fields W (liftH G) c τ
  have hAud := fun sps recs acc t4 hsl =>
    shdU1_inc_audit_and_carry Lq hLq key domain hdom tag Rp embDigest bInRow hbIn
      pre mPre hs hsq hmPre (W.TB 0) W.incTA W.incM W.incTH W.incSlot
      G c D hB hA hM hH hD sps recs acc t4 hsl
  exact ⟨rfl, hB, hA, hM, hH, hD, hMO, hAO, hHO,
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).1),
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).2.1)⟩

variable (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
/-- Draw-indexed context of the exact, original framed prover. In the
run instance the roots and binding are supplied by the original header. -/
noncomputable def framedEnv (root bnd : Draw → Dig) : Honest.Environment Draw (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins where
  hash ω := liftH ω.1
  stmt ω := honestStmt P.hdr (root ω) ((classifySpecP Rp x).getD 0)
  input _ := x
  coins ω := ω.2
  binding := bnd

variable (root bnd : ((QB Lq → Dig) × Coins) → Dig)

local notation "framed" => (framedEnv Lq Rp x P root bnd)

include hIn in
/-- The first framed W16R2 part. The match proof is the already existing
local execution theorem for the installed honest producer. -/
noncomputable def inPart
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig)
    (matchP : ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow
      ioIn ioOut checkOpening bndCheck blkDig epBase P x W) :
    Honest.Part (Θ := IncBudget) framed where
  prover := P.inC
  ready ω s := IncReadyAt Lq key domain tag Rp embDigest bInRow pre (W.TB 0)
    W.incTA W.incM W.incTH W.incSlot familyA familyH ω.1 ω.2 (dataAt ω) s.2
  events := (Finset.univ : Finset (SiteIdx incSegCount)).toList.map inEvent
  cover := by
    intro ω s hReady hErr
    have ht : s.2 = prefixAt ω := by
      exact (show IncReadyAt Lq key domain tag Rp embDigest bInRow pre
        (W.TB 0) W.incTA W.incM W.incTH W.incSlot familyA familyH
        ω.1 ω.2 (dataAt ω) s.2 from hReady).start_eq
    have hConcrete := matchP.inC_err (liftH ω.1) (root ω) ω.2 (bnd ω)
      (ZK60.Exec.Block.posTag (liftH ω.1) s.2) s.1 s.2 hErr
    have ref : incProve (liftH ω.1) VIn (dataAt ω) s.2 = .error () := by
      simp only [profileInData]
      rw [ht] at hConcrete ⊢
      exact hConcrete
    obtain ⟨i, hi⟩ := incPart_cover Lq hLq key domain hdom tag Rp hV embDigest bInRow
      pre mPre hs hsq hmPre (W.TB 0) W.incTA W.incM W.incTH W.hrIncA W.hrIncH W.incSlot
      familyA familyH hIn ω.1 ω.2 (dataAt ω) s.2 hReady ref
    exact ⟨inEvent i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, hi⟩

theorem inPart_ready_of_prefix
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig)
    (matchP : ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow
      ioIn ioOut checkOpening bndCheck blkDig epBase P x W)
    (hbIn : bInRow = 32 ∨ bInRow = 34)
    (ω : Draw) (s : Honest.State) (ht : s.2 = prefixAt ω) :
    (inPart Lq hLq key domain hdom tag Rp hR hIn hV embDigest bInRow wDigest bOutRow
      ioIn ioOut checkOpening epBase x W pre mPre hs hsq hmPre P root bnd bndCheck blkDig matchP).ready ω s := by
  change IncReadyAt Lq key domain tag Rp embDigest bInRow pre (W.TB 0)
    W.incTA W.incM W.incTH W.incSlot familyA familyH ω.1 ω.2 (dataAt ω) s.2
  rw [ht]
  exact inCore_ready_of_prefix Lq hLq key domain hdom tag Rp embDigest bInRow
    wDigest bOutRow ioIn ioOut checkOpening epBase x W pre mPre hs hsq hmPre hbIn ω

end InputStage

/-! The typed witness field identities keep kernel projection
checks independent of the size of the installed transcript program. -/
private theorem local_coreDataAt_aRoot_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).aRoot = rootOf H tag depth C.TA := rfl

private theorem local_coreDataAt_maskRoot_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).maskRoot = rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M) := rfl

private theorem local_coreDataAt_hRoot_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) (b g a : Fp2) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).hRoot b g a = rootOf H tag depth (C.TH b g a) := rfl

private theorem local_coreDataAt_mOpen_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).mOpen = bMask H tag shdP_U shdP_hbij C.M S := rfl

private theorem local_coreDataAt_aOpen_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).aOpen = bOpen H tag prm depth C.TA := rfl

private theorem local_coreDataAt_hOpen_u1 {P : BlockParams} (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (depth S : ℕ) (C : CoreTables P) (t : Tr) :
    (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t).hOpen
      = bOpen H tag prm depth
          (C.TH (coreB H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1
            (coreG H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1
            (coreA H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1) := by
  have h := bgaOf_core H tag shdP_U shdP_hbij prm depth S P C t
  have h1 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).1
      = (coreB H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1 := congrArg Prod.fst h
  have h2 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.1
      = (coreG H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1 := congrArg (fun x => x.2.1) h
  have h3 : (bgaOf H P (rootOf H tag depth C.TA) (rootOf H tag 12 (mTab S (cosetPt (rootFp 12)) C.M)) t).2.2
      = (coreA H P (coreDataAt H tag shdP_U shdP_hbij prm depth S P C t) t).1 := congrArg (fun x => x.2.2) h
  change bOpen H tag prm depth (C.TH _ _ _) = _
  rw [h1, h2, h3]

private theorem local_shdU1RunWitness_blkDataAt_fields {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (k : ℕ) (H : HIn → Dig) (c : Coins) (t : Tr) :
    let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
    let D := coreDataAt H tag shdP_U shdP_hbij w16r2Prm 15 23 P (W.blkTables k c).coreT t
    D.aRoot = rootOf H tag 15 (W.blkTA k c)
      ∧ D.maskRoot = rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) (W.blkM k c))
      ∧ (∀ b g a, D.hRoot b g a = rootOf H tag 15 (W.blkTH k c b g a))
      ∧ D.slot = W.blkSlot k c
      ∧ D.mOpen = bMask H tag shdP_U shdP_hbij (W.blkM k c) 23
      ∧ D.aOpen = bOpen H tag w16r2Prm 15 (W.blkTA k c)
      ∧ D.hOpen = bOpen H tag w16r2Prm 15 (W.blkTH k c (coreB H P D t).1 (coreG H P D t).1 (coreA H P D t).1) := by
  intro P D
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [local_coreDataAt_aRoot_u1]; exact congrArg (rootOf H tag 15) rfl
  · rw [local_coreDataAt_maskRoot_u1]; exact congrArg (fun m => rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) m)) rfl
  · intro b g a; rw [local_coreDataAt_hRoot_u1]; exact congrArg (rootOf H tag 15) rfl
  · rw [local_coreDataAt_mOpen_u1]; exact congrArg (fun m => bMask H tag shdP_U shdP_hbij m 23) rfl
  · rw [local_coreDataAt_aOpen_u1]; exact congrArg (bOpen H tag w16r2Prm 15) rfl
  · rw [local_coreDataAt_hOpen_u1]; exact congrArg (bOpen H tag w16r2Prm 15) rfl

private theorem local_outcDataAt_u1_aRoot {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) :
    (outcDataAt_abs_u1 tag H V C t).aRoot = rootOf H tag 14 C.TA := rfl

private theorem local_outcDataAt_u1_maskRoot {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) :
    (outcDataAt_abs_u1 tag H V C t).maskRoot = rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) C.M) := rfl

private theorem local_outcDataAt_u1_hRoot {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) (ch : List Fp2) :
    (outcDataAt_abs_u1 tag H V C t).hRoot ch = rootOf H tag 14 (C.TH ch) := rfl

private theorem local_outcDataAt_u1_mOpen {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) :
    (outcDataAt_abs_u1 tag H V C t).mOpen = bMask H tag shdP_U shdP_hbij C.M 8 := rfl

private theorem local_outcDataAt_u1_aOpen {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) :
    (outcDataAt_abs_u1 tag H V C t).aOpen = bOpen H tag ⟨12, 4, 256, 256⟩ 14 C.TA := rfl

private theorem local_outcDataAt_u1_hOpen {V : OutcV} (tag : MTag) (H : HIn → Dig) (C : OutcTables V) (t : Tr) :
    (outcDataAt_abs_u1 tag H V C t).hOpen
      = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (C.TH (outcCh H V (outcDataAt_abs_u1 tag H V C t) t).1) := rfl

private theorem local_shdU1RunWitness_outcDataAt_fields {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (H : HIn → Dig) (c : Coins) (t : Tr) :
    let v := (classifySpecP Rp x).getD 0
    let V := shdU1Vo tag Rp wDigest bOutRow v
    let D := shdU1_outcDataAt tag Rp wDigest bOutRow H v (W.outcTables c) t
    D.aRoot = rootOf H tag 14 (W.outcTA c)
      ∧ D.maskRoot = rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) (W.outcM c))
      ∧ (∀ ch, D.hRoot ch = rootOf H tag 14 (W.outcTH c ch))
      ∧ D.slot = W.outcSlot c
      ∧ D.mOpen = bMask H tag shdP_U shdP_hbij (W.outcM c) 8
      ∧ D.aOpen = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (W.outcTA c)
      ∧ D.hOpen = bOpen H tag ⟨12, 4, 256, 256⟩ 14 (W.outcTH c (outcCh H V D t).1) := by
  intro v V D
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [local_outcDataAt_u1_aRoot]; exact congrArg (rootOf H tag 14) rfl
  · rw [local_outcDataAt_u1_maskRoot]; exact congrArg (fun m => rootOf H tag 12 (mTab 8 (cosetPt (rootFp 12)) m)) rfl
  · intro ch; rw [local_outcDataAt_u1_hRoot]; exact congrArg (rootOf H tag 14) rfl
  · rw [local_outcDataAt_u1_mOpen]; exact congrArg (fun m => bMask H tag shdP_U shdP_hbij m 8) rfl
  · rw [local_outcDataAt_u1_aOpen]; exact congrArg (bOpen H tag ⟨12, 4, 256, 256⟩ 14) rfl
  · rw [local_outcDataAt_u1_hOpen]; exact congrArg (bOpen H tag ⟨12, 4, 256, 256⟩ 14) rfl


section Stages

variable {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
variable (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
variable (hw : Hdr → ClsHdrW) (P : RunP Hdr (shieldS0.Tok → ℕ) Coins)
variable (ioIn ioOut : ℕ)
variable (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
variable (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
variable (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow
  ioIn ioOut checkOpening epBase x)

private theorem minQ (h : 2 ^ 20 ≤ Lq) : 47 ≤ Lq := by omega

local notation "Draw" => ((QB Lq → Dig) × Coins)
local notation "dom" => shdU1_runDomain
local notation "hDom" => shdU1_runDomain_ne_35
local notation "Vout" => ((classifySpecP Rp x).getD 0)
private noncomputable def stagePrefix (k : ℕ) : Coins → TProg (List Exec.Block.ZClaim) :=
  shdU1_runPreBlk tag hw P.hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k

local notation "ctx" => (stagePrefix tag Rp hw P ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
  blkDig epBase x W)

omit [Fintype Coins] [Nonempty Coins] in
include hR in
private theorem stagePrefixFacts (k : ℕ) (hk : k ≤ 26) (c : Coins) :
    TProg.Sep key (ctx k c) ∧ SqLE (515 + k * 6451) (ctx k c) :=
  ⟨@shdU1_runPreBlk_sep Hdr Coins tag key hw P.hdr Rp hR embDigest bInRow wDigest bOutRow
      ioIn ioOut checkOpening blkDig epBase x W k c,
   @shdU1_runPreBlk_sqLE Hdr Coins tag hw P.hdr Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut
      checkOpening blkDig epBase x W k hk c⟩

local notation:max "bPre " k:arg => (515 + k * 6451)
local notation:max "sPre " k:arg hk:arg => (fun c => (stagePrefixFacts key tag Rp hR hw P ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow blkDig epBase x W k hk c).1)
local notation:max "qPre " k:arg hk:arg => (fun c => (stagePrefixFacts key tag Rp hR hw P ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow blkDig epBase x W k hk c).2)
local notation "hq" => (minQ Lq hL20)

/-- Exact prefix transcript, pending claims and owned root recovered by
the old productive-prefix theorem, without requiring later steps to run. -/
structure StageReady (k : ℕ) (ω : Draw) (s : Honest.State) : Prop where
  prefix_agrees : (ctx k ω.2).final (liftH ω.1) (Tr.newKeyed (liftH ω.1) dom key) = (s.2, s.1.pending)
  root : s.1.root = rootOf (liftH ω.1) tag 15 (W.TB k ω.2)
  claims : ∀ cl ∈ s.1.pending, ClaimTrue shdP_U (2 ^ 14) 14 (W.TB k ω.2).rows (toZClaim cl)
  carryOk : BndCarryOk (if k = 0 then bInRow else ioOut) s.1.pending

private noncomputable def stageEvent {n : Fin 7 → ℕ} (label : String)
    (sites : SiteIdx n → ProtocolClassify.Site (QB Lq) Coins shdP_K)
    (i : SiteIdx n) : RefusalEvent Draw IncBudget where
  fires ω := (sites i).fires shdP_U ω.1 ω.2
  term := ⟨label ++ "/" ++ toString i.1.val ++ "/" ++ toString i.2.val,
    fun p => ((p.maxBad i.1 * p.fiber : ℕ) : ℝ≥0∞) / p.digestCard + p.freshness i.1⟩

private noncomputable def localEvents {n : Fin 7 → ℕ} (label : String)
    (sites : SiteIdx n → ProtocolClassify.Site (QB Lq) Coins shdP_K) :
    List (RefusalEvent Draw IncBudget) :=
  (Finset.univ : Finset (SiteIdx n)).toList.map (stageEvent Lq label sites)

local notation "uniform" => (PMF.toOuterMeasure (PMF.uniformOfFintype Draw))

private theorem localEvent_bounds {n : Fin 7 → ℕ} (label : String)
    (sites : SiteIdx n → ProtocolClassify.Site (QB Lq) Coins shdP_K)
    (h : ∀ i, (sites i).k ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1 ∧ (sites i).δ = 0) :
    ∀ e ∈ localEvents Lq label sites, uniform {ω | e.fires ω} ≤ e.term.bound incBudget := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
  have hp : uniform {ω : Draw | (sites i).fires shdP_U ω.1 ω.2} ≤
      ((((sites i).k * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + (sites i).δ) := by
    simpa only [prHC] using (sites i).prob_le shdP_U shdP_hbij
  refine hp.trans ?_
  simp only [stageEvent, incBudget]
  exact add_le_add (ENNReal.div_le_div_right (by exact_mod_cast Nat.mul_le_mul_right _ (h i).1) _)
    (h i).2.le

private noncomputable def localPart {n : Fin 7 → ℕ}
    {env : Honest.Environment Draw (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins}
    (label : String) (p : SegP (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins)
    (ready : Draw → Honest.State → Prop)
    (sites : SiteIdx n → ProtocolClassify.Site (QB Lq) Coins shdP_K)
    (cover : ∀ ω s, ready ω s → env.step p ω s = .error () →
      ∃ i, (sites i).fires shdP_U ω.1 ω.2) :
    Honest.Part (Θ := IncBudget) env where
  prover := p
  ready := ready
  events := localEvents Lq label sites
  cover ω s hReady hErr := by
    obtain ⟨i, hi⟩ := cover ω s hReady hErr
    exact ⟨stageEvent Lq label sites i, List.mem_map.mpr
      ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩, hi⟩

/-- Each kind remains a parameterized charge. The verified actual number
of sites multiplies this function only at the list/finite-sum bridge. -/
private noncomputable def kindTerm (θ : IncBudget) (j : Fin 7) : ℝ≥0∞ :=
  ((θ.maxBad j * θ.fiber : ℕ) : ℝ≥0∞) / θ.digestCard + θ.freshness j

noncomputable def slotsCharge (n : Fin 7 → ℕ) (θ : IncBudget) : ℝ≥0∞ :=
  ∑ j : Fin 7, (n j : ℝ≥0∞) * kindTerm θ j

private theorem slotsCharge_eq_sum (n : Fin 7 → ℕ) (θ : IncBudget) :
    slotsCharge n θ = ∑ i : SiteIdx n, kindTerm θ i.1 := by
  rw [slotsCharge, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp

private theorem localEvents_total {n : Fin 7 → ℕ} (label : String)
    (sites : SiteIdx n → ProtocolClassify.Site (QB Lq) Coins shdP_K) (θ : IncBudget) :
    Budget.total ((localEvents Lq label sites).map RefusalEvent.term) θ = slotsCharge n θ := by
  simp only [Budget.total, localEvents, List.map_map]
  change (((Finset.univ : Finset (SiteIdx n)).toList.map
    (fun i => kindTerm θ i.1)).sum) = slotsCharge n θ
  rw [Finset.sum_map_toList, slotsCharge_eq_sum]

private theorem slotsCharge_add (n m : Fin 7 → ℕ) (θ : IncBudget) :
    slotsCharge (fun j => n j + m j) θ = slotsCharge n θ + slotsCharge m θ := by
  simp only [slotsCharge, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private theorem slotsCharge_mul (q : ℕ) (n : Fin 7 → ℕ) (θ : IncBudget) :
    slotsCharge (fun j => q * n j) θ = (q : ℝ≥0∞) * slotsCharge n θ := by
  simp only [slotsCharge, Nat.cast_mul, mul_assoc, Finset.mul_sum]

/-- The complete used-site budget, not 28 copies of the padded run
budget, satisfies the deployed completeness threshold. -/
theorem usedCharge_le_target :
    slotsCharge shdU1_runUsedCount incBudget ≤ εcTarget := by
  rw [slotsCharge_eq_sum]
  have hK := shield_k_le shdU1_runUsedCount (2 ^ 17) (2 ^ 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    le_rfl le_rfl
  have hδ : ∑ _ : SiteIdx shdU1_runUsedCount, (0 : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) ^ 41 := by simp
  exact ProtocolClassify.refusal_total_le_target
    (fun i : SiteIdx shdU1_runUsedCount => kPer gP (2 ^ 17) (2 ^ 20) i.1) (fun _ => 0) hK hδ

/- Keep the prefix index abstract during elaboration. Specializing the
   checked program at 26 before constructing these facts needlessly
   expands its whole recursive execution to normalize the proof types. -/
private theorem outPrefixFits (k : ℕ) (hk : k ≤ 26) : (515 : ℕ) + k * 6451 + 1000 < 2 ^ 64 := by omega

local notation:max "outA " k:arg hk:arg => (shdU1_outcCollA Lq hq key dom hDom tag Rp wDigest bOutRow Vout
  (ctx k) (bPre k) (sPre k hk) (qPre k hk) (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.outcSlot)
local notation:max "outH " k:arg hk:arg => (shdU1_outcCollH Lq hq key dom hDom tag Rp wDigest bOutRow Vout
  (ctx k) (bPre k) (sPre k hk) (qPre k hk) (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.outcSlot)
local notation:max "outB " k:arg hk:arg => (shdU1_outcCollB Lq hq key dom hDom tag Rp wDigest bOutRow Vout
  (ctx k) (bPre k) (sPre k hk) (qPre k hk) (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.outcSlot)

private noncomputable def outSites (k : ℕ) (hk : k ≤ 26) :
    SiteIdx outcSegCount → ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  outcU1SegSite Lq hq key dom hDom tag Rp wDigest bOutRow Vout (ctx k) (bPre k) (sPre k hk) (qPre k hk)
    (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.hrOutcA W.hrOutcH W.outcSlot
    (outA k hk) (outH k hk) (outB k hk)

local notation "outSite" => (outSites Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
  bInRow wDigest bOutRow blkDig epBase x W)
local notation "outV" => (shdU1Vo tag Rp wDigest bOutRow Vout)
local notation:max "dataOut " ω:arg t:arg => (shdU1_outcDataAt tag Rp wDigest bOutRow (liftH (ω).1)
  Vout (W.outcTables (ω).2) t)
local notation:max "atStage " k:arg => (StageReady Lq key tag Rp hw P ioIn ioOut checkOpening embDigest
  bInRow wDigest bOutRow blkDig epBase x W k)

private theorem outSites_bound (k : ℕ) (hk : k ≤ 26) (i : SiteIdx outcSegCount) :
    (outSite k hk i).k ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1 ∧ (outSite k hk i).δ = 0 :=
  outcU1SegSite_k_delta Lq hq key dom hDom tag Rp wDigest bOutRow Vout (ctx k) (bPre k) (sPre k hk) (qPre k hk)
    (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.hrOutcA W.hrOutcH W.outcSlot (outA k hk) (outH k hk) (outB k hk) i

/-- The final carry is owned because the prefix theorem supplies both its
root and true pending claims. The OUT-C opening audit uses that same carry. -/
private theorem outSites_cover (k : ℕ) (hend : k = 26)
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (ω : Draw) (s : Honest.State) (hReady : atStage k ω s)
    (hErr : outcProve (liftH ω.1) outV (dataOut ω s.2) s.1 s.2 = .error ()) :
    ∃ i, (outSite k (Nat.le_of_eq hend) i).fires shdP_U ω.1 ω.2 := by
  classical
  have hk : k ≤ 26 := Nat.le_of_eq hend
  rcases ω with ⟨G, c⟩
  have hprefix : ((ctx k c).final (liftH G) (Tr.newKeyed (liftH G) dom key)) =
      (s.2, s.1.pending) := hReady.prefix_agrees
  have ht : ((ctx k c).final (liftH G) (Tr.newKeyed (liftH G) dom key)).1 = s.2 :=
    congrArg Prod.fst hprefix
  have hpend : ((ctx k c).final (liftH G) (Tr.newKeyed (liftH G) dom key)).2 = s.1.pending :=
    congrArg Prod.snd hprefix
  let H := liftH G
  let t := ((ctx k c).final H (Tr.newKeyed H dom key)).1
  let D := dataOut (G,c) t
  have hcar : BndCarryOk ioOut s.1.pending := by
    simpa only [ite_eq_right (by omega : k ≠ 0)] using hReady.carryOk
  have hown : D.own s.1 = true := by
    dsimp only [D, shdU1_outcDataAt, outcDataAt_abs_u1, ShdU1RunWitness.outcTables]
    have hroot := hReady.root
    have hclaims := hReady.claims
    rw [hend] at hroot hclaims
    exact decide_eq_true ⟨hroot, hclaims⟩
  obtain ⟨hA, hM, hH, hD, hMO, hAO, hHO⟩ :=
    local_shdU1RunWitness_outcDataAt_fields W H c t
  have hAud := fun sps recs acc t4 hsl =>
    shdU1_outc_audit Lq hq key dom hDom tag Rp wDigest bOutRow Vout (ctx k) (bPre k) (sPre k hk) (qPre k hk)
      (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.outcSlot G c D hA hM hH hD sps recs acc t4 hsl
  have ht' : t = s.2 := ht
  have hErr' : outcProve H outV D s.1 t = .error () := by
    change outcProve H outV (dataOut (G,c) t) s.1 t = .error ()
    rw [ht']
    exact hErr
  exact outcU1Seg_refuse_cover Lq hq key dom hDom tag Rp wDigest bOutRow Vout (ctx k) (bPre k) (sPre k hk) (qPre k hk)
    (outPrefixFits k hk) W.outcTA W.outcM W.outcTH W.hrOutcA W.hrOutcH W.outcSlot (outA k hk) (outH k hk) (outB k hk) G c D s.1 hown
    hA hM hH hD hMO hAO hHO
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).1)
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).2.1)
    (fun sps recs acc t4 hsl => by
      rw [← hpend]
      exact (hAud sps recs acc t4 hsl).2.2 ioOut hB26 (by rwa [hpend]))
    hErr'

local notation:max "params " k:arg => (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
local notation:max "blkA " k:arg hk:arg => (shdU1_blkCollA Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk
  (blkDig k) (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
  (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.blkSlot k))
local notation:max "blkH " k:arg hk:arg => (shdU1_blkCollH Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk
  (blkDig k) (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
  (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.blkSlot k))
local notation:max "blkB " k:arg hk:arg => (shdU1_blkCollB Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk
  (blkDig k) (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
  (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.blkSlot k))

private noncomputable def blkSites (k : ℕ) (hk : k < 26) :
    SiteIdx blkU1SegCount → ProtocolClassify.Site (QB Lq) Coins shdP_K :=
  blkU1SegSite Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk
    (blkDig k) (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
    (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.hrBlkA k hk) (W.hrBlkH k hk) (W.blkSlot k)
    (blkA k hk) (blkH k hk) (blkB k hk)

local notation "blkSite" => (blkSites Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
  bInRow wDigest bOutRow blkDig epBase x W)

private theorem blkSites_bound (k : ℕ) (hk : k < 26) (i : SiteIdx blkU1SegCount) :
    (blkSite k hk i).k ≤ kPer gP (2 ^ 17) (2 ^ 20) i.1 ∧ (blkSite k hk i).δ = 0 :=
  blkU1SegSite_k_delta Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk
    (blkDig k) (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
    (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.hrBlkA k hk) (W.hrBlkH k hk) (W.blkSlot k)
    (blkA k hk) (blkH k hk) (blkB k hk) i

local notation:max "blockFrameAt " k:arg ω:arg => (((blkFrameProg k (blkDig k) (ctx k (ω).2)
  (rootOfP tag 15 (W.TB (k + 1) (ω).2))).final
  (liftH (ω).1) (Tr.newKeyed (liftH (ω).1) dom key)).1)
local notation:max "blkData " k:arg ω:arg t:arg => (coreDataAt (liftH (ω).1) tag shdP_U shdP_hbij w16r2Prm 15 23
  (params k) (W.blkTables k (ω).2).coreT t)

/-- At each productive block prefix, the local three-way refusal cover
checks only this block's alpha, prover and deferred boundary opening. -/
private theorem blkSites_cover (k : ℕ) (hk : k < 26)
    (ω : Draw) (s : Honest.State) (hReady : atStage k ω s)
    (bndCheckK : List Exec.Block.ZClaim → Tr → Except String Unit)
    (hpair : let r := if k = 0 then bInRow else ioOut
      (r = 32 ∧ ioIn = 34) ∨ (r = 34 ∧ ioIn = 32))
    (hchkA : ∀ cl t e, checkOpening (liftH ω.1) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH ω.1) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ cl t e, checkOpening (liftH ω.1) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH ω.1) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ cl t e, bndCheckK cl t = .error e →
      ∃ e', checkOpeningExec (liftH ω.1) shdP_bndOpenGeom 14 cl t = .error e')
    (hErr : let H := liftH ω.1
      let t := blockFrameAt k ω
      let D := blkData k ω t
      blkU1AlphaBadP (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
        (coreB H (params k) D t).1 (coreG H (params k) D t).1 (coreA H (params k) D t).1
        ∨ coreProve H (params k) D t = .error ()
        ∨ ∃ R e, coreProve H (params k) D t = .ok R
          ∧ bndCheckK (s.1.pending ++ R.acc.claims.inp) R.t7 = .error e) :
    ∃ i, (blkSite k hk i).fires shdP_U ω.1 ω.2 := by
  rcases ω with ⟨G, c⟩
  let H := liftH G
  let t := blockFrameAt k (G,c)
  let D := blkData k (G,c) t
  have hpend : ((ctx k c).final (liftH G) (Tr.newKeyed (liftH G) dom key)).2 = s.1.pending :=
    congrArg Prod.snd hReady.prefix_agrees
  obtain ⟨hA, hM, hH, hD, hMO, hAO, hHO⟩ :=
    local_shdU1RunWitness_blkDataAt_fields W k H c t
  have hAud := fun sps recs acc t4 hsl =>
    shdU1_blk_audit_and_carry Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk (blkDig k)
      (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
      (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.blkSlot k)
      G c D hA hM hH hD sps recs acc t4 hsl
  have hLen := shdU1_Pk0_slots_length tag ioIn ioOut checkOpening Rp hR k hk
  exact blkU1Seg_refuse_cover Lq hq key dom hDom tag ioIn ioOut checkOpening Rp hR k hk (blkDig k)
    (ctx k) (bPre k) (sPre k (by omega)) (qPre k (by omega)) (by omega)
    (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.hrBlkA k hk) (W.hrBlkH k hk) (W.blkSlot k)
    (blkA k hk) (blkH k hk) (blkB k hk) G c D s.1.pending bndCheckK hchkA hchkH hbnd hA hM hH hD hMO hAO hHO
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).1)
    (fun sps recs acc t4 hsl => (hAud sps recs acc t4 hsl).2.1)
    (fun R hRcp => by
      obtain ⟨hsl, -, -, -, -, -, -, -, -, -, -⟩ := coreProve_ok H _ _ _ R hRcp
      rw [hLen] at hsl
      rw [← hpend]
      exact (hAud _ _ _ _ hsl).2.2.2.2 _ hpair (by rw [hpend]; exact hReady.carryOk))
    hErr

variable (roots bindings : ((QB Lq → Dig) × Coins) → Dig)
variable (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
local notation "env" => (framedEnv Lq Rp x P roots bindings)
local notation "matchType" => (ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow
  ioIn ioOut checkOpening bndCheck blkDig epBase P x W)

private noncomputable def framedOut (m : matchType) (k : ℕ) (hend : k = 26)
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32)) :
    Honest.Part (Θ := IncBudget) env :=
  localPart Lq "OUT-C" P.outC (atStage k) (outSite k (Nat.le_of_eq hend)) (by
    intro ω s hr he
    apply outSites_cover Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
      bInRow wDigest bOutRow blkDig epBase x W k hend hB26 ω s hr
    exact m.outC_err (liftH ω.1) (roots ω) ω.2 (bindings ω)
      (ZK60.Exec.Block.posTag (liftH ω.1) s.2) s.1 s.2 he)

private theorem framedOut_ready (m : matchType) (k : ℕ) (hend : k = 26)
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (ω : Draw) (s : Honest.State) (h : atStage k ω s) :
    (framedOut Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest bInRow
      wDigest bOutRow blkDig epBase x W roots bindings bndCheck m k hend hB26).ready ω s := h

private noncomputable def framedBlk (m : matchType) (k : Fin 26)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) st k cl t e, k < 26 → bndCheck st k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e') :
    Honest.Part (Θ := IncBudget) env :=
  localPart Lq ("BLK/" ++ toString k.val) (P.blk k) (atStage k) (blkSite k k.isLt) (by
    intro ω s hr he
    have hCore := m.blk_err k k.isLt (liftH ω.1) (roots ω) ω.2 (bindings ω)
      (ZK60.Exec.Block.posTag (liftH ω.1) s.2) s.1 s.2 hr.root hr.claims he
    dsimp only at hCore
    have ht : ((blkFrameProg k (blkDig k) (TProg.done ()) (rootOfP tag 15 (W.TB (k + 1) ω.2))).final
        (liftH ω.1) s.2).1 = blockFrameAt k.val ω := by
      have hp : ((ctx k ω.2).final (liftH ω.1) (Tr.newKeyed (liftH ω.1) dom key)).1 = s.2 :=
        congrArg Prod.fst hr.prefix_agrees
      simp only [final_blkFrameProg, final_done_fst, hp]
    rw [ht] at hCore
    have hpair :
        let r := if k.val = 0 then bInRow else ioOut
        (r = 32 ∧ ioIn = 34) ∨ (r = 34 ∧ ioIn = 32) := by
      dsimp only
      by_cases h : k.val = 0
      · simpa only [ite_eq_left h] using hB0
      · simpa only [ite_eq_right h] using hBk
    exact blkSites_cover Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
      bInRow wDigest bOutRow blkDig epBase x W k k.isLt ω s hr (bndCheck ((env).stmt ω) k)
      hpair (hchkA ω.1) (hchkH ω.1) (fun cl t e => hbnd ω.1 ((env).stmt ω) k cl t e k.isLt) hCore)

end Stages

section ListAssembly

variable {Ω St X Coins : Type} {env : Honest.Environment Ω St X Coins}

private def partsOf (first : Honest.Part (Θ := IncBudget) env)
    (block : Fin 26 → Honest.Part (Θ := IncBudget) env)
    (last : Honest.Part (Θ := IncBudget) env) : List (Honest.Part (Θ := IncBudget) env) :=
  first :: ((List.finRange 26).map block ++ [last])

private theorem partsOf_length (first : Honest.Part (Θ := IncBudget) env)
    (block : Fin 26 → Honest.Part (Θ := IncBudget) env)
    (last : Honest.Part (Θ := IncBudget) env) :
    (partsOf first block last).length = 28 := by
  simp [partsOf]

private theorem partsOf_provers {Hdr : Type}
    {e : Honest.Environment Ω (ClsStmt Hdr) X Coins}
    (P : RunP Hdr X Coins)
    (first : Honest.Part (Θ := IncBudget) e) (block : Fin 26 → Honest.Part (Θ := IncBudget) e)
    (last : Honest.Part (Θ := IncBudget) e)
    (hin : first.prover = P.inC) (hblk : ∀ k, (block k).prover = P.blk k) (hout : last.prover = P.outC) :
    (partsOf first block last).map Honest.Part.prover = P.parts 26 := by
  have hRange : (List.finRange 26).map Fin.val = List.range 26 := by
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp
  have hblocks : Honest.Part.prover ∘ block = P.blk ∘ Fin.val := funext hblk
  simp only [partsOf, RunP.parts, List.map_cons, List.map_append, List.map_nil, hin, hout,
    List.map_map, hblocks, ← hRange]

/-- Construct readiness from actual accepting prefixes and local stage
lemmas. The block list position is determined by the profile's index,
not by frame content or a fresh probability draw. -/
private theorem partsOf_ready (ω : Ω) (s : Honest.State)
    (first : Honest.Part (Θ := IncBudget) env)
    (block : Fin 26 → Honest.Part (Θ := IncBudget) env)
    (last : Honest.Part (Θ := IncBudget) env)
    (hFirst : first.ready ω s)
    (hBlock : ∀ (k : Fin 26) (bs : List Honest.Frame) t,
      proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω) ((env).binding ω)
        (((partsOf first block last).map Honest.Part.prover).take (1 + k)) s.1 s.2 =
          .ok (bs, t) → (block k).ready ω t)
    (hLast : ∀ (bs : List Honest.Frame) t,
      proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω) ((env).binding ω)
        (((partsOf first block last).map Honest.Part.prover).take 27) s.1 s.2 =
          .ok (bs, t) → last.ready ω t) :
    Ready ω (((partsOf first block last).map Honest.Part.traced).map TracedSegment.erase) s := by
  apply ready_of_successful_prefixes
  intro before p after t hParts hRun
  let j := before.length
  have hTake : (partsOf first block last).take j = before := by
    rw [hParts, List.take_left' rfl]
  have hGet : (partsOf first block last)[j]? = some p := by
    rw [hParts, List.getElem?_append_right (by rfl)]
    simp [j]
  have hj : j < 28 := by
    have h := congrArg List.length hParts
    rw [partsOf_length, List.length_append, List.length_cons] at h
    omega
  obtain ⟨bs, hFramed⟩ := framed_prefix_of_run_ok ω before s t hRun
  rw [← hTake, List.map_take] at hFramed
  by_cases hj0 : j = 0
  · have hnil : before = [] := List.length_eq_zero_iff.mp hj0
    rw [hnil] at hRun
    simp only [List.map_nil, run, Except.ok.injEq] at hRun
    rw [hj0] at hGet
    have hp : p = first := by simpa [partsOf] using hGet.symm
    simpa only [← hRun, hp] using hFirst
  · by_cases hj27 : j < 27
    · let k : Fin 26 := ⟨j - 1, by omega⟩
      have he : j = 1 + k.val := by dsimp [k]; omega
      have hp : (partsOf first block last)[j]? = some (block k) := by
        rw [he, Nat.add_comm]
        change (((List.finRange 26).map block) ++ [last])[k.val]? = some (block k)
        rw [List.getElem?_append_left (by simp [k.isLt])]
        simp [k.isLt]
      rw [hp, Option.some.injEq] at hGet
      subst p
      rw [he] at hFramed
      exact hBlock k bs t hFramed
    · have he : j = 27 := by omega
      have hp : (partsOf first block last)[j]? = some last := by
        rw [he]
        change (((List.finRange 26).map block) ++ [last])[26]? = some last
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hp, Option.some.injEq] at hGet
      subst p
      rw [he] at hFramed
      exact hLast bs t hFramed

private theorem budget_of_list (ps : List (Honest.Part (Θ := IncBudget) env)) :
    budget ((ps.map Honest.Part.traced).map TracedSegment.erase) =
      ps.flatMap (fun p => p.events.map RefusalEvent.term) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hs : ((p.traced).erase).events = p.events := rfl
    simp only [budget, List.map_cons, events, hs, List.map_append, List.flatMap_cons]
    exact congrArg (List.append (p.events.map RefusalEvent.term)) ih

private theorem total_flatMap_const {A : Type} (xs : List A) (b : A → Budget IncBudget)
    (θ : IncBudget) (v : ℝ≥0∞)
    (he : ∀ x ∈ xs, Budget.total (b x) θ = v) :
    Budget.total (xs.flatMap b) θ = (xs.length : ℝ≥0∞) * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, Budget.total_append, he x List.mem_cons_self,
      ih (fun y hy => he y (List.mem_cons_of_mem x hy)), List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm v]

/-- Composition charges the exact used site count. All term functions
remain symbolic, and the bridge to a finite sum is in localEvents_total. -/
private theorem partsOf_budget (first : Honest.Part (Θ := IncBudget) env)
    (block : Fin 26 → Honest.Part (Θ := IncBudget) env)
    (last : Honest.Part (Θ := IncBudget) env) (θ : IncBudget)
    (hIn : Budget.total (first.events.map RefusalEvent.term) θ = slotsCharge incSegCount θ)
    (hBlk : ∀ k, Budget.total ((block k).events.map RefusalEvent.term) θ = slotsCharge blkU1SegCount θ)
    (hOut : Budget.total (last.events.map RefusalEvent.term) θ = slotsCharge outcSegCount θ) :
    Budget.total (budget (((partsOf first block last).map Honest.Part.traced).map TracedSegment.erase)) θ =
      slotsCharge shdU1_runUsedCount θ := by
  rw [budget_of_list]
  simp only [partsOf, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, Budget.total_append,
    Budget.total_nil, add_zero, hIn, hOut]
  have hb := total_flatMap_const ((List.finRange 26).map block)
    (fun p => p.events.map RefusalEvent.term) θ (slotsCharge blkU1SegCount θ) (by
      intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      exact hBlk k)
  rw [hb]
  change _ = slotsCharge (fun j => incSegCount j + 26 * blkU1SegCount j + outcSegCount j) θ
  rw [slotsCharge_add (fun j => incSegCount j + 26 * blkU1SegCount j) outcSegCount θ,
    slotsCharge_add incSegCount (fun j => 26 * blkU1SegCount j) θ, slotsCharge_mul 26 blkU1SegCount θ]
  simp only [List.length_map, List.length_finRange, Nat.cast_ofNat, add_assoc]

end ListAssembly

/-! Profile-level start and exact frame / legacy refusal contract. The
start comes from the original run verifier. All three producers use its
actual header binding, including on failing executions. -/

section InstalledRun

variable {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
variable (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
variable (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
variable (check0 : ClsStmt Hdr → ℕ → Except String Unit)
variable (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
variable (digest : ClsStmt Hdr → ℕ → Dig)
variable (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
variable (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6)
variable (P : RunP Hdr (shieldS0.Tok → ℕ) Coins) (x : shieldS0.Tok → ℕ)

local notation "Draw" => ((QB Lq → Dig) × Coins)
local notation "verdict" => ((classifySpecP Rp x).getD 0)
local notation "verifier" => (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp)
  bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)

private noncomputable def inputRoot (ω : Draw) : Dig :=
  honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) ω.1 x
    ((shdP_honestIn (Hdr := Hdr) tag epBase).base ω.2)

local notation "rootAt" => (inputRoot (Hdr := Hdr) Lq hL20 tag epBase x)

private noncomputable def headerStmt (ω : Draw) : ClsStmt Hdr :=
  honestStmt P.hdr (rootAt ω) verdict

local notation "statement" => (headerStmt Lq hL20 tag Rp epBase P x)

private noncomputable def startAt (ω : Draw) : Honest.State :=
  (carry0, (verifier).start (liftH ω.1) (statement ω))

local notation "start" => (startAt Lq hL20 key tag Rp hw preA preB check0 paths digest bndCheck ioIn ioOut
  checkOpening embDigest bInRow wDigest bOutRow epBase P x)

omit [Fintype Coins] [Nonempty Coins] in
private theorem start_transcript (ω : Draw) :
    (start ω).2 = ((shdP_hdrProg tag hw P.hdr verdict x (epBase ω.2)).final
      (liftH ω.1) (Tr.newKeyed (liftH ω.1) shdU1_runDomain key)).1 :=
  (final_shdP_hdrProg tag Lq hL20 hw P.hdr verdict shdU1_runDomain key ω.1 x (epBase ω.2)).symm

local notation "env" => (framedEnv Lq Rp x P rootAt (fun ω => (start ω).2.state))

open Classical in
/-- The exact public receipt of a frame trace, with the original one
refusal value. Failed prefixes remain internal. -/
noncomputable def receiptFromTrace (adm : (shieldS0.Tok → ℕ) → Prop) (ω : Draw)
    (tr : Trace Honest.State Honest.Frame) : ClsStmt Hdr × ClsReceipt :=
  if adm x then
    match tr.publicView with
    | .ok frames => (statement ω, frames)
    | .error _ => (P.refused, [])
  else (P.refused, [])

/-- The only profile-specific list identity needed here is the installed
parts. This uses the general byte/state correspondence, then the exact
D65 public projection. -/
theorem receiptFromTrace_eq_runProve (adm : (shieldS0.Tok → ℕ) → Prop) (ω : Draw)
    (ps : List (Honest.Part (Θ := IncBudget) env))
    (hParts : ps.map Honest.Part.prover = P.parts (verifier).L) :
    receiptFromTrace Lq hL20 tag Rp epBase P x adm ω (runTrace ω (ps.map Honest.Part.traced) (start ω)) =
      runProve verifier P adm (liftH ω.1) (rootAt ω) verdict x ω.2 := by
  unfold receiptFromTrace runProve
  rw [Trace.publicView, Honest.outcome_eq_proveSegs, hParts]
  by_cases ha : adm x
  · rw [ite_eq_left ha, ite_eq_left ha]
    have he : proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω)
        ((env).binding ω) (P.parts (verifier).L) (start ω).1 (start ω).2 =
        honestSegs verifier P (liftH ω.1) (rootAt ω) verdict x ω.2 := by
      simp only [framedEnv, startAt, headerStmt, honestSegs]
    rw [he]
    cases hs : honestSegs verifier P (liftH ω.1) (rootAt ω) verdict x ω.2 <;> rfl
  · rw [ite_eq_right ha, ite_eq_right ha]

variable (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut
  checkOpening epBase x)

local notation:max "reached " k:arg => (StageReady Lq key tag Rp hw P ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow blkDig epBase x W k)

/-- Convert a successful prefix of the actual framed prover into the
next segment's transcript and carry obligation. The hypotheses refer to
each component's output claims, never to the whole-run bound. -/
private theorem reached_of_framed_prefix
    (hbIn : bInRow = 32 ∨ bInRow = 34) (hioOut : ioOut = 32 ∨ ioOut = 34)
    (m : ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut
      checkOpening bndCheck blkDig epBase P x W)
    (ω : Draw)
    (hInc : ∀ t R,
      incProve (liftH ω.1) (shdVi tag Rp embDigest bInRow)
        (incDataAt (liftH ω.1) tag shdP_U shdP_hbij (shdVi tag Rp embDigest bInRow)
          2 3 256 256 (W.incTables (liftH ω.1) ω.2) t) t = .ok R →
      ∀ cl ∈ R.acc.claims.out, ClaimTrue shdP_U (2 ^ 14) 14 (W.TB 0 ω.2).rows (toZClaim cl))
    (hBlk : ∀ k, k < 26 → ∀ t R,
      coreProve (liftH ω.1) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
        (coreDataAt (liftH ω.1) tag shdP_U shdP_hbij w16r2Prm 15 23
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) (W.blkTables k ω.2).coreT t) t = .ok R →
      ∀ cl ∈ R.acc.claims.out, ClaimTrue shdP_U (2 ^ 14) 14 (W.TB (k + 1) ω.2).rows (toZClaim cl))
    (k : ℕ) (hk : k ≤ 26) (frames : List Honest.Frame) (last : Honest.State)
    (hRun : proveSegs ((env).hash ω) ((env).stmt ω) ((env).input ω) ((env).coins ω) ((env).binding ω)
      ((P.parts 26).take (1 + k)) (start ω).1 (start ω).2 = .ok (frames, last)) :
    reached k ω last := by
  rcases last with ⟨lastCarry, lastTr⟩
  obtain ⟨ht, hroot, hclaims, hcarry⟩ := shdU1_runPreBlk_of_proveSegs_take tag Lq hL20 key Rp hR
    hw preA preB check0 paths digest bndCheck ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
    hbIn hioOut blkDig epBase P x W m ω.1 ω.2 hInc hBlk k hk frames lastCarry lastTr
    (by simpa only [framedEnv, startAt, headerStmt, inputRoot] using hRun)
  exact ⟨ht, hroot, hclaims, hcarry⟩

/-- Local conditions of the installed producer. These are stage
ownership, claim and opening facts. Neither whole-run success nor its
probability is a field. The legacy concrete constructor discharges them. -/
structure StageConditions : Prop where
  inValid : Rp.inp.Valid
  inWidth : Rp.inp.V = 131072
  matchP : ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut
    checkOpening bndCheck blkDig epBase P x W
  bndIn : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32)
  bndBlk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32)
  bndOut : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32)
  openingA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
    ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e'
  openingH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
    ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e'
  openingB : ∀ (G : QB Lq → Dig) st k cl t e, k < 26 → bndCheck st k cl t = .error e →
    ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e'
  incClaims : ∀ (ω : Draw) t R,
    incProve (liftH ω.1) (shdVi tag Rp embDigest bInRow)
      (incDataAt (liftH ω.1) tag shdP_U shdP_hbij (shdVi tag Rp embDigest bInRow)
        2 3 256 256 (W.incTables (liftH ω.1) ω.2) t) t = .ok R →
    ∀ cl ∈ R.acc.claims.out, ClaimTrue shdP_U (2 ^ 14) 14 (W.TB 0 ω.2).rows (toZClaim cl)
  blkClaims : ∀ (ω : Draw) k, k < 26 → ∀ t R,
    coreProve (liftH ω.1) (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
      (coreDataAt (liftH ω.1) tag shdP_U shdP_hbij w16r2Prm 15 23
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k) (W.blkTables k ω.2).coreT t) t = .ok R →
    ∀ cl ∈ R.acc.claims.out, ClaimTrue shdP_U (2 ^ 14) 14 (W.TB (k + 1) ω.2).rows (toZClaim cl)

local notation "stageCond" => (StageConditions Lq tag Rp hR bndCheck ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow blkDig epBase P x W)
local notation "bndAt" => (fun ω => (start ω).2.state)
private theorem inPrefixSqFits : (0 : ℕ) + 1000 < 2 ^ 64 := by decide
local notation "headerProg" => (fun c => shdP_hdrProg tag hw P.hdr verdict x (epBase c))
local notation "hHeaderSep" => (fun c => @sep_shdP_hdrProg Hdr tag hw P.hdr verdict x (epBase c) key)
local notation "hHeaderSq" => (fun c => @sqLE_shdP_hdrProg Hdr tag hw P.hdr verdict x (epBase c))

private noncomputable def installedIn (C : stageCond) : Honest.Part (Θ := IncBudget) env :=
  inPart Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35 tag Rp hR C.inValid C.inWidth
    embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W headerProg 0
    hHeaderSep hHeaderSq inPrefixSqFits P rootAt bndAt bndCheck blkDig C.matchP

private noncomputable def installedBlks (C : stageCond) (k : Fin 26) : Honest.Part (Θ := IncBudget) env :=
  framedBlk Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
    blkDig epBase x W rootAt bndAt bndCheck C.matchP k C.bndIn C.bndBlk C.openingA C.openingH C.openingB

private noncomputable def installedOut (C : stageCond) : Honest.Part (Θ := IncBudget) env :=
  framedOut Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
    blkDig epBase x W rootAt bndAt bndCheck C.matchP 26 rfl C.bndOut

local notation "instIn" => (installedIn Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
  ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W)
local notation "instBlks" => (installedBlks Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
  ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W)
local notation "instOut" => (installedOut Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
  ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W)

/-- One input segment, exactly the 26 ordered deployed W16R2 blocks, and
one output segment. Each closure charges only its own named sites. -/
noncomputable def installedParts (C : stageCond) : List (Honest.Part (Θ := IncBudget) env) :=
  partsOf (instIn C) (instBlks C) (instOut C)

local notation "parts" => (installedParts Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
  ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W)

theorem installedParts_provers (C : stageCond) :
    (parts C).map Honest.Part.prover = P.parts 26 :=
  partsOf_provers P (instIn C) (instBlks C) (instOut C) rfl (fun _ => rfl) rfl

local notation "proversExact" => (installedParts_provers Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
  ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W)

theorem installedParts_ready (C : stageCond) (ω : Draw) :
    Ready ω (((parts C).map Honest.Part.traced).map TracedSegment.erase) (start ω) := by
  have hi := C.bndIn.imp And.left And.left
  have ho := C.bndBlk.imp And.left And.left
  have hr := reached_of_framed_prefix Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W hi ho C.matchP
    ω (C.incClaims ω) (C.blkClaims ω)
  have hm := proversExact C
  change (partsOf (instIn C) (instBlks C) (instOut C)).map Honest.Part.prover = _ at hm
  apply partsOf_ready ω (start ω) (instIn C) (instBlks C) (instOut C)
  · have he := start_transcript Lq hL20 key tag Rp hw preA preB check0 paths digest bndCheck ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow epBase P x ω
    unfold installedIn
    exact inPart_ready_of_prefix Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35
      tag Rp hR C.inValid C.inWidth embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W
      headerProg 0 hHeaderSep hHeaderSq inPrefixSqFits P rootAt bndAt bndCheck blkDig C.matchP hi ω (start ω)
      (by simpa only [profileInPrefix] using he)
  · intro k bs last h
    rw [hm] at h
    exact hr k (Nat.le_of_lt k.isLt) bs last h
  · intro bs last h
    rw [hm] at h
    unfold installedOut
    exact framedOut_ready Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest bInRow
      wDigest bOutRow blkDig epBase x W rootAt bndAt bndCheck C.matchP 26 rfl C.bndOut ω last
      (hr 26 le_rfl bs last h)

local notation "inFamilyA" => (shdU1_incCollA Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35
  tag Rp embDigest bInRow headerProg 0 hHeaderSep hHeaderSq inPrefixSqFits
  (W.TB 0) W.incTA W.incM W.incTH W.incSlot)
local notation "inFamilyH" => (shdU1_incCollH Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35
  tag Rp embDigest bInRow headerProg 0 hHeaderSep hHeaderSq inPrefixSqFits
  (W.TB 0) W.incTA W.incM W.incTH W.incSlot)
local notation:max "inSites " C:arg => (incU1SegSite Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35
  tag Rp (C).inWidth embDigest bInRow headerProg 0 hHeaderSep hHeaderSq inPrefixSqFits
  (W.TB 0) W.incTA W.incM W.incTH W.hrIncA W.hrIncH W.incSlot inFamilyA inFamilyH)
local notation "bs" => (blkSites Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
  bInRow wDigest bOutRow blkDig epBase x W)
local notation "os" => (outSites Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
  bInRow wDigest bOutRow blkDig epBase x W 26 le_rfl)
local notation:max "sBudget " C:arg => (budget (((parts C).map Honest.Part.traced).map TracedSegment.erase))
local notation "uniform" => (PMF.toOuterMeasure (PMF.uniformOfFintype Draw))

theorem installedParts_budget (C : stageCond) (θ : IncBudget) :
    Budget.total (sBudget C) θ = slotsCharge shdU1_runUsedCount θ :=
  partsOf_budget (instIn C) (instBlks C) (instOut C) θ
    (localEvents_total Lq "IN-C" (inSites C) θ)
    (fun k => localEvents_total Lq ("BLK/" ++ toString k.val) (bs k k.isLt) θ)
    (localEvents_total Lq "OUT-C" os θ)

private theorem installedEvents_bound (C : stageCond)
    (e : RefusalEvent Draw IncBudget) (he : e ∈ events (((parts C).map Honest.Part.traced).map TracedSegment.erase)) :
    uniform {ω | e.fires ω} ≤ e.term.bound incBudget := by
  rw [erased_events] at he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  change e ∈ p.events at he
  simp only [installedParts, partsOf, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
  rcases hp with heq | hp | heq
  · subst p
    refine localEvent_bounds Lq "IN-C" (inSites C) ?_ e he
    intro i
    exact incU1SegSite_k_delta Lq (minQ Lq hL20) key shdU1_runDomain shdU1_runDomain_ne_35
      tag Rp C.inWidth embDigest bInRow headerProg 0 hHeaderSep hHeaderSq inPrefixSqFits
      (W.TB 0) W.incTA W.incM W.incTH W.hrIncA W.hrIncH W.incSlot inFamilyA inFamilyH i
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    exact localEvent_bounds Lq ("BLK/" ++ toString k.val) (bs k k.isLt)
      (blkSites_bound Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
        bInRow wDigest bOutRow blkDig epBase x W k k.isLt) e he
  · subst p
    exact localEvent_bounds Lq "OUT-C" os
      (outSites_bound Lq hL20 key tag Rp hR hw P ioIn ioOut checkOpening embDigest
        bInRow wDigest bOutRow blkDig epBase x W 26 le_rfl) e he

private theorem traceRefusal_le_closed {Ω St X Cns Θ : Type}
    {e : Honest.Environment Ω St X Cns} (μ : MeasureTheory.OuterMeasure Ω) (θ : Θ)
    (ps : List (Honest.Part (Θ := Θ) e)) (init : Ω → Honest.State)
    (hr : ∀ ω, Ready ω ((ps.map Honest.Part.traced).map TracedSegment.erase) (init ω))
    (hb : ∀ a ∈ events ((ps.map Honest.Part.traced).map TracedSegment.erase),
      μ {ω | a.fires ω} ≤ a.term.bound θ) :
    μ {ω | (runTrace ω (ps.map Honest.Part.traced) (init ω)).outcome = .error ()} ≤
      Budget.total (budget ((ps.map Honest.Part.traced).map TracedSegment.erase)) θ := by
  simpa only [hr, true_and, Honest.outcome_eq_proveSegs] using
    (Honest.proveSegs_refusal_le μ θ ps init hb)

private theorem installedOutcome_eq (C : stageCond) (ω : Draw) :
    (runTrace ω ((parts C).map Honest.Part.traced) (start ω)).outcome =
      honestSegs verifier P (liftH ω.1) (rootAt ω) verdict x ω.2 := by
  have hL : (verifier).L = 26 := rfl
  rw [Honest.outcome_eq_proveSegs, proversExact C]
  simp only [framedEnv, startAt, headerStmt, honestSegs, hL]

/-- Non-resampled completeness bound for the actual installed W16R2
framed protocol. The list fold proves the bound rather than calling
the old whole-run cover. -/
theorem installed_refusal_le_target (C : stageCond) :
    uniform {ω | honestSegs verifier P (liftH ω.1) (rootAt ω) verdict x ω.2 = .error ()} ≤ εcTarget := by
  have h := traceRefusal_le_closed uniform incBudget (parts C) start
    (installedParts_ready Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C)
    (installedEvents_bound Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C)
  rw [installedParts_budget Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C incBudget] at h
  simpa only [installedOutcome_eq Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C] using h.trans usedCharge_le_target

/-- The real classifier's externally visible bytes, statement, and
single refusal result after attaching the certified site covers. -/
theorem installedReceipt_eq (C : stageCond) (ω : Draw) :
    receiptFromTrace Lq hL20 tag Rp epBase P x (classifyModelP Rp).admissible ω
      (runTrace ω ((parts C).map Honest.Part.traced) (start ω)) =
    runProve verifier P (classifyModelP Rp).admissible (liftH ω.1) (rootAt ω) verdict x ω.2 := by
  apply receiptFromTrace_eq_runProve
  exact proversExact C

/-- Successful frames are fed to the exact original verifier parts, with
the same starting carry, transcript and binding. -/
theorem installed_verifier_accepts (C : stageCond) (ω : Draw)
    (hx : (classifyModelP Rp).admissible x)
    (hc : List.Forall₂
      (SegComplete (fun z : shieldS0.Tok → ℕ => (classifyModelP Rp).admissible z) liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base))
      (P.parts 26) (verifier).parts)
    (frames : List Honest.Frame) (last : Honest.State)
    (hr : (runTrace ω ((parts C).map Honest.Part.traced) (start ω)).outcome = .ok (frames, last)) :
    runSegs ((env).hash ω) ((env).stmt ω) ((env).binding ω) (verifier).parts frames (start ω).1 (start ω).2 =
      .ok last :=
  Honest.runSegs_accepts_trace (fun z : shieldS0.Tok → ℕ => (classifyModelP Rp).admissible z) liftH
    (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    ω (parts C) (verifier).parts (start ω) ω.1 rfl rfl hx (by rwa [proversExact C]) frames last hr

variable (witnessFamily : (input : shieldS0.Tok → ℕ) →
  ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut
    checkOpening epBase input)

local notation:max "packed " C:arg => (shdU1_runSite tag Lq hL20 key Rp hR (C).inWidth hw P.hdr ioIn ioOut
  checkOpening embDigest bInRow wDigest bOutRow blkDig epBase witnessFamily x)

private theorem packed_eq_local (C : stageCond) (hwitness : witnessFamily x = W) :
    packed C = packU1RunSite (shdP_emptySite Lq) (inSites C) bs os := by
  subst W
  rfl

private theorem event_hits_packed (C : stageCond) (hwitness : witnessFamily x = W) (ω : Draw)
    (e : RefusalEvent Draw IncBudget) (he : e ∈ events (((parts C).map Honest.Part.traced).map TracedSegment.erase))
    (hf : e.fires ω) :
    ∃ i, (packed C i).fires shdP_U ω.1 ω.2 := by
  rw [packed_eq_local Lq hL20 key tag Rp hR hw bndCheck ioIn ioOut checkOpening embDigest
    bInRow wDigest bOutRow blkDig epBase P x W witnessFamily C hwitness]
  rw [erased_events] at he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  change e ∈ p.events at he
  simp only [installedParts, partsOf, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
  rcases hp with heq | hp | heq
  · subst p
    change e ∈ localEvents Lq "IN-C" (inSites C) at he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi⟩ := packU1RunSite_inc _ _ _ _ j
    exact ⟨i, by rw [hi]; exact hf⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    change e ∈ localEvents Lq ("BLK/" ++ toString k.val) (bs k k.isLt) at he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi⟩ := packU1RunSite_blk _ _ _ _ k k.isLt j
    exact ⟨i, by rw [hi]; exact hf⟩
  · subst p
    change e ∈ localEvents Lq "OUT-C" os at he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi⟩ := packU1RunSite_outc _ _ _ _ j
    exact ⟨i, by rw [hi]; exact hf⟩

/-- Read the exact old padded Site family, with the evidence provided by
the new list's first refusing edge. Allows the legacy assembly shell to
consume the new proof without stronger premises or a changed statement. -/
theorem installed_refuse_packed (C : stageCond) (hwitness : witnessFamily x = W) (ω : Draw)
    (hr : honestSegs verifier P (liftH ω.1) (rootAt ω) verdict x ω.2 = .error ()) :
    ∃ i, (packed C i).fires shdP_U ω.1 ω.2 := by
  have he := (installedOutcome_eq Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C ω).trans hr
  have hh := congrArg (fun p : Except Unit (List Honest.Frame × Honest.State) => p.map Prod.snd) he
  change (runTrace ω ((parts C).map Honest.Part.traced) (start ω)).result = .error () at hh
  rw [runTrace_result_erase] at hh
  have hReady := installedParts_ready Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W C ω
  obtain ⟨e, hm, hfire⟩ := refusal_cover ω _ (start ω) hReady hh
  exact event_hits_packed Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x W witnessFamily C hwitness ω e hm hfire

end InstalledRun

section WitnessConstructor

variable {Hdr Coins : Type}
variable (Lq : ℕ) (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
variable (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
variable (hV : Rp.inp.V = 131072)
variable (hdr : Hdr) (refused : ClsStmt Hdr)
variable (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
variable (check0 : ClsStmt Hdr → ℕ → Except String Unit)
variable (digest : ClsStmt Hdr → ℕ → Dig)
variable (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
variable (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6)
variable (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
variable (x : shieldS0.Tok → ℕ)

local notation "P" => (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
local notation "W" => (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
  embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x)

include hV in
/-- Produce the local conditions from the existing W16R2 witness and
the honest producer. In particular, the two claims facts are recovered
from individual core executions and the real boundary tables. -/
theorem stageConditions_of_rands
    (hx : (classifyModelP Rp).admissible x)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (ha : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hh : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hb : ∀ (G : QB Lq → Dig) st k cl t e, k < 26 → bndCheck st k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e') :
    StageConditions Lq tag Rp hR bndCheck ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
      blkDig epBase P x W := by
  refine ⟨hinPub, hV, ?_, hB0, hBk, hB26, ha, hh, hb, ?_, ?_⟩
  · exact shdU1_honestRun_proverMatch tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow check0 digest bndCheck blkDig hdig
      epBase incRndOf blkRndOf outcRndOf x hx
  · intro ω t R hrun
    rw [shdU1_honestRunWitness_incTables (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x hx (liftH ω.1) ω.2] at hrun
    rw [shdU1_honestRunWitness_TB0 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x hx ω.2]
    exact (shdU1_inc_arith (Hdr := Hdr) (liftH ω.1) tag Rp hinPub hV embDigest bInRow x hx
      (epBase ω.2) (incRndOf ω.2) t R hrun).2
  · intro ω k hk t R hrun
    rw [shdU1_honestRunWitness_blkTables (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x hx ω.2 k hk] at hrun
    rw [shdU1_honestRunWitness_TB (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
      checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x hx ω.2 (k + 1) (by omega)]
    exact shdU1_blk_outClaims_true_uncond (liftH ω.1) tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
      (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b h => (hweights b h).act0) x hx k hk)
      (shdU1_bndTableAt Rp hR hweights hinPub (incRndOf ω.2) (blkRndOf ω.2) x hx ⟨k, Nat.lt_succ_of_lt hk⟩)
      (shdU1_bndTableAt Rp hR hweights hinPub (incRndOf ω.2) (blkRndOf ω.2) x hx ⟨k + 1, Nat.succ_lt_succ hk⟩)
      (shdU1_bndTableAt_spec Rp hR hweights hinPub (incRndOf ω.2) (blkRndOf ω.2) x hx ⟨k + 1, Nat.succ_lt_succ hk⟩).rows_len
      (blkRndOf ω.2 ⟨k, hk⟩) t R hrun

end WitnessConstructor

theorem witness_hcover_from_trace {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) s k cl t e, k < 26 → bndCheck s k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e') :
    let P := shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf
    let W := shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf
    ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheck)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error () →
      ∃ i, (shdU1_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow blkDig epBase W x i).fires shdP_U G c := by
  intro P W x hx G c hr
  have conditions := stageConditions_of_rands Lq tag Rp hR hweights hinPub houtPub hV131072 hdr refused
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow check0 digest bndCheck blkDig epBase
    incRndOf blkRndOf outcRndOf x hx hdig hB0 hBk hB26 hchkA hchkH hbnd
  exact installed_refuse_packed Lq hL20 key tag Rp hR hw preA preB check0 paths digest bndCheck
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow blkDig epBase P x (W x)
    W conditions rfl (G, c) hr


/-! Closed fixture of the exact 1 / 26 / 1 assembler. It exercises the
installed list shape via the same real framed fold, but does not purport
to supply a closed trained classifier or its opening tables. -/

private def fixtureEnv : Honest.Environment Unit Unit Unit Unit where
  hash _ _ := zeroDig
  stmt _ := ()
  input _ := ()
  coins _ := ()
  binding _ := zeroDig

private def fixturePart (byte : UInt8) : Honest.Part (Θ := IncBudget) fixtureEnv where
  prover := ⟨fun _ _ _ _ _ _ cr t => .ok (fun _ => [byte], cr, t)⟩
  ready _ _ := True
  events := []
  cover := by
    intro ω s _ h
    simp [Honest.Environment.step] at h

private def fixtureStart : Honest.State :=
  (carry0, Tr.newKeyed (fixtureEnv.hash ()) [] none)

private def fixtureParts : List (Honest.Part (Θ := IncBudget) fixtureEnv) :=
  partsOf (fixturePart 7) (fun k => fixturePart (UInt8.ofNat (100 + k.val))) (fixturePart 11)

private def fixtureBytes : List UInt8 :=
  7 :: ((List.finRange 26).map (fun k => UInt8.ofNat (100 + k.val)) ++ [11])

private theorem fixture_parts_eq_map : fixtureParts = fixtureBytes.map fixturePart := by
  simp only [fixtureParts, fixtureBytes, partsOf, List.map_cons, List.map_append, List.map_nil, List.map_map,
    Function.comp_def]

private theorem fixture_ready_bytes (bytes : List UInt8) (s : Honest.State) :
    Ready () ((bytes.map fun b => (fixturePart b).traced).map TracedSegment.erase) s := by
  induction bytes generalizing s with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨True.intro, ?_⟩
    intro t _
    exact ih t

private theorem fixture_outcome_bytes (bytes : List UInt8) (s : Honest.State) :
    (runTrace () (bytes.map fun b => (fixturePart b).traced) s).outcome =
      .ok (bytes.map (fun b => [b]), s) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have hstep : (fixturePart b).traced.step () s = .ok (s, [b]) := rfl
    simp only [List.map_cons, runTrace, hstep, Trace.outcome, ih s, Except.map]

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises ω := Ready ω ((fixtureParts.map Honest.Part.traced).map TracedSegment.erase) fixtureStart
  honestAccepts ω := (runTrace ω (fixtureParts.map Honest.Part.traced) fixtureStart).outcome =
    .ok (fixtureBytes.map (fun b => [b]), fixtureStart) ∧ fixtureBytes.length = 28

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ?_, ?_, ?_⟩
  · simpa only [nonVacuitySpec, fixture_parts_eq_map, List.map_map, Function.comp_def] using fixture_ready_bytes fixtureBytes fixtureStart
  · simpa only [fixture_parts_eq_map, List.map_map, Function.comp_def] using fixture_outcome_bytes fixtureBytes fixtureStart
  · simp [fixtureBytes]


namespace OpeningFixture

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Sound ZK60.HonestClassify ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield ZK60.HonestShieldU1 ZK60.ProtocolClassify
open ZK60.Exec.Link

private abbrev queryLimit := 2 ^ 20

private def pre (_ : Unit) : TProg Unit := .done ()

private theorem sep (c : Unit) : TProg.Sep none (pre c) := by trivial

private theorem wrap (j : ℕ) (hj : j ≤ 1 + 3) (c : Unit) (dg : Dig) :
    TProg.NoWrap (drawProg j (pre c)) ⟨dg, 0, none⟩ :=
  noWrap_start_of_sqLE (sqLE_drawProg j 0 (pre c) (by trivial)) (by omega) dg

/-- The real kind-1 IN-C endpoint-opening coefficient, at an empty reference prefix. -/
noncomputable def site : Site (QB queryLimit) Unit shdP_K :=
  openZeroStartSite queryLimit (by decide) none shdU1_runDomain (by decide) 1 3 pre sep wrap 0

private def zeroDraw : (QB queryLimit → Dig) × Unit := (fun _ => zeroDig, ())

/-- The real coefficient reader rejects zero on any given starting transcript. -/
theorem zeroDigest_refuses (t : Tr) : Block.openingChallenges (fun _ => zeroDig) [1] 6 3 t =
    .error "zero group member coefficient; discard attempt" := by
  have hz (s : Tr) : ((s.challengeFp2 (fun _ => zeroDig)).1).isZero = true := by
    change (challengeFp2Of zeroDig).isZero = true
    decide
  have hg : Block.groupDraws (fun _ => zeroDig) 1 t =
      .error "zero group member coefficient; discard attempt" := by
    simp [Block.groupDraws, hz]
  simp [Block.openingChallenges, List.foldlM_cons, hg, Bind.bind, Except.bind]

private theorem hits : site.fires shdP_U zeroDraw.1 zeroDraw.2 := by
  change (challengeFp2Of zeroDig).toK shdP_U ∈ ({0} : Finset shdP_K)
  rw [show challengeFp2Of zeroDig = Fp2.zero from rfl]
  simp [Fp2.toK, Fp2.zero, Fp.zero, Fp.toGF, ZK60.Hiding.fp2]

/-- This local site can occur and its true uniform mass is below one. This
fixture does not assert that the whole trained run reaches the site. -/
theorem nonempty_subunit : 0 < prHC (fun G c => site.fires shdP_U G c) ∧
    prHC (fun G c => site.fires shdP_U G c) < 1 := by
  let μ := (PMF.uniformOfFintype ((QB queryLimit → Dig) × Unit)).toOuterMeasure
  have hmem : ({zeroDraw} : Set ((QB queryLimit → Dig) × Unit)) ⊆
      {p | site.fires shdP_U p.1 p.2} := Set.singleton_subset_iff.mpr hits
  have hp : 0 < μ {zeroDraw} := by
    dsimp only [μ]
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hk := openZeroStartSite_k_delta queryLimit (by decide) none shdU1_runDomain (by decide)
    1 3 pre sep wrap 0
  change site.k = 1 ∧ site.δ = 0 at hk
  have hb := site.prob_le shdP_U shdP_hbij
  rw [hk.1, hk.2, one_mul, add_zero] at hb
  refine ⟨hp.trans_le (μ.mono hmem), hb.trans_lt ?_⟩
  apply ENNReal.div_lt_of_lt_mul
  rw [one_mul]
  exact_mod_cast (fibC_le.trans_lt (by rw [card_Dig]; norm_num : 2 ^ 130 < Fintype.card Dig))

end OpeningFixture

end ZK60.Lib.SegmentRun.W16R2Honest
