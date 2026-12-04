/-
D102 step 6 (Antigravity lane): W16R2 Shieldstral-1.0-3B T128 (`export_u1`)
privacy adapter over the frozen `Lib/SegmentRun/Trace.lean` seam and
`Lib/SegmentRun/Privacy.lean`.

What this module establishes (only `propext`, `Classical.choice`, `Quot.sound`):
1. **Exact traced-run ↔ `proveSegs` / `runProve` / `shdU1_runFixedProg` correspondence**:
   lifts arbitrary `ProtocolClassify.SegP` lists into `TracedSegment` over `(Carry × Tr)`
   and `List UInt8` frames with exact START/END `posTag` framing, proving
   `runTrace_outcome_eq_proveSegs`, `runTrace_receipt_eq_runProve`,
   `w16_runTrace_receipt_eq_prog`, and `w16_runTrace_receipt_eq_fixedProg`
   (showing the public transcript, carry, emitted frames, and abort behavior
   exposed by `Trace.publicView` are identically those covered by
   `shdU1_runFixedProg` and `shdU1_zkProgWitness`).
2. **28-segment two-level `hHV` routed through `Privacy.twoLevel_pi_law_eq`**:
   constructively combines Level 1 (84 PCS tables via `shdL1_law_eq`) and
   Level 2 (all 28 segments via `honest_seg_cond_law_eq` + `Privacy.twoLevel_pi_law_eq 28`,
   with zero unproved marginal-implies-joint assumption) to derive W16R2's
   `ZeroKnowledge ... shdU1RunErrRes` (`w16_O_zk_ideal_via_privacy`).
3. **Symbolic W16R2 `PrivacyBudget` & installed concrete-hook D63 endpoints**:
   defines `w16PrivacyBudget` (`shdU1RunErrRes`), proves `w16PrivacyBudget_le_d63`,
   and constructively discharges `ZeroKnowledgeL` and `SemanticHidingL` on the
   installed W16R2 concrete-hook protocol (`classifyProtocolUExecP ... 768`) and
   split-eval protocol (`classifyProtocolUExecPSplit ... 768`) with ZERO open
   `W_zk` or `hzk` premises (`shdU1_zkProgWitness`), plus transparent
   `CoinExpanderIndist` transfer via `Privacy.zeroKnowledgeL_coinExpander_transfer`.
4. **Concrete non-vacuity and subunit abort fixtures**:
   exercises actual `Carry × Tr` / `List UInt8` framed `SegP` execution through
   `Trace.publicView` on both accepting (`ω = 0`) and refusing (`ω = 1`, exact
   probability `1/4 ∈ (0, 1)`) draws alongside W16R2's `shdU1_zkProg_counts` and
   subunit `w16PrivacyBudget` bound.

Does not edit frozen `Trace.lean`, root `ZK60Formal.lean`, or any legacy module.
-/
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.HonestShieldU1ZKProgInst

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.W16R2Privacy

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Exec.Block (posTag Segment BlockParams)
open ZK60.Circuit (gP GF)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShield
open ZK60.HonestShieldU1
open ZK60.ZKHonest (PProg)
open ZK60.D76 (zeroKnowledgeL_mono semanticHidingL_of_zeroKnowledgeL)

/-! ## 1. Exact Traced-Run ↔ `proveSegs` / `runProve` / `shdU1_runFixedProg` Bridge -/

section TraceReceiptBridge

/-- Lift a single `ProtocolClassify.SegP` into a `TracedSegment` over `(Carry × Tr)`
and raw frame bytes `List UInt8`, preserving exact START and END `posTag` framing.
(Refusal-cover events are left empty here because this lift is used strictly for
execution/trace-observation agreement; refusal covers belong to the Honest lane.) -/
def segPToTraced {St X Coins : Type}
    (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd : Dig)
    (p : SegP St X Coins) : TracedSegment Unit (Carry × Tr) (List UInt8) Unit where
  step _ st :=
    match p.run H s x c bnd (posTag H st.2) st.1 st.2 with
    | .error _ => .error ()
    | .ok (enc, cr', t') => .ok ((cr', t'), enc (posTag H t'))
  ready _ _ := False
  events := []
  cover _ _ h := False.elim h

/-- **Exact byte, carry, transcript, and abort correspondence** between frozen
`Trace.runTrace` and legacy `ProtocolClassify.proveSegs` (proved by list induction,
never by `rfl` across distinct folds). -/
theorem runTrace_outcome_eq_proveSegs {St X Coins : Type}
    (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd : Dig)
    (ps : List (SegP St X Coins)) (cr : Carry) (t : Tr) :
    (runTrace () (ps.map (segPToTraced H s x c bnd)) (cr, t)).outcome =
      proveSegs H s x c bnd ps cr t := by
  induction ps generalizing cr t with
  | nil => rfl
  | cons p ps ih =>
    cases hp : p.run H s x c bnd (posTag H t) cr t with
    | error e =>
      cases e
      simp only [List.map_cons, runTrace, segPToTraced, hp, Trace.outcome, proveSegs]
      rfl
    | ok r =>
      rcases r with ⟨enc, cr', t'⟩
      simp only [List.map_cons, runTrace, segPToTraced, hp, Trace.outcome, ih cr' t', proveSegs]
      let rest := proveSegs H s x c bnd ps cr' t'
      let prepend := fun q : List (List UInt8) × Carry × Tr => (enc (posTag H t') :: q.1, q.2)
      change rest.map prepend = rest.bind (fun q => .ok (prepend q))
      cases rest <;> rfl

/-- Project a traced run's `publicView : Except Unit (List (List UInt8))` into the
installed `(ClsStmt Hdr × ClsReceipt)` wire output (mapping `.error ()` to D65(2)'s
unique `(refused, [])` output). -/
def receiptFromPublicView {Hdr : Type} (stmt refused : ClsStmt Hdr)
    (pv : Except Unit (List (List UInt8))) : ClsStmt Hdr × ClsReceipt :=
  match pv with
  | .ok bs => (stmt, bs)
  | .error _ => (refused, [])

/-- On any admissible input `x`, `receiptFromPublicView` on the frozen `Trace.publicView`
of `P.parts V.L` matches `ProtocolClassify.runProve` identically (exact emitted frames,
carry/transcript `posTag` framing, and refusal abort). -/
theorem runTrace_receipt_eq_runProve {Hdr X Coins : Type}
    (V : RunV Hdr) (P : RunP Hdr X Coins) (adm : X → Prop)
    (H : HIn → Dig) (root : Dig) (verdict : ℕ) (x : X) (hx : adm x) (c : Coins) :
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start H st0
    receiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (segPToTraced H st0 x c t0.state)) (carry0, t0)).publicView
      = runProve V P adm H root verdict x c := by
  dsimp only
  unfold runProve honestSegs Trace.publicView
  rw [ite_eq_left hx, runTrace_outcome_eq_proveSegs]
  cases h : proveSegs H (honestStmt P.hdr root verdict) x c
      (V.start H (honestStmt P.hdr root verdict)).state (P.parts V.L) carry0
      (V.start H (honestStmt P.hdr root verdict)) with
  | error e => cases e; rfl
  | ok r => rfl

/-- **W16R2 trace-to-`PProg` receipt identity**: on any admissible input `x`,
`receiptFromPublicView` applied to the 28-segment `Trace.publicView` of
`shdU1_honestRunP_zk` (1 IN-C + 26 blocks + 1 OUT-C) equals BOTH
`(classifyProtocolP ...).prove (liftH G) () x.1 c` AND the fixed-schedule ZK
program `(W.prog x c).run G` for any `ShdU1ZKCountWitness` (in particular
`shdU1_zkProgWitness`). -/
theorem w16_runTrace_receipt_eq_prog {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdU1ZKCountWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (G : QB Lq → Dig) (x : {x // (classifyModelP R).admissible x}) (c : Coins) :
    let root := ProtocolClassify.honestRoot Cin Lq h64 hr G x.1 (base c)
    let verdict := (classifySpecP R x.1).getD 0
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start (liftH G) st0
    receiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (segPToTraced (liftH G) st0 x.1 c t0.state)) (carry0, t0)).publicView
      = (W.prog x c).run G := by
  dsimp only
  rw [W.hprog G x c]
  exact runTrace_receipt_eq_runProve V P (classifyModelP R).admissible (liftH G)
    (ProtocolClassify.honestRoot Cin Lq h64 hr G x.1 (base c))
    ((classifySpecP R x.1).getD 0) x.1 x.2 c

/-- **Concrete W16R2 trace-to-`shdU1_runFixedProg` receipt identity**: specializes
`w16_runTrace_receipt_eq_prog` via `shdU1_zkCountWitness_prog_eq` (using `x` itself
to inhabit the admissible branch), proving directly that `Trace.publicView` of the
28-segment `shdU1_honestRunP_zk` run produces the exact same `(ClsStmt × ClsReceipt)`
wire output as `(shdU1_runFixedProg ... x c).run G`. -/
theorem w16_runTrace_receipt_eq_fixedProg {Hdr : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Exec.Block.Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (hdr : Hdr)
    (hfit : 64 + ((hw hdr).shape.length + (hw hdr).params.length + (hw hdr).chunk.length + 84) ≤ Lq)
    (refused : ClsStmt Hdr) (ioIn ioOut : ℕ) (embDigest : Dig) (bInRow : ℕ)
    (wDigest : Dig) (bOutRow : ℕ) (blkDig : Fin 26 → Dig)
    (hdig : ∀ r v (k : Fin 26), digest (honestStmt hdr r v) k.val = blkDig k)
    (G : QB Lq → Dig) (x : {x // (classifyModelP Rp).admissible x}) (c : ShdU1Coins) :
    let V := shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp)
      bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut (checkField shdU1_blkOpenGeom) Rp)
      check0 paths digest bndCheckV
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
      (checkField shdU1_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
    let root := ProtocolClassify.honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20)
      (shdP_hr tag hL20) G x.1 ((shdP_honestIn (Hdr := Hdr) tag shdU1EpBase).base c)
    let verdict := (classifySpecP Rp x.1).getD 0
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start (liftH G) st0
    receiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (segPToTraced (liftH G) st0 x.1 c t0.state)) (carry0, t0)).publicView
      = (shdU1_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c).run G := by
  dsimp only
  have h1 := w16_runTrace_receipt_eq_prog Rp Lq hL20 tag key shdU1_runDomain (hw hdr).shape _ _ _
    (le64_of_le20 hL20) (shdP_hr tag hL20) _
    (shdU1_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig)
    G x c
  have hpeq := shdU1_zkCountWitness_prog_eq Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
    hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
    wDigest bOutRow blkDig hdig ⟨x⟩
  dsimp only at h1
  rw [hpeq] at h1
  exact h1

end TraceReceiptBridge

/-! ## 2. W16R2 28-Segment Two-Level `hHV` Routed Through `Privacy.twoLevel_pi_law_eq` -/

section W16TwoLevelViaPrivacy

private theorem uniform_prod_eq_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B)
      = (PMF.uniformOfFintype A).bind (fun a => (PMF.uniformOfFintype B).map (fun b => (a, b))) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp only [true_and]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; exact ite_eq_right (fun h => hne h.symm)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a' _ hne
    have h0 : (∑ b' : B, if a = a' ∧ b = b' then ((Fintype.card B : ℝ≥0∞)⁻¹) else 0) = 0 :=
      Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun h => hne h.1.symm))
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Abstract `n`-segment two-level conditional composition routed through `Privacy.pi_joint_law_eq`
and `Privacy.twoLevel_pi_law_eq`, parametric in arbitrary `Fintype` instances so large profile
coin types are never unfolded by `whnf`. -/
private theorem twoLevel_pi_of_cond_any {Dt C₁ V₁ : Type} (n : ℕ) {C₂ V₂ : Fin n → Type}
    {i₁ : Fintype C₁} [Nonempty C₁]
    {i₂ : ∀ s, Fintype (C₂ s)} [∀ s, Nonempty (C₂ s)]
    {i₁₂ : Fintype (C₁ × ((s : Fin n) → C₂ s))} [Nonempty (C₁ × ((s : Fin n) → C₂ s))]
    (X₁ : Dt → C₁ → V₁) (X₂ : (s : Fin n) → Dt → C₁ → C₂ s → V₂ s) (e e' : Dt)
    (h₁ : (@PMF.uniformOfFintype C₁ i₁ _).map (X₁ e) = (@PMF.uniformOfFintype C₁ i₁ _).map (X₁ e'))
    (h₂ : ∀ (d₁ d₂ : Dt) (ω₁ ω₁' : C₁) (s : Fin n), X₁ d₁ ω₁ = X₁ d₂ ω₁' →
      (@PMF.uniformOfFintype (C₂ s) (i₂ s) _).map (X₂ s d₁ ω₁)
        = (@PMF.uniformOfFintype (C₂ s) (i₂ s) _).map (X₂ s d₂ ω₁')) :
    (@PMF.uniformOfFintype (C₁ × ((s : Fin n) → C₂ s)) i₁₂ _).map
        (fun p => (X₁ e p.1, fun s => X₂ s e p.1 (p.2 s)))
      = (@PMF.uniformOfFintype (C₁ × ((s : Fin n) → C₂ s)) i₁₂ _).map
          (fun p => (X₁ e' p.1, fun s => X₂ s e' p.1 (p.2 s))) := by
  classical
  let _ : Fintype C₁ := i₁
  let _ : ∀ s, Fintype (C₂ s) := i₂
  let _ : Fintype ((s : Fin n) → C₂ s) := Pi.instFintype
  cases Subsingleton.elim i₁₂ (@instFintypeProd C₁ ((s : Fin n) → C₂ s) i₁ Pi.instFintype)
  obtain ⟨ω₀⟩ := ‹Nonempty C₁›
  let S₂ : (s : Fin n) → V₁ → C₂ s → V₂ s := fun s y =>
    if h : ∃ p : Dt × C₁, X₁ p.1 p.2 = y then X₂ s h.choose.1 h.choose.2 else X₂ s e ω₀
  have hS : ∀ (d : Dt) (ω₁ : C₁) (s : Fin n),
      (PMF.uniformOfFintype (C₂ s)).map (X₂ s d ω₁)
        = (PMF.uniformOfFintype (C₂ s)).map (S₂ s (X₁ d ω₁)) := by
    intro d ω₁ s
    have hex : ∃ p : Dt × C₁, X₁ p.1 p.2 = X₁ d ω₁ := ⟨(d, ω₁), rfl⟩
    have hval : S₂ s (X₁ d ω₁) = X₂ s hex.choose.1 hex.choose.2 := by
      dsimp only [S₂]; rw [dite_eq_left hex]
    rw [hval]
    exact h₂ d hex.choose.1 ω₁ hex.choose.2 s hex.choose_spec.symm
  have hrew : ∀ d : Dt,
      (PMF.uniformOfFintype (C₁ × ((s : Fin n) → C₂ s))).map
          (fun p => (X₁ d p.1, fun s => X₂ s d p.1 (p.2 s)))
        = (PMF.uniformOfFintype (C₁ × ((s : Fin n) → C₂ s))).map
            (fun p => (X₁ d p.1, fun s => S₂ s (X₁ d p.1) (p.2 s))) := by
    intro d
    rw [uniform_prod_eq_bind, PMF.map_bind, PMF.map_bind]
    congr 1; funext ω₁
    rw [PMF.map_comp, PMF.map_comp]
    have hsub1 : (PMF.uniformOfFintype ((s : Fin n) → C₂ s)).map
          ((fun p : C₁ × ((s : Fin n) → C₂ s) => (X₁ d p.1, fun s => X₂ s d p.1 (p.2 s)))
            ∘ fun ω₂ => (ω₁, ω₂))
        = ((PMF.uniformOfFintype ((s : Fin n) → C₂ s)).map (fun ω₂ s => X₂ s d ω₁ (ω₂ s))).map
            (fun v₂ => (X₁ d ω₁, v₂)) := by rw [PMF.map_comp]; rfl
    have hsub2 : (PMF.uniformOfFintype ((s : Fin n) → C₂ s)).map
          ((fun p : C₁ × ((s : Fin n) → C₂ s) => (X₁ d p.1, fun s => S₂ s (X₁ d p.1) (p.2 s)))
            ∘ fun ω₂ => (ω₁, ω₂))
        = ((PMF.uniformOfFintype ((s : Fin n) → C₂ s)).map (fun ω₂ s => S₂ s (X₁ d ω₁) (ω₂ s))).map
            (fun v₂ => (X₁ d ω₁, v₂)) := by rw [PMF.map_comp]; rfl
    rw [hsub1, hsub2, Privacy.pi_joint_law_eq n (fun s => X₂ s d ω₁) (fun s => S₂ s (X₁ d ω₁)) (hS d ω₁)]
  rw [hrew e, hrew e']
  exact Privacy.twoLevel_pi_law_eq n (X₁ e) (X₁ e') S₂ S₂ Prod.mk h₁ (fun _ _ => rfl)

/-- **28-segment two-level view equality via `Privacy.twoLevel_pi_law_eq`**:
factors W16R2's joint 28-segment view `(D1.view, fun s => (D2 s).view)` through
our generic `Privacy.twoLevel_pi_law_eq 28` (Level 1 = 84 PCS openings via
`shdL1_law_eq`; Level 2 = 28 conditionally independent segments via
`honest_seg_cond_law_eq`, with zero unproved marginal-implies-joint assumption). -/
theorem w16_twoLevel_view_law_eq_via_privacy {Dt : Type}
    {ks : ShdL1OpenK} {qs : Fin 28 → ℕ} (hc : ShdHostCoeffs shdP_K)
    (D1 : ShdL1Data GF shdP_K Dt shdU1_L1Spec ks)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K Dt (ShdL1Coins GF shdU1_L1Spec)
      (ShdL1View GF shdP_K shdU1_L1Spec ks) D1.view
      (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s))
    (e e' : Dt) :
    (PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec)).map
        (fun p => (D1.view e p.1, fun s => (D2 s).view e p.1 (p.2 s)))
      = (PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec)).map
          (fun p => (D1.view e' p.1, fun s => (D2 s).view e' p.1 (p.2 s))) :=
  twoLevel_pi_of_cond_any 28 D1.view (fun s => (D2 s).view) e e'
    (shdL1_law_eq shdP_finrank D1 e e')
    (fun d₁ d₂ ω₁ ω₁' s hX =>
      honest_seg_cond_law_eq (shdP_L2Spec s) (shdSegKind s) (shdSegHosts hc s)
        (D2 s).hd (D2 s).hdc shdP_two_ne_zero (D2 s).c (D2 s).hc (D2 s).ρ (shdSeg_hhosted hc s)
        shdP_U (D2 s).θ shdP_U_not_mem_range (7 : GF) shdP_hU (D2 s).P (D2 s).hm (D2 s).hmF
        (D2 s).hy (D2 s).hsum (D2 s).hW (D2 s).hpad (D2 s).w (D2 s).hlay
        ((D2 s).f d₁ ω₁) ((D2 s).f d₂ ω₁')
        ((D2 s).hf d₁ ω₁) ((D2 s).hf d₂ ω₁')
        ((D2 s).hstd d₁ ω₁) ((D2 s).hstd d₂ ω₁')
        ((D2 s).hsumH d₁ ω₁) ((D2 s).hsumH d₂ ω₁')
        (fun t => by rw [(D2 s).hterm d₁ ω₁ t, (D2 s).hterm d₂ ω₁' t, hX]))

/-- **W16R2 whole-run honest-verifier view equality (`hHV`) via `Privacy.twoLevel_pi_law_eq`**:
connects `ShdU1ZKProgWitness` directly through `w16_twoLevel_view_law_eq_via_privacy`
without re-running the old monolithic `shdU1_full_twoLevel_hHV`. -/
theorem w16_hHV_via_privacy {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ∀ x x' : {x // (classifyModelP R).admissible x},
      (classifySpecP R x.1).getD 0 = (classifySpecP R x'.1).getD 0 →
      ∀ v : Fin shdU1_zkResPts → Dig, ¬ W.visSpec.G v →
        (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x c) v)
          = (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x' c) v) := by
  intro x x' hverd v hg
  let verdict := (classifySpecP R x.1).getD 0
  let y : AdmAt R verdict := ⟨x, rfl⟩
  let y' : AdmAt R verdict := ⟨x', hverd.symm⟩
  have h1 : (fun c : Coins => PProg.outOf (W.prog x c) v)
      = (W.Rc verdict v hg ∘ fun p : ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec =>
          ((W.D1 verdict v hg).view y p.1, fun s => (W.D2 verdict v hg s).view y p.1 (p.2 s))) ∘ W.π := by
    funext c; exact W.hout verdict y c v hg
  have h2 : (fun c : Coins => PProg.outOf (W.prog x' c) v)
      = (W.Rc verdict v hg ∘ fun p : ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec =>
          ((W.D1 verdict v hg).view y' p.1, fun s => (W.D2 verdict v hg s).view y' p.1 (p.2 s))) ∘ W.π := by
    funext c; exact W.hout verdict y' c v hg
  rw [h1, h2]
  simp only [← PMF.map_comp]
  rw [W.hπ]
  exact congrArg (PMF.map (W.Rc verdict v hg))
    (w16_twoLevel_view_law_eq_via_privacy (W.hc verdict v hg) (W.D1 verdict v hg) (W.D2 verdict v hg) y y')

/-- **W16R2 ideal-coin `ZeroKnowledge` at `shdU1RunErrRes`** routed through
`w16_hHV_via_privacy` (and `Privacy.twoLevel_pi_law_eq`). -/
theorem w16_O_zk_ideal_via_privacy {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr base) shdU1RunErrRes :=
  shdU1_O_zk_ideal_of_hHV R Lq hL20 tag key domain shape V P Cin h64 hr base
    W.toShdU1ZKCountWitness
    (w16_hHV_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W)

end W16TwoLevelViaPrivacy

/-! ## 3. Symbolic W16R2 `PrivacyBudget` & Installed Concrete-Hook D63 Endpoints -/

section W16InstalledEndpoints

set_option maxHeartbeats 800000

/-- **Symbolic W16R2 privacy budget** preserving the tighter 112-tree / 28-segment
conservative reserve error `shdU1RunErrRes q R` as explicit `Budget ZKParam` data. -/
noncomputable def w16PrivacyBudget : PrivacyBudget :=
  [⟨"W16R2 112-tree / 28-segment conservative reserve (T = 2^20)", fun p => shdU1RunErrRes p.q p.R⟩]

@[simp] theorem w16PrivacyBudget_total (q R : ℕ) :
    Budget.total w16PrivacyBudget ⟨q, R⟩ = shdU1RunErrRes q R := by
  simp [w16PrivacyBudget, Budget.total_cons, Budget.total_nil]

/-- The symbolic W16R2 privacy budget lies strictly inside the approved D63 target
`q·2^-128 + R·2^-120` across the entire D76 range `q, R ≤ 2^64`. -/
theorem w16PrivacyBudget_le_d63 (q R : ℕ) (hq : q ≤ 2 ^ 64) (hR : R ≤ 2 ^ 64) :
    Budget.total w16PrivacyBudget ⟨q, R⟩ ≤ Budget.total d63Budget ⟨q, R⟩ := by
  rw [w16PrivacyBudget_total, d63Budget_total_eq]
  exact shdU1RunErrRes_hzk q R hq hR

/-- At `(q = 1, R = 1)`, the W16R2 privacy budget is strictly below `1`. -/
theorem w16PrivacyBudget_unit_lt_one :
    Budget.total w16PrivacyBudget ⟨1, 1⟩ < 1 :=
  lt_of_le_of_lt (w16PrivacyBudget_le_d63 1 1 (by decide) (by decide)) d63Budget_unit_nontrivial.2

/-- Generic W16R2 `classifyProtocolUP` tight-budget endpoint from any `ShdU1ZKProgWitness`
(parametric in `V` and `P` so `whnf` never unfolds `shdU1_runV` or `shdU1_honestRunP_zk`). -/
theorem w16_zkL_and_sem_UP_tight {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledgeL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q R' => Budget.total w16PrivacyBudget ⟨q, R'⟩)
      ∧ SemanticHidingL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q => Budget.total w16PrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget _ (classifyLeakP R) classifyUP_leaksAtMost
    w16PrivacyBudget
    (ProtocolClassify.RunShapeP.zkUP_of_zkP R Lq V P Cin h64 hr base e
      (w16_O_zk_ideal_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W))
    (fun q R' _ _ => by rw [w16PrivacyBudget_total])

/-- Generic W16R2 `classifyProtocolUP` D63-target endpoint from any `ShdU1ZKProgWitness`. -/
theorem w16_zkL_and_sem_UP_d63 {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledgeL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) εzkTarget
      ∧ SemanticHidingL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 _ (classifyLeakP R) classifyUP_leaksAtMost
    (ProtocolClassify.RunShapeP.zkUP_of_zkP R Lq V P Cin h64 hr base e
      (w16_O_zk_ideal_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W))
    (fun q R' hq hR' => by rw [← w16PrivacyBudget_total]; exact w16PrivacyBudget_le_d63 q R' hq hR')

/-- Generic W16R2 `classifyProtocolUP` transparent seeded-coin transfer from any
`ShdU1ZKProgWitness` via `Privacy.zeroKnowledgeL_coinExpander_transfer`. -/
theorem w16_zkL_and_sem_UP_coinExpander {S : ZK60.Block.BlockShape} {Hdr Salt Coins Seed : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdU1ZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (expand : Seed → Coins) (Brng : PrivacyBudget)
    (hRng : CoinExpanderIndist (classifyProtocolUP R Lq V P Cin h64 hr base e) expand
      (fun q R' => Budget.total Brng ⟨q, R'⟩))
    (hBrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      Budget.total Brng ⟨q, R'⟩ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ZeroKnowledgeL (classifyModelP R)
        (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
        (classifyLeakP R) εzkTarget
      ∧ SemanticHidingL (classifyModelP R)
        (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
        (classifyLeakP R) (fun q => εzkTarget q 1) := by
  have htight := w16_zkL_and_sem_UP_tight R Lq hL20 tag key domain shape V P Cin h64 hr base e W
  have htrans := Privacy.zeroKnowledgeL_coinExpander_transfer
    (M := classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
    (classifyLeakP R) expand w16PrivacyBudget Brng hRng htight.1
  have hL : ZeroKnowledgeL (classifyModelP R)
      (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
      (classifyLeakP R) εzkTarget :=
    zeroKnowledgeL_mono
      (M := classifyModelP R)
      (P := protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
      (classifyLeakP R) htrans.1 (fun q R' hq hR' => by
        rw [Budget.total_append, w16PrivacyBudget_total]
        exact shdU1RunErrRes_add_rng_le_target hBrng q R' hq hR')
  exact ⟨hL, semanticHidingL_of_zeroKnowledgeL
    (M := classifyModelP R)
    (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
    (classifyLeakP R) hL⟩

/-- **Installed concrete-hook W16R2 `ZeroKnowledgeL` and `SemanticHidingL` at the
exact tighter symbolic `w16PrivacyBudget`** — constructively discharges ALL
premises via `shdU1_zkProgWitness` + `w16_O_zk_ideal_via_privacy` +
`Privacy.zeroKnowledgeL_and_sem_of_budget` (ZERO open `W_zk`, `hzk`, or hook premises!). -/
theorem w16_installed_zkL_and_sem_tight
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ZeroKnowledgeL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) (fun q R => Budget.total w16PrivacyBudget ⟨q, R⟩)
      ∧ SemanticHidingL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) (fun q => Budget.total w16PrivacyBudget ⟨q, 1⟩) :=
  w16_zkL_and_sem_UP_tight Rp Lq hL20 tag key shdU1_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdU1_runV tag key shdU1_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768
    (shdU1_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))

/-- **Installed concrete-hook W16R2 `ZeroKnowledgeL` and `SemanticHidingL` at the
approved D63 target `εzkTarget q R = q·2^-128 + R·2^-120`** (ZERO open `W_zk`,
`hzk`, or hook premises; exact installed `classifyProtocolUExecP ... 768` protocol). -/
theorem w16_installed_zkL_and_sem_d63
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ZeroKnowledgeL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) εzkTarget
      ∧ SemanticHidingL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  w16_zkL_and_sem_UP_d63 Rp Lq hL20 tag key shdU1_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdU1_runV tag key shdU1_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768
    (shdU1_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))

/-- **Installed concrete-hook W16R2 `ZeroKnowledgeL` and `SemanticHidingL` on the
default split-eval verifier (`classifyProtocolUExecPSplit ... 768`)**. -/
theorem w16_installed_zkL_and_sem_d63_split
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ZeroKnowledgeL (classifyModelP Rp)
        (classifyProtocolUExecPSplit Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) εzkTarget
      ∧ SemanticHidingL (classifyModelP Rp)
        (classifyProtocolUExecPSplit Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdU1_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
            (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
          (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
          (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
        (classifyLeakP Rp) (fun q => εzkTarget q 1) := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
    (clsStart shdU1_runDomain key shdHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (d12aBlockProfSplit (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
    (d12aBlockProfSplit_segAgree (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))]
  exact w16_installed_zkL_and_sem_d63 tag Lq hL20 key hsep policy reg regBlkDig w hwFit
    wholeRunBits Rp hReg refused hweights hinPub houtPub

/-- **Transparent seeded-coin / OS-RNG transfer on the installed W16R2 protocol**
via `Privacy.zeroKnowledgeL_coinExpander_transfer`: `CoinExpanderIndist` is an
explicit query/request-bounded `Prop` premise (no OS-RNG attestation or separate
polynomial-time bound is claimed by the definition). -/
theorem w16_installed_zkL_and_sem_coinExpander {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (expand : Seed → ShdU1Coins) (Brng : PrivacyBudget)
    (hRng : CoinExpanderIndist
      (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdU1_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
      expand (fun q R => Budget.total Brng ⟨q, R⟩))
    (hBrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      Budget.total Brng ⟨q, R'⟩ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ZeroKnowledgeL (classifyModelP Rp)
        (protocolMapCoins
          (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
            (clsStart shdU1_runDomain key shdHdrW)
            (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
            (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
            (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
              (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
              (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
              (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
            (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
            (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
            (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
              (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
              (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
              (shdCheck0 regBlkDig) shdDigest
              shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
            (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
            (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
          expand)
        (classifyLeakP Rp) εzkTarget
      ∧ SemanticHidingL (classifyModelP Rp)
        (protocolMapCoins
          (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
            (clsStart shdU1_runDomain key shdHdrW)
            (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
            (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
            (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
              (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
              (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
              (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
            (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
            (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
            (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
              (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
              (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
              (shdCheck0 regBlkDig) shdDigest
              shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
            (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
            (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768)
          expand)
        (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  w16_zkL_and_sem_UP_coinExpander Rp Lq hL20 tag key shdU1_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdU1_runV tag key shdU1_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdU1EpBase).base 768
    (shdU1_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))
    expand Brng hRng hBrng

end W16InstalledEndpoints

/-! ## 4. Concrete Non-Vacuity & Subunit Framed-Abort Fixtures -/

section Fixtures

private def w16FixSeg0 : SegP (ClsStmt Unit) Unit (Fin 4) :=
  ⟨fun _ _ _ _ _ _ cr t => .ok (fun _ => [7], cr, t)⟩

private def w16FixSeg1 : SegP (ClsStmt Unit) Unit (Fin 4) :=
  ⟨fun _ _ _ c _ _ cr t => if c = 1 then .error () else .ok (fun _ => [11], cr, t)⟩

private def w16FixStmt : ClsStmt Unit := honestStmt () zeroDig 0
private def w16FixRefused : ClsStmt Unit := honestStmt () zeroDig 1
private def w16FixTr0 : Tr := Tr.new (fun _ => zeroDig) []

/-- Concrete 2-segment `SegP` framed-abort fixture on `(Carry × Tr)` and `List UInt8`:
- At accepting draw `c = 0`: `runTrace` and `proveSegs` emit the exact two frames `[[7], [11]]`
  and `receiptFromPublicView` returns `(w16FixStmt, [[7], [11]])`.
- At refusing draw `c = 1`: `runTrace` retains internal prefix frame `[7]`, suppresses it from
  `publicView`, and maps to D65(2)'s `(w16FixRefused, [])`.
- Under uniform `Fin 4`, the refusing receipt event has exact probability `1/4 ∈ (0, 1)`. -/
theorem w16Trace_abort_fixture :
    let trOf := fun c : Fin 4 =>
      runTrace () ([w16FixSeg0, w16FixSeg1].map
        (segPToTraced (fun _ => zeroDig) w16FixStmt () c w16FixTr0.state)) (carry0, w16FixTr0)
    (trOf 0).outcome = proveSegs (fun _ => zeroDig) w16FixStmt () 0 w16FixTr0.state
        [w16FixSeg0, w16FixSeg1] carry0 w16FixTr0
    ∧ receiptFromPublicView w16FixStmt w16FixRefused (trOf 0).publicView = (w16FixStmt, [[7], [11]])
    ∧ (trOf 1).frames = [[7]]
    ∧ receiptFromPublicView w16FixStmt w16FixRefused (trOf 1).publicView = (w16FixRefused, [])
    ∧ (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
        {c : Fin 4 | receiptFromPublicView w16FixStmt w16FixRefused (trOf c).publicView = (w16FixRefused, [])}
        = (4 : ℝ≥0∞)⁻¹
    ∧ (0 : ℝ≥0∞) < (4 : ℝ≥0∞)⁻¹ ∧ (4 : ℝ≥0∞)⁻¹ < 1 := by
  dsimp only
  have hout0 := runTrace_outcome_eq_proveSegs (fun _ => zeroDig) w16FixStmt () (0 : Fin 4)
    w16FixTr0.state [w16FixSeg0, w16FixSeg1] carry0 w16FixTr0
  have hacc0 : receiptFromPublicView w16FixStmt w16FixRefused
      (runTrace () ([w16FixSeg0, w16FixSeg1].map
        (segPToTraced (fun _ => zeroDig) w16FixStmt () (0 : Fin 4) w16FixTr0.state)) (carry0, w16FixTr0)).publicView
      = (w16FixStmt, [[7], [11]]) := by
    simp [runTrace, segPToTraced, w16FixSeg0, w16FixSeg1, Trace.publicView, Trace.outcome,
      receiptFromPublicView, Except.map]
  have hfr1 : (runTrace () ([w16FixSeg0, w16FixSeg1].map
      (segPToTraced (fun _ => zeroDig) w16FixStmt () (1 : Fin 4) w16FixTr0.state)) (carry0, w16FixTr0)).frames
      = [[7]] := by
    simp [runTrace, segPToTraced, w16FixSeg0, w16FixSeg1, Trace.frames]
  have href1 : receiptFromPublicView w16FixStmt w16FixRefused
      (runTrace () ([w16FixSeg0, w16FixSeg1].map
        (segPToTraced (fun _ => zeroDig) w16FixStmt () (1 : Fin 4) w16FixTr0.state)) (carry0, w16FixTr0)).publicView
      = (w16FixRefused, []) := by
    simp [runTrace, segPToTraced, w16FixSeg0, w16FixSeg1, Trace.publicView, Trace.outcome,
      receiptFromPublicView, Except.map]
  have hset : {c : Fin 4 | receiptFromPublicView w16FixStmt w16FixRefused
      (runTrace () ([w16FixSeg0, w16FixSeg1].map
        (segPToTraced (fun _ => zeroDig) w16FixStmt () c w16FixTr0.state)) (carry0, w16FixTr0)).publicView
      = (w16FixRefused, [])} = {1} := by
    ext c
    fin_cases c <;>
      simp [runTrace, segPToTraced, w16FixSeg0, w16FixSeg1, Trace.publicView, Trace.outcome,
        receiptFromPublicView, Except.map, w16FixStmt, w16FixRefused, honestStmt]
  have hprob : (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
      {c : Fin 4 | receiptFromPublicView w16FixStmt w16FixRefused
        (runTrace () ([w16FixSeg0, w16FixSeg1].map
          (segPToTraced (fun _ => zeroDig) w16FixStmt () c w16FixTr0.state)) (carry0, w16FixTr0)).publicView
        = (w16FixRefused, [])} = (4 : ℝ≥0∞)⁻¹ := by
    rw [hset, PMF.toOuterMeasure_apply_singleton]
    norm_num [PMF.uniformOfFintype_apply]
  exact ⟨hout0, hacc0, hfr1, href1, hprob,
    ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top, ENNReal.inv_lt_one.mpr (by norm_num)⟩

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/W16R2Privacy.lean`**:
witnesses W16R2's concrete 112-tree / 28-segment count invariant (`shdU1_zkProg_counts`),
subunit symbolic privacy budget (`w16PrivacyBudget ≤ d63Budget < 1` at `⟨1, 1⟩`),
and accepting `(Carry × Tr)` / `List UInt8` traced-segment framing agreement with `proveSegs`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises c :=
    c ≠ 1
    ∧ shdU1_zkTrees_total = 112
    ∧ shdU1_zkPts = 5724053
    ∧ shdU1_zkQueries = 8494999
  honestAccepts c :=
    let tr := runTrace () ([w16FixSeg0, w16FixSeg1].map
      (segPToTraced (fun _ => zeroDig) w16FixStmt () c w16FixTr0.state)) (carry0, w16FixTr0)
    tr.outcome = proveSegs (fun _ => zeroDig) w16FixStmt () c w16FixTr0.state
      [w16FixSeg0, w16FixSeg1] carry0 w16FixTr0
    ∧ receiptFromPublicView w16FixStmt w16FixRefused tr.publicView = (w16FixStmt, [[7], [11]])
    ∧ Budget.total w16PrivacyBudget ⟨1, 1⟩ ≤ Budget.total d63Budget ⟨1, 1⟩
    ∧ Budget.total w16PrivacyBudget ⟨1, 1⟩ < 1

/-- Concrete fixture `c = 0`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 4),
   ⟨by decide, shdU1_zkProg_counts.1, shdU1_zkProg_counts.2.2.2.2.2.2.1,
    shdU1_zkProg_counts.2.2.2.2.2.2.2.2.1⟩,
   ⟨w16Trace_abort_fixture.1, w16Trace_abort_fixture.2.1,
    w16PrivacyBudget_le_d63 1 1 (by decide) (by decide),
    w16PrivacyBudget_unit_lt_one⟩⟩

end Fixtures

end ZK60.Lib.SegmentRun.W16R2Privacy
