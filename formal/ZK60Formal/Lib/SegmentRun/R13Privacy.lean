/-
D102 step 6 (Antigravity lane): Shieldstral-1.0-3B T128 R13 privacy adapter over
the frozen `Lib/SegmentRun/Trace.lean` seam and `Lib/SegmentRun/Privacy.lean`
(independent of `W16R2Privacy.lean`, zero copied hybrid induction).

What this module establishes (only `propext`, `Classical.choice`, `Quot.sound`):
1. **Exact traced-run ↔ `proveSegs` / `runProve` / `shdP_runFixedProg` correspondence**:
   lifts arbitrary `ProtocolClassify.SegP` lists into `TracedSegment` over `(Carry × Tr)`
   and `List UInt8` frames with exact START/END `posTag` framing, proving
   `r13_runTrace_outcome_eq_proveSegs`, `r13_runTrace_receipt_eq_runProve`,
   `r13_runTrace_receipt_eq_prog`, and `r13_runTrace_receipt_eq_fixedProg`
   (showing the public transcript, carry, emitted frames, and abort behavior
   exposed by `Trace.publicView` are identically those covered by
   `shdP_runFixedProg` and `shdP_zkProgWitness`).
2. **28-segment two-level `hHV` routed through `Privacy.twoLevel_pi_law_eq`**:
   constructively combines Level 1 (84 PCS tables at `shdP_L1Spec` via `shdL1_law_eq`)
   and Level 2 (all 28 segments via `honest_seg_cond_law_eq` + `Privacy.twoLevel_pi_law_eq 28`,
   with zero unproved marginal-implies-joint assumption) to derive R13's
   `ZeroKnowledge ... shdRunErrRes` (`r13_O_zk_ideal_via_privacy`).
3. **Symbolic R13 `PrivacyBudget` & installed concrete-hook D63 endpoints**:
   defines `r13PrivacyBudget` (`shdRunErrRes`), proves `r13PrivacyBudget_le_d63`,
   and constructively discharges `ZeroKnowledgeL` and `SemanticHidingL` on the
   exact installed R13 ProgInst concrete-hook protocol (`classifyProtocolUExecP ... 768`
   over `ShdHdr`, `shdPreA`, `shdP_bndCheckPure`, matching
   `HonestShieldZKProgInst.shdP_honest_productionReadyL_complete`, distinct from
   `HonestShieldBndOracle`'s `ShdCompHdr` / `shdBndCheckOracle` 96-bit-floor `full`
   endpoint family) with ZERO open `W_zk` or `hzk` premises (`shdP_zkProgWitness`),
   plus transparent `CoinExpanderIndist` transfer via
   `Privacy.zeroKnowledgeL_coinExpander_transfer`.
4. **Concrete non-vacuity and subunit framed-abort fixtures**:
   exercises actual `Carry × Tr` / `List UInt8` framed `SegP` execution through
   `Trace.publicView` on both accepting (`c = 0`) and refusing (`c = 1`, exact
   probability `1/4 ∈ (0, 1)`) draws alongside R13's `shdP_zkProg_counts` and
   subunit `r13PrivacyBudget` bound.

Does not edit frozen `Trace.lean`, `Privacy.lean`, root `ZK60Formal.lean`, or any legacy module.
-/
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.HonestShieldZKProgInst

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.R13Privacy

open scoped ENNReal BigOperators
open Finset
open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.Exec.Block (posTag BlockParams)
open ZK60.Circuit (gP GF)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0 ShieldRun)
open ZK60.HonestShield
open ZK60.ZKHonest (PProg)
open ZK60.D76 (zeroKnowledgeL_mono semanticHidingL_of_zeroKnowledgeL)

/-! ## 1. Exact Traced-Run ↔ `proveSegs` / `runProve` / `shdP_runFixedProg` Bridge -/

section TraceReceiptBridge

/-- Lift a single `ProtocolClassify.SegP` into a `TracedSegment` over `(Carry × Tr)`
and raw frame bytes `List UInt8`, preserving exact START and END `posTag` framing. -/
def r13SegPToTraced {St X Coins : Type}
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
theorem r13_runTrace_outcome_eq_proveSegs {St X Coins : Type}
    (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd : Dig)
    (ps : List (SegP St X Coins)) (cr : Carry) (t : Tr) :
    (runTrace () (ps.map (r13SegPToTraced H s x c bnd)) (cr, t)).outcome =
      proveSegs H s x c bnd ps cr t := by
  induction ps generalizing cr t with
  | nil => rfl
  | cons p ps ih =>
    cases hp : p.run H s x c bnd (posTag H t) cr t with
    | error e =>
      cases e
      simp only [List.map_cons, runTrace, r13SegPToTraced, hp, Trace.outcome, proveSegs]
      rfl
    | ok r =>
      rcases r with ⟨enc, cr', t'⟩
      simp only [List.map_cons, runTrace, r13SegPToTraced, hp, Trace.outcome, ih cr' t', proveSegs]
      let rest := proveSegs H s x c bnd ps cr' t'
      let prepend := fun q : List (List UInt8) × Carry × Tr => (enc (posTag H t') :: q.1, q.2)
      change rest.map prepend = rest.bind (fun q => .ok (prepend q))
      cases rest <;> rfl

/-- Project a traced run's `publicView : Except Unit (List (List UInt8))` into the
installed `(ClsStmt Hdr × ClsReceipt)` wire output (mapping `.error ()` to D65(2)'s
unique `(refused, [])` output). -/
def r13ReceiptFromPublicView {Hdr : Type} (stmt refused : ClsStmt Hdr)
    (pv : Except Unit (List (List UInt8))) : ClsStmt Hdr × ClsReceipt :=
  match pv with
  | .ok bs => (stmt, bs)
  | .error _ => (refused, [])

/-- On any admissible input `x`, `r13ReceiptFromPublicView` on the frozen
`Trace.publicView` of `P.parts V.L` matches `ProtocolClassify.runProve` identically. -/
theorem r13_runTrace_receipt_eq_runProve {Hdr X Coins : Type}
    (V : RunV Hdr) (P : RunP Hdr X Coins) (adm : X → Prop)
    (H : HIn → Dig) (root : Dig) (verdict : ℕ) (x : X) (hx : adm x) (c : Coins) :
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start H st0
    r13ReceiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (r13SegPToTraced H st0 x c t0.state)) (carry0, t0)).publicView
      = runProve V P adm H root verdict x c := by
  dsimp only
  unfold runProve honestSegs Trace.publicView
  rw [ite_eq_left hx, r13_runTrace_outcome_eq_proveSegs]
  cases h : proveSegs H (honestStmt P.hdr root verdict) x c
      (V.start H (honestStmt P.hdr root verdict)).state (P.parts V.L) carry0
      (V.start H (honestStmt P.hdr root verdict)) with
  | error e => cases e; rfl
  | ok r => rfl

/-- **R13 trace-to-`PProg` receipt identity**: on any admissible input `x`,
`r13ReceiptFromPublicView` applied to the 28-segment `Trace.publicView` equals
`(W.prog x c).run G` for any `ShdZKCountWitness`. -/
theorem r13_runTrace_receipt_eq_prog {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdZKCountWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
    (G : QB Lq → Dig) (x : {x // (classifyModelP R).admissible x}) (c : Coins) :
    let root := ProtocolClassify.honestRoot Cin Lq h64 hr G x.1 (base c)
    let verdict := (classifySpecP R x.1).getD 0
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start (liftH G) st0
    r13ReceiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (r13SegPToTraced (liftH G) st0 x.1 c t0.state)) (carry0, t0)).publicView
      = (W.prog x c).run G := by
  dsimp only
  rw [W.hprog G x c]
  exact r13_runTrace_receipt_eq_runProve V P (classifyModelP R).admissible (liftH G)
    (ProtocolClassify.honestRoot Cin Lq h64 hr G x.1 (base c))
    ((classifySpecP R x.1).getD 0) x.1 x.2 c

/-- **Concrete R13 trace-to-`shdP_runFixedProg` receipt identity**: specializes
`r13_runTrace_receipt_eq_prog` to `shdP_zkCountWitness` (using `x` itself to
inhabit the admissible branch), proving directly that `Trace.publicView` of the
28-segment `shdP_honestRunP_zk` run produces the exact same `(ClsStmt × ClsReceipt)`
wire output as `(shdP_runFixedProg ... x c).run G`. -/
theorem r13_runTrace_receipt_eq_fixedProg {Hdr : Type}
    (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (hsep : KeySep tag key)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldRun Rp)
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
    (G : QB Lq → Dig) (x : {x // (classifyModelP Rp).admissible x}) (c : ShdCoins) :
    let V := shdP_runV tag key shdP_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp)
      bInRow wDigest bOutRow (shdP_Pk0 tag ioIn ioOut (checkField shdP_blkOpenGeom) Rp)
      check0 paths digest bndCheckV
    let P := shdP_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
      (checkField shdP_blkOpenGeom) embDigest bInRow wDigest bOutRow check0 digest
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
    let root := ProtocolClassify.honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20)
      (shdP_hr tag hL20) G x.1 ((shdP_honestIn (Hdr := Hdr) tag shdEpBase).base c)
    let verdict := (classifySpecP Rp x.1).getD 0
    let st0 := honestStmt P.hdr root verdict
    let t0 := V.start (liftH G) st0
    r13ReceiptFromPublicView st0 P.refused
      (runTrace () ((P.parts V.L).map (r13SegPToTraced (liftH G) st0 x.1 c t0.state)) (carry0, t0)).publicView
      = (shdP_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig x c).run G := by
  dsimp only
  have h1 := r13_runTrace_receipt_eq_prog Rp Lq hL20 tag key shdP_runDomain (hw hdr).shape _ _ _
    (le64_of_le20 hL20) (shdP_hr tag hL20) _
    (shdP_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig)
    G x c
  have hne : Nonempty {x // (classifyModelP Rp).admissible x} := ⟨x⟩
  have hpeq : (shdP_zkCountWitness Lq hL20 tag key hsep Rp hR hV131072 hweights hinPub houtPub
      hw preA preB check0 paths digest bndCheckV hdr hfit refused ioIn ioOut embDigest bInRow
      wDigest bOutRow blkDig hdig).prog
      = shdP_runFixedProg Lq hL20 tag key Rp hR hweights hinPub houtPub hw hdr hfit refused
          ioIn ioOut embDigest bInRow wDigest bOutRow blkDig := by
    unfold shdP_zkCountWitness
    rw [dite_eq_left hne]; rfl
  dsimp only at h1
  rw [hpeq] at h1
  exact h1

end TraceReceiptBridge

/-! ## 2. R13 28-Segment Two-Level `hHV` Routed Through `Privacy.twoLevel_pi_law_eq` -/

section R13TwoLevelViaPrivacy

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

/-- **R13 28-segment two-level view equality via `Privacy.twoLevel_pi_law_eq`**:
factors R13's joint 28-segment view `(D1.view, fun s => (D2 s).view)` through
our generic `Privacy.twoLevel_pi_law_eq 28` (Level 1 = 84 PCS openings at
`shdP_L1Spec` via `shdL1_law_eq`; Level 2 = 28 conditionally independent segments
via `honest_seg_cond_law_eq`, with zero unproved marginal-implies-joint assumption). -/
theorem r13_twoLevel_view_law_eq_via_privacy {Dt : Type}
    {ks : ShdL1OpenK} {qs : Fin 28 → ℕ} (hc : ShdHostCoeffs shdP_K)
    (D1 : ShdL1Data GF shdP_K Dt shdP_L1Spec ks)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K Dt (ShdL1Coins GF shdP_L1Spec)
      (ShdL1View GF shdP_K shdP_L1Spec ks) D1.view
      (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (shdP_L2Spec s) (qs s))
    (e e' : Dt) :
    (PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdP_L1Spec shdP_L2Spec)).map
        (fun p => (D1.view e p.1, fun s => (D2 s).view e p.1 (p.2 s)))
      = (PMF.uniformOfFintype (ShdViewCoins GF shdP_K shdP_L1Spec shdP_L2Spec)).map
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

/-- **R13 whole-run honest-verifier view equality (`hHV`) via `Privacy.twoLevel_pi_law_eq`**. -/
theorem r13_hHV_via_privacy {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ∀ x x' : {x // (classifyModelP R).admissible x},
      (classifySpecP R x.1).getD 0 = (classifySpecP R x'.1).getD 0 →
      ∀ v : Fin shdP_zkResPts → Dig, ¬ W.visSpec.G v →
        (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x c) v)
          = (PMF.uniformOfFintype Coins).map (fun c => PProg.outOf (W.prog x' c) v) := by
  intro x x' hverd v hg
  let verdict := (classifySpecP R x.1).getD 0
  let y : AdmAt R verdict := ⟨x, rfl⟩
  let y' : AdmAt R verdict := ⟨x', hverd.symm⟩
  have h1 : (fun c : Coins => PProg.outOf (W.prog x c) v)
      = (W.Rc verdict v hg ∘ fun p : ShdViewCoins GF shdP_K shdP_L1Spec shdP_L2Spec =>
          ((W.D1 verdict v hg).view y p.1, fun s => (W.D2 verdict v hg s).view y p.1 (p.2 s))) ∘ W.π := by
    funext c; exact W.hout verdict y c v hg
  have h2 : (fun c : Coins => PProg.outOf (W.prog x' c) v)
      = (W.Rc verdict v hg ∘ fun p : ShdViewCoins GF shdP_K shdP_L1Spec shdP_L2Spec =>
          ((W.D1 verdict v hg).view y' p.1, fun s => (W.D2 verdict v hg s).view y' p.1 (p.2 s))) ∘ W.π := by
    funext c; exact W.hout verdict y' c v hg
  rw [h1, h2]
  simp only [← PMF.map_comp]
  rw [W.hπ]
  exact congrArg (PMF.map (W.Rc verdict v hg))
    (r13_twoLevel_view_law_eq_via_privacy (W.hc verdict v hg) (W.D1 verdict v hg) (W.D2 verdict v hg) y y')

/-- **R13 ideal-coin `ZeroKnowledge` at `shdRunErrRes`** routed through
`r13_hHV_via_privacy` (and `Privacy.twoLevel_pi_law_eq`). -/
theorem r13_O_zk_ideal_via_privacy {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt)
    (W : ShdZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledge (classifyModelP R) (classifyProtocolP R Lq V P Cin h64 hr base) shdRunErrRes :=
  shdP_O_zk_ideal_of_hHV R Lq hL20 tag key domain shape V P Cin h64 hr base
    W.toShdZKCountWitness
    (r13_hHV_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W)

end R13TwoLevelViaPrivacy

/-! ## 3. Symbolic R13 `PrivacyBudget` & Installed Concrete-Hook D63 Endpoints -/

section R13InstalledEndpoints

set_option maxHeartbeats 800000

/-- **Symbolic R13 privacy budget** preserving the tighter 112-tree / 28-segment
conservative reserve error `shdRunErrRes q R` as explicit `Budget ZKParam` data. -/
noncomputable def r13PrivacyBudget : PrivacyBudget :=
  [⟨"R13 112-tree / 28-segment conservative reserve (T = 2^20)", fun p => shdRunErrRes p.q p.R⟩]

@[simp] theorem r13PrivacyBudget_total (q R : ℕ) :
    Budget.total r13PrivacyBudget ⟨q, R⟩ = shdRunErrRes q R := by
  simp [r13PrivacyBudget, Budget.total_cons, Budget.total_nil]

/-- The symbolic R13 privacy budget lies inside the approved D63 target
`q·2^-128 + R·2^-120` across the entire D76 range `q, R ≤ 2^64`. -/
theorem r13PrivacyBudget_le_d63 (q R : ℕ) (hq : q ≤ 2 ^ 64) (hR : R ≤ 2 ^ 64) :
    Budget.total r13PrivacyBudget ⟨q, R⟩ ≤ Budget.total d63Budget ⟨q, R⟩ := by
  rw [r13PrivacyBudget_total, d63Budget_total_eq]
  exact shdRunErrRes_hzk q R hq hR

/-- At `(q = 1, R = 1)`, the R13 privacy budget is strictly below `1`. -/
theorem r13PrivacyBudget_unit_lt_one :
    Budget.total r13PrivacyBudget ⟨1, 1⟩ < 1 :=
  lt_of_le_of_lt (r13PrivacyBudget_le_d63 1 1 (by decide) (by decide)) d63Budget_unit_nontrivial.2

/-- Generic R13 `classifyProtocolUP` tight-budget endpoint from any `ShdZKProgWitness`. -/
theorem r13_zkL_and_sem_UP_tight {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledgeL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q R' => Budget.total r13PrivacyBudget ⟨q, R'⟩)
      ∧ SemanticHidingL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q => Budget.total r13PrivacyBudget ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_and_sem_of_budget _ (classifyLeakP R) classifyUP_leaksAtMost
    r13PrivacyBudget
    (ProtocolClassify.RunShapeP.zkUP_of_zkP R Lq V P Cin h64 hr base e
      (r13_O_zk_ideal_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W))
    (fun q R' _ _ => by rw [r13PrivacyBudget_total])

/-- Generic R13 `classifyProtocolUP` D63-target endpoint from any `ShdZKProgWitness`. -/
theorem r13_zkL_and_sem_UP_d63 {S : ZK60.Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base) :
    ZeroKnowledgeL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) εzkTarget
      ∧ SemanticHidingL (classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
        (classifyLeakP R) (fun q => εzkTarget q 1) :=
  Privacy.zeroKnowledgeL_and_sem_d63 _ (classifyLeakP R) classifyUP_leaksAtMost
    (ProtocolClassify.RunShapeP.zkUP_of_zkP R Lq V P Cin h64 hr base e
      (r13_O_zk_ideal_via_privacy R Lq hL20 tag key domain shape V P Cin h64 hr base W))
    (fun q R' hq hR' => by rw [← r13PrivacyBudget_total]; exact r13PrivacyBudget_le_d63 q R' hq hR')

/-- Generic R13 `classifyProtocolUP` transparent seeded-coin transfer from any
`ShdZKProgWitness` via `Privacy.zeroKnowledgeL_coinExpander_transfer`. -/
theorem r13_zkL_and_sem_UP_coinExpander {S : ZK60.Block.BlockShape} {Hdr Salt Coins Seed : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (R : ClassifyRunPublicP S) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (tag : MTag) (key : Option Dig) (domain shape : List UInt8)
    (V : RunV Hdr) (P : RunP Hdr (S.Tok → ℕ) Coins)
    (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt) (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq)
    (base : Coins → Salt) (e : ℕ)
    (W : ShdZKProgWitness R Lq hL20 tag key domain shape V P Cin h64 hr base)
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
  have htight := r13_zkL_and_sem_UP_tight R Lq hL20 tag key domain shape V P Cin h64 hr base e W
  have htrans := Privacy.zeroKnowledgeL_coinExpander_transfer
    (M := classifyModelP R) (classifyProtocolUP R Lq V P Cin h64 hr base e)
    (classifyLeakP R) expand r13PrivacyBudget Brng hRng htight.1
  have hL : ZeroKnowledgeL (classifyModelP R)
      (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
      (classifyLeakP R) εzkTarget :=
    zeroKnowledgeL_mono
      (M := classifyModelP R)
      (P := protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
      (classifyLeakP R) htrans.1 (fun q R' hq hR' => by
        rw [Budget.total_append, r13PrivacyBudget_total]
        exact shdRunErrRes_add_rng_le_target hBrng q R' hq hR')
  exact ⟨hL, semanticHidingL_of_zeroKnowledgeL
    (M := classifyModelP R)
    (protocolMapCoins (classifyProtocolUP R Lq V P Cin h64 hr base e) expand)
    (classifyLeakP R) hL⟩

/-- **Installed concrete-hook R13 `ZeroKnowledgeL` and `SemanticHidingL` at the
exact tighter symbolic `r13PrivacyBudget`** — constructively discharges ALL
premises via `shdP_zkProgWitness` + `r13_O_zk_ideal_via_privacy` +
`Privacy.zeroKnowledgeL_and_sem_of_budget` (ZERO open `W_zk`, `hzk`, or hook premises!). -/
theorem r13_installed_zkL_and_sem_tight
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ZeroKnowledgeL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdP_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
            (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
          (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
          (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
        (classifyLeakP Rp) (fun q R => Budget.total r13PrivacyBudget ⟨q, R⟩)
      ∧ SemanticHidingL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdP_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
            (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
          (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
          (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
        (classifyLeakP Rp) (fun q => Budget.total r13PrivacyBudget ⟨q, 1⟩) :=
  r13_zkL_and_sem_UP_tight Rp Lq hL20 tag key shdP_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdP_runV tag key shdP_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdP_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768
    (shdP_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdP_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))

/-- **Installed concrete-hook R13 `ZeroKnowledgeL` and `SemanticHidingL` at the
approved D63 target `εzkTarget q R = q·2^-128 + R·2^-120`** (ZERO open `W_zk`,
`hzk`, or hook premises; exact installed `classifyProtocolUExecP ... 768` protocol
matching `shdP_honest_productionReadyL_complete`). -/
theorem r13_installed_zkL_and_sem_d63
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ZeroKnowledgeL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdP_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
            (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
          (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
          (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
        (classifyLeakP Rp) εzkTarget
      ∧ SemanticHidingL (classifyModelP Rp)
        (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
          (clsStart shdP_runDomain key shdHdrW)
          (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
          (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
          (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
            (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
            (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
            (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
          (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
          (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
          (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
            (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
            (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
            (shdCheck0 regBlkDig) shdDigest
            shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
          (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
        (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  r13_zkL_and_sem_UP_d63 Rp Lq hL20 tag key shdP_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdP_runV tag key shdP_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdP_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768
    (shdP_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdP_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))

/-- **Transparent seeded-coin / OS-RNG transfer on the installed R13 protocol**
via `Privacy.zeroKnowledgeL_coinExpander_transfer`: `CoinExpanderIndist` is an
explicit query/request-bounded `Prop` premise (no OS-RNG attestation or separate
polynomial-time bound is claimed by the definition). -/
theorem r13_installed_zkL_and_sem_coinExpander {Seed : Type}
    [Fintype Seed] [Nonempty Seed] [Inhabited Seed]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (expand : Seed → ShdCoins) (Brng : PrivacyBudget)
    (hRng : CoinExpanderIndist
      (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdP_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
          (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
        (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
        (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest
          shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
      expand (fun q R => Budget.total Brng ⟨q, R⟩))
    (hBrng : ∀ q R', q ≤ 2 ^ 64 → R' ≤ 2 ^ 64 →
      Budget.total Brng ⟨q, R'⟩ ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 129 + (R' : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 121) :
    ZeroKnowledgeL (classifyModelP Rp)
        (protocolMapCoins
          (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
            (clsStart shdP_runDomain key shdHdrW)
            (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
            (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
            (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
              (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
              (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
              (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
            (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
            (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
            (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
              (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
              (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
              (shdCheck0 regBlkDig) shdDigest
              shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
            (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
            (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
          expand)
        (classifyLeakP Rp) εzkTarget
      ∧ SemanticHidingL (classifyModelP Rp)
        (protocolMapCoins
          (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
            (clsStart shdP_runDomain key shdHdrW)
            (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
            (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
            (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
              (shdP_sgeom (ShdHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
              (vdChk (shdCheck0 regBlkDig)) shdP_segPaths shdDigest (fun _ => 38) (fun _ => 14)
              (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
            (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
            (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
            (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
              (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
              (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
              (shdCheck0 regBlkDig) shdDigest
              shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
            (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
            (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768)
          expand)
        (classifyLeakP Rp) (fun q => εzkTarget q 1) :=
  r13_zkL_and_sem_UP_coinExpander Rp Lq hL20 tag key shdP_runDomain
    (shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)).shape
    (shdP_runV tag key shdP_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      Rp reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
      (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdCheck0 regBlkDig) shdP_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
    (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest
      shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
    (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdHdr Lq) tag shdEpBase).base 768
    (shdP_zkProgWitness Lq hL20 tag key hsep Rp hReg.1 hReg.2 hweights hinPub houtPub
      shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdP_segPaths
      shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) hwFit refused 34 32
      reg.embDigest 32 reg.wDigest 34 regBlkDig
      (fun r v k => (shdDigest_honest reg regBlkDig w hwFit wholeRunBits r v k.val k.isLt).trans
        (by unfold shdBlkDigFn; exact dite_eq_left k.isLt)))
    expand Brng hRng hBrng

end R13InstalledEndpoints

/-! ## 4. Concrete Non-Vacuity & Subunit Framed-Abort Fixtures -/

section Fixtures

private def r13FixSeg0 : SegP (ClsStmt Unit) Unit (Fin 4) :=
  ⟨fun _ _ _ _ _ _ cr t => .ok (fun _ => [7], cr, t)⟩

private def r13FixSeg1 : SegP (ClsStmt Unit) Unit (Fin 4) :=
  ⟨fun _ _ _ c _ _ cr t => if c = 1 then .error () else .ok (fun _ => [11], cr, t)⟩

private def r13FixStmt : ClsStmt Unit := honestStmt () zeroDig 0
private def r13FixRefused : ClsStmt Unit := honestStmt () zeroDig 1
private def r13FixTr0 : Tr := Tr.new (fun _ => zeroDig) []

/-- Concrete 2-segment `SegP` framed-abort fixture on `(Carry × Tr)` and `List UInt8`
with exact refusing-receipt probability `1/4 ∈ (0, 1)`. -/
theorem r13Trace_abort_fixture :
    let trOf := fun c : Fin 4 =>
      runTrace () ([r13FixSeg0, r13FixSeg1].map
        (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () c r13FixTr0.state)) (carry0, r13FixTr0)
    (trOf 0).outcome = proveSegs (fun _ => zeroDig) r13FixStmt () 0 r13FixTr0.state
        [r13FixSeg0, r13FixSeg1] carry0 r13FixTr0
    ∧ r13ReceiptFromPublicView r13FixStmt r13FixRefused (trOf 0).publicView = (r13FixStmt, [[7], [11]])
    ∧ (trOf 1).frames = [[7]]
    ∧ r13ReceiptFromPublicView r13FixStmt r13FixRefused (trOf 1).publicView = (r13FixRefused, [])
    ∧ (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
        {c : Fin 4 | r13ReceiptFromPublicView r13FixStmt r13FixRefused (trOf c).publicView = (r13FixRefused, [])}
        = (4 : ℝ≥0∞)⁻¹
    ∧ (0 : ℝ≥0∞) < (4 : ℝ≥0∞)⁻¹ ∧ (4 : ℝ≥0∞)⁻¹ < 1 := by
  dsimp only
  have hout0 := r13_runTrace_outcome_eq_proveSegs (fun _ => zeroDig) r13FixStmt () (0 : Fin 4)
    r13FixTr0.state [r13FixSeg0, r13FixSeg1] carry0 r13FixTr0
  have hacc0 : r13ReceiptFromPublicView r13FixStmt r13FixRefused
      (runTrace () ([r13FixSeg0, r13FixSeg1].map
        (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () (0 : Fin 4) r13FixTr0.state)) (carry0, r13FixTr0)).publicView
      = (r13FixStmt, [[7], [11]]) := by
    simp [runTrace, r13SegPToTraced, r13FixSeg0, r13FixSeg1, Trace.publicView, Trace.outcome,
      r13ReceiptFromPublicView, Except.map]
  have hfr1 : (runTrace () ([r13FixSeg0, r13FixSeg1].map
      (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () (1 : Fin 4) r13FixTr0.state)) (carry0, r13FixTr0)).frames
      = [[7]] := by
    simp [runTrace, r13SegPToTraced, r13FixSeg0, r13FixSeg1, Trace.frames]
  have href1 : r13ReceiptFromPublicView r13FixStmt r13FixRefused
      (runTrace () ([r13FixSeg0, r13FixSeg1].map
        (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () (1 : Fin 4) r13FixTr0.state)) (carry0, r13FixTr0)).publicView
      = (r13FixRefused, []) := by
    simp [runTrace, r13SegPToTraced, r13FixSeg0, r13FixSeg1, Trace.publicView, Trace.outcome,
      r13ReceiptFromPublicView, Except.map]
  have hset : {c : Fin 4 | r13ReceiptFromPublicView r13FixStmt r13FixRefused
      (runTrace () ([r13FixSeg0, r13FixSeg1].map
        (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () c r13FixTr0.state)) (carry0, r13FixTr0)).publicView
      = (r13FixRefused, [])} = {1} := by
    ext c
    fin_cases c <;>
      simp [runTrace, r13SegPToTraced, r13FixSeg0, r13FixSeg1, Trace.publicView, Trace.outcome,
        r13ReceiptFromPublicView, Except.map, r13FixStmt, r13FixRefused, honestStmt]
  have hprob : (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
      {c : Fin 4 | r13ReceiptFromPublicView r13FixStmt r13FixRefused
        (runTrace () ([r13FixSeg0, r13FixSeg1].map
          (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () c r13FixTr0.state)) (carry0, r13FixTr0)).publicView
        = (r13FixRefused, [])} = (4 : ℝ≥0∞)⁻¹ := by
    rw [hset, PMF.toOuterMeasure_apply_singleton]
    norm_num [PMF.uniformOfFintype_apply]
  exact ⟨hout0, hacc0, hfr1, href1, hprob,
    ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top, ENNReal.inv_lt_one.mpr (by norm_num)⟩

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/R13Privacy.lean`**:
witnesses R13's concrete 112-tree / 28-segment count invariant (`shdP_zkProg_counts`),
subunit symbolic privacy budget (`r13PrivacyBudget ≤ d63Budget < 1` at `⟨1, 1⟩`),
and accepting `(Carry × Tr)` / `List UInt8` traced-segment framing agreement with `proveSegs`. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises c :=
    c ≠ 1
    ∧ shdP_zkTrees_total = 112
    ∧ shdP_zkPts = 11002999
    ∧ shdP_zkQueries = 16362617
  honestAccepts c :=
    let tr := runTrace () ([r13FixSeg0, r13FixSeg1].map
      (r13SegPToTraced (fun _ => zeroDig) r13FixStmt () c r13FixTr0.state)) (carry0, r13FixTr0)
    tr.outcome = proveSegs (fun _ => zeroDig) r13FixStmt () c r13FixTr0.state
      [r13FixSeg0, r13FixSeg1] carry0 r13FixTr0
    ∧ r13ReceiptFromPublicView r13FixStmt r13FixRefused tr.publicView = (r13FixStmt, [[7], [11]])
    ∧ Budget.total r13PrivacyBudget ⟨1, 1⟩ ≤ Budget.total d63Budget ⟨1, 1⟩
    ∧ Budget.total r13PrivacyBudget ⟨1, 1⟩ < 1

/-- Concrete fixture `c = 0`. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 4),
   ⟨by decide, shdP_zkProg_counts.1, shdP_zkProg_counts.2.2.2.2.2.2.1,
    shdP_zkProg_counts.2.2.2.2.2.2.2.2.1⟩,
   ⟨r13Trace_abort_fixture.1, r13Trace_abort_fixture.2.1,
    r13PrivacyBudget_le_d63 1 1 (by decide) (by decide),
    r13PrivacyBudget_unit_lt_one⟩⟩

end Fixtures

end ZK60.Lib.SegmentRun.R13Privacy
