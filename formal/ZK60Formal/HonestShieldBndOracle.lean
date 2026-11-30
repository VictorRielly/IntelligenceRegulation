/-
D63 Item (2) — Closing R13 & W16R2 Model Limit (c) AND Combined Closure of Limits (b) + (c)
(`HonestShieldBndOracle.lean`):

Closes model limit (c) (verifier-side `boundary::check_opening(&pspec, &claims, &tr)?` including
`openingChallenges` on internal boundaries `B_0..25`, `classify_run.rs:1001`, `boundary.rs:287-289`)
for BOTH R13 (`R13_SHIELD_T128_H24`) and W16R2 (`W16R2_SHIELD_T128_H24` / `export_u1`), on BOTH
non-split (`classifyProtocolUExecP`) and default split-eval (`classifyProtocolUExecPSplit`)
verifiers, AND combines it with `HonestShieldHooksComp.lean`'s computable `shdPreAComp` (limit b):

1. **Generic strict-verifier `ProductionReadyL` transfer (`productionReadyL_of_strictVerify`)**:
   proves that strengthening `P.verify` to a stricter verifier `V'` preserves `ProductionReadyL`
   whenever `V'` implies `P.verify` (soundness monotonicity; `circuit`, `binding`, `zk`, `semantic`
   depend only on `P.prove`/`P.opensIn`/`P.opensOut`) and `V'` accepts whenever `P.verify` accepts
   an honest proof on an admissible input.
2. **Oracle-aware internal-boundary block profiles (`d12aBlockProfH`, `d12aBlockProfSplitH`)**:
   wires `bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit` directly
   before `bndOpen` inside `BlockProfV`, instantiated with `checkOpeningExec H shdP_bndOpenGeom 14`
   on every internal boundary `B_0..25`. Proves:
   - exact fixed-oracle agreement (`d12aBlockProfH_seg_run_eq`),
   - non-trivial refusal on `checkOpeningExec` / `openingChallenges` failure
     (`d12aBlockProfH_refuses_bndCheckH_err`),
   - strict verifier monotonicity over `shdP_bndCheckPure` (`classifyVerifyE_of_bndCheckH_mono`),
   - split-eval agreement (`d12aBlockProfSplitH_segAgree`).
3. **Honest `SegComplete` for `shdP_honestRunP_zk` and `shdU1_honestRunP_zk` against the stricter
   oracle-checked boundary verifier `d12aBlockProfH`**: since both ZK-guarded provers already
   enforce `checkOpeningExec H shdP_bndOpenGeom 14` on `B_0..25`, instantiating
   `shdP_blk_segComplete_runV_valid` / `shdU1_blk_segComplete_runV_valid` at each fixed oracle
   `H = liftH G` establishes full `SegComplete` directly against `d12aBlockProfH`.
4. **Four top-level `ProductionReadyL` theorems closing BOTH model limits (b) and (c)** (ZERO open
   `W_zk` or hook premises, ZERO self-reported `tierOk`/`nttOk`/`wholeRunBits`, full verifier-side
   `checkOpeningExec` on `B_0..25`):
   - `ZK60.HonestShield.shdP_honest_productionReadyL_full` (R13)
   - `ZK60.HonestShield.shdP_honest_productionReadyL_full_split` (R13 split)
   - `ZK60.HonestShieldU1.shdU1_honest_productionReadyL_full` (W16R2 `export_u1`)
   - `ZK60.HonestShieldU1.shdU1_honest_productionReadyL_full_split` (W16R2 `export_u1` split)

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/
import ZK60Formal.HonestShieldHooksComp

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShield

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.RunShape ZK60.RunShape.Shield
open ZK60.HonestRun ZK60.HonestOpen
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom)

/-! ## 1. Generic Strict-Verifier Transfer for `ProductionReadyL` -/

section StrictVerifyLift

/-- **Strict-verifier lifting theorem for `ProductionReadyL`**:
strengthening a protocol's verifier `P.verify` to `V'` preserves `ProductionReadyL` at the exact
same targets `(εc, εs, εb, εzk)` whenever:
1. `V'` is strictly at least as strict as `P.verify` (`hmono`, preserving `KnowledgeSound`);
2. `V'` accepts every honest proof on an admissible input that `P.verify` accepts (`hcomp`,
   preserving `Complete`).
`CircuitIff`, `Binding`, `ZeroKnowledgeL`, and `SemanticHidingL` are unaffected because they do
not inspect `P.verify`. -/
theorem productionReadyL_of_strictVerify {Q D Coins : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    {M : IntModel} {A : Arith M} {L : Type} {Λ : M.Input → L}
    {εc : ℝ≥0∞} {εs εb : ℕ → ℝ≥0∞} {εzk : ℕ → ℕ → ℝ≥0∞}
    (P : Protocol Q D Coins M)
    (V' : (Q → D) → M.Weights → P.Stmt → P.Receipt → Bool)
    (hPR : ProductionReadyL M A P Λ εc εs εb εzk)
    (hmono : ∀ G W s rc, V' G W s rc = true → P.verify G W s rc = true)
    (hcomp : ∀ G W x c, M.admissible x →
      P.verify G W (P.prove G W x c).1 (P.prove G W x c).2 = true →
      V' G W (P.prove G W x c).1 (P.prove G W x c).2 = true) :
    ProductionReadyL M A { P with verify := V' } Λ εc εs εb εzk where
  circuit := hPR.circuit
  complete := fun W x hx => by
    refine (hPR.complete W x hx).trans ?_
    unfold prHC
    refine MeasureTheory.measure_mono ?_
    rintro ⟨H, c⟩ ⟨hv, hy, hi, ho⟩
    exact ⟨hcomp H W x c hx hv, hy, hi, ho⟩
  sound := by
    obtain ⟨E, hE⟩ := hPR.sound
    refine ⟨E, fun W q Adv hAdv => ?_⟩
    refine le_trans ?_ (hE W q Adv hAdv)
    unfold prH
    refine MeasureTheory.measure_mono ?_
    rintro H ⟨hv, hbad⟩
    exact ⟨hmono H W _ _ hv, hbad⟩
  binding := hPR.binding
  zk := by
    obtain ⟨S, hS⟩ := hPR.zk
    exact ⟨SimulatorL.mk (State := S.State) (SCoins := S.SCoins) (fin := S.fin) (ne := S.ne)
      (inh := S.inh) S.init S.step, hS⟩
  semantic := hPR.semantic

end StrictVerifyLift

/-! ## 2. Oracle-Aware Internal-Boundary Block Profiles (`d12aBlockProfH`, `d12aBlockProfSplitH`) -/

section OracleBndProf

/-- **Oracle-aware D12a block profile**: runs `bndCheckH H s k cl t` (e.g.
`checkOpeningExec H shdP_bndOpenGeom 14 cl t`, matching `classify_run.rs:1001` / `boundary.rs:287-289`)
immediately before `bndOpen` on every internal boundary `B_0..25`. -/
def d12aBlockProfH {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr) :
    BlockProfV St :=
  d12aBlockProf Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
    (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)

/-- **Split-eval twin of `d12aBlockProfH`** (matching the Rust verifier's default split core
evaluation plus oracle-checked internal boundaries `B_0..25`). -/
def d12aBlockProfSplitH {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr) :
    BlockProfV St :=
  d12aBlockProfSplit Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
    (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)

/-- Standard internal-boundary oracle check (`boundary::check_opening`, `classify_run.rs:1001`):
runs `checkOpeningExec H shdP_bndOpenGeom 14 cl t` (auditing claims, exact group count `= 2`,
and `openingChallenges` refusals). -/
def shdBndCheckOracle {St : Type} (H : HIn → Dig) (_ : St) (_ : ℕ) (cl : List Exec.Block.ZClaim) (t : Tr) :
    Except String Unit :=
  checkOpeningExec H shdP_bndOpenGeom 14 cl t

/-- Split agreement between `d12aBlockProfSplitH` and `d12aBlockProfH` for every block `k`. -/
theorem d12aBlockProfSplitH_segAgree {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr) :
    ∀ k, SegAgree
      (blockSeg (d12aBlockProfSplitH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) k)
      (blockSeg (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) k) :=
  d12aBlockProfSplit_segAgree Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
    (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)

/-- **Fixed-oracle identity**: at any fixed oracle `H`, `blockSeg (d12aBlockProfH ... bndCheckH ...)`
executes identically to `blockSeg (d12aBlockProf ... (bndCheckH H) ...)`. -/
theorem d12aBlockProfH_seg_run_eq {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (k : ℕ) (H : HIn → Dig) (s : St) (bytes : List UInt8) (bnd start : Dig) (cr : Carry) (t : Tr) :
    (blockSeg (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) k).run
        H s bytes bnd start cr t
      = (blockSeg (d12aBlockProf Pk sgeom check paths digest bRows bLogN (bndCheckH H) bndOpen) k).run
          H s bytes bnd start cr t := by
  unfold blockSeg d12aBlockProfH d12aBlockProf blockFrame
  dsimp only
  cases check s k with
  | error _ => rfl
  | ok _ =>
    dsimp only [Bind.bind, Except.bind]
    cases Exec.Block.decodeSegment (sgeom s k) bnd start bytes with
    | error _ => rfl
    | ok d =>
      dsimp only [Bind.bind, Except.bind]
      cases paths s d.1 with
      | error _ => rfl
      | ok _ =>
        dsimp only [Bind.bind, Except.bind]
        cases d.1.bRoot with
        | none => rfl
        | some root =>
          dsimp only [optOk, Bind.bind, Except.bind]
          cases Exec.Block.blockVerify H (Pk k) d.1.core
              (Exec.Block.absorbRoot H
                ((t.absorbU64 H labRunStage (UInt64.ofNat (k + 1))).absorb H labRunBlock (digest s k).toList)
                labB root (bRows (k + 1)) (bLogN (k + 1))) with
          | error _ => rfl
          | ok c =>
            dsimp only [Bind.bind, Except.bind]
            cases bndCheckH H s k (cr.pending ++ c.1.1) c.2 <;> rfl

/-- **Non-trivial refusal theorem for `d12aBlockProfH` (closes model limit (c))**:
if a decoded block segment produces incoming claims `ic` and transcript `t₂` on which
`bndCheckH H s k (cr.pending ++ ic) t₂` returns `.error msg` (for example, `checkOpeningExec`
refusing on an `openingChallenges` failure), then `blockSeg (d12aBlockProfH ...)` REFUSES
(cannot return `.ok (cr', t')` for any `(cr', t')`). -/
theorem d12aBlockProfH_refuses_bndCheckH_err {St : Type} (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (k : ℕ) (H : HIn → Dig) (s : St) (bnd : Dig) (bytes : List UInt8) (cr : Carry) (t : Tr)
    (sg : Segment) (e root : Dig) (ic oc : List Exec.Block.ZClaim) (t₂ : Tr) (msg : String)
    (hdec : Exec.Block.decodeSegment (sgeom s k) bnd (Exec.Block.posTag H t) bytes = .ok (sg, e))
    (hroot : sg.bRoot = some root)
    (hcore : Exec.Block.blockVerify H (Pk k) sg.core
      (blockFrame (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) H s k root t)
      = .ok ((ic, oc), t₂))
    (herr : bndCheckH H s k (cr.pending ++ ic) t₂ = .error msg) :
    ∀ cr' t', segStep (blockSeg (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) k)
      H s bnd bytes cr t ≠ .ok (cr', t') := by
  intro cr' t' hok
  obtain ⟨-, sg', e', root', ic', oc', t₂', hdec', -, hroot', hcore', -, hopen', -, -⟩ :=
    (d12a_blockSeg_step_ok_iff Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
      (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)
      k H s bnd bytes cr t cr' t').mp hok
  rw [hdec] at hdec'
  cases hdec'
  rw [hroot] at hroot'
  cases hroot'
  have hcoreEq : blockFrame (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) H s k root t
      = blockFrame (d12aBlockProf Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
          (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)) H s k root t := rfl
  rw [← hcoreEq, hcore] at hcore'
  cases hcore'
  simp only [herr, Bind.bind, Except.bind] at hopen'
  cases hopen'

/-- Per-segment verifier monotonicity: if `bndCheckH H s k cl t = .ok () → bndCheckP s k cl t = .ok ()`,
then `blockSeg (d12aBlockProfH ...)` accepting implies `blockSeg (d12aBlockProf ...)` accepts with
the exact same carry and transcript. -/
theorem d12aBlockProfH_segStep_mono {St : Type} (Pk : ℕ → BlockParams) (sgeom : St → ℕ → SegGeom)
    (check : St → ℕ → Except String Unit) (paths : St → Segment → Except String Unit)
    (digest : St → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndCheckP : St → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (himp : ∀ H s k cl t, bndCheckH H s k cl t = .ok () → bndCheckP s k cl t = .ok ())
    (k : ℕ) (H : HIn → Dig) (s : St) (bnd : Dig) (bytes : List UInt8) (cr : Carry) (t : Tr)
    (cr' : Carry) (t' : Tr)
    (hok : segStep (blockSeg (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) k)
      H s bnd bytes cr t = .ok (cr', t')) :
    segStep (blockSeg (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheckP bndOpen) k)
      H s bnd bytes cr t = .ok (cr', t') := by
  obtain ⟨hchk, sg, e, root, ic, oc, t₂, hdec, hpat, hroot, hcore, -, hopen, he, hcr⟩ :=
    (d12a_blockSeg_step_ok_iff Pk sgeom check paths digest bRows bLogN (fun _ _ _ _ => .ok ())
      (fun H s k root cl op t => bndCheckH H s k cl t >>= fun _ => bndOpen H s k root cl op t)
      k H s bnd bytes cr t cr' t').mp hok
  simp only [ex_bind_ok_iff] at hopen
  obtain ⟨u, hbh, hbo⟩ := hopen
  cases u
  refine (d12a_blockSeg_step_ok_iff Pk sgeom check paths digest bRows bLogN bndCheckP bndOpen
    k H s bnd bytes cr t cr' t').mpr ?_
  exact ⟨hchk, sg, e, root, ic, oc, t₂, hdec, hpat, hroot, hcore, himp H s k _ t₂ hbh, hbo, he, hcr⟩

private theorem runSegs_mono {St : Type} (H : HIn → Dig) (s : St) (bnd : Dig) :
    ∀ (vs₁ vs₂ : List (SegV St)) (bs : List (List UInt8)) (cr : Carry) (t : Tr) (cr' : Carry) (t' : Tr),
      List.Forall₂ (fun v₁ v₂ => ∀ bytes cr₀ t₀ cr₁ t₁,
        segStep v₁ H s bnd bytes cr₀ t₀ = .ok (cr₁, t₁) →
        segStep v₂ H s bnd bytes cr₀ t₀ = .ok (cr₁, t₁)) vs₁ vs₂ →
      runSegs H s bnd vs₁ bs cr t = .ok (cr', t') →
      runSegs H s bnd vs₂ bs cr t = .ok (cr', t')
  | [], [], [], _, _, _, _, _, h => h
  | [], [], _ :: _, _, _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, _, hrel, _ => absurd hrel (by simp)
  | _ :: _, [], _, _, _, _, _, hrel, _ => absurd hrel (by simp)
  | _ :: _, _ :: _, [], _, _, _, _, _, h => by cases h
  | v₁ :: vs₁, v₂ :: vs₂, b :: bs, cr, t, cr', t', hrel, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp hrel
    unfold runSegs at h ⊢
    cases hs : segStep v₁ H s bnd b cr t with
    | error e => rw [hs] at h; cases h
    | ok r =>
      rw [hs] at h
      dsimp only [Bind.bind, Except.bind] at h
      rw [h1 b cr t r.1 r.2 hs]
      dsimp only [Bind.bind, Except.bind]
      exact runSegs_mono H s bnd vs₁ vs₂ bs r.1 r.2 cr' t' h2 h

private theorem forall₂_append_h {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 ht1, h2 => .cons h1 (forall₂_append_h ht1 h2)

private theorem forall₂_map_range_h {α β : Type} {R : α → β → Prop} (f : ℕ → α) (g : ℕ → β) :
    ∀ (n : ℕ), (∀ k, k < n → R (f k) (g k)) →
      List.Forall₂ R ((List.range n).map f) ((List.range n).map g)
  | 0, _ => List.Forall₂.nil
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    exact forall₂_append_h (forall₂_map_range_h f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (List.Forall₂.cons (h n (Nat.lt_succ_self n)) List.Forall₂.nil)

/-- Whole-run verifier monotonicity: `classifyVerifyE` with `d12aBlockProfH ... bndCheckH` accepting
implies `classifyVerifyE` with `d12aBlockProf ... bndCheckP` accepts. -/
theorem classifyVerifyE_of_bndCheckH_mono {Hdr : Type} (Lb : ℕ)
    (preA preB : Hdr → Except String Unit) (start : (HIn → Dig) → ClsStmt Hdr → Tr)
    (inc : Hdr → IncV) (incG : Hdr → StageGeom)
    (Pk : ℕ → BlockParams) (sgeom : ClsStmt Hdr → ℕ → SegGeom)
    (check : ClsStmt Hdr → ℕ → Except String Unit) (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig) (bRows bLogN : ℕ → ℕ)
    (bndCheckH : (HIn → Dig) → ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndCheckP : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (bndOpen : (HIn → Dig) → ClsStmt Hdr → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (outc : Hdr → ℕ → OutcV) (outcG : Hdr → StageGeom)
    (himp : ∀ H s k cl t, bndCheckH H s k cl t = .ok () → bndCheckP s k cl t = .ok ())
    (H : HIn → Dig) (s : ClsStmt Hdr) (segs : List (List UInt8))
    (hok : classifyVerifyE
      (classifyRunV Lb preA preB start inc incG
        (d12aBlockProfH Pk sgeom check paths digest bRows bLogN bndCheckH bndOpen) outc outcG)
      H s segs = .ok ()) :
    classifyVerifyE
      (classifyRunV Lb preA preB start inc incG
        (d12aBlockProf Pk sgeom check paths digest bRows bLogN bndCheckP bndOpen) outc outcG)
      H s segs = .ok () := by
  unfold classifyVerifyE at hok ⊢
  simp only [ex_bind_ok_iff] at hok ⊢
  obtain ⟨uA, hA, uC, hC, uB, hB, ⟨crf, tf⟩, hrun, -⟩ := hok
  refine ⟨uA, hA, uC, hC, uB, hB, (crf, tf), ?_, trivial⟩
  refine runSegs_mono H s _ _ _ segs carry0 _ crf tf ?_ hrun
  unfold RunV.parts classifyRunV
  dsimp only
  refine List.Forall₂.cons (fun _ _ _ _ _ h => h) ?_
  refine forall₂_append_h
    (forall₂_map_range_h _ _ Lb fun k _ => fun bytes cr₀ t₀ cr₁ t₁ h =>
      d12aBlockProfH_segStep_mono Pk sgeom check paths digest bRows bLogN bndCheckH bndCheckP
        bndOpen himp k H s _ bytes cr₀ t₀ cr₁ t₁ h)
    (List.Forall₂.cons (fun _ _ _ _ _ h => h) List.Forall₂.nil)

/-- Honest-run verifier upgrade lemma: if `V₁` and `V₂` share `(L, start)`, `V₂` passes `preA`/`preB`
on `P.hdr`, and `V₂` satisfies `List.Forall₂ SegComplete` for `P`, then whenever `V₁` accepts an
honest proof produced by `P` on an admissible input `x`, `V₂` also accepts it (using that refused
outputs have `[]` receipt length `0 ≠ L + 2` and hence are never accepted by `V₁`). -/
theorem classifyProtocolUP_honest_verify_upgrade {S : Block.BlockShape} {Hdr Salt Coins : Type}
    (R : ClassifyRunPublicP S) (Lq : ℕ) (V₁ V₂ : RunV Hdr)
    (hL : V₂.L = V₁.L) (hS : V₂.start = V₁.start)
    (P : RunP Hdr (S.Tok → ℕ) Coins) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt)
    (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) (e : ℕ)
    (hpreA : V₂.preA P.hdr = .ok ()) (hpreB : V₂.preB P.hdr = .ok ())
    (hparts : List.Forall₂ (SegComplete (classifyModelP R).admissible liftH
      (clsStmtOfP R Lq P Cin h64 hr base)) (P.parts V₂.L) V₂.parts)
    (G : QB Lq → Dig) (W : Unit) (x : S.Tok → ℕ) (c : Coins)
    (hx : (classifyModelP R).admissible x)
    (hv₁ : (classifyProtocolUP R Lq V₁ P Cin h64 hr base e).verify G W
      ((classifyProtocolUP R Lq V₁ P Cin h64 hr base e).prove G W x c).1
      ((classifyProtocolUP R Lq V₁ P Cin h64 hr base e).prove G W x c).2 = true) :
    (classifyProtocolUP R Lq V₂ P Cin h64 hr base e).verify G W
      ((classifyProtocolUP R Lq V₁ P Cin h64 hr base e).prove G W x c).1
      ((classifyProtocolUP R Lq V₁ P Cin h64 hr base e).prove G W x c).2 = true := by
  have hW : W = () := rfl
  subst hW
  change okB (classifyVerifyE V₁ (liftH G) _ _) = true at hv₁
  change okB (classifyVerifyE V₂ (liftH G) _ _) = true
  have hprove_unfold :
      (classifyProtocolUP R Lq V₁ P Cin h64 hr base e).prove G () x c
        = match honestSegs V₁ P (liftH G) (honestRoot Cin Lq h64 hr G x (base c))
            ((classifySpecP R x).getD 0) x c with
          | .ok r => (honestStmt P.hdr (honestRoot Cin Lq h64 hr G x (base c)) ((classifySpecP R x).getD 0), r.1)
          | .error _ => (P.refused, []) := by
    show runProve V₁ P (classifyModelP R).admissible (liftH G) _ _ x c = _
    unfold runProve
    exact ite_eq_left hx
  rw [hprove_unfold] at hv₁ ⊢
  cases hseg : honestSegs V₁ P (liftH G) (honestRoot Cin Lq h64 hr G x (base c))
      ((classifySpecP R x).getD 0) x c with
  | error _ =>
    rw [hseg] at hv₁
    dsimp only at hv₁
    rw [okB_eq_true] at hv₁
    obtain ⟨u, hok⟩ := hv₁
    unfold classifyVerifyE at hok
    simp only [ex_bind_ok_iff, countOk_eq_ok] at hok
    obtain ⟨_, _, _, hlen, _⟩ := hok
    simp at hlen
  | ok r =>
    obtain ⟨bs, crf, tf⟩ := r
    dsimp only
    have hseg₂ : honestSegs V₂ P (liftH G) (honestRoot Cin Lq h64 hr G x (base c))
        ((classifySpecP R x).getD 0) x c = .ok (bs, crf, tf) := by
      unfold honestSegs at hseg ⊢
      rw [hL, hS]
      exact hseg
    rw [okB_eq_true]
    refine ⟨(), ?_⟩
    unfold classifyVerifyE
    simp only [ex_bind_ok_iff, countOk_eq_ok]
    have hlen : bs.length = V₂.L + 2 := by
      rw [proveSegs_length _ _ _ _ _ (P.parts V₂.L) carry0 _ bs crf tf hseg₂, RunP.parts_length]
    have hrun := runSegs_of_proveSegs (classifyModelP R).admissible liftH
      (clsStmtOfP R Lq P Cin h64 hr base) G x c _ hx (P.parts V₂.L) V₂.parts hparts
      carry0 _ bs crf tf hseg₂
    exact ⟨(), hpreA, (), hlen, (), hpreB, (crf, tf), hrun, trivial⟩

/-- **Abstract `RunV`-level strict-verifier transfer for `classifyProtocolUP`** (avoids unfolding
concrete provers `P` during kernel `isDefEq` checking): strengthens `V₁` to `V₂` sharing `(L, start)`
whenever `V₂` implies `V₁` (`hmono`) and accepts every honest proof produced by `P` (`hpreA`, `hpreB`,
`hparts`). -/
theorem classifyProtocolUP_strict_productionReadyL {S : Block.BlockShape} {Hdr Salt Coins : Type}
    [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (R : ClassifyRunPublicP S) {L : Type} {Λ : (classifyModelP R).Input → L}
    {εc : ℝ≥0∞} {εs εb : ℕ → ℝ≥0∞} {εzk : ℕ → ℕ → ℝ≥0∞}
    (Lq : ℕ) (V₁ V₂ : RunV Hdr)
    (hL : V₂.L = V₁.L) (hS : V₂.start = V₁.start)
    (P : RunP Hdr (S.Tok → ℕ) Coins) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt)
    (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) (e : ℕ)
    (hPR : ProductionReadyL (classifyModelP R) (classifyArithP R)
      (classifyProtocolUP R Lq V₁ P Cin h64 hr base e) Λ εc εs εb εzk)
    (hmono : ∀ H s rc, classifyVerifyE V₂ H s rc = .ok () → classifyVerifyE V₁ H s rc = .ok ())
    (hpreA : V₂.preA P.hdr = .ok ()) (hpreB : V₂.preB P.hdr = .ok ())
    (hparts : List.Forall₂ (SegComplete (classifyModelP R).admissible liftH
      (clsStmtOfP R Lq P Cin h64 hr base)) (P.parts V₂.L) V₂.parts) :
    ProductionReadyL (classifyModelP R) (classifyArithP R)
      (classifyProtocolUP R Lq V₂ P Cin h64 hr base e) Λ εc εs εb εzk := by
  have hpeq : classifyProtocolUP R Lq V₂ P Cin h64 hr base e
      = { classifyProtocolUP R Lq V₁ P Cin h64 hr base e with
          verify := fun G _ s rc => okB (classifyVerifyE V₂ (liftH G) s rc) } := by
    unfold classifyProtocolUP
    congr 1
    funext G _ x c
    exact runProve_congr V₁ V₂ hL hS P (classifyModelP R).admissible (liftH G)
      (honestRoot Cin Lq h64 hr G x (base c)) ((classifySpecP R x).getD 0) x c
  rw [hpeq]
  exact productionReadyL_of_strictVerify
    (classifyProtocolUP R Lq V₁ P Cin h64 hr base e)
    (fun G _ s rc => okB (classifyVerifyE V₂ (liftH G) s rc))
    hPR
    (fun G _ s rc hv => by
      rw [okB_eq_true] at hv
      obtain ⟨u, hok⟩ := hv
      cases u
      change okB (classifyVerifyE V₁ (liftH G) s rc) = true
      rw [okB_eq_true]
      exact ⟨(), hmono (liftH G) s rc hok⟩)
    (fun G W x c hx hv =>
      classifyProtocolUP_honest_verify_upgrade R Lq V₁ V₂ hL hS P Cin h64 hr base e
        hpreA hpreB hparts G W x c hx hv)

end OracleBndProf

/-! ## 3. R13 `SegComplete` Against Oracle-Checked `d12aBlockProfH` & Combined `ProductionReadyL` -/

section R13FullClosure

private theorem clsStmtOfP_eq_of_hdr_o {S : Block.BlockShape} {Hdr Salt Coins : Type}
    (R : ClassifyRunPublicP S) (Lq : ℕ) (P₁ P₂ : RunP Hdr (S.Tok → ℕ) Coins)
    (hhdr : P₁.hdr = P₂.hdr) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt)
    (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) :
    clsStmtOfP R Lq P₁ Cin h64 hr base = clsStmtOfP R Lq P₂ Cin h64 hr base := by
  funext G x c; unfold clsStmtOfP; rw [hhdr]

/-- **`hsegBlk` for `shdP_honestRunP_zk` directly against the stricter oracle-checked boundary
verifier `d12aBlockProfH ... shdBndCheckOracle (cbBndOpen tag 38)`** (closes R13 model limit (c)). -/
theorem shdP_honestRunP_zk_hsegBlk_oracle {Hdr Coins : Type}
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldRun Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRand) (blkRndOf : Coins → Fin 26 → BlkRand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdP_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 4577 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 4390 14).length = 9) :
    let P := shdP_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (d12aBlockProfH (shdP_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdP_sgeom Hdr (shdP_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) shdP_segPaths digest (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (cbBndOpen tag 38)) k) := by
  intro P k hk G x c bnd cr t enc cr' t' hx hrun
  let bcG : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit :=
    shdBndCheckOracle (liftH G)
  let P_eq : RunP Hdr (shieldS0.Tok → ℕ) Coins :=
    { hdr := hdr
      inC := P.inC
      blk := shdP_blkSegP_run tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest bcG incRndOf blkRndOf
      outC := P.outC
      refused := refused }
  have hst : clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base
    = clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base :=
    clsStmtOfP_eq_of_hdr_o Rp Lq P P_eq rfl (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base
  have hCheck0' : ∀ k', k' < 26 → ∀ G' x' c', (classifyModelP Rp).admissible x' →
      check0 (clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G' x' c') k' = .ok () := by
    intro k' hk' G' x' c' hx'
    rw [← hst]
    exact hCheck0 k' hk' G' x' c' hx'
  have hc0 := shdP_blk_segComplete_runV_valid tag Lq hL20 key Rp hR hw preA preB check0 digest
    bcG ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hweights hinPub houtPub
    incRndOf blkRndOf P_eq epBase (fun _ _ => rfl) hCheck0' hgrpA hgrpH
    (fun _ _ _ cl t₀ h => shdP_blk_hgrpB_of_pure cl (shdP_checkOpeningExec_implies_bndCheckPure (liftH G) cl t₀ h))
    k hk
  have hblkEq : ∀ s' x' c' bnd' st' cr' t',
      (P.blk k).run (liftH G) s' x' c' bnd' st' cr' t'
        = (P_eq.blk k).run (liftH G) s' x' c' bnd' st' cr' t' := by
    intro s' x' c' bnd' st' cr' t'
    change (shdP_blkSegP_run_zk tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest incRndOf blkRndOf k).run
        (liftH G) s' x' c' bnd' st' cr' t'
      = (shdP_blkSegP_run tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest bcG incRndOf blkRndOf k).run
        (liftH G) s' x' c' bnd' st' cr' t'
    unfold shdP_blkSegP_run_zk shdP_blkSegP_run
    rw [dite_eq_left hk, dite_eq_left hk]
    dsimp only [shdP_blkSegP_zkGuarded, bcG, shdBndCheckOracle]
    rfl
  rw [hst] at hrun ⊢
  have hrun' : (P_eq.blk k).run (liftH G)
      (clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) x c bnd
      (Exec.Block.posTag (liftH G) t) cr t = .ok (enc, cr', t') :=
    (hblkEq _ x c bnd (Exec.Block.posTag (liftH G) t) cr t).symm.trans hrun
  have hres := hc0 G x c bnd cr t enc cr' t' hx hrun'
  rw [d12aBlockProfH_seg_run_eq]
  exact hres

/-- **COMPLETE R13 SHIELDSTRAL T128 `ProductionReadyL` CLOSING BOTH MODEL LIMITS (b) AND (c)
(`shdP_honest_productionReadyL_full`)**:
- Computable `shdPreAComp` (`shdTierCheck`, `shdFitsNttTables`, derived `shdWholeRunFloorBits = 96`)
  with ZERO self-reported `tierOk`, `nttOk`, or `wholeRunBits` (model limit b closed);
- Oracle-checked internal boundaries `d12aBlockProfH ... shdBndCheckOracle` running
  `checkOpeningExec H shdP_bndOpenGeom 14` (`openingChallenges`) on every `B_0..25` (model limit c closed);
- ZERO open `W_zk` or hook premises, at approved targets `(εcTarget, εsTarget, εsTarget, εzkTarget)`. -/
theorem shdP_honest_productionReadyL_full
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 96)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdP_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfH (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
          (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (cbBndOpen tag 38))
        (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
        (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  let hdr := shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit
  let P_zk := shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
    (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
    (shdCheck0Comp regBlkDig) shdDigestComp shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
  let V_pure := classifyRunV 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdP_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProf (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38))
    (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
  let V_full := classifyRunV 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdP_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProfH (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (cbBndOpen tag 38))
    (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
  have hBase := shdP_honest_productionReadyL_compHooks tag Lq hL20 hL64 key hsep policy hpol reg
    regBlkDig w hwFit Rp hReg refused hweights hinPub houtPub
  have hparts : List.Forall₂ (SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P_zk (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base))
      (P_zk.parts V_full.L) V_full.parts := by
    refine classifyP_parts_of_segs Rp Lq V_full P_zk (shdP_cin (ShdCompHdr Lq) tag)
      (le64_of_le20 hL20) (shdP_hr tag hL20) (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base ?_ ?_ ?_
    · exact shdP_honestRunP_zk_hsegIn tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdP_segPaths shdDigestComp
        (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdP_blkOpenGeom)
        reg.embDigest 32 reg.wDigest 34 hdr refused hReg.2 hweights hinPub houtPub
        shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
    · exact shdP_honestRunP_zk_hsegBlk_oracle tag Lq hL20 key Rp hReg.1 shdCompHdrW
        (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdDigestComp
        34 32 (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 hdr refused
        hweights hinPub houtPub shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
        (fun k hk _ _ _ _ => shdCheck0Comp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit _ _ k hk)
        shdP_blk_hgrpA_of_checkOpeningExec shdP_blk_hgrpH_of_checkOpeningExec
    · exact shdP_honestRunP_zk_hsegOut tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdP_segPaths shdDigestComp
        (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdP_blkOpenGeom)
        reg.embDigest 32 reg.wDigest 34 hdr refused hweights hinPub houtPub
        shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf
  exact classifyProtocolUP_strict_productionReadyL Rp Lq V_pure V_full rfl rfl P_zk
    (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base 768
    hBase
    (fun H s rc hok =>
      classifyVerifyE_of_bndCheckH_mono 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdP_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
        (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
        (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
        shdBndCheckOracle (fun _ _ cl _ => shdP_bndCheckPure cl) (cbBndOpen tag 38)
        (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
        (fun H' _ _ cl t h => shdP_checkOpeningExec_implies_bndCheckPure H' cl t h)
        H s rc hok)
    (shdPreAComp_honest_r13 policy reg regBlkDig w hwFit hpol)
    (shdPreBComp_honest ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit)
    hparts

/-- **COMPLETE R13 SHIELDSTRAL T128 SPLIT-EVAL `ProductionReadyL` CLOSING BOTH MODEL LIMITS (b) AND (c)
(`shdP_honest_productionReadyL_full_split`)**. -/
theorem shdP_honest_productionReadyL_full_split
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 96)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldRunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecPSplit Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdP_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfSplitH (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
          (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (cbBndOpen tag 38))
        (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
        (shdP_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdR13Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdP_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdEpBase shdIncRndOf shdBlkRndOf shdOutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdEpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdP_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProfH (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (cbBndOpen tag 38))
    (d12aBlockProfSplitH (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (cbBndOpen tag 38))
    (fun _ v => shdP_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdP_outcV tag Rp reg.wDigest 34 0) 28)
    (d12aBlockProfSplitH_segAgree (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp)
      (shdP_sgeom (ShdCompHdr Lq) (shdP_Pk0 tag 34 32 (checkField shdP_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdP_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (cbBndOpen tag 38))]
  exact shdP_honest_productionReadyL_full tag Lq hL20 hL64 key hsep policy hpol reg
    regBlkDig w hwFit Rp hReg refused hweights hinPub houtPub

end R13FullClosure

end ZK60.HonestShield

namespace ZK60.HonestShieldU1

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP ZK60.RunShape ZK60.RunShape.Shield
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestRun ZK60.HonestOpen ZK60.HonestShield
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom)

/-! ## 4. W16R2 `SegComplete` Against Oracle-Checked `d12aBlockProfH` & Combined `ProductionReadyL` -/

section U1FullClosure

/-- **`hsegBlk` for `shdU1_honestRunP_zk` directly against the stricter oracle-checked boundary
verifier `d12aBlockProfH ... shdBndCheckOracle (shdU1_bndOpen tag 38)`** (closes W16R2 model limit (c)). -/
theorem shdU1_honestRunP_zk_hsegBlk_oracle {Hdr Coins : Type}
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 2504 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 2606 14).length = 9) :
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (d12aBlockProfH (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (shdU1_bndOpen tag 38)) k) := by
  intro P k hk G x c bnd cr t enc cr' t' hx hrun
  let bcG : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit :=
    shdBndCheckOracle (liftH G)
  let P_eq : RunP Hdr (shieldS0.Tok → ℕ) Coins :=
    { hdr := hdr
      inC := P.inC
      blk := shdU1_blkSegP_run tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest bcG incRndOf blkRndOf
      outC := P.outC
      refused := refused }
  have hst : clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base
    = clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base := by
    funext G' x' c'; unfold clsStmtOfP; rfl
  have hCheck0' : ∀ k', k' < 26 → ∀ G' x' c', (classifyModelP Rp).admissible x' →
      check0 (clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G' x' c') k' = .ok () := by
    intro k' hk' G' x' c' hx'
    rw [← hst]
    exact hCheck0 k' hk' G' x' c' hx'
  have hc0 := shdU1_blk_segComplete_runV_valid tag Lq hL20 key Rp hR hw preA preB check0 digest
    bcG ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hweights hinPub houtPub
    incRndOf blkRndOf P_eq epBase (fun _ _ => rfl) hCheck0' hgrpA hgrpH
    (fun _ _ _ cl t₀ h => shdP_blk_hgrpB_of_pure cl (shdP_checkOpeningExec_implies_bndCheckPure (liftH G) cl t₀ h))
    k hk
  have hblkEq : ∀ s' x' c' bnd' st' cr' t',
      (P.blk k).run (liftH G) s' x' c' bnd' st' cr' t'
        = (P_eq.blk k).run (liftH G) s' x' c' bnd' st' cr' t' := by
    intro s' x' c' bnd' st' cr' t'
    change (shdU1_blkSegP_run_zk tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest incRndOf blkRndOf k).run
        (liftH G) s' x' c' bnd' st' cr' t'
      = (shdU1_blkSegP_run tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest bcG incRndOf blkRndOf k).run
        (liftH G) s' x' c' bnd' st' cr' t'
    unfold shdU1_blkSegP_run_zk shdU1_blkSegP_run
    rw [dite_eq_left hk, dite_eq_left hk]
    dsimp only [shdU1_blkSegP_zkGuarded, bcG, shdBndCheckOracle]
    rfl
  rw [hst] at hrun ⊢
  have hrun' : (P_eq.blk k).run (liftH G)
      (clsStmtOfP Rp Lq P_eq (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) x c bnd
      (Exec.Block.posTag (liftH G) t) cr t = .ok (enc, cr', t') :=
    (hblkEq _ x c bnd (Exec.Block.posTag (liftH G) t) cr t).symm.trans hrun
  have hres := hc0 G x c bnd cr t enc cr' t' hx hrun'
  rw [d12aBlockProfH_seg_run_eq]
  exact hres

/-- **COMPLETE W16R2 SHIELDSTRAL T128 (`export_u1`) `ProductionReadyL` CLOSING BOTH MODEL LIMITS (b) AND (c)
(`shdU1_honest_productionReadyL_full`)**:
- Computable `shdPreAComp` (`shdTierCheck`, `shdFitsNttTables`, derived `shdWholeRunFloorBits = 97`)
  with ZERO self-reported `tierOk`, `nttOk`, or `wholeRunBits` (model limit b closed);
- Oracle-checked internal boundaries `d12aBlockProfH ... shdBndCheckOracle` running
  `checkOpeningExec H shdP_bndOpenGeom 14` (`openingChallenges`) on every `B_0..25` (model limit c closed);
- ZERO open `W_zk` or hook premises, at approved targets `(εcTarget, εsTarget, εsTarget, εzkTarget)`. -/
theorem shdU1_honest_productionReadyL_full
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 97)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdU1_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfH (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  let hdr := shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit
  let P_zk := shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub hdr refused 34 32
    (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
    (shdCheck0Comp regBlkDig) shdDigestComp shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
  let V_pure := classifyRunV 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdU1_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
  let V_full := classifyRunV 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdU1_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProfH (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
  have hBase := shdU1_honest_productionReadyL_compHooks tag Lq hL20 hL64 key hsep policy hpol reg
    regBlkDig w hwFit Rp hReg refused hweights hinPub houtPub
  have hparts : List.Forall₂ (SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P_zk (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base))
      (P_zk.parts V_full.L) V_full.parts := by
    refine classifyP_parts_of_segs Rp Lq V_full P_zk (shdP_cin (ShdCompHdr Lq) tag)
      (le64_of_le20 hL20) (shdP_hr tag hL20) (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base ?_ ?_ ?_
    · exact shdU1_honestRunP_zk_hsegIn tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdU1_segPaths shdDigestComp
        (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
        reg.embDigest 32 reg.wDigest 34 hdr refused hReg.2 hweights hinPub houtPub
        shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
    · exact shdU1_honestRunP_zk_hsegBlk_oracle tag Lq hL20 key Rp hReg.1 shdCompHdrW
        (shdPreAComp policy reg) (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdDigestComp
        34 32 (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 hdr refused
        hweights hinPub houtPub shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
        (fun k hk _ _ _ _ => shdCheck0Comp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit _ _ k hk)
        shdU1_blk_hgrpA_of_checkOpeningExec shdU1_blk_hgrpH_of_checkOpeningExec
    · exact shdU1_honestRunP_zk_hsegOut tag Lq hL20 key Rp hReg.1 shdCompHdrW (shdPreAComp policy reg)
        (shdPreBComp regBlkDig) (shdCheck0Comp regBlkDig) shdU1_segPaths shdDigestComp
        (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
        reg.embDigest 32 reg.wDigest 34 hdr refused hweights hinPub houtPub
        shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf
  exact classifyProtocolUP_strict_productionReadyL Rp Lq V_pure V_full rfl rfl P_zk
    (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
    (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base 768
    hBase
    (fun H s rc hok =>
      classifyVerifyE_of_bndCheckH_mono 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdU1_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
        (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
        (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
        shdBndCheckOracle (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38)
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (fun H' _ _ cl t h => shdP_checkOpeningExec_implies_bndCheckPure H' cl t h)
        H s rc hok)
    (shdPreAComp_honest_w16r2 policy reg regBlkDig w hwFit hpol)
    (shdPreBComp_honest ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit)
    hparts

/-- **COMPLETE W16R2 SHIELDSTRAL T128 (`export_u1`) SPLIT-EVAL `ProductionReadyL` CLOSING BOTH
MODEL LIMITS (b) AND (c) (`shdU1_honest_productionReadyL_full_split`)**:
matches the Rust verifier's default split-eval path (`blockVerifySplit`, `stSlotsLoopSplit`,
`stageSlotsSplit`), computable header checks (`shdPreAComp`), and full oracle-checked internal
boundaries `B_0..25` (`checkOpeningExec H shdP_bndOpenGeom 14`), with ZERO open `W_zk` or hook premises! -/
theorem shdU1_honest_productionReadyL_full_split
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (hsep : KeySep tag key)
    (policy : ShdPolicy) (hpol : policy.minWholeRunBits ≤ 97)
    (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdCompHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecPSplit Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
        (clsStart shdU1_runDomain key shdCompHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProfSplitH (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
          shdBndCheckOracle (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdCompHonestHdr ShdTier.r1Mvp shdW16R2Geom reg regBlkDig w hwFit) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0Comp regBlkDig) shdDigestComp
          shdU1EpBase shdU1IncRndOf shdU1BlkRndOf shdU1OutcRndOf)
        (shdP_cin (ShdCompHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdCompHdr Lq) tag shdU1EpBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget := by
  rw [classifyProtocolUExecPSplit_eq Rp Lq 26 (shdPreAComp policy reg) (shdPreBComp regBlkDig)
    (clsStart shdU1_runDomain key shdCompHdrW)
    (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
    (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
    (d12aBlockProfH (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (shdU1_bndOpen tag 38))
    (d12aBlockProfSplitH (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (shdU1_bndOpen tag 38))
    (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
    (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
    (d12aBlockProfSplitH_segAgree (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
      (shdU1_sgeom (ShdCompHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
      (vdChk (shdCheck0Comp regBlkDig)) shdU1_segPaths shdDigestComp (fun _ => 38) (fun _ => 14)
      shdBndCheckOracle (shdU1_bndOpen tag 38))]
  exact shdU1_honest_productionReadyL_full tag Lq hL20 hL64 key hsep policy hpol reg
    regBlkDig w hwFit Rp hReg refused hweights hinPub houtPub

end U1FullClosure

end ZK60.HonestShieldU1
