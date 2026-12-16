/-
Route (b1), D110, piece [D]: the Level-2 field `D2` of `ZkSAsm.DPartA`, the generic one-segment constructor of
`HonestShield.ShdSegL2Data` at the deployed J v2 counts, split into a public half (a function of the answer vector
alone) and an input half.

* `mPub256`: the public data of one segment's `M` opening with ALL `256` drawn column indices, in order, repeats kept.
  The deployed opener (`LeafRuleProver.maskProveR`) maps over the `256` drawn indices with no deduplication, so the
  opened point count is `256 = AstParams.astQs s` at every answer vector. Its message domain, pad positions and
  weights are `segMOpenPub`'s (`mPub256_y`, `mPub256_π`, `mPub256_Wre`, `mPub256_Wim`, `rfl`); its points are
  `x q = 7·ω₁₂^(idx q)` (`mPub256_x`). `mPub256_hy`, `mPub256_hsum`, `mPub256_hpad` come from `shdP_M_pub_facts`,
  whose pad lemma takes ANY sample map (repeated points need nothing more); `mPub256_hW`, `mPub256_hlay` from
  `segMOpenPub_hW` / `segMOpenPub_hlay`.
* `CodeFsAt s ν c ρ`: mask functionals whose terms realise the code's functional list at `(c, ρ)` (the three
  conclusions of `slotAcc_codeFuns_hW_hlay`); `CodeFsAt.ofSlotAcc` builds it from that lemma at a segment's block
  parameters.
* `SegPub s ν`: the public fields of one segment (`c`, `hc`, `ρ`, `θ`, `P` with `hy`, `hsum`, `hW`, `hpad`, `hlay`);
  **`SegPub.ofCode`** (the deployed form: `θ` read through `toK`, `P = mPub256` at code functionals) and
  **`SegPub.idle`** (`c = 1`, `ρ = 0`, `θ = 0`, zero weights, so `hlay` reads `0 = mfComb 0 .. = 0`).
* `SegInp s ν ρ Dt Ω₁ V₁ X₁`: the input fields (`f`, `hf`, `hstd`, `T`, `hterm`, `hsumH`); **`SegInp.idle`** (`f = 0`,
  `T = 0`) exists at every `ρ` and every `Dt`, empty ones included.
* **`segL2 pub inp`**: the `ShdSegL2Data` at `(shdSegKind s, shdSegHosts ν s, shdP_U, 7, shdP_L2Spec s, 256)`, with
  `hd`, `hdc` from `shdP_L2_slot_bounds`, `hm`, `hmF` closed and `w := segMaskW s`; `segL2_view` (`rfl`).
* **`segIdle`**, **`segPick good act`** (the actual data where the answer-vector condition `good` holds, the idle
  data elsewhere; `segPick_pos`, `segPick_neg`).
* **`d2Fam`**, **`d2A`**: the 28-segment family at every answer vector and verdict; `d2A` is typed exactly as
  `ZkSDAsm.dPartA_of`'s `D2` input (checked by elaboration).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at an index map that repeats ONE column `256` times, the opening's pad
lemma holds at every segment, slot and message, and idle segment data exist over an EMPTY input type; failure control
(`nonVacuity_discriminates`): a zero slot challenge cannot serve as `c` (the reason for the fallback).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDAsm
import ZK60Formal.HonestShieldZKTraceExtract

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.ZKLinks ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij)
open ZK60.Exec.Slot.W16R2 (Kind nSlots)
open ZK60.Exec.Block (BlockParams SlotDef SlotKind)
open ZK60.ZKW16 (slotView)
open ZK60.HonestClassify (honestCo)

/-! ## 1. The `M` opening with all `256` drawn columns -/

private theorem nil_lt : ∀ j ∈ ([] : List ℕ), j < 2 ^ 12 := by
  intro j hj
  cases hj

/-- `segMOpenPub` with no sampled column: its message domain, pads and weights. -/
noncomputable def mPub0 (s : Fin 28) (fs : List Exec.Block.MaskFunctional) (θ : Fp2) (rs : List Fp2) :
    Hiding.MOpenPub GF 512 (shdSegNS s) 256 (nodupCols ([] : List ℕ)).length :=
  segMOpenPub s fs θ rs [] nil_lt

/-- **One segment's `M` opening public data at all `256` drawn column indices** (repeats kept, as the deployed
opener opens them). -/
noncomputable def mPub256 (s : Fin 28) (fs : List Exec.Block.MaskFunctional) (θ : Fp2) (rs : List Fp2)
    (idx : Fin 256 → Fin 4096) : Hiding.MOpenPub GF 512 (shdSegNS s) 256 256 where
  y := (mPub0 s fs θ rs).y
  π := (mPub0 s fs θ rs).π
  Wre := (mPub0 s fs θ rs).Wre
  Wim := (mPub0 s fs θ rs).Wim
  ρa := (mPub0 s fs θ rs).ρa
  ρb := (mPub0 s fs θ rs).ρb
  x := fun q => (7 : GF) * (rootFp 12).toGF ^ (idx q : ℕ)

section MPub

variable (s : Fin 28) (fs : List Exec.Block.MaskFunctional) (θ : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096)

theorem mPub256_y : (mPub256 s fs θ rs idx).y = fun i : Fin 512 => (rootFp 9).toGF ^ (i : ℕ) := rfl

theorem mPub256_π : (mPub256 s fs θ rs idx).π = fun t => Hiding.mPadPos (shdP_L2_slot_bounds s t).2.2.2 := rfl

theorem mPub256_Wre (idxs : List ℕ) (h : ∀ j ∈ idxs, j < 2 ^ 12) :
    (mPub256 s fs θ rs idx).Wre = (segMOpenPub s fs θ rs idxs h).Wre := rfl

theorem mPub256_Wim (idxs : List ℕ) (h : ∀ j ∈ idxs, j < 2 ^ 12) :
    (mPub256 s fs θ rs idx).Wim = (segMOpenPub s fs θ rs idxs h).Wim := rfl

/-- The sampled points: one per drawn index, `7·ω₁₂^idx`, repeats kept. -/
theorem mPub256_x (q : Fin 256) : (mPub256 s fs θ rs idx).x q = (7 : GF) * (rootFp 12).toGF ^ (idx q : ℕ) := rfl

theorem mPub256_hy : Function.Injective (mPub256 s fs θ rs idx).y := by
  obtain ⟨_, _, hy, _, _, _, _⟩ := shdP_M_pub_facts
  exact hy

theorem mPub256_hsum :
    ∀ j < 2 * 512, ∑ i, (mPub256 s fs θ rs idx).y i ^ j = if j = 0 ∨ j = 512 then (512 : GF) else 0 := by
  obtain ⟨_, _, _, hsum, _, _, _⟩ := shdP_M_pub_facts
  exact hsum

/-- **The pads reach every sampled point**, at ANY index map (repeated indices included). -/
theorem mPub256_hpad : ∀ (t : Fin (shdSegNS s)) (v : Fin 512 → GF), ∃ g : Fin 256 → GF,
    ∀ q, (Lagrange.interpolate Finset.univ (mPub256 s fs θ rs idx).y
      (v - Hiding.placePads ((mPub256 s fs θ rs idx).π t) g)).eval ((mPub256 s fs θ rs idx).x q) = 0 := by
  obtain ⟨_, _, _, _, _, _, hpadAll⟩ := shdP_M_pub_facts
  intro t v
  exact hpadAll (shdP_L2_slot_bounds s t).2.2.2 le_rfl idx v

theorem mPub256_hW
    (hLen : ∀ f ∈ fs, ∀ tm ∈ f.terms, ∃ hlt : tm.1 < shdSegNS s, tm.2.length ≤ shdP_slotMaskLen s ⟨tm.1, hlt⟩) :
    ∀ (t : Fin (shdSegNS s)) (l : Fin 256),
      (mPub256 s fs θ rs idx).Wre t ((mPub256 s fs θ rs idx).π t l) = 0
        ∧ (mPub256 s fs θ rs idx).Wim t ((mPub256 s fs θ rs idx).π t l) = 0 :=
  segMOpenPub_hW s fs (fun f hf tm htm _ => (hLen f hf tm htm).elim fun _ h => h) θ rs [] nil_lt

end MPub

/-! ## 2. Code functionals -/

/-- **Mask functionals realising the code's functional list at `(c, ρ)`**: the three conclusions of
`slotAcc_codeFuns_hW_hlay` (term lengths within the slot mask lengths, one functional per code functional, each
functional's value on the masks is the code functional's). -/
structure CodeFsAt (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (c : Fin (shdSegNS s) → shdP_K)
    (ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K) where
  fs : List Exec.Block.MaskFunctional
  hLen : ∀ f ∈ fs, ∀ tm ∈ f.terms, ∃ hlt : tm.1 < shdSegNS s, tm.2.length ≤ shdP_slotMaskLen s ⟨tm.1, hlt⟩
  hCount : fs.length = (codeFuns (shdSegNS s) (shdSegKind s) (shdSegHosts ν s)).length
  hEach : ∀ (a : (t : Fin (shdSegNS s)) → Hiding.CfsCoeffs shdP_K ((shdP_L2Spec s).n t) ((shdP_L2Spec s).d t))
      (i : Fin (codeFuns (shdSegNS s) (shdSegKind s) (shdSegHosts ν s)).length),
      ((fs[i.val]'(by rw [hCount]; exact i.isLt)).terms.map (Exec.Block.mdot shdP_U (mRowKOf (shdSegNS s)
          (packSegMA s ((a, (fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0)), fun _ => zeroDig))) 512)).sum
        = mfMask c ρ (codeFunsAt (shdSegNS s) (shdSegKind s) (shdSegHosts ν s) i) a

/-- **`CodeFsAt` from `slotAcc_codeFuns_hW_hlay`** at a segment's block parameters (slot kinds and shapes the
segment's, at most `63` sumcheck variables per slot, the hosted lists the host coefficients'), for the code's
functional terms at the drawn challenges `cs` and sumcheck challenges `rhos`. -/
noncomputable def CodeFsAt.ofSlotAcc (s : Fin 28) (P : BlockParams) (ν : ShdHostCoeffs shdP_K)
    (hKind : ∀ t : Fin (shdSegNS s), P.kind t.val = match shdSegKind s t with
      | .standalone => SlotKind.standalone | .priv => SlotKind.priv | .host => SlotKind.host)
    (hShape : ∀ t : Fin (shdSegNS s),
      (Exec.Block.slotShape P t.val).1 + (Exec.Block.slotShape P t.val).2.1 = (shdP_L2Spec s).n t + 1
      ∧ (Exec.Block.slotShape P t.val).2.2 = (shdP_L2Spec s).d t)
    (hN64 : ∀ t : Fin (shdSegNS s), (shdP_L2Spec s).n t + 1 < 64)
    (cs : Fin (shdSegNS s) → Fp2)
    (rhos : Fin (shdSegNS s) → List Fp2)
    (hrhoLen : ∀ t : Fin (shdSegNS s), (rhos t).length = (shdP_L2Spec s).n t + 1)
    (dfs : Fin (shdSegNS s) → SlotDef)
    (hHosted : ∀ t : Fin (shdSegNS s), shdSegKind s t = .host →
      (dfs t).hosted.map (fun hk => (hk.1, hk.2.toK shdP_U))
        = (shdSegHosts ν s t).map (fun p => (p.1.val, p.2))
      ∧ ∀ hk ∈ (dfs t).hosted, hk.1 < t.val)
    (fs : List Exec.Block.MaskFunctional)
    (hFsTerms : fs.map Exec.Block.MaskFunctional.terms =
      (List.finRange (shdSegNS s)).flatMap (fun t =>
        let nd := Exec.Block.slotShape P t.val
        let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (cs t))
        let ev := [(t.val, Cfs.evalWeights (rhos t) nd.2.2)]
        match P.kind t.val with | .standalone => [[(t.val, sw)], ev] | _ => [ev])
      ++ (List.finRange (shdSegNS s)).filterMap (fun t =>
        let nd := Exec.Block.slotShape P t.val
        let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (cs t))
        match P.kind t.val with
        | .host =>
          some ((t.val, sw) :: (dfs t).hosted.map fun hk =>
            (hk.1, (Cfs.sumWeights ((Exec.Block.slotShape P hk.1).1 + (Exec.Block.slotShape P hk.1).2.1)
              (Exec.Block.slotShape P hk.1).2.2).map
                (fun w => w.mul (hk.2.mul (if h : hk.1 < shdSegNS s then cs ⟨hk.1, h⟩ else Fp2.zero)).neg)))
        | _ => none)) :
    CodeFsAt s ν (fun t => (cs t).toK shdP_U) (fun t => vecK shdP_U ((shdP_L2Spec s).n t + 1) (rhos t)) :=
  let h := slotAcc_codeFuns_hW_hlay s P ν hKind hShape hN64 cs rhos hrhoLen dfs hHosted fs hFsTerms
  ⟨fs, h.1, h.2.1, h.2.2⟩

theorem mPub256_hlay (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (c : Fin (shdSegNS s) → shdP_K)
    (ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K) (cf : CodeFsAt s ν c ρ)
    (θ : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096) :
    ∀ a, ∑ t : Fin (shdSegNS s), ∑ j : Fin 512,
        Hiding.fp2 shdP_U (segMaskW s a t true j, segMaskW s a t false j)
          * Hiding.fp2 shdP_U ((mPub256 s cf.fs θ rs idx).Wre t j, (mPub256 s cf.fs θ rs idx).Wim t j)
      = mfComb (θ.toK shdP_U) (codeFunsAt (shdSegNS s) (shdSegKind s) (shdSegHosts ν s)) c ρ a :=
  segMOpenPub_hlay s ν c ρ cf.fs cf.hCount (fun f hf tm htm => (cf.hLen f hf tm htm).fst) cf.hEach θ rs [] nil_lt

/-! ## 3. The public half and the input half of one segment -/

/-- **The public fields of one segment** (functions of the answer vector alone). -/
structure SegPub (s : Fin 28) (ν : ShdHostCoeffs shdP_K) where
  c : Fin (shdSegNS s) → shdP_K
  hc : ∀ t, c t ≠ 0
  ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K
  θ : shdP_K
  P : Hiding.MOpenPub GF 512 (shdSegNS s) 256 256
  hy : Function.Injective P.y
  hsum : ∀ j < 2 * 512, ∑ i, P.y i ^ j = if j = 0 ∨ j = 512 then (512 : GF) else 0
  hW : ∀ t l, P.Wre t (P.π t l) = 0 ∧ P.Wim t (P.π t l) = 0
  hpad : ∀ t (v : Fin 512 → GF), ∃ g : Fin 256 → GF,
    ∀ q, (Lagrange.interpolate Finset.univ P.y (v - Hiding.placePads (P.π t) g)).eval (P.x q) = 0
  hlay : ∀ a : (t : Fin (shdSegNS s)) → Hiding.CfsCoeffs shdP_K ((shdP_L2Spec s).n t) ((shdP_L2Spec s).d t),
    ∑ t, ∑ i : Fin 512, Hiding.fp2 shdP_U (segMaskW s a t true i, segMaskW s a t false i)
        * Hiding.fp2 shdP_U (P.Wre t i, P.Wim t i)
      = mfComb θ (codeFunsAt (shdSegNS s) (shdSegKind s) (shdSegHosts ν s)) c ρ a

/-- **The deployed public half**: the slot challenges `c` (nonzero) and sumcheck challenges `ρ`, the mask
opener's `θ` read through `toK`, and `P = mPub256` at code functionals for `(c, ρ)`, the row coefficients `rs` and the
`256` drawn indices `idx`. -/
noncomputable def SegPub.ofCode {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (c : Fin (shdSegNS s) → shdP_K)
    (hc : ∀ t, c t ≠ 0) (ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K)
    (cf : CodeFsAt s ν c ρ) (θ : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096) : SegPub s ν where
  c := c
  hc := hc
  ρ := ρ
  θ := θ.toK shdP_U
  P := mPub256 s cf.fs θ rs idx
  hy := mPub256_hy s cf.fs θ rs idx
  hsum := mPub256_hsum s cf.fs θ rs idx
  hW := mPub256_hW s cf.fs θ rs idx cf.hLen
  hpad := mPub256_hpad s cf.fs θ rs idx
  hlay := mPub256_hlay s ν c ρ cf θ rs idx

theorem SegPub.ofCode_P {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (c : Fin (shdSegNS s) → shdP_K)
    (hc : ∀ t, c t ≠ 0) (ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K)
    (cf : CodeFsAt s ν c ρ) (θ : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096) :
    (SegPub.ofCode c hc ρ cf θ rs idx).P = mPub256 s cf.fs θ rs idx := rfl

/-- The fallback opening: zero weights, one repeated sampled column. -/
noncomputable def pubIdleP (s : Fin 28) : Hiding.MOpenPub GF 512 (shdSegNS s) 256 256 where
  y := fun i => (rootFp 9).toGF ^ (i : ℕ)
  π := fun t => Hiding.mPadPos (shdP_L2_slot_bounds s t).2.2.2
  Wre := fun _ _ => 0
  Wim := fun _ _ => 0
  ρa := fun _ _ => (0, 0)
  ρb := fun _ => (0, 0)
  x := fun _ => (7 : GF) * (rootFp 12).toGF ^ ((0 : Fin 4096) : ℕ)

private theorem fp2_zero_zero : Hiding.fp2 shdP_U ((0 : GF), (0 : GF)) = 0 := by
  simp only [Hiding.fp2, map_zero, mul_zero, add_zero]

/-- **The fallback public half** (answer vectors the deployed run refuses): `c = 1`, `ρ = 0`, `θ = 0`, zero
weights; `hlay` is `0 = mfComb 0 .. = 0`. -/
noncomputable def SegPub.idle (s : Fin 28) (ν : ShdHostCoeffs shdP_K) : SegPub s ν where
  c := fun _ => 1
  hc := fun _ => one_ne_zero
  ρ := fun _ _ => 0
  θ := 0
  P := pubIdleP s
  hy := by
    obtain ⟨_, _, hy, _, _, _, _⟩ := shdP_M_pub_facts
    exact hy
  hsum := by
    obtain ⟨_, _, _, hsum, _, _, _⟩ := shdP_M_pub_facts
    exact hsum
  hW := fun _ _ => ⟨rfl, rfl⟩
  hpad := by
    obtain ⟨_, _, _, _, _, _, hpadAll⟩ := shdP_M_pub_facts
    intro t v
    exact hpadAll (shdP_L2_slot_bounds s t).2.2.2 le_rfl (fun _ => (0 : Fin 4096)) v
  hlay := by
    intro a
    have hR : mfComb (0 : shdP_K) (codeFunsAt (shdSegNS s) (shdSegKind s) (shdSegHosts ν s))
        (fun _ => (1 : shdP_K)) (fun _ _ => (0 : shdP_K)) a = 0 := by
      unfold mfComb
      exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (Nat.succ_ne_zero _), zero_mul]
    rw [hR]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
    show _ * Hiding.fp2 shdP_U ((0 : GF), (0 : GF)) = 0
    rw [fp2_zero_zero, mul_zero]

/-- **The input fields of one segment** at the public sumcheck challenges `ρ`. -/
structure SegInp (s : Fin 28) (ν : ShdHostCoeffs shdP_K)
    (ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K)
    (Dt Ω₁ V₁ : Type) (X₁ : Dt → Ω₁ → V₁) where
  f : Dt → Ω₁ → (t : Fin (shdSegNS s)) → (Fin ((shdP_L2Spec s).n t + 1) → shdP_K) → shdP_K
  hf : ∀ e ω₁ t, Sound.IndDegLE ((shdP_L2Spec s).d t) (f e ω₁ t)
  hstd : ∀ e ω₁ t, shdSegKind s t = .standalone → Sound.cubeSum (f e ω₁ t) = 0
  T : (t : Fin (shdSegNS s)) → V₁ → shdP_K
  hterm : ∀ e ω₁ t, f e ω₁ t (ρ t) = T t (X₁ e ω₁)
  hsumH : ∀ e ω₁ t, shdSegKind s t = .host →
    Sound.cubeSum (f e ω₁ t) = ((shdSegHosts ν s t).map (fun p => p.2 * Sound.cubeSum (f e ω₁ p.1))).sum

private theorem cubeSum_zeroFn {n : ℕ} : Sound.cubeSum (fun _ : Fin n → shdP_K => (0 : shdP_K)) = 0 := by
  unfold Sound.cubeSum
  exact Finset.sum_const_zero

/-- **The fallback input half**: `f = 0`, `T = 0`; it exists at every `ρ` and every input type. -/
noncomputable def SegInp.idle {s : Fin 28} {ν : ShdHostCoeffs shdP_K}
    {ρ : (t : Fin (shdSegNS s)) → Fin ((shdP_L2Spec s).n t + 1) → shdP_K}
    {Dt Ω₁ V₁ : Type} {X₁ : Dt → Ω₁ → V₁} : SegInp s ν ρ Dt Ω₁ V₁ X₁ where
  f := fun _ _ _ _ => 0
  hf := fun _ _ _ _ _ => ⟨0, by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _,
    fun _ => by rw [Polynomial.eval_zero]⟩
  hstd := fun _ _ _ _ => cubeSum_zeroFn
  T := fun _ _ => 0
  hterm := fun _ _ _ => rfl
  hsumH := fun _ _ t _ => by
    simp only [cubeSum_zeroFn, mul_zero]
    generalize shdSegHosts ν s t = l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih, add_zero]

/-! ## 4. The segment constructor, the fallback and the per-answer-vector choice -/

private theorem gf512_ne : (512 : GF) ≠ 0 := by
  obtain ⟨_, h, _⟩ := shdP_M_pub_facts
  exact h

/-- **One segment's Level-2 data** from a public half and an input half at its `ρ`. -/
noncomputable def segL2 {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (pub : SegPub s ν) {Dt Ω₁ V₁ : Type}
    {X₁ : Dt → Ω₁ → V₁} (inp : SegInp s ν pub.ρ Dt Ω₁ V₁ X₁) :
    ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256 where
  hd t := (shdP_L2_slot_bounds s t).1
  hdc t := (shdP_L2_slot_bounds s t).2.2.1
  c := pub.c
  hc := pub.hc
  ρ := pub.ρ
  f := inp.f
  hf := inp.hf
  hstd := inp.hstd
  T := inp.T
  hterm := inp.hterm
  hsumH := inp.hsumH
  θ := pub.θ
  P := pub.P
  hm := by show 0 < 512; omega
  hmF := gf512_ne
  hy := pub.hy
  hsum := pub.hsum
  hW := pub.hW
  hpad := pub.hpad
  w := segMaskW s
  hlay := pub.hlay

/-- The view of `segL2`: the masked slot views at the public half's challenges and the input half's polynomials,
the `M` opening view at `P`, the `M` salts. -/
theorem segL2_view {s : Fin 28} {ν : ShdHostCoeffs shdP_K} (pub : SegPub s ν) {Dt Ω₁ V₁ : Type}
    {X₁ : Dt → Ω₁ → V₁} (inp : SegInp s ν pub.ρ Dt Ω₁ V₁ X₁) (e : Dt) (ω₁ : Ω₁)
    (ω₂ : SegL2Coins GF shdP_K (shdP_L2Spec s)) :
    (segL2 pub inp).view e ω₁ ω₂ =
      ((fun t => slotView (maskedOfKind (shdSegKind s t))
          (honestCo ((shdP_L2Spec s).d t) ((shdP_L2Spec s).n t) (inp.f e ω₁ t) (pub.ρ t)) (pub.c t) (pub.ρ t)
          (ω₂.1.1 t),
        Hiding.mOpenView (7 : GF) pub.P (by show 0 < 512; omega) (segMaskW s ω₂.1.1) ω₂.1.2), ω₂.2) := rfl

/-- **The fallback segment data**: idle public and input halves. -/
noncomputable def segIdle (s : Fin 28) (ν : ShdHostCoeffs shdP_K) (Dt Ω₁ V₁ : Type) (X₁ : Dt → Ω₁ → V₁) :
    ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256 :=
  segL2 (SegPub.idle s ν) SegInp.idle

/-- **One segment's data at an answer vector**: the actual data where `good` holds, the fallback elsewhere. -/
noncomputable def segPick {s : Fin 28} {ν : ShdHostCoeffs shdP_K} {Dt Ω₁ V₁ : Type} {X₁ : Dt → Ω₁ → V₁}
    (good : Prop)
    (act : good →
      ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256) :
    ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256 :=
  @dite _ good (Classical.propDecidable good) act (fun _ => segIdle s ν Dt Ω₁ V₁ X₁)

theorem segPick_pos {s : Fin 28} {ν : ShdHostCoeffs shdP_K} {Dt Ω₁ V₁ : Type} {X₁ : Dt → Ω₁ → V₁}
    {good : Prop}
    (act : good →
      ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256)
    (h : good) : segPick good act = act h := by
  unfold segPick
  rw [dite_eq_left h]

theorem segPick_neg {s : Fin 28} {ν : ShdHostCoeffs shdP_K} {Dt Ω₁ V₁ : Type} {X₁ : Dt → Ω₁ → V₁}
    {good : Prop}
    (act : good →
      ShdSegL2Data GF shdP_K Dt Ω₁ V₁ X₁ (shdSegKind s) (shdSegHosts ν s) shdP_U (7 : GF) (shdP_L2Spec s) 256)
    (h : ¬ good) : segPick good act = segIdle s ν Dt Ω₁ V₁ X₁ := by
  unfold segPick
  rw [dite_eq_right h]

/-! ## 5. The 28-segment family -/

section Fam

variable {Vs : Unit → Type} {Dts : ℕ → Type} {Ω₁ V₁ : (W : Unit) → Vs W → Type}

/-- **The 28-segment Level-2 family** at every answer vector and verdict: at `v` with `good W v`, segment `s` is
`segL2 (pub W v h s) (inp W v h verdict s)`; elsewhere the fallback. Nothing here needs an element of `Dts verdict`. -/
noncomputable def d2Fam (X₁ : (W : Unit) → (v : Vs W) → (verdict : ℕ) → Dts verdict → Ω₁ W v → V₁ W v)
    (ν : (W : Unit) → Vs W → ShdHostCoeffs shdP_K) (good : (W : Unit) → Vs W → Prop)
    (pub : (W : Unit) → (v : Vs W) → good W v → (s : Fin 28) → SegPub s (ν W v))
    (inp : (W : Unit) → (v : Vs W) → (h : good W v) → (verdict : ℕ) → (s : Fin 28) →
      SegInp s (ν W v) (pub W v h s).ρ (Dts verdict) (Ω₁ W v) (V₁ W v) (X₁ W v verdict))
    (W : Unit) (v : Vs W) (verdict : ℕ) (s : Fin 28) :
    ShdSegL2Data GF shdP_K (Dts verdict) (Ω₁ W v) (V₁ W v) (X₁ W v verdict) (shdSegKind s)
      (shdSegHosts (ν W v) s) shdP_U (7 : GF) (shdP_L2Spec s) 256 :=
  segPick (good W v) (fun h => segL2 (pub W v h s) (inp W v h verdict s))

end Fam

/-! ## 6. The family at `ZkSDAsm.dPartA_of`'s `D2` type -/

section Asm

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB jNativeTwoLevelSaltB_hHV)
open ZK60.Lib.SegmentRun.JPrivacy.B1Witness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit (JDeployedB1WitnessSA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA bPartA)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes jHdrShapeBytes jHdrParamsBytes jHdrChunkBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hdrLensS hL_of_domS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm (DPartA)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill)
open ZK60.Lib.SegmentRun.JPrivacy.B1Shear (basePad)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (execTerminals)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (liftB padsCoinsVia)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide)

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`D2` at the exact type `ZkSDAsm.dPartA_of` takes** (so `ZkSAsm.DPartA.D2`'s): the 28-segment family `d2Fam` at
the tower side's Level-1 view, the host coefficients `astHostCoeffs (hdOf W v)` and the fixed count `astQs s = 256`.
`good` is a condition on the answer vector alone; `pub` gives the public halves where it holds and `inp` the input
halves at their `ρ`. -/
noncomputable def d2A
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (S : TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R))
    (hdOf : (W : Unit) → (Fin (B.FM W).k → Dig) → HostDraws)
    (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
      JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs)
    (good : (W : Unit) → (Fin (B.FM W).k → Dig) → Prop)
    (pub : (W : Unit) → (v : Fin (B.FM W).k → Dig) → good W v → (s : Fin 28) → SegPub s (astHostCoeffs (hdOf W v)))
    (inp : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (h : good W v) → (verdict : ℕ) → (s : Fin 28) →
      SegInp s (astHostCoeffs (hdOf W v)) (pub W v h s).ρ (AdmissibleFor R verdict)
        (JNativeL1Coins jInstalledEpSpec (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
          (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k)))
        (JNativeL1View jInstalledEpSpec astKs (astJointRung (S.jdOf W v)) (fun k => astBlkRung (S.bdOf W v k)))
        (S.D1 ep W v verdict).view) :
    (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
      ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
        (JNativeL1Coins jInstalledEpSpec (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
          (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k)))
        (JNativeL1View jInstalledEpSpec astKs (astJointRung (S.jdOf W v)) (fun k => astBlkRung (S.bdOf W v k)))
        (S.D1 ep W v verdict).view (shdSegKind s) (shdSegHosts (astHostCoeffs (hdOf W v)) s) shdP_U (7 : GF)
        (shdP_L2Spec s) (astQs s) :=
  d2Fam (Vs := fun W => Fin (B.FM W).k → Dig) (Dts := AdmissibleFor R)
    (Ω₁ := fun W v => JNativeL1Coins jInstalledEpSpec (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
      (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k)))
    (V₁ := fun W v =>
      JNativeL1View jInstalledEpSpec astKs (astJointRung (S.jdOf W v)) (fun k => astBlkRung (S.bdOf W v k)))
    (fun W v verdict => (S.D1 ep W v verdict).view) (fun W v => astHostCoeffs (hdOf W v)) good pub inp

end Asm

/-! ## 7. Non-vacuity -/

/-- Premise: the index map repeats ONE column `256` times. Honest: the opening's pad lemma holds at every segment,
slot and message, and idle segment data exist over an EMPTY input type at every segment. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 256 → Fin 4096
  premises idx := ∀ q, idx q = 0
  honestAccepts idx :=
    (∀ (s : Fin 28) (t : Fin (shdSegNS s)) (v : Fin 512 → GF), ∃ g : Fin 256 → GF,
      ∀ q, (Lagrange.interpolate Finset.univ (mPub256 s [] Fp2.zero [] idx).y
        (v - Hiding.placePads ((mPub256 s [] Fp2.zero [] idx).π t) g)).eval ((mPub256 s [] Fp2.zero [] idx).x q) = 0)
    ∧ ∀ s : Fin 28, Nonempty (ShdSegL2Data GF shdP_K Empty Unit Unit (fun _ _ => ()) (shdSegKind s)
        (shdSegHosts (⟨fun _ _ _ => 0, 0, 0⟩ : ShdHostCoeffs shdP_K) s) shdP_U (7 : GF) (shdP_L2Spec s) 256)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, fun _ => rfl, fun s t v => mPub256_hpad s [] Fp2.zero [] _ t v,
    fun s => ⟨segIdle s _ Empty Unit Unit _⟩⟩

/-- **Failure control (fixed count)**: the deduplicated column count of the earlier W16R2 opener is NOT `256` at an
index list that repeats one column, so the fixed count `astQs s = 256` needs the deployed opener's undeduplicated
columns (`mPub256`). -/
theorem nonVacuity_discriminates : (nodupCols (List.replicate 256 0)).length ≠ 256 := by decide

/-- **Failure control (fallback)**: a zero slot challenge cannot serve as `c`. -/
theorem nonVacuity_zero_challenge :
    ¬ ∀ t : Fin (shdSegNS ⟨0, by decide⟩), (fun _ => (0 : shdP_K)) t ≠ 0 :=
  fun h => h ⟨0, by decide⟩ rfl

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub
