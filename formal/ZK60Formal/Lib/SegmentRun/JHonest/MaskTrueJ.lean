/-
The `mTrue` part of item 3 (cursor clauses), one slot at a time, at J's installed slot data after the FINDING 6 model
correction (`ConcreteSlots.committedMaskWords` reads the `M` rows' values).

* `FTrue S R mf`: the functional's terms name masks below `S` and its value is the sum of its terms' `Block.mdot` on the
  row table `R` (the legacy `mTrue_terms_mdot` form). `AccTrue S R acc`: every functional of `acc.fs ++ acc.hostFs`.
* `jMask_mkMTable`: at an honest table `mkMTable S a ..` J's slot mask polynomial is the legacy
  `Link.maskPoly (mRowKOf S a)` (the corrected words are `mRowKOf`, `MaskWordsBridge.committedMaskWords_mkMTable`).
* `slotProve_congr`: `slotProve` reads its slot data only at its own slot.
* `slot_accTrue`: one honest slot of `ConcreteSlots.slotData` at `M = mkMTable S a ..` keeps `AccTrue`, given the slot's
  arithmetic (the inputs of `SlotArithJ`'s `SlotSum`: the individual degree of `jF`, the hosted claimed sum) and the
  canonical circuit output `(df.poly vals).Canon`, plus the public shape bounds of the slot and of its hosted slots.
  The standalone / host sum functionals hold by `mTrue_sumWeights_eq`; the eval functional by the sumcheck terminal
  (`scVerify_honest`, `Slot.terminal_iff`) and `mTrue_evalWeights_eq`.
* `mTrue_of_accTrue`: `AccTrue` of a stage's final accumulator IS the `mTrue` conjunct of `CursorJ.HonestCursorJ`.
* `own_terms_eq`: at a selected slot whose plane is the schedule's (`ConcreteSlots.scheduledPlane_agrees`),
  `OwnedSlot.ownSlotData` writes the terminal word `slotData` already wrote.
* `proveLoop_accTrue`: J's slot loop (`OwnedSchedule.proveLoop` on `loopD`, the data `NativeWiring.algorithms` builds
  at `M = mkMTable S a ..`) keeps `AccTrue` under `LoopMaskArith`: at every reachable cursor, the slot's public shape
  bounds (`ShapeOk`) and `SlotMaskArith` at the pair the slot uses.

`SlotMaskArith` (plan for its instance at J): `deg` and `claimed` are the same per-slot facts `SlotArithJ` reduces
`LoopArithmetic` to (individual degree of `jF`; the claimed sum: by construction for a private slot, `slotSum_priv`; a
vanishing cube sum for a standalone slot; the hosted identity for a host slot); `polyCanon` is planned from the circuit
polynomials' `Fp2` operations returning canonical words (not yet checked); `hosted` and `ShapeOk` are closed public evaluations like
`SlotArithJ`'s degree bounds. They are discharged together with `LoopArithmetic`.

Non-vacuity: `AccTrue` holds at the empty accumulator, and the one-term functional with value `1` is `FTrue` on the
all-ones rows; failure fixture: with value `0` it is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.MaskWordsBridge
import ZK60Formal.Lib.SegmentRun.JHonest.SlotArithJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.MaskTrueJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ

/-! ## 1. The invariant -/

/-- A functional is true on the row table `R` (row width `512`) for `S` masks. -/
def FTrue (S : ℕ) (R : ℕ → ℕ → shdP_K) (mf : Block.MaskFunctional) : Prop :=
  (∀ t ∈ mf.terms, t.1 < S) ∧ mf.value.toK shdP_U = (mf.terms.map (Block.mdot shdP_U R 512)).sum

/-- Every functional of the accumulator is true. -/
def AccTrue (S : ℕ) (R : ℕ → ℕ → shdP_K) (acc : Acc) : Prop :=
  ∀ mf ∈ acc.fs ++ acc.hostFs, FTrue S R mf

theorem accTrue_empty (S : ℕ) (R : ℕ → ℕ → shdP_K) : AccTrue S R {} := by
  intro mf hmf
  simp at hmf

/-! ## 2. The mask polynomial at an honest table -/

section Mask

variable (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- J's slot mask on `mkMTable` is the legacy mask polynomial on `mRowKOf`. -/
theorem jMask_mkMTable (P : BlockParams) (s : ℕ) (hs : s < S) (hW : slotN P s * slotD P s + 2 ≤ 512)
    (x : Fin (slotN P s) → shdP_K) :
    jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s x = Link.maskPoly (mRowKOf S a) s (slotN P s) (slotD P s) x := by
  unfold jMask
  have hw : ConcreteSlots.committedMaskWords shdP_U (mkMTable S a bRe bIm uRe uIm salts) =
      MaskWordsBridge.evalMaskWords shdP_U MaskWordsBridge.omegaK (mkMTable S a bRe bIm uRe uIm salts) := by
    funext s' j
    exact MaskWordsBridge.committedMaskWords_eq_evalMaskWords _ s' j
  rw [hw]
  exact MaskWordsBridge.maskPoly_evalMaskWords S a bRe bIm uRe uIm salts s _ _ hs hW x

end Mask

/-! ## 3. `slotProve` reads its data only at its slot -/

theorem slotProve_congr (H : HIn → Dig) (P : BlockParams) (D₁ D₂ : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (h1 : D₁.scalar s = D₂.scalar s) (h2 : D₁.strat s = D₂.strat s) (h3 : D₁.terms s = D₂.terms s) :
    slotProve H P D₁ s hist acc t = slotProve H P D₂ s hist acc t := by
  unfold slotProve slotRho slotSP
  rw [h1, h2, h3]

/-! ## 4. The hosted terms -/

/-- The hosted terms' `mdot` sum is minus the hosted part of the host scalar. -/
theorem hosted_mdot (S : ℕ) (a : Fin S → Fin 512 → Fp2) (P : BlockParams) (cs : List Fp2) :
    ∀ (L : List (ℕ × Fp2)),
      (∀ hk ∈ L, 0 < slotN P hk.1 ∧ slotN P hk.1 < 64 ∧ slotN P hk.1 * slotD P hk.1 + 2 ≤ 512) →
      ((L.map (fun hk => (hk.1, (Cfs.sumWeights ((slotShape P hk.1).1 + (slotShape P hk.1).2.1)
          (slotShape P hk.1).2.2).map (fun w => w.mul (hk.2.mul (cs.getD hk.1 Fp2.zero)).neg)))).map
          (Block.mdot shdP_U (mRowKOf S a) 512)).sum =
        -(L.map (fun hk => hk.2.toK shdP_U * (cs.getD hk.1 Fp2.zero).toK shdP_U *
          cubeSum (Link.maskPoly (mRowKOf S a) hk.1 (slotN P hk.1) (slotD P hk.1)))).sum
  | [], _ => by simp
  | hk :: L, hb => by
    have ih := hosted_mdot S a P cs L (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    obtain ⟨h0, h64, hW⟩ := hb hk List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have h1 := mTrue_sumWeights_eq S a hk.1 (slotN P hk.1) (slotD P hk.1) h0 h64 hW
      (hk.2.mul (cs.getD hk.1 Fp2.zero)).neg
    rw [h1, Fp2.toK_neg shdP_U _ (Fp2.canon_mul _ _), Fp2.toK_mul shdP_U shdP_hU]
    ring

/-! ## 5. One slot keeps `AccTrue` -/

section Slot

variable (H : HIn → Dig) (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- J's installed slot data at an honest mask table. -/
noncomputable abbrev sdJ : SlotData P :=
  ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair

/-- **The per-slot inputs** of `slot_accTrue` at a definition `df` and challenge `c`. -/
structure SlotMaskArith (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) : Prop where
  deg : IndDegLE (slotD P s) (jF shdP_U shdP_hbij P assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair
    s hist df c)
  claimed : ∀ claimed, hostedSum acc.scalars ((sdJ P assign select plane pair S a bRe bIm uRe uIm salts).scalar
      s hist acc df c) df.hosted = .ok claimed →
    claimed.Canon ∧ claimed.toK shdP_U = cubeSum (jF shdP_U shdP_hbij P assign select plane
      (mkMTable S a bRe bIm uRe uIm salts) pair s hist df c)
  polyCanon : ∀ vals, (df.poly vals).Canon
  hosted : ∀ hk ∈ df.hosted, hk.1 < S ∧ 0 < slotN P hk.1 ∧ slotN P hk.1 < 64 ∧ slotN P hk.1 * slotD P hk.1 + 2 ≤ 512

/-- The slot polynomial at the honest challenges is the circuit's value on the terminal words. -/
theorem slotPolynomial_at (s : ℕ) (hist : Hist) (df : SlotDef) (rho : List Fp2) (vals : List Fp2)
    (hlen : rho.length = slotN P s) (hcan : ∀ x ∈ rho, x.Canon)
    (htab : tabVals (oneMinusProd (rho.drop (slotShape P s).1)) (rho.take (slotShape P s).1)
      (ConcreteSlots.privateWords shdP_U shdP_hbij P (assign hist) (select s) plane pair df
        (rho.take (slotShape P s).1) (rho.drop (slotShape P s).1)) df.tabs 0 = .ok vals) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df
      (vecK shdP_U (slotN P s) rho) = (df.poly vals).toK shdP_U := by
  unfold ConcreteSlots.slotPolynomial
  have hw : stgWords shdP_U shdP_hbij (vecK shdP_U (slotN P s) rho) = rho :=
    stgWords_toK shdP_U shdP_hbij shdP_hU rho hcan (slotN P s) hlen
  dsimp only
  rw [hw, htab]

/-- The functionals a slot adds. -/
theorem mem_slotAcc (s : ℕ) (acc : Acc) (df : SlotDef) (c sc g : Fp2) (rho terms : List Fp2)
    (mf : Block.MaskFunctional)
    (h : mf ∈ (slotAcc P s acc df c sc g rho terms).fs ++ (slotAcc P s acc df c sc g rho terms).hostFs) :
    mf ∈ acc.fs ++ acc.hostFs ∨ mf = ⟨[(s, Cfs.evalWeights rho (slotShape P s).2.2)], g⟩ ∨
      (P.kind s = .standalone ∧ mf = ⟨[(s, (Cfs.sumWeights ((slotShape P s).1 + (slotShape P s).2.1)
        (slotShape P s).2.2).map (fun w => w.mul c))], sc⟩) ∨
      (P.kind s = .host ∧ mf = ⟨(s, (Cfs.sumWeights ((slotShape P s).1 + (slotShape P s).2.1)
        (slotShape P s).2.2).map (fun w => w.mul c)) :: df.hosted.map (fun hk =>
          (hk.1, (Cfs.sumWeights ((slotShape P hk.1).1 + (slotShape P hk.1).2.1) (slotShape P hk.1).2.2).map
            (fun w => w.mul (hk.2.mul (acc.cs.getD hk.1 Fp2.zero)).neg))), sc⟩) := by
  cases hk : P.kind s <;> simp only [slotAcc, hk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    reduceCtorEq, false_and, true_and] at h ⊢ <;> tauto

/-- **One honest slot of J's installed data keeps `AccTrue`** at an honest mask table. -/
theorem slot_accTrue (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (sp : SlotProof) (r : SlotRec) (acc' : Acc)
    (t' : Tr) (hs : s < S) (hN0 : 0 < slotN P s) (hN64 : slotN P s < 64) (hW : slotN P s * slotD P s + 2 ≤ 512)
    (hd : 1 ≤ slotD P s) (hdp : slotD P s < gP)
    (hA : ∀ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      SlotMaskArith P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df (slotC H P s t))
    (hinv : AccTrue S (mRowKOf S a) acc)
    (hp : slotProve H P (sdJ P assign select plane pair S a bRe bIm uRe uIm salts) s hist acc t =
      .ok (sp, r, acc', t')) :
    AccTrue S (mRowKOf S a) acc' := by
  have hG : ∀ s', s' < S → slotN P s' * slotD P s' + 2 ≤ 512 →
      cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s') =
        cubeSum (Link.maskPoly (mRowKOf S a) s' (slotN P s') (slotD P s')) := fun s' h1 h2 =>
    congrArg cubeSum (funext (jMask_mkMTable S a bRe bIm uRe uIm salts P s' h1 h2))
  unfold slotProve at hp
  split at hp
  · cases hp
  · rename_i df hdef
    split_ifs at hp with hcZ hes
    cases hchk : slotDefChecks P s acc df with
    | error _ => simp [hchk] at hp
    | ok _ =>
      cases hhost : hostedSum acc.scalars
          (slotSP H P (sdJ P assign select plane pair S a bRe bIm uRe uIm salts) s hist acc t df).scalar
          df.hosted with
      | error _ => simp [hchk, hhost] at hp
      | ok claimed =>
        cases htab : tabVals (oneMinusProd ((slotRho H P (sdJ P assign select plane pair S a bRe bIm uRe uIm salts)
              s hist acc t df).drop (slotShape P s).1))
            ((slotRho H P (sdJ P assign select plane pair S a bRe bIm uRe uIm salts) s hist acc t df).take
              (slotShape P s).1)
            (slotSP H P (sdJ P assign select plane pair S a bRe bIm uRe uIm salts) s hist acc t df).terms
            df.tabs 0 with
        | error _ => simp [hchk, hhost, htab] at hp
        | ok vals =>
          simp only [hchk, hhost, htab, Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, -, rfl, -⟩ := hp
          obtain ⟨hdeg, hcl, hpolyCan, hhosted⟩ := hA df hdef
          set D := sdJ P assign select plane pair S a bRe bIm uRe uIm salts with hD
          set c := slotC H P s t with hc
          set rhoFull := slotRho H P D s hist acc t df with hrho
          set fin := scFinalExec (slotSP H P D s hist acc t df).rounds rhoFull claimed with hfin
          have hcCan : c.Canon := canon_challengeFp2Of _
          have hcNe : c ≠ Fp2.zero := fun h0 => hcZ (by rw [h0]; rfl)
          obtain ⟨hclCan, hclVal⟩ := hcl claimed hhost
          obtain ⟨fin', hscV, hfin'Val, -⟩ := scVerify_honest shdP_U H shdP_hU hd hdp (slotN P s)
            (D.strat s hist acc df c) _ hdeg (honestW_honest shdP_U shdP_hbij _ _ _) claimed hclCan hclVal
            (slotT4 H P s t (D.scalar s hist acc df c))
          have hfinEq : fin' = fin :=
            (scVerify_fin_eq H claimed (slotD P s) (slotN P s) hd _ _ fin' _ hscV).1
          have hrhoLen : rhoFull.length = slotN P s := by
            show (scChal H (scProve H (slotN P s) _ _).1 _).1.length = slotN P s
            rw [scChal_length]
            exact scProve_length _ _ _ _
          have hrhoCan : ∀ x ∈ rhoFull, x.Canon := scChal_canon H _ _
          have hpoly := slotPolynomial_at P assign select plane pair s hist df rhoFull vals hrhoLen hrhoCan htab
          have hfinJ : fin.toK shdP_U = jF shdP_U shdP_hbij P assign select plane
              (mkMTable S a bRe bIm uRe uIm salts) pair s hist df c (vecK shdP_U (slotN P s) rhoFull) := by
            rw [← hfinEq]
            exact hfin'Val
          have hfinToK : fin.toK shdP_U = (df.poly vals).toK shdP_U +
              c.toK shdP_U * Link.maskPoly (mRowKOf S a) s (slotN P s) (slotD P s) (vecK shdP_U (slotN P s) rhoFull) := by
            rw [hfinJ, ← hpoly, ← jMask_mkMTable S a bRe bIm uRe uIm salts P s hs hW]
            rfl
          have hgVal : (Slot.gValW fin (df.poly vals) c).toK shdP_U =
              Link.maskPoly (mRowKOf S a) s (slotN P s) (slotD P s) (vecK shdP_U (slotN P s) rhoFull) :=
            (Slot.terminal_iff shdP_U shdP_hU fin (df.poly vals) c (canon_scFinalExec _ _ _ hclCan) (hpolyCan vals)
              hcCan hcNe _).mpr hfinToK
          intro mf hmf
          rcases mem_slotAcc P s acc df c _ _ rhoFull _ mf hmf with hold | rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
          · exact hinv mf hold
          · refine ⟨fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact hs, ?_⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact hgVal.trans
              (mTrue_evalWeights_eq S a s (slotN P s) (slotD P s) hN0 rhoFull hrhoLen hW).symm
          · refine ⟨fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact hs, ?_⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hsc : (slotSP H P D s hist acc t df).scalar.toK shdP_U =
                c.toK shdP_U * cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s) := by
              unfold slotSP
              rw [hD]
              dsimp only [sdJ, ConcreteSlots.slotData, polySlotData]
              rw [toK_ofK, hk]
              rfl
            rw [hsc, hG s hs hW]
            exact (mTrue_sumWeights_eq S a s (slotN P s) (slotD P s) hN0 hN64 hW c).symm
          · refine ⟨fun x hx => ?_, ?_⟩
            · simp only [List.mem_cons, List.mem_map] at hx
              rcases hx with hx | ⟨hk', hmem, rfl⟩
              · rw [hx]; exact hs
              · exact (hhosted hk' hmem).1
            · have hsc : (slotSP H P D s hist acc t df).scalar.toK shdP_U =
                  c.toK shdP_U * cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s) -
                    (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
                      cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) hk.1)).sum := by
                unfold slotSP
                rw [hD]
                dsimp only [sdJ, ConcreteSlots.slotData, polySlotData]
                rw [toK_ofK, hk]
                rfl
              have hmap : (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
                    cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) hk.1)) =
                  df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
                    cubeSum (Link.maskPoly (mRowKOf S a) hk.1 (slotN P hk.1) (slotD P hk.1)) := by
                refine List.map_congr_left fun hk' hmem => ?_
                obtain ⟨h1, -, -, h4⟩ := hhosted hk' hmem
                rw [hG hk'.1 h1 h4]
              rw [hsc, hmap, hG s hs hW, List.map_cons, List.sum_cons,
                hosted_mdot S a P acc.cs df.hosted (fun hk' hmem => (hhosted hk' hmem).2),
                mTrue_sumWeights_eq S a s (slotN P s) (slotD P s) hN0 hN64 hW c]
              ring

end Slot

/-! ## 6. The bridge to the `mTrue` conjunct -/

/-- `AccTrue` at an honest table gives the `mTrue` conjunct of `HonestCursorJ`'s post-loop facts. -/
theorem mTrue_of_accTrue (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)
    (acc : Acc) (h : AccTrue S (mRowKOf S a) acc) :
    ∀ j : Fin ((acc.fs ++ acc.hostFs).map toMF).length,
      (((acc.fs ++ acc.hostFs).map toMF).get j).value.toK shdP_U =
        mTrue (algebraMap GF shdP_K (rootFp 9).toGF) (wtOf shdP_U ((acc.fs ++ acc.hostFs).map toMF) S)
          (mA shdP_U (mkMTable S a bRe bIm uRe uIm salts) S) j := by
  intro i
  have hmem := List.getElem_mem (l := acc.fs ++ acc.hostFs) (n := i.val) (by simpa using i.isLt)
  have hget : ((acc.fs ++ acc.hostFs).map toMF).get i
      = toMF ((acc.fs ++ acc.hostFs)[i.val]'(by simpa using i.isLt)) := by
    rw [List.get_eq_getElem, List.getElem_map]
  unfold mTrue wtOf
  rw [hget]
  obtain ⟨hlt, hv⟩ := h _ hmem
  exact hv.trans (mTrue_terms_mdot S a bRe bIm uRe uIm salts _ _ hlt).symm

/-! ## 7. J's step functions keep `AccTrue` -/

theorem accTrue_congr (S : ℕ) (R : ℕ → ℕ → shdP_K) (acc acc' : Acc) (h1 : acc'.fs = acc.fs)
    (h2 : acc'.hostFs = acc.hostFs) (h : AccTrue S R acc) : AccTrue S R acc' := by
  unfold AccTrue
  rw [h1, h2]
  exact h

/-- `jStSlotProve` is `slotProve` with the claims replaced. -/
theorem jStSlotProve_acc (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok out) :
    ∃ sp r acc' t', slotProve H P D s hist acc t = .ok (sp, r, acc', t') ∧ out.2.2.1.fs = acc'.fs ∧
      out.2.2.1.hostFs = acc'.hostFs := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨sp₁, r₁, a₁, t₁, hslot, rfl, rfl⟩

/-! ## 8. The selected slot reads the same terminal words -/

/-- At a selected slot whose plane is the schedule's, `ownSlotData` writes the word `slotData` already wrote. -/
theorem own_terms_eq (Q : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (sel : ℕ → Option Lane)
    (planeF : Lane → List Fp) (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF)
    (salts : ℕ → Dig) (lane : Lane) (pair : Fp2) (s : ℕ) (hsel : sel s = some lane) :
    (OwnedSlot.ownSlotData Q (fun pr => sdJ Q assign sel planeF pr S a bRe bIm uRe uIm salts) lane (planeF lane)
      pair).terms s = (sdJ Q assign sel planeF pair S a bRe bIm uRe uIm salts).terms s := by
  funext hist acc df c full
  have hpw : (sdJ Q assign sel planeF pair S a bRe bIm uRe uIm salts).terms s hist acc df c full =
      ConcreteSlots.patchSelected (some lane) planeF pair df.tabs (full.take (slotShape Q s).1)
        (full.drop (slotShape Q s).1) (stgPrivVals shdP_U shdP_hbij Q (assign hist) (full.take (slotShape Q s).1)
          (full.drop (slotShape Q s).1) df.tabs) := by
    show ConcreteSlots.patchSelected (sel s) planeF pair df.tabs _ _ _ = _
    rw [hsel]
  simp only [OwnedSlot.ownSlotData]
  rw [hpw]
  unfold ConcreteSlots.patchSelected
  cases h1 : OwnedSlot.selectedPrivate lane 0 df.tabs with
  | none => simp [h1]
  | some x =>
    obtain ⟨i, q⟩ := x
    cases h2 : OwnedSlot.terminalFor (planeF lane) q (full.take (slotShape Q s).1) (full.drop (slotShape Q s).1) with
    | none => simp [h1, h2]
    | some t => simp [h1, h2, List.set_set]

/-! ## 9. The slot loop -/

section Loop

open OwnedSchedule ZK60.Exec.StageV
open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- J's stage slot data at an honest mask table (the form `NativeWiring.algorithms` builds). -/
noncomputable abbrev loopD : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)) := fun s pair =>
  sdJ (atLog P (elog s)) assign sel (ConcreteSlots.scheduledPlane prepared stage) pair S a bRe bIm uRe uIm salts

/-- The public slot shape bounds `slot_accTrue` reads. -/
def ShapeOk (Q : BlockParams) (s : ℕ) : Prop :=
  s < S ∧ 0 < slotN Q s ∧ slotN Q s < 64 ∧ slotN Q s * slotD Q s + 2 ≤ 512 ∧ 1 ≤ slotD Q s ∧ slotD Q s < gP

/-- The slot's inputs at the pair the slot actually uses (`Fp2.zero` off the schedule's selected slots). -/
def EdgeMaskArith (s : ℕ) (before : SlotCursor) : Prop :=
  ShapeOk S (atLog P (elog s)) s ∧
  match sel s with
  | none => ∀ df, (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
      (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
      SlotMaskArith (atLog P (elog s)) assign sel (ConcreteSlots.scheduledPlane prepared stage) Fp2.zero S a bRe bIm
        uRe uIm salts s (histOf beta gamma alpha before.recs) before.acc df (slotC H (atLog P (elog s)) s before.tr)
  | some lane => ∀ pair next, before.pairs.take stage lane = some (pair, next) →
      ∀ df, (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
      SlotMaskArith (atLog P (elog s)) assign sel (ConcreteSlots.scheduledPlane prepared stage) pair S a bRe bIm
        uRe uIm salts s (histOf beta gamma alpha before.recs) before.acc df (slotC H (atLog P (elog s)) s before.tr)

/-- The inputs at every reachable cursor of the loop. -/
def LoopMaskArith : ℕ → ℕ → SlotCursor → Prop
  | 0, _, _ => True
  | n + 1, s, before =>
    EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts s before ∧
      ∀ sp next, advance H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared
          stage beta gamma alpha s before = .ok (sp, next) →
        LoopMaskArith n (s + 1) next

/-- **One step of the loop keeps `AccTrue`.** -/
theorem advance_accTrue (s : ℕ) (before next : SlotCursor) (sp : SlotProof) (hp : before.pairs.agrees prepared)
    (he : EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts s before)
    (hinv : AccTrue S (mRowKOf S a) before.acc)
    (h : advance H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage
      beta gamma alpha s before = .ok (sp, next)) :
    AccTrue S (mRowKOf S a) next.acc := by
  obtain ⟨⟨hs, hN0, hN64, hW, hd, hdp⟩, hrest⟩ := he
  cases hsel : sel s with
  | none =>
    rw [hsel] at hrest
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta gamma alpha
      s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    obtain ⟨sp', r', acc', t', hslot, hf, hh⟩ := jStSlotProve_acc H _ _ none s _ _ _ r hr
    exact accTrue_congr S _ acc' _ hf hh (slot_accTrue H (atLog P (elog s)) assign sel
      (ConcreteSlots.scheduledPlane prepared stage) Fp2.zero S a bRe bIm uRe uIm salts s _ before.acc before.tr
      sp' r' acc' t' hs hN0 hN64 hW hd hdp hrest hinv hslot)
  | some lane =>
    rw [hsel] at hrest
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta gamma alpha
      s lane before next sp hsel h
    obtain ⟨pair, ht, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s))
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hpl := ConcreteSlots.scheduledPlane_agrees prepared stage lane before.pairs z.pairs pair hp ht
    rw [← hpl] at hj
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    obtain ⟨sp', r', acc', t', hslot, hf, hh⟩ := jStSlotProve_acc H _ _ (some lane) s _ _ _ _ hj
    rw [slotProve_congr H (atLog P (elog s))
      (OwnedSlot.ownSlotData (atLog P (elog s)) (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts s)
        lane (ConcreteSlots.scheduledPlane prepared stage lane) pair) (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts s pair)
      s _ _ _ rfl rfl (own_terms_eq (atLog P (elog s)) assign sel (ConcreteSlots.scheduledPlane prepared stage)
        S a bRe bIm uRe uIm salts lane pair s hsel)] at hslot
    exact accTrue_congr S _ acc' _ hf hh (slot_accTrue H (atLog P (elog s)) assign sel
      (ConcreteSlots.scheduledPlane prepared stage) pair S a bRe bIm uRe uIm salts s _ before.acc before.tr
      sp' r' acc' t' hs hN0 hN64 hW hd hdp (hrest pair z.pairs ht) hinv hslot)

/-- **The loop keeps `AccTrue`.** -/
theorem proveLoop_accTrue : ∀ n s before slots ending,
    before.pairs.agrees prepared → before.pairs.next = before.census.length →
    LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s before →
    AccTrue S (mRowKOf S a) before.acc →
    proveLoop H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage
      beta gamma alpha n s before = .ok (slots, ending) →
    AccTrue S (mRowKOf S a) ending.acc
  | 0, s, before, slots, ending, _, _, _, hinv, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hinv
  | n + 1, s, before, slots, ending, hp, hc, hL, hinv, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨hp', hc', -⟩ := advance_pairCounts H P elog sel
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta gamma alpha
      s before next sp hp hc hf
    exact proveLoop_accTrue n (s + 1) next tail last hp' hc' (hL.2 sp next hf)
      (advance_accTrue H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts s before next sp
        hp hL.1 hinv hf) hr

end Loop

/-! ## Non-vacuity -/

theorem mdot_ones : Block.mdot shdP_U (fun _ _ => (1 : shdP_K)) 512 (0, [Fp2.one]) = 1 := by
  unfold Block.mdot
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  have h0 : ∀ j ∈ List.range 511,
      ((fun j => ([Fp2.one].getD j Fp2.zero).toK shdP_U * (1 : shdP_K)) ∘ Nat.succ) j = 0 := by
    intro j _
    simp only [Function.comp, List.getD_cons_succ, List.getD_nil, Fp2.toK_zero, zero_mul]
  rw [List.map_congr_left h0, List.map_const', List.sum_replicate, smul_zero, add_zero]
  simp only [List.getD_cons_zero, Fp2.toK_one, mul_one]

/-- Witness: the one-term functional with value `1` is true on the all-ones rows; failure fixture: with value `0` it
is not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises v := v = Fp2.one
  honestAccepts v := FTrue 1 (fun _ _ => 1) ⟨[(0, [Fp2.one])], v⟩ ∧
    ¬ FTrue 1 (fun _ _ => 1) ⟨[(0, [Fp2.one])], Fp2.zero⟩ ∧ AccTrue 1 (fun _ _ => 1) {}

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨Fp2.one, rfl, ⟨fun x hx => ?_, ?_⟩, fun h => ?_, accTrue_empty 1 _⟩
  · simp only [List.mem_singleton] at hx
    rw [hx]
    exact Nat.zero_lt_one
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [mdot_ones]
    exact Fp2.toK_one shdP_U
  · have h2 := h.2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    rw [mdot_ones, Fp2.toK_zero] at h2
    exact zero_ne_one h2

end ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
