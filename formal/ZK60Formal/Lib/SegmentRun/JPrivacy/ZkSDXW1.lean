/-
Outgoing later-rung coefficient words, generic algebra. For one tower transition `old -> next`
with public draws `P`, the ORIGINAL `generatorWeights` succeeds on the typed reader pairs, and
both its words and the ORIGINAL `laterWeights` words are exactly the canonical ideal words of
the model's batching weight `batWeight` at the carried-cell matrix layout (data, pads, U,
U-pads, fill, row-major). Coefficient algebra only: the pairs are the typed public draws.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstParams
import ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHw
import ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW1

open scoped BigOperators
open Finset
open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU shdP_hbij)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
  (dotK encCo divK divK_eq dotK_generatorWeights dotK_laterWeights laterWeights_canon)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw (laterWeights_length)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp)

/-! ## Canonical ideal words -/

theorem zkdxw_ideal_length {m : ℕ} (f : Fin m → shdP_K) : (idealExtWords f).length = m :=
  List.length_ofFn

theorem zkdxw_ideal_getD {m : ℕ} (f : Fin m → shdP_K) (j : ℕ) (hj : j < m) :
    (idealExtWords f).getD j Fp2.zero = ofK shdP_U shdP_hbij (f ⟨j, hj⟩) := by
  unfold idealExtWords
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]

theorem zkdxw_ideal_canon {m : ℕ} (f : Fin m → shdP_K) : ∀ x ∈ idealExtWords f, x.Canon := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ofK_canon shdP_U shdP_hbij _

/-- The claim of an ideal word list on a cell reading `y`. -/
theorem zkdxw_dotK_ideal {m : ℕ} (f : Fin m → shdP_K) (y : ℕ → shdP_K) :
    dotK shdP_U (idealExtWords f) y = ∑ j : Fin m, f j * y j := by
  unfold dotK
  rw [zkdxw_ideal_length,
    ← Fin.sum_univ_eq_sum_range (fun n => ((idealExtWords f).getD n Fp2.zero).toK shdP_U * y n) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zkdxw_ideal_getD f j j.isLt, toK_ofK]

/-- **Canonical word lists are fixed by their claims**: a canonical list of length `m` whose claim
on every cell reading is `Σ f j · y j` is the ideal word list of `f`. -/
theorem zkdxw_words_eq {m : ℕ} (W : List Fp2) (f : Fin m → shdP_K) (hl : W.length = m)
    (hc : ∀ x ∈ W, x.Canon) (hd : ∀ y : ℕ → shdP_K, dotK shdP_U W y = ∑ j : Fin m, f j * y j) :
    W = idealExtWords f := by
  apply List.ext_getElem (by rw [hl, zkdxw_ideal_length])
  intro i h1 h2
  have hi : i < m := hl ▸ h1
  have e := hd (fun n => if n = i then 1 else 0)
  have lhs : dotK shdP_U W (fun n => if n = i then 1 else 0) = (W.getD i Fp2.zero).toK shdP_U := by
    unfold dotK
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_range.mpr h1) h
  have rhs : ∑ j : Fin m, f j * (if (j : ℕ) = i then 1 else 0) = f ⟨i, hi⟩ := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      have hb' : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [lhs, rhs, List.getD_eq_getElem _ _ h1] at e
  have hv : (idealExtWords f)[i] = ofK shdP_U shdP_hbij (f ⟨i, hi⟩) := by
    rw [← List.getD_eq_getElem _ Fp2.zero h2, zkdxw_ideal_getD f i hi]
  rw [hv]
  exact Fp2.toK_injective shdP_U shdP_hU (hc _ (List.getElem_mem h1)) (ofK_canon _ _ _)
    (e.trans (toK_ofK _ _ _).symm)

/-! ## The model claim at the matrix layout -/

/-- A row-major claim at `matrixLayout`, split in the carried order: data, pads, U, U-pads, fill. -/
theorem zkdxw_layout_sum {rr ww n Q k fl : ℕ} (h : rr * ww = n + (Q + ((2 * k + 1) + (Q + fl))))
    (g : Cells n Q k fl → shdP_K) (y : ℕ → shdP_K) :
    ∑ j : Fin (rr * ww), g (AstParams.matrixLayout h (finProdFinEquiv.symm j)) * y j =
      ∑ j : Fin n, g (Sum.inl j) * y j
      + (∑ l : Fin Q, g (Sum.inr (Sum.inl l)) * y (n + l)
      + (∑ j : Fin (2 * k + 1), g (Sum.inr (Sum.inr (Sum.inl j))) * y (n + (Q + j))
      + (∑ l : Fin Q, g (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) * y (n + (Q + ((2 * k + 1) + l)))
      + ∑ l : Fin fl, g (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))
          * y (n + (Q + ((2 * k + 1) + (Q + l))))))) := by
  let e : Fin (rr * ww) ≃ Cells n Q k fl := (finCongr h).trans (AstParams.serialCells n Q k fl).symm
  have he : ∀ j, AstParams.matrixLayout h (finProdFinEquiv.symm j) = e j := by
    intro j
    simp only [AstParams.matrixLayout, Equiv.trans_apply, Equiv.apply_symm_apply, e]
  have hy : ∀ j : Fin (rr * ww), (j : ℕ) = (AstParams.serialCells n Q k fl (e j) : ℕ) := by
    intro j
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
  rw [Fintype.sum_equiv e (fun j => g (AstParams.matrixLayout h (finProdFinEquiv.symm j)) * y j)
    (fun c => g c * y (AstParams.serialCells n Q k fl c : ℕ)) (fun j => by rw [he, ← hy])]
  simp only [Fintype.sum_sum_type]
  rfl

theorem zkdxw_seg {q m : ℕ} (A z : Fin q → shdP_K) (Y : ℕ → shdP_K) :
    ∑ j : Fin m, (∑ t, A t * z t ^ (j : ℕ)) * Y j = ∑ t, A t * ∑ i ∈ range m, z t ^ i * Y i := by
  calc ∑ j : Fin m, (∑ t, A t * z t ^ (j : ℕ)) * Y j
        = ∑ j : Fin m, ∑ t, A t * (z t ^ (j : ℕ) * Y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t, ∑ j : Fin m, A t * (z t ^ (j : ℕ) * Y j) := Finset.sum_comm
    _ = ∑ t, A t * ∑ i ∈ range m, z t ^ i * Y i := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => A t * (z t ^ i * Y i)) m]

theorem zkdxw_seg_add {q m : ℕ} (A z : Fin q → shdP_K) (c : Fin m → shdP_K) (Y : ℕ → shdP_K) :
    ∑ j : Fin m, (∑ t, A t * z t ^ (j : ℕ) + c j) * Y j
      = ∑ t, A t * ∑ i ∈ range m, z t ^ i * Y i + ∑ j : Fin m, c j * Y j := by
  rw [← zkdxw_seg A z Y, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _

/-- **The model's row-major claim** of `batWeight P` at the matrix layout, in closed form. -/
theorem zkdxw_bat_claim {r n q N Q k fl rr ww : ℕ} (P : LaterPub shdP_K r n q N)
    (h : rr * ww = n + (Q + ((2 * k + 1) + (Q + fl)))) (y : ℕ → shdP_K) :
    ∑ j : Fin (rr * ww), batWeight P (AstParams.matrixLayout h (finProdFinEquiv.symm j)) * y j
      = ∑ t, (P.al t * (∑ i ∈ range n, P.X (P.s t) ^ i * y i
            + (P.X (P.s t) ^ n - 1) * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + i))
          + P.be t * (∑ i ∈ range (2 * k + 1), P.X (P.s t) ^ i * y (n + (Q + i))
            + (P.X (P.s t) ^ n - 1) * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + (Q + ((2 * k + 1) + i)))))
        + P.sig * (P.eps * ∑ j : Fin n, P.cf j * y j
          + ∑ j : Fin (2 * k + 1), uMaskWeight P.rho (j : ℕ) * y (n + (Q + j))) := by
  rw [zkdxw_layout_sum h]
  simp only [batWeight, Sum.elim_inl, Sum.elim_inr]
  rw [zkdxw_seg_add (fun t => P.al t) (fun t => P.X (P.s t)) (fun j => P.sig * P.eps * P.cf j) y,
    zkdxw_seg (fun t => P.al t * (P.X (P.s t) ^ n - 1)) (fun t => P.X (P.s t)) (fun l => y (n + l)),
    zkdxw_seg_add (fun t => P.be t) (fun t => P.X (P.s t)) (fun j => P.sig * uMaskWeight P.rho (j : ℕ))
      (fun j => y (n + (Q + j))),
    zkdxw_seg (fun t => P.be t * (P.X (P.s t) ^ n - 1)) (fun t => P.X (P.s t))
      (fun l => y (n + (Q + ((2 * k + 1) + l))))]
  have z0 : ∑ l : Fin fl, (0 : shdP_K) * y (n + (Q + ((2 * k + 1) + (Q + l)))) = 0 := by simp
  have c1 : ∑ j : Fin n, P.sig * P.eps * P.cf j * y j = P.sig * (P.eps * ∑ j : Fin n, P.cf j * y j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have c3 : ∑ j : Fin (2 * k + 1), P.sig * uMaskWeight P.rho (j : ℕ) * y (n + (Q + j))
      = P.sig * ∑ j : Fin (2 * k + 1), uMaskWeight P.rho (j : ℕ) * y (n + (Q + j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eR : ∑ t, (P.al t * (∑ i ∈ range n, P.X (P.s t) ^ i * y i
            + (P.X (P.s t) ^ n - 1) * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + i))
          + P.be t * (∑ i ∈ range (2 * k + 1), P.X (P.s t) ^ i * y (n + (Q + i))
            + (P.X (P.s t) ^ n - 1) * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + (Q + ((2 * k + 1) + i)))))
      = ∑ t, P.al t * ∑ i ∈ range n, P.X (P.s t) ^ i * y i
        + ∑ t, P.al t * (P.X (P.s t) ^ n - 1) * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + i)
        + ∑ t, P.be t * ∑ i ∈ range (2 * k + 1), P.X (P.s t) ^ i * y (n + (Q + i))
        + ∑ t, P.be t * (P.X (P.s t) ^ n - 1)
            * ∑ i ∈ range Q, P.X (P.s t) ^ i * y (n + (Q + ((2 * k + 1) + i))) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [z0, c1, c3, eR]
  ring

/-! ## The native claim -/

/-- **The ORIGINAL `generatorWeights` succeeds on the typed reader pairs** and its claim is the
model's generator part, at the actual evaluation points. -/
theorem zkdxw_native_gen {r q : ℕ} (old next : Shp) (P : LaterPub shdP_K r old.width q (2 ^ old.codeLog))
    (hX : P.X = AstParams.towerDomain old.codeLog) (hlog : old.codeLog ≤ 21) (hn : old.width < 2 ^ 64)
    (hfit : old.width + old.pads + old.maskWords + old.pads ≤ next.rows * next.width) :
    ∃ gen, generatorWeights 21 old old.maskWords next
        (List.ofFn (fun t : Fin q => ((P.s t : ℕ), ofK shdP_U shdP_hbij (P.al t), ofK shdP_U shdP_hbij (P.be t))))
        = some gen ∧ gen.length = next.rows * next.width ∧ (∀ x ∈ gen, x.Canon) ∧
      ∀ y : ℕ → shdP_K, dotK shdP_U gen y
        = ∑ t, (P.al t * (∑ i ∈ range old.width, P.X (P.s t) ^ i * y i
            + (P.X (P.s t) ^ old.width - 1) * ∑ i ∈ range old.pads, P.X (P.s t) ^ i * y (old.width + i))
          + P.be t * (∑ i ∈ range (2 * old.rowVars + 1), P.X (P.s t) ^ i * y (old.width + (old.pads + i))
            + (P.X (P.s t) ^ old.width - 1) * ∑ i ∈ range old.pads,
              P.X (P.s t) ^ i * y (old.width + (old.pads + ((2 * old.rowVars + 1) + i))))) := by
  have hmw : old.maskWords = 2 * old.rowVars + 1 := by
    show 1 + 2 * old.rowVars = _
    omega
  have hpc : ∀ p ∈ List.ofFn (fun t : Fin q =>
      ((P.s t : ℕ), ofK shdP_U shdP_hbij (P.al t), ofK shdP_U shdP_hbij (P.be t))), p.2.1.Canon ∧ p.2.2.Canon := by
    intro p hp
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨ofK_canon shdP_U shdP_hbij _, ofK_canon shdP_U shdP_hbij _⟩
  rcases hg : generatorWeights 21 old old.maskWords next
      (List.ofFn (fun t : Fin q => ((P.s t : ℕ), ofK shdP_U shdP_hbij (P.al t), ofK shdP_U shdP_hbij (P.be t))))
      with _ | gen
  · exfalso
    unfold generatorWeights at hg
    dsimp only at hg
    split_ifs at hg with hcond
    apply hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hlog, hfit⟩, fun p hp => ?_⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp
    exact (P.s t).isLt
  obtain ⟨hl, hc, hd⟩ := dotK_generatorWeights shdP_U 21 old old.maskWords next _ gen hg hpc
  refine ⟨gen, rfl, hl, hc, fun y => ?_⟩
  rw [hd y, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hZ : algebraMap GF shdP_K (evalPt old.codeLog (P.s t : ℕ)).toGF = P.X (P.s t) := by
    rw [hX, AstParams.towerDomain_eq_code _ (by omega)]
  simp only [Function.comp_apply, toK_ofK, encCo]
  rw [divK_eq _ _ hn, hZ, hmw]
  have e1 : ∑ i ∈ range (2 * old.rowVars + 1), P.X (P.s t) ^ i * y (old.width + old.pads + i)
      = ∑ i ∈ range (2 * old.rowVars + 1), P.X (P.s t) ^ i * y (old.width + (old.pads + i)) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]
  have e2 : ∑ i ∈ range old.pads, P.X (P.s t) ^ i * y (old.width + old.pads + (2 * old.rowVars + 1) + i)
      = ∑ i ∈ range old.pads, P.X (P.s t) ^ i * y (old.width + (old.pads + ((2 * old.rowVars + 1) + i))) :=
    Finset.sum_congr rfl fun i _ => by simp only [Nat.add_assoc]
  rw [e1, e2]

/-! ## The generic transition -/

/-- **One transition, the outgoing coefficient words.** At public draws `P` over the source shape
`old` (domain the deployed coset, `X = towerDomain`), with the typed reader pairs, the ORIGINAL
`generatorWeights 21 old old.maskWords next` succeeds with `gen`, `gen` has the next rung's cell
count and is canonical, `gen` is the ideal words of the generator part (`batWeight` at `sig = 0`),
and the ORIGINAL `laterWeights` vector is the ideal words of `batWeight P` at `matrixLayout hcap`. -/
theorem zkdxw_generic {r q : ℕ} (old next : Shp) (fl kk : ℕ) (P : LaterPub shdP_K r old.width q (2 ^ old.codeLog))
    (hX : P.X = AstParams.towerDomain old.codeLog) (hlog : old.codeLog ≤ 21) (hn : old.width < 2 ^ 64)
    (hk : kk = old.rowVars)
    (hcap : next.rows * next.width = old.width + (old.pads + ((2 * old.rowVars + 1) + (old.pads + fl))))
    (pairs : List (ℕ × Fp2 × Fp2))
    (hp : pairs = List.ofFn (fun t : Fin q =>
      ((P.s t : ℕ), ofK shdP_U shdP_hbij (P.al t), ofK shdP_U shdP_hbij (P.be t))))
    (gen : List Fp2) (hgen : gen = (generatorWeights 21 old old.maskWords next pairs).getD [])
    (out : List Fp2) (hout : out = laterWeights old gen (idealExtWords P.cf)
      (idealExtWords (fun i : Fin kk => P.rho i)) (ofK shdP_U shdP_hbij P.sig) (ofK shdP_U shdP_hbij P.eps)) :
    generatorWeights 21 old old.maskWords next pairs = some gen ∧
      gen.length = next.rows * next.width ∧ (∀ x ∈ gen, x.Canon) ∧
      gen = idealExtWords (fun j : Fin (next.rows * next.width) =>
        batWeight { P with sig := 0 } (AstParams.matrixLayout hcap (finProdFinEquiv.symm j))) ∧
      out = idealExtWords (fun j : Fin (next.rows * next.width) =>
        batWeight P (AstParams.matrixLayout hcap (finProdFinEquiv.symm j))) := by
  have hmw : old.maskWords = 2 * old.rowVars + 1 := by
    show 1 + 2 * old.rowVars = _
    omega
  obtain ⟨g, hg, hl, hc, hd⟩ := zkdxw_native_gen old next P hX hlog hn (by rw [hmw]; omega)
  subst hp
  rw [hg, Option.getD_some] at hgen
  subst hgen hout hk
  refine ⟨hg, hl, hc, ?_, ?_⟩
  · refine zkdxw_words_eq _ _ hl hc fun y => ?_
    rw [hd y, zkdxw_bat_claim]
    dsimp only
    rw [zero_mul, add_zero]
  · have hpl : (idealExtWords (fun i : Fin old.rowVars => P.rho i)).length = old.rowVars :=
      zkdxw_ideal_length _
    have hcw : (idealExtWords P.cf).length ≤ gen.length := by
      rw [zkdxw_ideal_length, hl, hcap]
      omega
    have hm : old.width + old.pads + (1 + 2 * (idealExtWords (fun i : Fin old.rowVars => P.rho i)).length)
        ≤ gen.length := by
      rw [hpl, hl, hcap]
      omega
    have hsc := ofK_canon shdP_U shdP_hbij P.sig
    refine zkdxw_words_eq _ _ ?_ (laterWeights_canon _ _ _ _ _ _ hc) fun y => ?_
    · rw [laterWeights_length _ _ _ _ _ _ hcw hm, hl]
    rw [dotK_laterWeights shdP_U shdP_hU old gen _ _ _ _ hc hcw hm hsc y, hd y, zkdxw_bat_claim,
      zkdxw_dotK_ideal, toK_ofK, toK_ofK, hpl]
    have hu : ZK60.B6b.uPre (fun j => y (old.width + old.pads + j))
          (fun j => ((idealExtWords (fun i : Fin old.rowVars => P.rho i)).getD j Fp2.zero).toK shdP_U) old.rowVars
        = ∑ j : Fin (2 * old.rowVars + 1), uMaskWeight P.rho (j : ℕ) * y (old.width + (old.pads + j)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => uMaskWeight P.rho j * y (old.width + (old.pads + j))),
        sum_range_uMaskWeight P.rho (fun j => y (old.width + (old.pads + j))) old.rowVars]
      unfold ZK60.B6b.uPre
      simp only [Nat.add_assoc, Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [zkdxw_ideal_getD _ j (Finset.mem_range.mp hj), toK_ofK]
    rw [hu]

/-! ## Non-vacuity -/

/-- One reader pair at position `p` with zero draws. -/
def zkdxwNvPairs (p : ℕ) : List (ℕ × Fp2 × Fp2) := [(p, Fp2.zero, Fp2.zero)]

/-- Fixture: the ORIGINAL generator's guard at the installed joint W3 -> W4 geometry accepts a
position on the W3 domain (`2^14` points); failure control: the first position off the domain is
refused (the guard `zkdxw_native_gen` discharges from the typed positions). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises p := p < 2 ^ 14
  honestAccepts p :=
    (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp (zkdxwNvPairs p)).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), show (0 : ℕ) < 2 ^ 14 by decide,
    show (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp (zkdxwNvPairs 0)).isSome = true
      by decide⟩

theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (2 ^ 14 : ℕ) := by
  show ¬ (generatorWeights 21 jJointW3Shp jJointW3Shp.maskWords jJointW4Shp (zkdxwNvPairs (2 ^ 14))).isSome = true
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXW1
