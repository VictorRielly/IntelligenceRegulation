/-
D108, the S bundle's window system (the J7 instance lane), work item 1: **`FirstCtAsm.GdLen` and
`FirstCtAsm.MsgIn` from the first rung's per-oracle data** (so `hcFirst` at S carries neither as a separate premise).

* **`relE_of`**, **`mem_liftN_std`**, **`gd_take`** (generic): on a forest reading whose heads start with a keyed run's
  heads `nHeads kS 0 Z` (whole steps, every item fitting), the first `s ≤ |stpsOps Z|` entries relate to a one-key
  chain under `RlE (RlF kS)` (the window guard's form);
* **`take_tr`**: a keyed trace's first `|stpsOps A|` entries are `A`'s trace;
* **`gdLen_of`** (generic): `GdLen` at `a₁ = i0J pr o`, `aT = 10`, `a₃ = 9 + n2J P o + wB`, `kT = some K_open`, any
  `sEnt ≤ 10`, from the bind window's heads at a whole-step parse `Z` of the run through `M` (`BatZB`'s inputs) and the
  `.first` window's heads `nHeads (some K_open) 0 (towStps … tgt pt gens) ++ rT` with `wB = 1 + 2·|gens|`
  (`BatZB.bindPre_forestZ`, `BatZB.tRem_bind_forestZ`, `BatTwA.towT_forest`, `LaterRd.tRem_keyed`);
* **`msgIn_of_fst`**, **`gdLen_of_fst`**: `MsgIn` and `GdLen` at block `k` from `BatSF.FstBatS` (the data premise
  `hBatData` of `BatSS.hcFirst_fldSGS`): `MsgIn` is a projection; for `GdLen` the accepting tower verifier's values
  (`BatRA.jAccWG_tvR`, `BatRA.win_execFR` at `lrV2`) give a `TowVR` triple whose pair count is the column count
  (`BatST.oldColsR_length`), and `FstBatS`'s `TowHd` at that triple gives the `.first` heads.

Every object is S's where the lemma is not generic (`TowVR lrV2`, `firstBlockR lrV2`, `maskFieldR lrV2`). No premise
carries a conclusion: `gdLen_of_fst` / `msgIn_of_fst` take `FstBatS` (already a premise of `hcFirst_fldSGS`) and the
two window constants `sEnt ≤ 10`, `kT = some K_open`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the one-key relation at a concrete one-entry chain (an absorb under
the key `none`); failure control: a rekey item relates to no one-key item.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatST
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatGL

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (Role FirstRungP BlockCfg NIt NItB firstOpeningProfile)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE RlN)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (GdLen MsgIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps towT_forest len_towPre len_s2 abOnly_towPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (bindPre_forestZ tRem_bind_forestZ opsZ_app)

/-! ## 1. The window guard on a keyed run's heads (generic) -/

section Gd

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- Entries each carrying a one-key item relate to a one-key chain. -/
theorem relE_of (kS : Option Dig) : ∀ l : List (ItF R Ks L × Dig),
    (∀ e ∈ l, ∃ a : ItB L, RlF R Ks L kS a e.1) →
      ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kS)) τ1 l
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | e :: l, h => by
    obtain ⟨a, ha⟩ := h e List.mem_cons_self
    obtain ⟨τ1, hτ⟩ := relE_of kS l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    exact ⟨(a, e.2) :: τ1, List.Forall₂.cons ⟨ha, rfl⟩ hτ⟩

/-- Every lifted item is a `std kS` item. -/
theorem mem_liftN_std (kS : Option Dig) : ∀ (ts : List TItem) (x : NItB R L), x ∈ liftN R L kS ts →
    ∃ t, x.1 = NIt.std kS t
  | [], x, hx => by simp only [liftN, List.not_mem_nil] at hx
  | t :: ts, x, hx => by
    by_cases h : NIt.Fits R L (.std kS t)
    · rw [liftN_cons_fit R L kS t ts h] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨t, rfl⟩
      · exact mem_liftN_std kS ts x hx'
    · rw [liftN, dite_eq_right_of_eq_false (eq_false h)] at hx
      exact mem_liftN_std kS ts x hx

/-- **The guard on a forest reading whose heads start with a keyed run's heads** (module header). -/
theorem gd_take (kS : Option Dig) (c : ι) (G : QB L → Dig) (hF : List (ItF R Ks L)) (Z : List Link.Stp)
    (r : List (NItB R L)) (hFv : hF.map Subtype.val = nHeads R L kS 0 Z ++ r)
    (hok : Link.StpOK (fun c => W (c + off kS)) 0 Z)
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps Z), NIt.Fits R L (.std kS it)) (s : ℕ)
    (hs : s ≤ (Link.stpsOps Z).length) :
    ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kS)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
        (hF.flatMap (stepsF R Ks L off W hW hW64).items)).take s) := by
  apply relE_of R Ks L kS
  intro e he
  have h1 : e.1 ∈ (hF.flatMap (stepsF R Ks L off W hW hW64).items).take s := by
    have h := List.mem_map_of_mem (f := Prod.fst) he
    rw [List.map_take, ChainEnc.chainFrom_nil_map_fst] at h
    exact h
  have h2 : e.1.1 ∈ ((nHeads R L kS 0 Z).flatMap
      (ZK60.Lib.SegmentRun.JTower.stepsK R L off W hW hW64).items) := by
    have h := List.mem_map_of_mem (f := Subtype.val) h1
    rw [List.map_take, flatMap_stepsF_val, hFv, List.flatMap_append,
      List.take_append_of_le_length (by rw [len_nHeads R L off W hW hW64 kS 0 Z hok hfit]; exact hs)] at h
    exact List.mem_of_mem_take h
  rw [nHeads_items R L off W hW hW64 kS 0 Z hok hfit] at h2
  obtain ⟨t, ht⟩ := mem_liftN_std R L kS _ _ h2
  have hf : NIt.Fits R L (.std kS t) := ht ▸ e.1.1.2
  exact ⟨⟨t, hf.1, hf.2.1⟩, ht⟩

end Gd

/-! ## 2. `GdLen` from the two windows' heads (generic) -/

section Len

/-- A keyed trace's first `|stpsOps A|` entries are `A`'s trace, whatever follows. -/
theorem take_tr (H : HIn → Dig) (T : Tr) (A B : List Link.Stp) (f : TItem × Dig → TItem × Dig)
    (Zr : List (TItem × Dig)) (n : ℕ) (hn : (Link.stpsOps A).length = n) :
    ((opTrace H T (Link.stpsOps (A ++ B))).map f ++ Zr).take n = (opTrace H T (Link.stpsOps A)).map f := by
  rw [Link.stpsOps_append, Block.opTrace_append, List.map_append, List.append_assoc,
    List.take_left' (by rw [List.length_map, Block.opTrace_length, hn])]

/-- The `.first` window's head part through `aT`: `towPre` and the target absorb. -/
theorem abOnly_aT (P : JSegP) (o : JHd) (cx : Dig) (tgt : Fp2) :
    AbOnly (towPre P o cx ++ [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [tgt])]) := by
  intro s' hs'
  rcases List.mem_append.mp hs' with h | h
  · exact abOnly_towPre P o cx s' h
  · rw [List.mem_singleton.mp h]
    exact ⟨_, _, rfl⟩

/-- **`aT = 10`**: `towPre`'s nine absorbs and the target absorb. -/
theorem len_aT (P : JSegP) (o : JHd) (cx : Dig) (tgt : Fp2) :
    (Link.stpsOps (towPre P o cx ++ [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [tgt])])).length = 10 := by
  rw [len_ops_ab _ (abOnly_aT P o cx tgt), List.length_append, ← len_ops_ab _ (abOnly_towPre P o cx), len_towPre]
  rfl

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  {SrcC FP : Type} {Jp : JParams SrcC FP} (pr : JMProf Jp) (P : JSegP) (o : JHd)
  {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α) (G : QB L → Dig)

include hs in
/-- **`GdLen` FROM THE TWO WINDOWS' HEADS** (module header). -/
theorem gdLen_of (hcB : st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩)) (Z : List Link.Stp)
    (rB : List (NItB R L)) (hZ : Link.stpsOps Z = Link.stpsOps (vSJ pr o.jo))
    (h1ok : Link.StpOK (fun c => Wf (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT])))
    (hFvB : (Wd.heads wB (Ar.run G)).map Subtype.val
      = nHeads R L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L)
    (hcT : st (Wd.root w) = (some P.kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
    (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (rT : List (NItB R L))
    (hFvT : (Wd.heads w (Ar.run G)).map Subtype.val
      = nHeads R L (some P.kOpen) 0 (towStps P o cx tgt pt gens) ++ rT)
    (hokT : Link.StpOK (fun c => Wf (c + off (some P.kOpen))) 0 (towStps P o cx tgt pt gens))
    (hfitT : ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o cx tgt pt gens)), NIt.Fits R L (.std (some P.kOpen) it))
    (hwB : P.wB = 1 + 2 * gens.length) (sEnt : ℕ) (hsE : sEnt ≤ 10) :
    GdLen R Ks st hinj hst Wf hW hW64 (i0J pr o) P.key off Wd w wB Ar sEnt 10 (9 + n2J P o + P.wB)
      (some P.kOpen) G := by
  have hzy := opsZ_app pr o.jo Z (bindAb o ++ [.sq P.wT]) hZ
  have hfitB : ∀ it ∈ opItems 0 (Link.stpsOps (Z ++ (bindAb o ++ [.sq P.wT]))), NIt.Fits R L (.std P.key it) := by
    rw [hzy]; exact h1fit
  have hpreB := bindPre_forestZ R Ks L off st hinj hst Wf hW hW64 domain hs hL G pr P o (Wd.root wB) hcB
    (Wd.heads wB (Ar.run G)) rB Z hFvB hZ h1ok h1fit
  have hlenB := congrArg List.length hpreB
  simp only [List.length_take, List.length_map, Block.opTrace_length, len_ops_bind] at hlenB
  -- the tower window's reading
  obtain ⟨Zr, hτ⟩ := towT_forest R Ks L off st hinj hst Wf hW hW64 (ascii firstOpeningProfile)
    ForestJT.towerDom_hs hLT (some P.kOpen) (Wd.root w) hcT G (Wd.heads w (Ar.run G)) _ rT hFvT hokT hfitT
  have hab3 : AbOnly (t3Stps pt gens) := fun s' hs' => abOnly_t3 pt gens s' (List.mem_append_left _ hs')
  have e3 : towStps P o cx tgt pt gens = (towPre P o cx ++ s2 P o tgt ++ t3Stps pt gens) ++ batStps P.wB := by
    simp only [towStps, List.append_assoc]
  have l3 : (Link.stpsOps (towPre P o cx ++ s2 P o tgt ++ t3Stps pt gens)).length = 9 + n2J P o + P.wB := by
    rw [Link.stpsOps_append, Link.stpsOps_append, List.length_append, List.length_append, len_towPre, len_s2,
      len_ops_ab _ hab3, t3Stps_length, hwB]
  have lb : (Link.stpsOps (batStps P.wB)).length = 1 + P.wB := by
    simp [batStps, Link.stpsOps, Link.Stp.ops]
    omega
  have lT : (Link.stpsOps (towStps P o cx tgt pt gens)).length = 9 + n2J P o + P.wB + (1 + P.wB) := by
    rw [e3, Link.stpsOps_append, List.length_append, l3, lb]
  have hn2 : 3 ≤ n2J P o := by unfold n2J; omega
  unfold GdLen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gd_take R Ks L off st hinj hst Wf hW hW64 P.key (Wd.root wB) G _ _ rB hFvB h1ok hfitB _
      (by rw [hzy, len_ops_bind]; omega)
  · rw [List.length_map]
    omega
  · exact tRem_bind_forestZ R Ks L off st hinj hst Wf hW hW64 domain hs hL G pr P o (Wd.root wB) hcB _ rB Z hFvB hZ
      h1ok h1fit
  · exact gd_take R Ks L off st hinj hst Wf hW hW64 (some P.kOpen) (Wd.root w) G _ _ rT hFvT hokT hfitT _
      (by rw [lT]; omega)
  · rw [hτ, List.length_append, List.length_map, Block.opTrace_length, lT]
    omega
  · -- whole steps at `aT = 10`: `towPre` and the target absorb
    have e10 : towStps P o cx tgt pt gens = (towPre P o cx ++ [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [tgt])])
        ++ ((s2 P o tgt).tail ++ (t3Stps pt gens ++ batStps P.wB)) := by
      simp only [towStps, s2, List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [hτ, e10, take_tr _ _ _ _ _ _ 10 (len_aT P o cx tgt)]
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) Wf (some P.kOpen) off []
      (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some P.kOpen)) _ rfl (stpOK_abOnly _ _ _ (abOnly_aT P o cx tgt))
    rwa [List.nil_append] at h
  · -- whole steps at `a₃`: `towPre`, segment 2 and `blockT3`'s absorbs
    have hok3 : Link.StpOK (fun c => Wf (c + off (some P.kOpen))) 0 (towPre P o cx ++ s2 P o tgt ++ t3Stps pt gens) := by
      have h := hokT
      rw [e3] at h
      exact stpOK_left _ 0 _ _ h
    rw [hτ, e3, take_tr _ _ _ _ _ _ _ l3]
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed (liftH G) Wf (some P.kOpen) off []
      (Tr.newKeyed (liftH G) (ascii firstOpeningProfile) (some P.kOpen)) _ rfl hok3
    rwa [List.nil_append] at h

end Len

/-! ## 3. `MsgIn` and `GdLen` from the first rung's per-oracle data `FstBatS` -/

section Fst

open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF (FstBatS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
variable (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FirstRungP (S k) (Lay k)) (k : Fin blocks) (pr : JMProf (b4 k.1).jp)
  (P : JSegP)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ) (rA rH a₁ : ℕ)
variable (LC : (HIn → Dig) → LaterCh) (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
  {α : Type} (Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α) (wB : JWin5) (Ar : OC (QB L) Dig α)
  (chs : α → List (ι × List (ItF (fun _ => false) Ks L))) (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (G : QB L → Dig)

/-- **`MsgIn` FROM `FstBatS`** (a projection: the frozen prefix, the fuel and the per-message conjunct). -/
theorem msgIn_of_fst
    (h : FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
      colOf rA rH a₁ LC hLa hLh Wd wB Ar chs iP iA f aT a₃ lbl G) :
    MsgIn (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ off (b4 k.1) Wd (.inr (k, .first)) wB Ar chs iP iA f aT lbl G := by
  obtain ⟨o, h1, -, -, -, -, -, ⟨s, hs1, hs2, hs3, hs4⟩, hf, hm, -⟩ := h
  exact ⟨s, h1 ▸ hs1, hs2, hs3, hs4, hf, hm⟩

/-- **`GdLen` FROM `FstBatS`** at `sEnt ≤ 10` and `kT = some K_open` (module header). -/
theorem gdLen_of_fst (sEnt : ℕ) (kT : Option Dig) (hsE : sEnt ≤ 10) (hkT : kT = some P.kOpen)
    (h : FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
      colOf rA rH a₁ LC hLa hLh Wd wB Ar chs iP iA f aT a₃ lbl G) :
    GdLen (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ P.key off Wd (.inr (k, .first)) wB Ar sEnt aT a₃ kT G := by
  obtain ⟨o, h1, h2, h3, -, hcB, ⟨Z, rB, hZ, hok, hFvB⟩, -, -, -, -, -, fR, bga, rs, acc, hA, hWa, hsrc, -, -, -, -,
    -, -, -, -, -, hPm, hd1, C, nttLog, E, scJ, hse, hfR, htg, hcf, hoA, hoH, hva, hvh, hkO, hGg, hzB, hwT, pk, hpk,
    hsq, hdec, -, hwB, -, -, -, -, h1fit, ⟨hLT, hcT⟩, hTow, -⟩ := h
  subst h1 h2 h3 hkT
  obtain ⟨bytes, t', hb, htv⟩ := BatRA.jAccWG_tvR lrV2 LC P.key domain (b4 k.1).jp fR k.1 (b4 k.1).hdrLen G o.jo
    bga rs acc pr hPm hd1 tags C P.G P.kOpen nttLog P.z o.src scJ (E.expandH (liftH G)) o.aRoot o.hRoot o.va o.vh
    hse hfR htg hcf hoA hoH hva hvh hWa
  obtain ⟨ws, tb, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, -, -, -, -, -, hws, hcb, heps, hfr, hpos,
    hold, -, -, -, -, hlenc0, -⟩ := BatRA.win_execFR lrV2 (liftH G) domain pr (LC (liftH G)) tags P o C nttLog
      (E.expandH (liftH G)) _ bytes t' hkO hGg hzB rfl hwT pk hpk hsq (hdec bytes hb) htv
  obtain ⟨rT, hFvT, hokT, hfitT⟩ := hTow tgt ptarget gens
    ⟨ws, tb, ts, eps, t2, point, t3, c', pos, t4, hws, hcb, heps, hfr, hpos, hold⟩
  have hgl : gens.length = o.rung.cols.length := by
    rw [BatST.oldColsR_length lrV2 (liftH G) tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold, hlenc0,
      min_self]
  exact gdLen_of (fun _ => false) Ks off st hinj hst Wf hW hW64 domain hs hL pr P o Wd (.inr (k, .first)) wB Ar G
    hcB Z rB hZ hok hFvB h1fit hLT hcT _ tgt ptarget gens rT hFvT hokT hfitT (by rw [hwB, hgl]) sEnt hsE

end Fst

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.SegJ (nvP nvO)

/-- **Witness**: at `SegJ`'s fixture the `.first` window's head part through `aT` has `10` operations. -/
theorem fxAT_ok : (Link.stpsOps (towPre nvP nvO zeroDig
    ++ [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [Fp2.zero])])).length = 10 :=
  len_aT nvP nvO zeroDig Fp2.zero

/-- **Failure control**: without the target absorb the head part has `9` operations, not `aT = 10`. -/
theorem fxAT_fail : (Link.stpsOps (towPre nvP nvO zeroDig)).length ≠ 10 := by
  rw [len_towPre]
  decide

/-- The component's non-vacuity (gate convention): `fxAT_ok`; failure control `fxAT_fail`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (Link.stpsOps (towPre nvP nvO zeroDig)).length ≠ 10
  honestAccepts _ := (Link.stpsOps (towPre nvP nvO zeroDig
    ++ [Link.Stp.ab (ascii "b6b-source-fold-target") (fpB [Fp2.zero])])).length = 10

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxAT_fail, fxAT_ok⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatGL
