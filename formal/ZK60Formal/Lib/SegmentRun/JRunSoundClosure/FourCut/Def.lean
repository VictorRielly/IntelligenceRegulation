/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER, part 2: **define schedules whose polynomials read the fourth cut,
and the IO slots' bound at the four-cut instance** (`jio_bound` / `jio_bound_run` with J's plane read at J's root).

The IO schedule's polynomials (slots 21 and 22) read J's plane (`bIn`, `bOut`), which is committed at J's root: with the
fourth cut they read the log cut at J's root, so the schedule is NOT a three-cut `DefSched` and the existing define
layer (`jblock_defines_fs_knowledge_pos`) does not apply as a black box. The fourth cut is handled POINTWISE at the
sub-protocol level, the fixed-cut trick of the ruling: the state of a sub-protocol reads the log `Lg` and the header
`hdr`, so the fourth cut `cutO absOf (absAt hdr jpos) Lg` and J's root bytes `absAt hdr jpos` are fixed by the state's
own arguments, and at those fixed values the state IS `defSqJ`'s:
* `Φ4At`, `Gd4At`: the four-cut polynomial / start claim at a fixed fourth cut and root bytes (a three-cut one);
* `defSqJ4`: the sub-protocol (`SqX`): `defSqJ`'s window, rounds and escape count, its state `defSqJ`'s at the cut
  read off its own arguments; `defSqJ4_rbr` (from `defSqJ_rbr` at that cut), **`defSqJ4_stab`** (`defSqJ_stab` at the
  cut, plus `cut4_stable` at `jpos < hdrLen + 11`: the fourth cut is frozen with the header);
* `defWinJ4_event` (`defWinJ_event` at the cut read off the outcome's own header: on the trace, entry `jpos` is the
  header's operation `jpos`, `absAt_opTrace_eq`);
* **`jblock_defines_fs_knowledge_pos4`**: `fs_sq_knowledge_pos` on `defSqJ4`: the same bound as the three-cut theorem;
* `ioDefSchedJ4` (J's IO schedule with the endpoints read at the fourth cut), **`jio_bound4`**, **`jio_bound_run4`**:
  the IO slots' event at the four-cut instance (`evIO` at `atG`) within ONE define schedule's per-position term,
  `(q + draws₂₁ + draws₂₂)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + defLen P (hdrLen + 6) + 1`,
  exactly `jio_bound`'s. One added premise, a deterministic fact of the instance and no conclusion:
  `hjpos : jpos < hdrLen` (J's root is absorbed inside the block's header, at `|hdr| + 1 < hdrLen`).
* Fixture `jdef4_oneSlot_lt_one` (`nonVacuity`): the four-cut define theorem on a one-slot schedule, bound evaluated
  `≤ 2^-61 < 1` for every `q ≤ 2^64`-bounded prover.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open scoped ENNReal

/-! ## 1. Four-cut define sub-protocols -/

section Def4

variable {K : Type} [Field K] {L : ℕ}

/-- A four-cut define polynomial at a FIXED fourth cut and root bytes: a three-cut one. -/
def Φ4At {P : BlockParams}
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K :=
  fun cu rt => Φ4 cu c4 jr rt

/-- A four-cut start claim at a FIXED fourth cut and root bytes: a three-cut one. -/
def Gd4At (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) : Cuts3 L → RootsO → ℕ → Hist → Prop :=
  fun cu rt => Gd4 cu c4 jr rt

/-- **Slot `k`'s draws as a sub-protocol whose polynomial reads the fourth cut**: `defSqJ`'s window, rounds and escape
count; its state is `defSqJ`'s at the fourth cut and J's root bytes read off the state's own log and header (entry
`jpos`). -/
def defSqJ4 (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) (k : ℕ) : SqX K L where
  a := defPos P (hdrLen + 6) k
  n := P.draws k
  e := dg k
  St Lg hdr τ := (defSqJ P hdrLen absOf (Φ4At Φ4 (cutO absOf (absAt hdr jpos) Lg) (absAt hdr jpos)) dg k).St Lg hdr τ

theorem defSqJ4_St (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) (k : ℕ) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) :
    (defSqJ4 P hdrLen jpos absOf Φ4 dg k).St Lg hdr
      = (defSqJ P hdrLen absOf (Φ4At Φ4 (cutO absOf (absAt hdr jpos) Lg) (absAt hdr jpos)) dg k).St Lg hdr := rfl

variable [Fintype K] [DecidableEq K]

/-- Its round condition, from `defSqJ_rbr` at the cut its state reads. -/
theorem defSqJ4_rbr (P : BlockParams) (hdrLen jpos : ℕ) (absOf : QB L → Option (List UInt8))
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) (k : ℕ) (hdeg : ∀ cu c4 jr rt h, IndDegLE (dg k) (Φ4 cu c4 jr rt k h)) :
    (defSqJ4 P hdrLen jpos absOf Φ4 dg k).Rbr := by
  intro Lg hdr τ m hlt hn
  exact defSqJ_rbr P hdrLen absOf (Φ4At Φ4 (cutO absOf (absAt hdr jpos) Lg) (absAt hdr jpos)) dg k
    (fun cu rt h => hdeg cu _ _ rt h) Lg hdr τ m hlt hn

omit [Fintype K] [DecidableEq K] in
/-- **The four-cut draws' states are frozen once the header up to the `H` root is logged**: `defSqJ_stab` at the fourth
cut, which is itself frozen (`cut4_stable`, J's root shown at entry `jpos < hdrLen + 11`). -/
theorem defSqJ4_stab (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P : BlockParams) (hdrLen jpos : ℕ) (hj : jpos < hdrLen + 11) (ks : List ℕ)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) {β : Type} (A : OC (QB L) Dig β) :
    ∀ (G : QB L → Dig) (P1 P1' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = hdrLen + 11 → (∀ y ∈ qs, y ∈ P1.map Prod.fst) →
      P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ ks.map (defSqJ4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg), ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) := by
  intro G P1 P1' τ qs hc hl hq hpre hans sx hsx ext
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  rw [defSqJ4_St, defSqJ4_St,
    cut4_stable (chainEncB key domain hs L hL) G τ qs hc P1 P1' hq hpre A jpos (by rw [hl]; exact hj) ext]
  exact defSqJ_stab key domain hs hL P hdrLen [k]
    (Φ4At Φ4 (cutO (absOfC (chainEncB key domain hs L hL)) (absAt (τ.map entB ++ ext) jpos) (proverLog A P1'))
      (absAt (τ.map entB ++ ext) jpos)) dg A G P1 P1' τ qs hc hl hq hpre hans _
    (List.mem_map.mpr ⟨k, List.mem_singleton_self k, rfl⟩) ext

end Def4

section Def4Thm

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The prover wins against four-cut draws on J's header**: `DefWinJ` at the fourth cut `c4` and root bytes `jr`. -/
abbrev DefWinJ4 (U : K) (key : Option Dig) (domain : List UInt8) (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (ks : List ℕ) (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (cu : Cuts3 L) (c4 : List (QB L × Dig)) (jr : Option (List UInt8)) (rt : RootsO) (G : QB L → Dig) (out : JOut) :
    Prop :=
  DefWinJ U key domain P sA sH hdrLen ks (Gd4At Gd4 c4 jr) (Φ4At Φ4 c4 jr) cu rt G out

/-- **A win against four-cut draws is the composed event** at `defSqJ4` (`defWinJ_event` at the fourth cut read off
the outcome's own header: entry `jpos < hdrLen` of the trace is the header's operation `jpos`). -/
theorem defWinJ4_event (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape) (hdrLen jpos : ℕ)
    (hjpos : jpos < hdrLen) (ks : List ℕ) (hks : ∀ k ∈ ks, k < P.geom.slots.length)
    (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) (hΦ : ∀ cu c4 jr rt k h, k ∈ ks → (∀ x, Φ4 cu c4 jr rt k h x = 0) → Gd4 cu c4 jr rt k h)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (out : JOut)
    (hw : DefWinJ4 U key domain P sA sH hdrLen ks Gd4 Φ4
      (cuts3 (absOfC (chainEncB key domain hs L hL)) Lg (rootsOf out.2))
      (cutO (absOfC (chainEncB key domain hs L hL)) (opAbs out.1.1 jpos) Lg) (opAbs out.1.1 jpos)
      (rootsOf out.2) G out) :
    (∀ op ∈ jAllOps P sA sH out, op.len ≤ L) ∧ (jAllOps P sA sH out).length ≤ defLen P (hdrLen + 6)
      ∧ (∃ sx ∈ ks.map (defSqJ4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg),
          sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).length
          ∧ ¬ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).take sx.a) [])
      ∧ ∀ sx ∈ ks.map (defSqJ4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg),
          ∃ (ks' : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks'.length = sx.n ∧ ds.length = sx.n
          ∧ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).drop sx.a
            = (ks'.map TItem.squeeze).zip ds ++ rest
          ∧ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out)).take sx.a)
            (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U))) := by
  set absOf := absOfC (chainEncB key domain hs L hL) with habs
  set jr := opAbs out.1.1 jpos with hjr
  set c4 := cutO absOf jr Lg with hc4
  set tr := opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps P sA sH out) with htr
  have hhl : out.1.1.length = hdrLen := by
    obtain ⟨_, _, _, h, -⟩ := hw
    exact h.1
  -- at every window of the schedule, the trace's entry `jpos` is J's root bytes, so the four-cut state is the
  -- three-cut state at `c4`, `jr`
  have hSt : ∀ k, (defSqJ4 P hdrLen jpos absOf Φ4 dg k).St Lg (tr.take (defPos P (hdrLen + 6) k))
      = (defSqJ P hdrLen absOf (Φ4At Φ4 c4 jr) dg k).St Lg (tr.take (defPos P (hdrLen + 6) k)) := by
    intro k
    have hpos : jpos < defPos P (hdrLen + 6) k := by unfold defPos; omega
    have hab : absAt (tr.take (defPos P (hdrLen + 6) k)) jpos = jr := by
      rw [show absAt (tr.take (defPos P (hdrLen + 6) k)) jpos = absAt tr jpos by
        unfold absAt
        rw [List.getElem?_take_of_lt hpos]]
      rw [htr, absAt_opTrace_eq, jAllOps, List.append_assoc, opAbs_append_left _ _ _ (by rw [hhl]; exact hjpos)]
    rw [defSqJ4_St, hab]
  have h := defWinJ_event U key domain hs hL hL81 P sA sH hdrLen ks hks (Gd4At Gd4 c4 jr) (Φ4At Φ4 c4 jr) dg
    (fun cu rt k hh hk h0 => hΦ cu c4 jr rt k hh hk h0) hgeom hgt G Lg out hw
  obtain ⟨h1, h2, ⟨sx, hsx, h3, h4⟩, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
    refine ⟨defSqJ4 P hdrLen jpos absOf Φ4 dg k, List.mem_map.mpr ⟨k, hk, rfl⟩, h3, ?_⟩
    show ¬ (defSqJ4 P hdrLen jpos absOf Φ4 dg k).St Lg (tr.take (defPos P (hdrLen + 6) k)) []
    rw [hSt k]
    exact h4
  · intro sx hsx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
    obtain ⟨ks', ds, rest, e1, e2, e3, e4⟩ := h5 _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    refine ⟨ks', ds, rest, e1, e2, e3, ?_⟩
    show (defSqJ4 P hdrLen jpos absOf Φ4 dg k).St Lg (tr.take (defPos P (hdrLen + 6) k)) _
    rw [hSt k]
    exact e4

/-- **The four-cut slots' draws under Fiat–Shamir on J's header, per position** (`jblock_defines_fs_knowledge_pos`
with the polynomials reading the fourth cut): the same bound,
`(q·dmax + Σ draws·dg)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, `T = q + defLen P (hdrLen + 6) + 1`. -/
theorem jblock_defines_fs_knowledge_pos4 [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen jpos : ℕ) (hjpos : jpos < hdrLen) (ks : List ℕ) (hks : ∀ k ∈ ks, k < P.geom.slots.length)
    (Gd4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop)
    (Φ4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K)
    (dg : ℕ → ℕ) (dmax : ℕ) (hdg : ∀ k ∈ ks, dg k ≤ dmax)
    (hdeg : ∀ k ∈ ks, ∀ cu c4 jr rt h, IndDegLE (dg k) (Φ4 cu c4 jr rt k h))
    (hΦ : ∀ cu c4 jr rt k h, k ∈ ks → (∀ x, Φ4 cu c4 jr rt k h x = 0) → Gd4 cu c4 jr rt k h)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => DefWinJ4 U key domain P sA sH hdrLen ks Gd4 Φ4 (cutsOf key domain hs hL A G)
        (cut4 key domain hs hL jpos A G) (jr4 jpos A G) (rootsOf (A.run G).2) G (A.run G))
      ≤ (((q * dmax + defND P ks dg) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen P (hdrLen + 6) + 1) Dig + collBound (q + defLen P (hdrLen + 6) + 1 + 1) Dig := by
  have hnd : sqND (ks.map (defSqJ4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg)) = defND P ks dg := by
    unfold sqND defND
    exact congrArg List.sum (List.map_map.trans rfl)
  have hmain := fs_sq_knowledge_pos U hU hK2 key domain hs hL hL64
    (ks.map (defSqJ4 P hdrLen jpos (absOfC (chainEncB key domain hs L hL)) Φ4 dg)) dmax
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact defSqJ4_rbr P hdrLen jpos _ Φ4 dg k (hdeg k hk))
    (fun sx hsx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsx
      exact hdg k hk)
    (jAllOps P sA sH) (defLen P (hdrLen + 6)) (hdrLen + 11)
    (fun sx hsx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
      show hdrLen + 11 < defPos P (hdrLen + 6) k
      unfold defPos
      omega)
    q A hA (defSqJ4_stab key domain hs hL P hdrLen jpos (by omega) ks Φ4 dg A)
  rw [hnd] at hmain
  refine le_trans (MeasureTheory.measure_mono ?_) hmain
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact defWinJ4_event U key domain hs hL hL81 P sA sH hdrLen jpos hjpos ks hks Gd4 Φ4 dg hΦ hgeom hgt G
    (A.runLog G).2 (A.run G) hG

end Def4Thm

/-! ## 2. The IO slots at the four-cut instance -/

section IO4

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **J's IO define schedule with the endpoints read at the fourth cut** (slots 21 and 22): `ioDefSchedJ` whose `J`
planes `bIn4`, `bOut4` read the fourth cut and J's root bytes; at a fixed fourth cut it is `ioDefSchedJ`. -/
noncomputable def ioPhi4 (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Hist → (Fin (P.draws k) → K) → K :=
  fun cu c4 jr rt => (ioDefSchedJ P n h21 h22 aIn aOut (fun cu rt => bIn4 cu c4 jr rt) (fun cu rt => bOut4 cu c4 jr rt)).Φ
    cu rt

/-- The IO schedule's start claims with the endpoints read at the fourth cut. -/
def ioGd4 (P : BlockParams) (n : ℕ) (h21 : n ≤ P.draws 21) (h22 : n ≤ P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → Hist → Prop :=
  fun cu c4 jr rt => (ioDefSchedJ P n h21 h22 aIn aOut (fun cu rt => bIn4 cu c4 jr rt) (fun cu rt => bOut4 cu c4 jr rt)).Gd
    cu rt

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The IO slots' event at the four-cut instance is one define schedule's Fiat–Shamir bound** (`jio_bound` with J's
planes read at J's root): `evIO` at `atG`, J's planes read by `Xc4` at the fourth cut, is at most
`(q + draws₂₁ + draws₂₂)/|K|·(1 + p/2^128)² + collBound T + collBound (T + 1)`, given the per-outcome fact `hvIO`
(the schedule at the fourth cut vanishes at the drawn `τ`, on `AccTJ4`) and the reading `hA`, `hB`. -/
theorem jio_bound4 [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (hjpos : bi.jpos < bi.hdrLen) (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool))
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs) :
    prH (fun G : QB L → Dig => evIO U key domain hs hL π ix k (bi.atG key domain hs hL G)
        (Xc4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)
          (rootsOf (bi.A.run G).2)) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  have hks : ∀ j ∈ [21, 22], j < bi.jp.P.geom.slots.length := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  have h := jblock_defines_fs_knowledge_pos4 U hU hK2 key domain hs hL hL64 hL81 bi.jp.P bi.jp.srcA bi.jp.srcH
    bi.hdrLen bi.jpos hjpos [21, 22] hks (ioGd4 bi.jp.P n h21 h22 aIn aOut bIn4 bOut4)
    (ioPhi4 bi.jp.P n h21 h22 aIn aOut bIn4 bOut4) (fun _ => 1) 1 (fun _ _ => le_rfl)
    (fun j _ cu c4 jr rt hh => ioDefSchedJ_indDeg bi.jp.P n h21 h22 aIn aOut _ _ cu rt j hh)
    (fun cu c4 jr rt j hh hj h0 => ioDefSchedJ_hΦ bi.jp.P n h21 h22 aIn aOut _ _ cu rt j hh hj h0) hgeom hgt q bi.A hA0
  rw [Nat.mul_one] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  obtain ⟨bga, rs, acc, hw, ho, hcl, hng⟩ := hG
  have hT : AccTJ4 U key domain hs hL k bi G bga rs acc := ⟨hw, ho, hcl⟩
  obtain ⟨i, -, hw'⟩ := cover_layersJ U key domain bi.jp.P bi.jp.srcA bi.jp.srcH bi.hdrLen 1
    (fun _ => ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
      (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
      (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
    _ _ G (bi.A.run G) bga rs acc _
    (slotsAccJ_of_jAccW key domain bi.jp k bi.hdrLen G (bi.A.run G) bga rs acc hw (hdec G hw.1))
    (fun _ _ _ => hvIO G bga rs acc hT) (fun hall => by
      have hg := hall 0 Nat.one_pos
      have g21 := (hg 21 (by simp [ioDefSchedJ])).1 rfl
      have g22 := (hg 22 (by simp [ioDefSchedJ])).2 rfl
      intro c
      show (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)).X c = _
        ∧ (bi.xtE (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)).X2 c = _
      rw [(hA _ _ c).1, (hA _ _ c).2, g21, g22]
      beta_reduce
      rw [(hB _ _ _ _ c).1, (hB _ _ _ _ c).2]
      exact ⟨rfl, rfl⟩) hng
  exact hw'

omit [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] in
/-- **The run theorems' `hIO` at the four-cut instance**: on any event `RA` on which the matrix read at block `k`'s
FOUR cuts is the run's `X` (four-cut extraction stability `hXs4`), `RA ∧ evIO` at `X` is at most `jio_bound4`'s term. -/
theorem jio_bound_run4 [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay) (hjpos : bi.jpos < bi.hdrLen) (q : ℕ) (hA0 : bi.A.Bounded q)
    (hgeom : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length) (h22s : 22 < bi.jp.P.geom.slots.length)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain bi.jp k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (n : ℕ) (h21 : n ≤ bi.jp.P.draws 21) (h22 : n ≤ bi.jp.P.draws 22)
    (aIn aOut : Cuts3 L → RootsO → (Fin n → Bool) → K)
    (bIn4 bOut4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (Fin n → Bool) → K)
    (π : K → GF) (ix : Ct × Cw → ℕ) (pos : Ct × Cw → (Fin n → Bool))
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hA : ∀ cu rt c, (bi.xtE cu rt).X c = π (aIn cu rt (pos c)) ∧ (bi.xtE cu rt).X2 c = π (aOut cu rt (pos c)))
    (hB : ∀ cu c4 jr rt c, bIn4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt (k * width + ix c)
      ∧ bOut4 cu c4 jr rt (pos c) = Xc4 cu c4 jr rt ((k + 1) * width + ix c))
    (hvIO : ∀ G bga rs acc, AccTJ4 U key domain hs hL k bi G bga rs acc →
      SchedVan U bi.jp.P (ioDefSchedJ bi.jp.P n h21 h22 aIn aOut
          (fun cu rt => bIn4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt)
          (fun cu rt => bOut4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt))
        (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2) bga rs)
    (RA : (QB L → Dig) → Prop) (X : (QB L → Dig) → ℕ → K)
    (hXs4 : ∀ G, RA G → Xc4 (cutsOf key domain hs hL bi.A G) (cut4 key domain hs hL bi.jpos bi.A G)
      (jr4 bi.jpos bi.A G) (rootsOf (bi.A.run G).2) = X G) :
    prH (fun G : QB L → Dig => RA G ∧ evIO U key domain hs hL π ix k (bi.atG key domain hs hL G) (X G) G)
      ≤ (((q + defND bi.jp.P [21, 22] (fun _ => 1)) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1) Dig
        + collBound (q + defLen bi.jp.P (bi.hdrLen + 6) + 1 + 1) Dig := by
  refine le_trans (jprH_mono fun G h => ?_) (jio_bound4 U hU hK2 key domain hs hL hL64 hL81 k bi hjpos q hA0 hgeom hgt
    h22s hdec n h21 h22 aIn aOut bIn4 bOut4 π ix pos Xc4 hA hB hvIO)
  rw [hXs4 G h.1]
  exact h.2

end IO4

/-! ## 3. Fixtures -/

section Fix

/-- **The four-cut define theorem applied to a non-empty schedule, bound evaluated below `1`** (failure fixture):
`jblock_defines_fs_knowledge_pos4` at J's header with `oneSlotP` (one slot), header length `1`, J's root at header
position `0`, the schedule `[0]` with the zero polynomial and the trivial start claim: for ANY prover of at most
`q ≤ 2^64` queries, the probability of the four-cut define win (`DefWinJ4` at the fourth cut and root bytes read off
the oracle) is at most `q/p²·(1 + p/2^128)² + collBound (q + 24) + collBound (q + 25) ≤ 2^-61 < 1`. -/
theorem jdef4_oneSlot_lt_one {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) {L : ℕ} (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64)
    (hL20 : 2 ^ 20 ≤ L) (q : ℕ) (hq : q ≤ 2 ^ 64) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => DefWinJ4 U key domain oneSlotP ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩ 1 [0]
        (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => (0 : K)) (cutsOf key domain hs hL A G)
        (cut4 key domain hs hL 0 A G) (jr4 0 A G) (rootsOf (A.run G).2) G (A.run G)) < 1 := by
  have h81 : 81 ≤ L := le_trans (by norm_num) hL20
  have h := jblock_defines_fs_knowledge_pos4 U hU hK2 key domain hs hL hL64 h81 oneSlotP ⟨1, 1, 1, 1, 1⟩
    ⟨1, 1, 1, 1, 1⟩ 1 0 Nat.one_pos [0] (fun k hk => by simp at hk; subst hk; show 0 < 1; omega)
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => (0 : K)) (fun _ => 1) 1 (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ => ZK60.StageX.IndDegLE.const 0) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun k hk => by
      have hk0 : k = 0 := by simpa [oneSlotP] using hk
      subst hk0
      show 1 ≤ 1 ∧ 56 + 16 * (1 + 1) ≤ L ∧ 55 + 16 * 1 ≤ L
      exact ⟨le_rfl, le_trans (by norm_num) hL20, le_trans (by norm_num) hL20⟩)
    rfl q A hA
  have hF : Fintype.card K = gP ^ 2 :=
    card_of_pairs gP (Equiv.ofBijective _ (ZK60.Hiding.fp2_bijective hK2 hU seven_not_square))
  have hnd : defND oneSlotP [0] (fun _ => 1) = 0 := rfl
  have hlen : defLen oneSlotP (1 + 6) = 23 := rfl
  rw [hF, hnd, hlen] at h
  have hT : q + 23 + 1 ≤ 2 ^ 64 + 2 ^ 20 := by
    norm_num at hq ⊢
    omega
  refine lt_of_le_of_lt h (lt_of_le_of_lt (le_trans ?_ (block_bound_le gP (q + 23 + 1) 1 (by norm_num [gP])
    (by norm_num [gP]) hT (by norm_num))) (pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num))
    (by norm_num)))
  refine add_le_add (add_le_add (mul_le_mul' (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl)
    le_rfl) le_rfl

/-- The component's non-vacuity (gate convention): at the fixture query budget `q = 2^64` (the largest the evaluation
permits), `jblock_defines_fs_knowledge_pos4` applied to the one-slot schedule bounds the four-cut define win strictly
below `1` for every field `K` of the protocol's kind, every hash domain and every `q`-bounded prover
(`jdef4_oneSlot_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q ≤ 2 ^ 64
  honestAccepts q := ∀ (K : Type) [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K),
    U ^ 2 = algebraMap GF K 7 → Module.finrank GF K = 2 → ∀ (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (L : ℕ) (hL : (startMsg domain).length ≤ L), L < 2 ^ 64 →
    2 ^ 20 ≤ L → ∀ (A : OC (QB L) Dig JOut), A.Bounded q →
    prH (fun G : QB L → Dig => DefWinJ4 U key domain oneSlotP ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩ 1 [0]
        (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => (0 : K)) (cutsOf key domain hs hL A G)
        (cut4 key domain hs hL 0 A G) (jr4 0 A G) (rootsOf (A.run G).2) G (A.run G)) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 64 : ℕ), (le_rfl : (2 ^ 64 : ℕ) ≤ 2 ^ 64), by
    intro K _ _ _ _ U hU hK2 key domain hs L hL hL64 hL20 A hA
    exact jdef4_oneSlot_lt_one U hU hK2 key domain hs hL hL64 hL20 (2 ^ 64) le_rfl A hA⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Def
