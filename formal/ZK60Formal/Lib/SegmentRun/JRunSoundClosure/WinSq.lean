/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W8: **the squeeze-run windows (`SqX`: the
define draws, hence the `nR` relation layers, and LogUp's `β, γ, α`) on block `k`'s chain, on J's steps `pr.W`**
(Finding 2, option (1), agreement branch; `RelW16Chain.lean`, `RelW16Pos.lean`, `RelW16Define.lean`,
`LookupW16FS.lean` untouched).

The chain lemma `RelW16Pos.fs_sq_knowledge_pos` reads the schedule `sqAt U sxs A` on single-squeeze steps (`W1`) on the
trace of ANY list of verifier operations. Here that schedule is a `WinCs` window at ANY width rule, and its event is
carried to J's chain under `pr.W` whenever the operations it reads are a prefix of J's operations before `M`:

* **generic** (any `W`, steps `S`, prover): `sqW_win`, **`sqW_round`** (`hround`, cap `WinSc.scEps emax`),
  **`sqW_stab`** (`hstab`, by `allSt_sq_congr` at `W`), `sqW_start`;
* **the transfer**: `sq_a_le` (a sub-protocol with a squeeze reads inside the trace), **`sqW_end_ext`** (the event of
  `fs_sq_knowledge_pos` on a trace `τ` with `W = W1` on `τ` is an escape under `W` at `τ ++ τ₂`, for ANY extension
  `τ₂`: the readers are complete after their squeezes, `WinFz.allSt_ext` / `everSt_ext`);
* **J's chain**: `jChain_split` (J's chain under `pr.W` is the trace of `jAllOps` and `M`'s part, `pr.W = W1` on the
  first), `jHeads` (the first `s ≤ hdrLen + 16` heads are single items), **`sqW_end_J`**, **`sqW_end`** (the event on
  a prefix `X'` of `jAllOps` is the window's escape at the end of `headsJ`, at any log on which the block prover's log
  reads back, ruling (b));
* **J's define draws** (`ks.map (defSqR (jRootHdr ..) J.P pr.hdrLen absOf Φ dg)`, window start `hdrLen + posH + 1`;
  each relation layer of `rel_of_defines_pos` is one such schedule): `defJ_win`, **`defJ_event`** from `DefWinR`
  (the event `block_defines_fs_knowledge_posR` bounds), stability `RelW16Define.defSqR_stab`;
* **J's LogUp** (`[lkSqR (jRootHdr ..) pr.hdrLen absOf Alk T mlk]` on `lkOpsR`, a prefix of `jAllOps`; window start
  `hdrLen + posA + 1`): `lkJ_win`, **`lkJ_event`** from `LkWinR` (the event `block_logup_fs_knowledge_pos`'s `R` form
  bounds), stability `LookupW16FS.lkSqR_stab`.

Added premises (named; about the run's output or parameters, none carrying a conclusion): `GoodOJ pr L (A.run G)`;
`0 < J.P.draws k` for the define schedules' slots `k ∈ ks` (a schedule entry with no draw has no squeeze to read).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `sq_a_le` on the trace `sqTr = [(absorb [] [], dig0), (squeeze 0, dig0)]`
with a one-squeeze sub-protocol at window `1` (`sq_fix`: `1 < 2`); failure fixture `sq_fail`: a sub-protocol with NO
squeeze (`n = 0`) at window `5` meets the drop premise on the same trace (`[] = [] ++ []`) though its window `5` is past
the trace's end (`2`), so `0 < n` is needed. The probability bound `sqW_round` is `WinCs.csW_round` at the schedule
(fixture `WinCs.nonVacuity`, member at bound `≤ 1/64`); its cap `scEps` is strictly between `0` and `1` at `5`
(`WinSc.scEps_pos`, `WinSc.scEps_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSc
import ZK60Formal.RelW16Pos
import ZK60Formal.LookupW16FS

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinFz
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open scoped ENNReal

/-! ## 1. The squeeze-run window at any width rule -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **The windows start after `s` entries** (at every log). -/
theorem sqW_win (sxs : List (SqX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a) :
    ∀ P, ∀ c ∈ sqAt U sxs A P, s < c.a := by
  intro P c hc
  rw [sqAt] at hc
  obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
  exact hwin sx hsx

/-- **`hround` for the squeeze-run window, at any width rule** (each sub-protocol's round `e·fibC/|Dig|`, capped by
`scEps emax`). -/
theorem sqW_round [Fintype K] [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (sxs : List (SqX K L)) (emax : ℕ) (hR : ∀ sx ∈ sxs, sx.Rbr)
    (he : ∀ sx ∈ sxs, sx.e ≤ emax) {β : Type} (A : OC (QB L) Dig β) (S : Steps (ItB L))
    (hS : StepsOK W (fun it : ItB L => it.1) S) (P : List (QB L × Dig)) (τ : List (ItB L × Dig)) (it : ItB L)
    (hbd : ∃ hs : List (ItB L), τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → Dig)).toOuterMeasure
      {b | csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W (sqSk sxs) (scEps emax) (fun it : ItB L => it.1) τ it :=
  csW_round W hW (sqAt U sxs A) (sqSk sxs) (fun P => sqAt_sk U sxs A P) (scEps emax)
    (fun P c hc => by
      rw [sqAt] at hc
      obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
      exact sqSub_rbr U hbij sx (hR sx hsx) _)
    (fun P c hc => by
      rw [sqAt] at hc
      obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hc
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (he sx hsx))) _)
    (fun P k c _ _ _ _ hc _ _ _ _ hrel => by
      rw [sqAt, List.getElem?_map] at hc
      obtain ⟨sx, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact absurd hrel id)
    _ S hS P τ it hbd hns

/-- **`hstab` for the squeeze-run window, at any width rule** (from the states' stability at `s` entries,
`fs_sq_knowledge_pos`'s). -/
theorem sqW_stab (W : UInt64 → ℕ) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (sxs : List (SqX K L)) {β : Type} (A : OC (QB L) Dig β)
    (S : Steps (ItB L)) (s : ℕ) (hwin : ∀ sx ∈ sxs, s < sx.a)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB key domain hs L hL).Chain G τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P) (τ.map entB ++ ext) = sx.St (proverLog A P') (τ.map entB ++ ext))
    (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L))
    (hc : (chainEncB key domain hs L hL).Chain G τ qs) (hin : csIn s (τ.map Prod.fst))
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (hans : ∀ e ∈ P', e.2 = G e.1) :
    (csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P τ ↔ csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P' τ)
      ∧ ∀ (it : ItB L) (ds : List Dig),
        (csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P (τ ++ S.ents it ds)
          ↔ csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P' (τ ++ S.ents it ds)) :=
  csW_stab W (sqAt U sxs A) (fun it : ItB L => it.1) S (chainEncB key domain hs L hL) s (sqW_win U sxs A s hwin)
    (fun H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 ext => by
      rw [sqAt, sqAt]
      refine allSt_sq_congr U W sxs _ _ _ (fun sx hsx => ?_)
      have hlt := hwin sx hsx
      have hτl : (τ1.map (toTE (fun it : ItB L => it.1))).length = s := by rw [List.length_map, hl1]
      have e : (τ1.map (toTE (fun it : ItB L => it.1)) ++ ext).take sx.a
          = τ1.map (toTE (fun it : ItB L => it.1)) ++ ext.take (sx.a - s) := by
        rw [List.take_append, List.take_of_length_le (by omega), hτl]
      rw [e]
      exact hstab H P1 P1' τ1 qs1 hc1 hl1 hq1 hpre1 hans1 sx hsx _)
    G P P' τ qs hc hin hq hpre hans

/-- **STARTS NOT ESCAPED** at the first `s` heads when they have at most `s` items. -/
theorem sqW_start (W : UInt64 → ℕ) (sxs : List (SqX K L)) {β : Type} (A : OC (QB L) Dig β) (s : ℕ)
    (hwin : ∀ sx ∈ sxs, s < sx.a) (S : Steps (ItB L)) (E : ChainEnc (ItB L) (QB L) Dig) (P : List (QB L × Dig))
    (H : QB L → Dig) (hd : List (ItB L)) (hhd : ((hd.take s).flatMap S.items).length ≤ s) :
    ¬ csSt W (sqAt U sxs A) (fun it : ItB L => it.1) P (E.chainFrom H [] ((hd.take s).flatMap S.items)) :=
  csW_start_heads W _ _ S E s (sqW_win U sxs A s hwin) P H hd hhd

end Gen

/-! ## 2. The transfer: the event on a trace, escaped on every extension -/

section Transfer

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}

/-- **A sub-protocol with a squeeze reads inside the trace.** -/
theorem sq_a_le (sx : SqX K L) (hn : 0 < sx.n) (τ : List (TItem × Dig)) (ks : List UInt64) (ds : List Dig)
    (rest : List (TItem × Dig)) (hk : ks.length = sx.n) (hd : ds.length = sx.n)
    (hτ : τ.drop sx.a = (ks.map TItem.squeeze).zip ds ++ rest) : sx.a < τ.length := by
  by_contra h
  rw [List.drop_eq_nil_of_le (by omega)] at hτ
  have h2 := congrArg List.length hτ
  rw [List.length_append, List.length_zip, List.length_map, List.length_nil, hk, hd, min_self] at h2
  omega

/-- **The squeeze-run event on a trace is an escape under any width rule that agrees with `W1` on the trace, at every
extension.** -/
theorem sqW_end_ext (sxs : List (SqX K L)) (Lg : List (QB L × Dig)) (W : UInt64 → ℕ) (τ τ₂ : List (TItem × Dig))
    (hag : WAgree W W1 τ) (ha : ∀ sx ∈ sxs, sx.a ≤ τ.length)
    (h1 : ∃ sx ∈ sxs, sx.a ≤ τ.length ∧ ¬ sx.St Lg (τ.take sx.a) [])
    (h2 : ∀ sx ∈ sxs, ∃ (ks : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks.length = sx.n
      ∧ ds.length = sx.n ∧ τ.drop sx.a = (ks.map TItem.squeeze).zip ds ++ rest
      ∧ sx.St Lg (τ.take sx.a) (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U)))) :
    everSt W (sxs.map (fun sx => sqSub U sx Lg)) (τ ++ τ₂) := by
  obtain ⟨hdoom, -⟩ := sq_event U sxs Lg τ τ rfl h1 h2
  have hall : allSt W (sxs.map (fun sx => sqSub U sx Lg)) (τ ++ τ₂) := by
    refine allSt_ext W W1 _ τ τ₂ hag (fun k c hk => ?_)
    rw [List.getElem?_map] at hk
    obtain ⟨sx, hsx, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hm := List.mem_of_getElem? hsx
    obtain ⟨ks, ds, rest, hk', hd, hτ, hst⟩ := h2 sx hm
    refine ⟨ha sx hm, ⟨ds.map (fun d => (([] : List UInt8), [d])), none, [], ?_, ?_⟩, ?_⟩
    · show (τ.drop sx.a).foldl (cRdStep (sqR sx.n) W1) (some ([], none, [])) = _
      rw [hτ]
      exact cRd_sq sx.n ks ds [] rest (by rw [List.length_nil, zero_add, hk']) (by rw [hk', hd])
    · show sx.n ≤ (ds.map _).length
      rw [List.length_map, hd]
    · rcases sqSub_alive U sx Lg τ ks ds rest hk' hd hτ hst with h | h | h
      · exact absurd h (by have := ha sx hm; show ¬ τ.length < sx.a; omega)
      · exact h
      · exact h.elim
  exact everSt_ext W W1 _ τ τ₂ hag hdoom hall

end Transfer

/-! ## 3. J's chain under `pr.W` -/

section JChain

variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **J's chain under `pr.W`** is the trace of J's operations before `M` (`jAllOps`), on which `pr.W = W1`, then
`M`'s part. -/
theorem jChain_split (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (L : ℕ)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (G : QB L → Dig) (o : JOut) (hgood : GoodOJ pr L o) :
    cChain (chainEncB key domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L o)
        = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH o)
          ++ opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH o))
            (Link.stpsOps (Link.mStps pr.S o.2.maskOpen))
      ∧ WAgree pr.W W1 (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH o)) := by
  have hheads := headsJ_good pr L o hgood
  obtain ⟨-, -, hok, hfit, -⟩ := hgood
  have hvs : Link.stpsOps (vSJ pr o) = jAllOps J.P J.srcA J.srcH o ++ Link.stpsOps (Link.mStps pr.S o.2.maskOpen) := by
    rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps]
  refine ⟨?_, ?_⟩
  · rw [hheads, ← opTrace_append, ← hvs]
    exact Link.cChain_stps L pr.W pr.W_pos pr.W_le key domain hs hL hL64 G (vSJ pr o) hok hfit
  · have hok' : Link.StpOK pr.W 0 (Link.opsStps (jAllOps J.P J.srcA J.srcH o) ++ Link.mStps pr.S o.2.maskOpen) :=
      hok
    exact wAgree_opTrace pr.W (liftH G) _ _ (scStpOK_left pr.W 0 _ _ hok')

/-- **The first `s ≤ hdrLen + 16` heads of `headsJ` are single items.** -/
theorem jHeads {L : ℕ} (hL64 : L < 2 ^ 64) (o : JOut) (s : ℕ) (hs16 : s ≤ pr.hdrLen + 16) :
    (((headsJ pr L o).take s).flatMap (stBJ pr L).items).length ≤ s := by
  by_cases h : GoodOJ pr L o
  · rw [headsJ_good pr L o h]
    unfold stBJ
    exact (Link.heads_single L pr.W pr.W_pos pr.W_le _ _ 0 _ (by
      simp only [jAllOps, List.length_append, h.1, jRootOps_length]; omega) h.2.2.1 (headsJ_fit pr L hL64 o h)).le
  · unfold headsJ
    rw [ite_eq_right h]
    simp

/-- **The squeeze-run event on a prefix of J's operations before `M` is an escape on J's chain under `pr.W`.** -/
theorem sqW_end_J (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (L : ℕ)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (sxs : List (SqX K L)) (Lg : List (QB L × Dig))
    (G : QB L → Dig) (o : JOut) (hgood : GoodOJ pr L o) (X' Y : List Op) (hX : jAllOps J.P J.srcA J.srcH o = X' ++ Y)
    (ha : ∀ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').length)
    (h1 : ∃ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').length
      ∧ ¬ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').take sx.a) [])
    (h2 : ∀ sx ∈ sxs, ∃ (ks : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks.length = sx.n
      ∧ ds.length = sx.n ∧ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').drop sx.a
        = (ks.map TItem.squeeze).zip ds ++ rest
      ∧ sx.St Lg ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').take sx.a)
        (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U)))) :
    everSt pr.W (sxs.map (fun sx => sqSub U sx Lg))
      (cChain (chainEncB key domain hs L hL) (fun it => it.1) (stBJ pr L) G (headsJ pr L o)) := by
  obtain ⟨hch, hag⟩ := jChain_split pr key domain hs L hL hL64 G o hgood
  rw [hch, hX, opTrace_append, List.append_assoc]
  rw [hX, opTrace_append] at hag
  exact sqW_end_ext U sxs Lg pr.W _ _ (fun e he => hag e (List.mem_append_left _ he)) ha h1 h2

/-- **The squeeze-run window's event on J's chain** (the window's state `csSt`), at any log on which the block
prover's log reads back. -/
theorem sqW_end (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (L : ℕ)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (sxs : List (SqX K L)) (A : OC (QB L) Dig JOut)
    (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2) (hgood : GoodOJ pr L (A.run G))
    (X' Y : List Op) (hX : jAllOps J.P J.srcA J.srcH (A.run G) = X' ++ Y)
    (ha : ∀ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').length)
    (h1 : ∃ sx ∈ sxs, sx.a ≤ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').length
      ∧ ¬ sx.St (A.runLog G).2 ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').take sx.a) [])
    (h2 : ∀ sx ∈ sxs, ∃ (ks : List UInt64) (ds : List Dig) (rest : List (TItem × Dig)), ks.length = sx.n
      ∧ ds.length = sx.n ∧ (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').drop sx.a
        = (ks.map TItem.squeeze).zip ds ++ rest
      ∧ sx.St (A.runLog G).2 ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) X').take sx.a)
        (ds.map (fun d => (([] : List UInt8), (challengeFp2Of d).toK U)))) :
    csSt pr.W (sqAt U sxs A) (fun it : ItB L => it.1) RL
      ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  unfold csSt sqAt
  rw [hP]
  exact sqW_end_J U pr key domain hs L hL hL64 sxs (A.runLog G).2 G (A.run G) hgood X' Y hX ha h1 h2

end JChain

/-! ## 4. J's define draws and LogUp -/

section J

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **J's define windows start after `hdrLen + posH + 1` entries.** -/
theorem defJ_win (absOf : QB L → Option (List UInt8)) (ks : List ℕ)
    (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (J.P.draws k) → K) → K) (dg : ℕ → ℕ) :
    ∀ sx ∈ ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen absOf Φ dg),
      pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 < sx.a := by
  intro sx hsx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hsx
  have := (jRootHdr_spaced J.srcA J.srcH).2
  show pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1
    < pr.hdrLen + (jRootHdr J.srcA J.srcH).len + defOff J.P 0 k
  omega

/-- **J's define window event**: a define win (`DefWinR` at J's header, the event `block_defines_fs_knowledge_posR`
bounds) on J's output of the profile's shape implies, at any log on which the block prover's log reads back, that the
window is not escaped at the first `hdrLen + posH + 1` heads and escaped at the end of `headsJ`, under `pr.W`. -/
theorem defJ_event (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k < J.P.geom.slots.length) (hdr1 : ∀ k ∈ ks, 0 < J.P.draws k)
    (Gd : Cuts3 L → RootsO → ℕ → Hist → Prop) (Φ : Cuts3 L → RootsO → (k : ℕ) → Hist → (Fin (J.P.draws k) → K) → K)
    (dg : ℕ → ℕ) (hΦ : ∀ cu rt k h, k ∈ ks → (∀ x, Φ cu rt k h x = 0) → Gd cu rt k h)
    (hgeom : ∀ k, k < J.P.geom.slots.length → 1 ≤ (slotShape J.P k).2.2
      ∧ 56 + 16 * ((slotShape J.P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P k ≤ L)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hgood : GoodOJ pr L (A.run G))
    (hw : DefWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen ks Gd Φ
      (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2)) (rootsOf (A.run G).2) G
      ((A.run G).1.1, (A.run G).2)) :
    ¬ csSt pr.W (sqAt U (ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen
          (absOfC (chainEncB key domain hs L hL)) Φ dg)) A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G []
          (((headsJ pr L (A.run G)).take (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1)).flatMap
            (stBJ pr L).items))
      ∧ csSt pr.W (sqAt U (ks.map (defSqR (jRootHdr J.srcA J.srcH) J.P pr.hdrLen
          (absOfC (chainEncB key domain hs L hL)) Φ dg)) A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  have hp := jRootHdr_pos J.srcA J.srcH
  refine ⟨sqW_start U pr.W _ A _ (defJ_win pr _ ks Φ dg) (stBJ pr L) _ RL G _
    (jHeads pr hL64 (A.run G) _ (by rw [hp.2.2.1]; omega)), ?_⟩
  obtain ⟨-, -, h1, h2⟩ := defWinR_event (jRootHdr J.srcA J.srcH) U key domain hs hL hL81 J.P pr.hdrLen ks hks Gd Φ dg
    hΦ hgeom hgt (fun c op hop => jRootOps_len J.srcA J.srcH c L hL81 op (by rw [jRootOps_eq]; exact hop)) G
    (A.runLog G).2 ((A.run G).1.1, (A.run G).2) hw
  refine sqW_end U pr key domain hs L hL hL64 _ A G RL hP hgood (jAllOps J.P J.srcA J.srcH (A.run G)) []
    (List.append_nil _).symm (fun sx hsx => ?_) h1 h2
  obtain ⟨ks', ds, rest, hk, hd, hτ, -⟩ := h2 sx hsx
  obtain ⟨k, hk0, rfl⟩ := List.mem_map.mp hsx
  exact (sq_a_le _ (hdr1 k hk0) _ ks' ds rest hk hd hτ).le

variable [DecidableEq K] {ι π κ : Type} [Fintype ι] [Fintype π] [Fintype κ]

/-- **J's LogUp window starts after `hdrLen + posA + 1` entries.** -/
theorem lkJ_win (absOf : QB L → Option (List UInt8)) (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K)
    (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K) :
    ∀ sx ∈ [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen absOf Alk T mlk],
      pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1 < sx.a := by
  intro sx hsx
  rw [List.mem_singleton] at hsx
  subst hsx
  have hp := jRootHdr_pos J.srcA J.srcH
  show pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1 < pr.hdrLen + (jRootHdr J.srcA J.srcH).preLen
  rw [hp.1, hp.2.2.2.1]
  omega

/-- **J's LogUp window event**: a win against LogUp (`LkWinR` at J's header, at the block prover's output and the
cut at its log) on J's output of the profile's shape implies, at any log on which the block prover's log reads back,
that the window is not escaped at the first `hdrLen + posA + 1` heads and escaped at the end of `headsJ`, under
`pr.W`. -/
theorem lkJ_event (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L)
    (Alk : List (QB L × Dig) → ι ⊕ (π ⊕ π) → Tup K) (T : κ → Tup K) (mlk : List (QB L × Dig) → κ → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (RL : List (QB L × Dig)) (hP : proverLog A RL = (A.runLog G).2)
    (hgood : GoodOJ pr L (A.run G))
    (hG : LkWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen Alk T mlk
      (cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2)).1 G
      ((A.run G).1.1, (A.run G).2)) :
    ¬ csSt pr.W (sqAt U [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk] A)
        (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G []
          (((headsJ pr L (A.run G)).take (pr.hdrLen + (jRootHdr J.srcA J.srcH).posA + 1)).flatMap
            (stBJ pr L).items))
      ∧ csSt pr.W (sqAt U [lkSqR (jRootHdr J.srcA J.srcH) pr.hdrLen (absOfC (chainEncB key domain hs L hL)) Alk T mlk]
          A) (fun it : ItB L => it.1) RL
        ((chainEncB key domain hs L hL).chainFrom G [] ((headsJ pr L (A.run G)).flatMap (stBJ pr L).items)) := by
  have hp := jRootHdr_pos J.srcA J.srcH
  refine ⟨sqW_start U pr.W _ A _ (lkJ_win pr _ Alk T mlk) (stBJ pr L) _ RL G _
    (jHeads pr hL64 (A.run G) _ (by rw [hp.1]; omega)), ?_⟩
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hrun : A₀.run G = ((A.run G).1.1, (A.run G).2) := by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : (A₀.runLog G).2 = (A.runLog G).2 := by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hcut : cutsOf key domain hs hL A₀ G
      = cuts3 (absOfC (chainEncB key domain hs L hL)) (A.runLog G).2 (rootsOf (A.run G).2) := by
    unfold cutsOf
    rw [hrun, hlog]
  have hG' : LkWinR (jRootHdr J.srcA J.srcH) U key domain J.P pr.hdrLen Alk T mlk (cutsOf key domain hs hL A₀ G).1 G
      (A₀.run G) := by
    rw [hcut, hrun]
    exact hG
  obtain ⟨-, -, h1, h2⟩ := lkWinR_event (jRootHdr J.srcA J.srcH) U key domain hs hL hL81 J.P pr.hdrLen Alk T mlk
    (fun c op hop => jRootOps_len J.srcA J.srcH c L hL81 op (by rw [jRootOps_eq]; exact hop)) A₀ G hG'
  rw [hrun, hlog] at h1 h2
  refine sqW_end U pr key domain hs L hL hL64 _ A G RL hP hgood
    (lkOpsR (jRootHdr J.srcA J.srcH) ((A.run G).1.1, (A.run G).2)) (fullOps J.P 0 (A.run G).2.slots) rfl
    (fun sx hsx => ?_) h1 h2
  obtain ⟨ks', ds, rest, hk, hd, hτ, -⟩ := h2 sx hsx
  rw [List.mem_singleton] at hsx
  subst hsx
  exact (sq_a_le _ (by show 0 < 3; omega) _ ks' ds rest hk hd hτ).le

end J

/-! ## Non-vacuity -/

section NonVac

/-- A two-entry trace: an absorb, then one squeeze. -/
def sqTr : List (TItem × Dig) := [(.absorb [] [], dig0), (.squeeze 0, dig0)]

/-- One squeeze at window `1`. -/
def sqX1 : SqX GF 64 := ⟨1, 1, 1, fun _ _ _ => True⟩

/-- No squeeze, window `5`. -/
def sqX0 : SqX GF 64 := ⟨5, 0, 1, fun _ _ _ => True⟩

theorem sq_drop1 : sqTr.drop sqX1.a = (([0] : List UInt64).map TItem.squeeze).zip [dig0] ++ [] := rfl

/-- **`sq_a_le` at the fixture**: the window `1` is inside the trace of length `2`. -/
theorem sq_fix : sqX1.a < sqTr.length :=
  sq_a_le sqX1 Nat.one_pos sqTr [0] [dig0] [] rfl rfl sq_drop1

/-- **Failure fixture**: with no squeeze, the drop premise holds (`[] = [] ++ []`) while the window `5` is past the
trace's end: `0 < n` is needed. -/
theorem sq_fail : sqTr.drop sqX0.a = (([] : List UInt64).map TItem.squeeze).zip ([] : List Dig) ++ []
    ∧ ¬ sqX0.a < sqTr.length :=
  ⟨rfl, by decide⟩

/-- The component's non-vacuity (gate convention): `sq_a_le` at a one-squeeze sub-protocol on `sqTr`; with no squeeze
the conclusion fails while the drop premise holds; the windows' cap at `5` is strictly between `0` and `1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := SqX GF 64
  premises sx := 0 < sx.n ∧ sqTr.drop sx.a = (([0] : List UInt64).map TItem.squeeze).zip [dig0] ++ []
  honestAccepts sx := sx.a < sqTr.length
    ∧ (sqTr.drop sqX0.a = (([] : List UInt64).map TItem.squeeze).zip ([] : List Dig) ++ [] ∧ ¬ sqX0.a < sqTr.length)
    ∧ (0 : ℝ≥0∞) < scEps 5 ∧ scEps 5 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨sqX1, ⟨Nat.one_pos, sq_drop1⟩, sq_fix, sq_fail, scEps_pos, scEps_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
