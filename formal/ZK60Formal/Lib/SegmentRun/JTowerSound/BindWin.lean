/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (1): **the bind window on the block
root**, as a keyed two-start window (`LaterKWin2.IsLWinK2`) whose schedule is the bind alone.

Under option (a) each block's first-rung kind splits into the BIND window on the block root (the bind's four absorbs
and its `wT` draws are run-chain steps there) and the first-rung window on the tower root `c_T`. The bind window's
schedule is `bindCs J P := [J.bindSub P]` (`FirstFS.JFirst.bindSub`: the source claims' batching, one round of `wT`
draws at entry `J.a₁`), read with keys on the forest (`LaterKWin.toTFK`), entry start `sEnt < J.a₁`, any head start.
Its plug-in facts for `RunFS` are `LaterKWin2`'s at this schedule:

* the schedule's facts: `bindCs_sk` (one skeleton `⟨J.a₁, J.R₁, J.errB⟩`), `bindCs_and`, **`bindCs_rbr`** (the bind is
  round-by-round sound, `B6bFirstFS.bindCSub_rbr`), `bindCs_eps` (its error `J.errB` under any cap above it),
  `bindCs_win` (its window is past `sEnt`);
* **`bindW_round`** (PROBABILITY BOUND: RunFS's `hround` at a bind window, the per-step escape at most `csE`, through
  `LaterKWin2.lK2_round`), `bindW_e` (cap);
* the stability on the step family: `allSt_handL_one` (the hand-off schedule of one member is that member, never
  released), **`bind_famL`** (`JFamEq` of the schedule's state from the bind's data freeze, through
  `FirstFS.JFirst.rd_bind`); on the forest: **`root_logged_forest`** (a root a family reading names in its first `s`
  entries is absorbed in the logged chain, so logged, and the run's reader `absDigC (chainEncB key ..)` reads it),
  `hroot_forest`, **`hdat_forest`** (the bind's log-read data and U's log row frozen on the forest root's family,
  `FirstData.hdat_of_roots`), **`bindW_fam`** (the window's `hfam` at a statement reader whose two roots are named in
  the first `sEnt` entries), **`bindW_stab`** (RunFS's `hstab` at a bind window, through `LaterKWin2.lK2_stabF`).

Named premises (none carrying a conclusion): the reader premises `haR`/`hhR` (the statement's roots are absorbs of
the block's transcript among the header's first `sEnt` entries; `PosRd.haR_xOfJP`/`hhR_xOfJP` give them for J's
positional reader when its positions are below `sEnt`), `sEnt ≤ J.a₁`, the cap `J.errB ≤ εmax`.

Witness `nonVacuity`: the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round fixture bounds an escape set
with a member (`LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`), the engine `bindW_round` runs
through; failure fixture `bw_relFail`: the one-member hand-off schedule is NOT released (its member's release is
`False`), so a dead bind stays dead (`allSt_handL_one` is not trivial).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterKWin2
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BindWin

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (NIt NItB nestEncB keyBytes Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_round lK2_e lK2_stabF)
open scoped ENNReal

/-! ## 1. The bind's schedule -/

section Sched

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q)

/-- **The bind window's schedule**: the bind alone. -/
noncomputable def bindCs (P : List (Q × Dig)) : List (CSub Dig) := [J.bindSub P]

theorem bindCs_sk (P : List (Q × Dig)) : (bindCs J P).map CSub.sk = [⟨J.a₁, J.R₁, J.errB⟩] := rfl

theorem bindCs_and (P : List (Q × Dig)) : ANd (bindCs J P) := trivial

/-- **The bind is round-by-round sound** (`bindCSub_rbr`). -/
theorem bindCs_rbr [NeZero J.p] [DecidableEq Qc] (P : List (Q × Dig)) :
    ∀ c ∈ bindCs J P, RbrWide c.R.n c.R.w c.St c.ε := by
  intro c hc
  rw [bindCs, List.mem_singleton] at hc
  subst hc
  exact ZK60.B6b.bindCSub_rbr J.p J.eF J.enc J.e J.uw J.src J.upart (J.datB P) J.eQ J.a₁ J.hasMsg₁ J.lab₁ J.xOf₁
    J.dec₁ J.rel₁

theorem bindCs_eps (εmax : ℝ≥0∞) (hε : J.errB ≤ εmax) (P : List (Q × Dig)) : ∀ c ∈ bindCs J P, c.ε ≤ εmax := by
  intro c hc
  rw [bindCs, List.mem_singleton] at hc
  subst hc
  exact hε

theorem bindCs_win (sEnt : ℕ) (hs : sEnt < J.a₁) (P : List (Q × Dig)) : ∀ c ∈ bindCs J P, sEnt < c.a := by
  intro c hc
  rw [bindCs, List.mem_singleton] at hc
  subst hc
  exact hs

end Sched

/-! ## 2. The one-member hand-off schedule -/

section One

variable {D : Type}

/-- **The hand-off schedule of one member is that member, never released.** -/
theorem allSt_handL_one (W : UInt64 → ℕ) (c : CSub D) (τ : List (TItem × D)) :
    allSt W (handL W [c]) τ ↔ τ.length < c.a ∨ rdAlive W c τ := by
  constructor
  · intro h
    have h0 := h 0 _ rfl
    rcases h0 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact h3.elim
  · intro h k c' hk
    rcases k with _ | k
    · have e : withRel c (relOf W []) = c' := Option.some.inj hk
      subst e
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · simp [handL] at hk

end One

/-! ## 3. The stability on the step family -/

section Fam

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx Q) {It' : Type}

/-- **The bind window's state is frozen on the step family** once the bind's data and U's row at the bind's header
are (`rd_bind`). -/
theorem bind_famL (C : ChainEnc It' Q Dig) (toT : It' → TItem) (S : Steps It') (s : ℕ)
    (hdat : JFamEq C toT S s (fun P L => (J.datB P (J.xOf₁ (L.take J.a₁)), J.uB P (J.xOf₁ (L.take J.a₁))))) :
    JFamEq C toT S s (fun P X => allSt J.W (handL J.W (bindCs J P)) X) := by
  intro H P P' τ qs hc hl hq hpre hans L hL
  have hrd : rdAlive J.W (J.bindSub P) L = rdAlive J.W (J.bindSub P') L :=
    J.rd_bind C toT S s hdat H P P' τ qs hc hl hq hpre hans L hL
  show allSt J.W (handL J.W (bindCs J P)) L = allSt J.W (handL J.W (bindCs J P')) L
  apply propext
  simp only [bindCs]
  rw [allSt_handL_one, allSt_handL_one, hrd]
  rfl

end Fam

/-! ## 4. Roots named on a forest root's family are logged -/

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **A root a forest family reading names in its first `s` entries is logged**, and the run's reader
`absDigC (chainEncB key ..)` reads its query as the root (`FirstNest.root_logged_nest`'s forest twin). -/
theorem root_logged_forest (S : Steps (ItF R Ks L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (c : ι) (H : QB L → Dig)
    (P : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
    (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs) (hl : s ≤ τ.length)
    (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (Lr : List (TItem × Dig)) (hLr : JFam (toTFK R Ks L off) S τ Lr)
    (lbl : List UInt8) (a d : Dig) (hmem : (TItem.absorb (keyBytes key ++ lbl) a.toList, d) ∈ (Lr.take a₁).take s) :
    ∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some a := by
  rw [List.take_take, Nat.min_eq_left hsa] at hmem
  have hτ := jfam_take_mem (toTFK R Ks L off) S τ Lr hLr s hl _ hmem
  obtain ⟨⟨it, d'⟩, hit, he⟩ := List.mem_map.mp hτ
  simp only [toTE, Prod.mk.injEq] at he
  obtain ⟨hg, hit1⟩ := nestK_entry_std R L off it.1 lbl key a he.1
  obtain ⟨d'', hl'⟩ := chain_item_link_mem _ H hc _ d' hit
  obtain ⟨e, he', hee⟩ := List.mem_map.mp (hq _ hl')
  refine ⟨e, he', ?_⟩
  rw [hee]
  have e2 : ((forestJ R Ks L st hinj hst).toEnc c).link d'' it
      = (nestEncB R key domain hs L hL).link d'' ⟨_, hg⟩ := by
    obtain ⟨itv, hk⟩ := it
    simp only at hit1
    subst hit1
    rfl
  rw [e2]
  exact absDigC_nest_std R L key domain hs hL key domain hs hL lbl a hg d''

/-- **`hdat_of_roots`'s premise on a forest root**: for a statement reader whose two roots are named by absorbs of the
block's transcript (key `key`) among the header's first `s` entries, both are logged and read by the run's reader. -/
theorem hroot_forest (S : Steps (ItF R Ks L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (c : ι) {Sx : Type}
    (xOf₁ : List (TItem × Dig) → Sx) (aR hR : Sx → Option Dig) (labA labH : List UInt8)
    (haR : ∀ hdr a, aR (xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ Lr, JFam (toTFK R Ks L off) S τ Lr → ∀ a r, aR (xOf₁ (Lr.take a₁)) = some a →
          hR (xOf₁ (Lr.take a₁)) = some r →
          (∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some a)
            ∧ (∃ e ∈ P, absDigC (chainEncB key domain hs L hL) e.1 = some r) := by
  intro H P _ τ qs hc hl hq _ _ Lr hLr a r ha hr
  obtain ⟨da, hda⟩ := haR _ a ha
  obtain ⟨dr, hdr⟩ := hhR _ r hr
  exact ⟨root_logged_forest R Ks L st hinj hst off key domain hs hL S s a₁ hsa c H P τ qs hc hl hq Lr hLr labA a da
      hda,
    root_logged_forest R Ks L st hinj hst off key domain hs hL S s a₁ hsa c H P τ qs hc hl hq Lr hLr labH r dr hdr⟩

/-- **The bind's log-read data and U's log row are frozen on a forest root's family** (`hdat_of_roots` with the run's
reader). -/
theorem hdat_forest (tags : Role → MTag) (h64 : 64 ≤ L) {K μ Qc Sx : Type} [Field K] [Algebra ZK60.Circuit.GF K]
    [Fintype μ] [Fintype Qc] {kr h : ℕ} {γ : Type} (A : OC (QB L) Dig γ) (U : K) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K)
    (aR hR : Sx → Option Dig) (S : Steps (ItF R Ks L)) (s a₁ : ℕ) (hsa : s ≤ a₁) (c : ι)
    (xOf₁ : List (TItem × Dig) → Sx) (labA labH : List UInt8)
    (haR : ∀ hdr a, aR (xOf₁ hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take s)
    (hhR : ∀ hdr r, hR (xOf₁ hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take s) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) S s (fun P Lr =>
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows Cf vf aR hR P (xOf₁ (Lr.take a₁)),
        uLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) U nA dA dH pos rows aR hR P (xOf₁ (Lr.take a₁)))) :=
  hdat_of_roots tags L h64 A _ U nA dA dH pos rows Cf vf aR hR _ (toTFK R Ks L off) S s a₁ xOf₁
    (hroot_forest R Ks L st hinj hst off key domain hs hL S s a₁ hsa c xOf₁ aR hR labA labH haR hhR)

end Forest

/-! ## 5. The bind window's plug-in facts at J's first rung -/

section Plug

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra ZK60.Circuit.GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := ZK60.Circuit.GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (sh : ZK60.B6b.TowerExec.Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (nA dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log, at the forest rule `Wf`, the run's reader `absDigC (chainEncB key ..)`. -/
local notation "jB" => ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf tags
  h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2

/-- **The bind window's `hfam`** at J's first rung: the hand-off schedule of the bind alone is frozen on the forest
root's family at the entry start `sEnt`, when the statement reader names its two roots among the header's first
`sEnt` entries. -/
theorem bindW_fam (sEnt : ℕ) (hsa : sEnt ≤ a₁) (c : ι) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
      (fun P X => allSt Wf (handL Wf (bindCs (jB) P)) X) :=
  bind_famL (jB) ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) sEnt
    (hdat_forest R Ks L st hinj hst off key domain hs hL tags h64 A U nA dA dH pos rows _ _ aRJ hRJ
      (stepsF R Ks L off Wf hW hW64) sEnt a₁ hsa c xOf labA labH haR hhR)

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kB : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **RunFS's `hround` at a bind window** (PROBABILITY BOUND): the per-step escape of the bind window's state is at
most its charge `csE` (`LaterKWin2.lK2_round` at the bind's schedule). -/
theorem bindW_round (hε : (jB).errB ≤ εmax)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd sEnt Wd hd w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  have : NeZero (jB).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  exact lK2_round (hW := hW) (hW64 := hW64) (fun P => bindCs_sk (jB) P) (fun P => bindCs_and (jB) P)
    (fun P => bindCs_rbr (jB) P) (fun P => bindCs_eps (jB) εmax hε P) hw

/-- **The cap at a bind window.** -/
theorem bindW_e
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd sEnt Wd hd w) :
    ∀ τ it, Wd.e w τ it ≤ εmax :=
  lK2_e hw

/-- **RunFS's `hstab` at a bind window** (`LaterKWin2.lK2_stabF` with `bindW_fam`). -/
theorem bindW_stab (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd sEnt Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (bindW_fam U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 sh hn hnQ mw e kr B wT a₁ a₂ kk xOf
    tags h64 A nA dA dH pos rows coef Pb xW2 sEnt hsa (Wd.root w) labA labH haR hhR)

end Plug

/-! ## Fixtures -/

section NonVac

/-- **Failure fixture**: the one-member hand-off schedule is never released: a member dead at a reading past its
window (here the member whose state is `False`, window `0`) leaves the schedule dead. -/
theorem bw_relFail :
    ¬ allSt (fun _ => 1) (handL (fun _ => 1) [(⟨0, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0,
      fun _ _ => False, fun _ => True⟩ : CSub (Fin 64))]) ([] : List (TItem × Fin 64)) := by
  rw [allSt_handL_one]
  rintro (h | ⟨-, h⟩)
  · exact Nat.lt_irrefl 0 h
  · revert h
    rcases cRd (⟨0, fun _ => 1, fun _ => false, fun _ => []⟩ : Rounds) (fun _ => 1)
      (([] : List (TItem × Fin 64)).drop 0) with _ | ⟨ptr, pm, ds⟩
    · exact id
    · exact id

/-- The component's non-vacuity (gate convention, module header): the round bound's core `LaterPlug.lp_round` at
`WinCs`'s one-round fixture bounds an escape set with a member (`LaterWin.lw_mem`) by a charge below `1`
(`WinCs.c1_bound_lt_one`); failure fixture `bw_relFail` (the bind window's schedule is never released). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ allSt (fun _ => 1) (handL (fun _ => 1) [(⟨0, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0,
      fun _ _ => False, fun _ => True⟩ : CSub (Fin 64))]) ([] : List (TItem × Fin 64))
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, bw_relFail⟩, lw_mem, LaterPlug.lp_round, c1_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.BindWin
