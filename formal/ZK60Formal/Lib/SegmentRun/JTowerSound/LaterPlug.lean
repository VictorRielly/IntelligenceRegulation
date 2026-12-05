/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L23: **the later rungs' window as
a plug-in on J's forest, and its per-root cap** (the ruling-independent part of the plug-in; the closure lane's
`WinF.hF_of_kinds` takes the cap).

The later rungs' window is a HAND-OFF schedule (`LaterWin.handL`: each member released when the next enters its window
doomed), and its members read the prover's log (the extracted tables at the W2 / W3 / BASE roots), so the schedule is
a function of the log `P`. `WinBF.IsBWin` fixes the heads (`headsF`, J's steps through `M`) and its round bound needs
members never released; here the window's data equations are those of `IsBWin` with the schedule `handL (cs P)` and the
heads a parameter (the root's chain heads past `M`: the bind, the first rung, the later rungs, BASE).

**What is proved.**
* **`lrP_round`**: `LaterWin.lrW_round` for a LOG-DEPENDENT hand-off schedule (`WinCs.csW_round` with the frame from
  `handL_frame`; one skeleton for every log);
* **`IsLWin`** (data equations: root, range `csIn s`, state `gSt … (handL (cs P)) …`, start `s`, heads `hd`, error
  `csE … sk εmax …`), **`lPlug_round`**, **`lPlug_e`**, **`lPlug_stab`**, `lPlug_cov`, **`lPlug_start`** (the window is
  not escaped at the first `s` heads when no member starts there);
* the instance: **`ljCapL`** (the later rungs' cap: the maximum of W2's and W3's rung errors `rungErr` and BASE's
  `lbaseErr` at J's biases), **`ljSix_eps`** (every member of J's schedule `ljSixCs` has error at most `ljCapL`, for
  every reader of the log), **`ljSix_sk`** (the schedule's skeleton does not depend on the log readers: `hsk`),
  `ljSix_win` (every member starts after `s` when W2's window does).
Premises named (none carrying a conclusion): the members' round facts `hR` (`LaterSix.six_rbr`), the window order
`hch` (`LaterSix.six_and`'s form, `ljSix_and`), the one-key stability `hstab0` at the start segment, `hwin`.
OPEN (the event part): the window's end-escape on the root's chain needs the root's heads past `M` (the tower lane's
event chain, `BatChainX`/`BindRdJ`); `LaterPos.ljSix_pos` is the escape on that chain's items.

Witness (`nonVacuity`): `lrP_round` at `WinCs`'s one-round fixture as a constant schedule bounds the escape set at the
doomed chain `tau0` and the next squeeze, which has a member (`LaterWin.lw_mem`), by a charge below `1`
(`WinCs.c1_bound_lt_one`); failure fixture `LaterWin.lw_fail` (`HandOK` fails at the doomed chain).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgtJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterPlug

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ forestJ_start)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open scoped ENNReal

/-! ## 1. A log-dependent hand-off schedule -/

section Gen

variable {D It' Q : Type} [Fintype D] [Nonempty D] [DecidableEq D]

/-- **`hround` at a log-dependent hand-off schedule**: each member (at every log) round-by-round sound with error at
most `εmax`, the windows nondecreasing at every log, one skeleton for every log. -/
theorem lrP_round (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (cs : List (Q × D) → List (CSub D)) (sk : List CSk)
    (hsk : ∀ P, (cs P).map CSub.sk = sk) (hch : ∀ P, ANd (cs P))
    (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (εmax : ℝ≥0∞) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (toT : It' → TItem) (S : Steps It') (hS : StepsOK W toT S) (P : List (Q × D)) (τ : List (It' × D)) (it : It')
    (hbd : ∃ hs : List It', τ.map Prod.fst = hs.flatMap S.items)
    (hns : ¬ csSt W (fun P => handL W (cs P)) toT P τ) :
    (PMF.uniformOfFintype (Fin (S.wd it) → D)).toOuterMeasure
        {b | csSt W (fun P => handL W (cs P)) toT P (τ ++ S.ents it (List.ofFn b))}
      ≤ csE W sk εmax toT τ it :=
  csW_round W hW (fun P => handL W (cs P)) sk (fun P => (handL_sk W (cs P)).trans (hsk P)) εmax
    (fun P c hc => by
      obtain ⟨c₀, h0, -, hRe, hεe, hSt⟩ := handL_mem W (cs P) c hc
      rw [hRe, hεe, hSt]
      exact hR P c₀ h0)
    (fun P c hc => by
      obtain ⟨c₀, h0, -, -, hεe, -⟩ := handL_mem W (cs P) c hc
      rw [hεe]
      exact hε P c₀ h0)
    (fun P => handL_frame W (cs P) (hch P)) toT S hS P τ it hbd hns

/-- Every member of `handL cs` starts after `s` when every member of `cs` does. -/
theorem handL_win (W : UInt64 → ℕ) (cs : List (Q × D) → List (CSub D)) (s : ℕ) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a) :
    ∀ P, ∀ c ∈ handL W (cs P), s < c.a := by
  intro P c hc
  obtain ⟨c₀, h0, ha, -⟩ := handL_mem W (cs P) c hc
  rw [ha]
  exact hwin P c₀ h0

end Gen

/-! ## 2. The later rungs' window on the forest -/

section Plug

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (kB : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type}

/-- **Window `w` IS a later-rung window on a root** (data equations only): the hand-off schedule `handL (cs P)` (at
the log `P`), skeleton `sk`, cap `εmax`, start `s`, heads `hd`. -/
structure IsLWin (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) (εmax : ℝ≥0∞) (s : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L)) (w : W) : Prop where
  root_eq : st (Wd.root w) = (kB, ⟨startMsg domain, hL⟩)
  inW_eq : Wd.inW w = csIn s
  St_eq : Wd.St w = gSt (RlF R Ks L kB) s (fun c => Wf (c + o)) (fun P => handL (fun c => Wf (c + o)) (cs P))
    (toTF R Ks L off o)
  s_eq : Wd.s w = s
  heads_eq : Wd.heads w = hd
  e_eq : Wd.e w = csE (fun c => Wf (c + o)) sk εmax (toTF R Ks L off o)

variable {R Ks st hinj hst kB domain hs hL off o Wf hW hW64}
variable {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {s : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **`hround` at a later-rung window**, from the members' round facts, the window order and one skeleton. -/
theorem lPlug_round (hsk : ∀ P, (cs P).map CSub.sk = sk) (hch : ∀ P, ANd (cs P))
    (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hw : IsLWin R Ks st kB domain hL off o Wf cs sk εmax s Wd hd w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it := by
  intro P τ it hin hbd hns
  rw [hw.inW_eq] at hin
  rw [hw.St_eq] at hns ⊢
  rw [hw.e_eq]
  exact gW_round (RlF R Ks L kB) s (fun c => Wf (c + o)) (fun P => handL (fun c => Wf (c + o)) (cs P))
    (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) _ P τ it hin
    (fun hns' => lrP_round (fun c => Wf (c + o)) (fun _ => hW _) cs sk hsk hch hR εmax hε (toTF R Ks L off o)
      (stepsF R Ks L off Wf hW hW64) (stepsF_ok R Ks L off Wf hW hW64 o) P τ it hbd hns') hns

/-- **The cap at a later-rung window** (`WinF.hF_of_kinds`'s `he` at the later kind). -/
theorem lPlug_e (hw : IsLWin R Ks st kB domain hL off o Wf cs sk εmax s Wd hd w) :
    ∀ τ it, Wd.e w τ it ≤ εmax := by
  intro τ it
  rw [hw.e_eq]
  exact csE_le _ _ _ _ τ it

/-- **`hstab` at a later-rung window**, from the schedule's one-key stability at `s` entries of `chainEncB kB` under
the window rule. -/
theorem lPlug_stab (hoff : off kB = o) (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hstab0 : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain H τ qs → τ.length = s → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
      (∀ e ∈ P', e.2 = H e.1) → ∀ ext : List (TItem × Dig),
        allSt (fun c => Wf (c + o)) (handL (fun c => Wf (c + o)) (cs P))
            (τ.map (toTE (fun it : ItB L => it.1)) ++ ext)
          ↔ allSt (fun c => Wf (c + o)) (handL (fun c => Wf (c + o)) (cs P'))
            (τ.map (toTE (fun it : ItB L => it.1)) ++ ext))
    (hw : IsLWin R Ks st kB domain hL off o Wf cs sk εmax s Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) := by
  intro H P P' τ qs hc hin hq hpre hans
  rw [hw.inW_eq] at hin
  rw [hw.St_eq]
  exact gW_stab (chainEncB kB domain hs L hL) ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB)
    (forestJ_start kB domain hs hL (Wd.root w) hw.root_eq)
    (forest_link_rel R Ks L st hinj hst kB domain hs hL (Wd.root w))
    (toT1 := fun it : ItB L => it.1) (toTF_rel R Ks L off kB o hoff) (stepsF R Ks L off Wf hW hW64)
    (fun c => Wf (c + o)) (fun P => handL (fun c => Wf (c + o)) (cs P)) s
    (handL_win (fun c => Wf (c + o)) cs s hwin) hstab0 H P P' τ qs hc hin hq hpre hans

/-- **`hcov` at a later-rung window** (`WinCs.csW_cov`). -/
theorem lPlug_cov (hw : IsLWin R Ks st kB domain hL off o Wf cs sk εmax s Wd hd w) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) := by
  intro a pre it post h hsw
  rw [hw.inW_eq]
  rw [hw.s_eq] at hsw
  exact csW_cov (stepsF R Ks L off Wf hW hW64) s (Wd.heads w a) pre it post h hsw

/-- **The window is not escaped at its start** (the first half of the window's event): no member starts within the
first `s` entries, and the first `s` heads give at most `s` entries. -/
theorem lPlug_start (hwin : ∀ P, ∀ c ∈ cs P, s < c.a)
    (hw : IsLWin R Ks st kB domain hL off o Wf cs sk εmax s Wd hd w) (P : List (QB L × Dig)) (G : QB L → Dig)
    (a : α) (hhd : (((hd a).take s).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ s) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items)) := by
  rw [hw.St_eq, hw.heads_eq, hw.s_eq]
  exact gW_start (C2 := (forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (RlF R Ks L kB) (fun c => Wf (c + o))
    (fun P => handL (fun c => Wf (c + o)) (cs P)) (toTF R Ks L off o) (stepsF R Ks L off Wf hW hW64) s
    (handL_win (fun c => Wf (c + o)) cs s hwin) P G (hd a) hhd

end Plug

/-! ## 3. The per-root cap at J's later rungs -/

section Cap

open ZK60.B6b
open ZK60.B6b.TowerExec (Shp Batch)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix (sixCs)

/-- **The later rungs' cap**: the maximum of W2's and W3's rung errors (`rungErr` at J's biases, source shapes `s2`,
`s3`) and BASE's error (`lbaseErr` at shape `sB`). -/
noncomputable def ljCapL (K : Type) [Fintype K] (s2 s3 sB : Shp) (B2 B3 e2 e3 A eA : ℕ) : ℝ≥0∞ :=
  max (max (rungErr K (Fin (2 ^ s2.codeLog)) B2 2 e2 s2.checks (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
        (fp2Bias gP ^ (2 * (1 + 2 * s2.checks))))
      (rungErr K (Fin (2 ^ s3.codeLog)) B3 2 e3 s3.checks (fp2Bias gP ^ 2) (fp2Bias gP ^ 2) 1
        (fp2Bias gP ^ (2 * (1 + 2 * s3.checks)))))
    (lbaseErr K (Fin (2 ^ sB.codeLog)) A eA sB.checks (fp2Bias gP ^ 2) 1)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Sx : Type} (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2 a3 b3 : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)
  (nttLog : ℕ) (bIn : Sx → Batch) (eB : ℕ) {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
  (A eA aB : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8) (zOf : List (TItem × Dig) → Z)
  (relB : List (TItem × Dig) → Prop) (aP : ℕ) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
  (ext : List (TItem × Dig) → List UInt8 → List UInt8)

/-- **Every member of J's later-rung schedule has error at most `ljCapL`**, for every log reader (`Vn`, `Dn`, `dat`,
`un`, `Mn`). -/
theorem ljSix_eps (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
    (Mn : Z → Fin (2 ^ sB.codeLog) → K) :
    ∀ c ∈ ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un
      Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext, c.ε ≤ ljCapL K s2 s3 sB B2 B3 e2 e3 A eA := by
  intro c hc
  simp only [ljSixCs, sixCs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_max_of_le_left (le_max_of_le_left le_rfl)
  · exact le_max_of_le_left (le_max_of_le_left le_rfl)
  · exact le_max_of_le_left (le_max_of_le_right le_rfl)
  · exact le_max_of_le_left (le_max_of_le_right le_rfl)
  · exact le_max_of_le_right le_rfl
  · exact le_max_of_le_right le_rfl

/-- **The schedule's skeleton does not depend on the log readers** (`hsk` of `lPlug_round`). -/
theorem ljSix_sk (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn Dn' : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat dat' : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool))
    (un un' : List UInt8 → Fin (2 ^ s3.codeLog) → K) (Mn Mn' : Z → Fin (2 ^ sB.codeLog) → K) :
    (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A
        eA aB hasMsgB labB zOf relB aP hmP labP ext).map CSub.sk
      = (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn eB Dn' hqB dat'
        un' Mn' A eA aB hasMsgB labB zOf relB aP hmP labP ext).map CSub.sk := by
  simp only [ljSixCs, sixCs, List.map_cons, List.map_nil, LRungP.lhead_sk, LRungP.lbat_sk]
  rfl

/-- **The window order of J's schedule** (`hch` of `lPlug_round`), for every log reader. -/
theorem ljSix_and (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
    (Mn : Z → Fin (2 ^ sB.codeLog) → K) (h0 : a2 ≤ b2) (h1 : b2 ≤ a3) (h2 : a3 ≤ b3) (h3 : b3 ≤ aB) (h4 : aB ≤ aP) :
    ANd (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un
      Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext) :=
  ⟨h0, h1, h2, h3, h4, trivial⟩

/-- **Every member of J's schedule starts after `s`** when W2's window does (`hwin` of `lPlug_stab` / `lPlug_start`). -/
theorem ljSix_win (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
    (Mn : Z → Fin (2 ^ sB.codeLog) → K) (s : ℕ) (hs : s < a2) (h0 : a2 ≤ b2) (h1 : b2 ≤ a3) (h2 : a3 ≤ b3)
    (h3 : b3 ≤ aB) (h4 : aB ≤ aP) :
    ∀ c ∈ ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un
      Mn A eA aB hasMsgB labB zOf relB aP hmP labP ext, s < c.a := by
  intro c hc
  simp only [ljSixCs, sixCs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs
  · show s < b2
    omega
  · show s < a3
    omega
  · show s < b3
    omega
  · show s < aB
    omega
  · show s < aP
    omega

end Cap

end ZK60.Lib.SegmentRun.JTowerSound.LaterPlug

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterPlug

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open scoped ENNReal

/-- **`lrP_round` at the fixture** (`WinCs`'s one-round schedule as a constant log-dependent schedule): at the doomed
chain `tau0` and the next squeeze. -/
theorem lp_round :
    (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) :=
  lrP_round w1 w1_pos (fun _ : List (Unit × Fin 64) => [c1]) ([c1].map CSub.sk) (fun _ => rfl) (fun _ => trivial)
    (fun _ c hc => by rw [List.mem_singleton] at hc; subst hc; exact c1_rbr) wcE1
    (fun _ c hc => by rw [List.mem_singleton] at hc; subst hc; exact le_rfl) _ s1 c1_stepsOK [] tau0 (sq1 1) c1_hbd
    c1_tau0_not

/-- The component's non-vacuity (gate convention): `lrP_round` at `WinCs`'s one-round fixture bounds the escape set
(member: digest `0`, `LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`); failure fixture
`LaterWin.lw_fail` (`HandOK` fails at the doomed chain, so the cover needs the hand-offs). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ HandOK w1 [(TItem.squeeze 0, (0 : Fin 64))] [c1, cDead]
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, lw_fail⟩, lw_mem, lp_round, c1_bound_lt_one⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterPlug
