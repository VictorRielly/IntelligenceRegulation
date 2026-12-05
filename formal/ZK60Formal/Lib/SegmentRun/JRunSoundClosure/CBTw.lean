/-
D102 step 7, J7 closure B (session 7, item 1): **`WinOK` at the tower kinds' windows** (the bind window, the
first-rung window on `c_T`, the later-rungs window), assembled from the tower and later lanes' gated plug-in lemmas;
their files are not modified.

All three kinds are two-start keyed windows (`LaterKWin2.IsLWinK2`). Their heads are read through a GUARD on the item
count (as `CBGrd`'s stage guards), so the heads bound `hh` holds on every output:

* `gHd S n hd` (keep `hd a` when its heads carry at most `n` items, else `[]`), **`gHd_hh`** (at most `n` items on
  every output), `gHd_of`, `gHd_cases`, **`hdShape_gHd`** (`BindEvJ.HdShape` survives the guard);
* the generic constructor **`winOK_lK2`**: an `IsLWinK2` window is `WinOK` (cap `εmax`, `n` items) from its schedule's
  round facts (`hsk`, `hch`, `hR`, `hε`, as `LaterKWin2.lK2_round` takes them), its family stability `hfam`
  (`lK2_stabF`), the head shape at a positive head start (`lK2_cov` via `BindEvJ.hdShape_hhdE`) and a heads bound;
  `rg_lK2` (its range fact for `CBFor2.hdis_of_ranges_top`: `inW = csIn sEnt`);
* **`winOK_bindJ`** (the bind window at J's first rung `FirstJ.jfJL`: `BindWin.bindCs_sk` / `bindCs_and` /
  `bindCs_rbr` / `bindCs_eps`, `BindWin.bindW_fam`); **`winOK_ct`** (the first-rung window on `c_T`:
  `FirstCtSub.csT_sk` / `csT_and` / `csT_rbr` / `csT_eps`, `FirstCtStab.ctFam`); **`winOK_lj`** (the later-rungs
  window at `LaterFamJ.ljCsF`: `LaterPlug.ljSix_sk` / `ljSix_and` / `ljSix_eps`, `LaterFamJ.ljFamJ`; the members'
  round facts `hRl` are NAMED, their source being `LaterSix.six_rbr` at J's two rung codes and BASE's
  `lbaseCSub_rbr`).

Named premises (none carrying a conclusion): the schedules' code facts as the owning lanes state them (`henc`, `hdm`,
`h2`, `hmca`, `hh`; `hRl` for the later rungs), the window orders, the caps (`J.errB ≤ εmax`, `J.errR ≤ εmax`,
`ljCapL ≤ εmax`), the readers' premises (`haR`, `hhR`, `hgy`, `ha2`, `hM0`), `0 < sHd` and the head shape of the
UNGUARDED heads (`BindEvJ.hdShape_lift` at J).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the guard keeps a one-head list of two items at bound `2` and the head
shape survives it (`fxT_keep`); failure fixture `fxT_drop`: at bound `1` the same heads are dropped, so the unguarded
heads' count is not bounded by `1`. No new probability bound (the round bounds are the lanes' `lK2_round` instances).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBWd
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtStab
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterEvJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterPlug
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JTower (JFirst JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_round lK2_e lK2_stabF lK2_cov)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape hdShape_hhdE)
open scoped ENNReal

/-! ## 1. The heads guard -/

section Grd

variable {It α : Type}

/-- **The guarded heads**: keep `hd a` when its heads carry at most `n` items, else no heads. -/
def gHd (S : Steps It) (n : ℕ) (hd : α → List It) (a : α) : List It :=
  CBGrd.gL (fun l => (l.flatMap S.items).length) n (hd a)

/-- **The guarded heads carry at most `n` items** on every output. -/
theorem gHd_hh (S : Steps It) (n : ℕ) (hd : α → List It) (a : α) : ((gHd S n hd a).flatMap S.items).length ≤ n :=
  CBGrd.gL_cnt (fun l => (l.flatMap S.items).length) (by simp) n (hd a)

theorem gHd_of (S : Steps It) (n : ℕ) (hd : α → List It) (a : α) (h : ((hd a).flatMap S.items).length ≤ n) :
    gHd S n hd a = hd a :=
  CBGrd.gL_of _ n (hd a) h

theorem gHd_cases (S : Steps It) (n : ℕ) (hd : α → List It) (a : α) : gHd S n hd a = hd a ∨ gHd S n hd a = [] :=
  CBGrd.gL_cases _ n (hd a)

/-- **The head shape survives the guard.** -/
theorem hdShape_gHd (S : Steps It) (n : ℕ) (hd : α → List It) (sHd sEnt : ℕ) (h : HdShape hd S sHd sEnt) :
    HdShape (gHd S n hd) S sHd sEnt := by
  intro a
  rcases gHd_cases S n hd a with e | e
  · rw [e]
    exact h a
  · exact Or.inl e

end Grd

/-! ## 2. The generic two-start window -/

section Gen

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {ι : Type} {st : ι → QB L} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {off : Option Dig → UInt64} {Wf : UInt64 → ℕ}
variable {W α : Type} {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {sHd sEnt : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **A two-start keyed window is `WinOK`** (cap `εmax`, at most `n` items) from its schedule's round facts, its
family stability at the entry start, the head shape at a positive head start, and a heads bound. -/
theorem winOK_lK2 (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (hsk : ∀ P, (cs P).map CSub.sk = sk) (hch : ∀ P, ANd (cs P))
    (hR : ∀ P, ∀ c ∈ cs P, RbrWide c.R.n c.R.w c.St c.ε) (hε : ∀ P, ∀ c ∈ cs P, c.ε ≤ εmax)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P X => allSt Wf (handL Wf (cs P)) X))
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w where
  round := lK2_round (hW := hW) (hW64 := hW64) hsk hch hR hε hw
  stab := lK2_stabF hw hfam
  cov := lK2_cov (hW := hW) (hW64 := hW64) hw (fun a hl => hdShape_hhdE h0 hsh a hl)
  e := lK2_e hw
  hh := fun a => by
    rw [hw.heads_eq]
    exact hhb a

/-- **The range fact at a two-start window** (`inW = csIn sEnt`, unbounded above) for
`CBFor2.hdis_of_ranges_top`'s off-root windows and `CBForest`'s `c_T` sums. -/
theorem rg_lK2 (hw : IsLWinK2 R Ks st kB domain hL off Wf cs sk εmax sHd sEnt Wd hd w) (lo : ℕ) (hlo : lo ≤ sEnt)
    (its : List (ItF R Ks L)) (h : Wd.inW w its) : lo ≤ its.length :=
  CBWd.rg_csIn sEnt lo hw.inW_eq hlo its h

end Gen

/-! ## 3. The bind window at J's first rung -/

section Bind

open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs bindCs_sk bindCs_and bindCs_rbr bindCs_eps bindW_fam)
open ZK60.B6b.TowerExec (keyBytes Role)
open ZK60.Lib.SegmentRun.JTower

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

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kB : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **THE BIND WINDOW IS `WinOK`** (cap `εmax`, at most `n` items): `BindWin`'s schedule facts and `bindW_fam`. -/
theorem winOK_bindJ (hε : (jB).errB ≤ εmax) (hsa : sEnt ≤ a₁) (labA labH : List UInt8)
    (haR : ∀ hdr a, aRJ (xOf hdr) = some a → ∃ d, (TItem.absorb (keyBytes key ++ labA) a.toList, d) ∈ hdr.take sEnt)
    (hhR : ∀ hdr r, hRJ (xOf hdr) = some r → ∃ d, (TItem.absorb (keyBytes key ++ labH) r.toList, d) ∈ hdr.take sEnt)
    (h0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd sEnt Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  have : NeZero (jB).p := ⟨by show (18446744069414584321 : ℕ) ≠ 0; decide⟩
  exact winOK_lK2 hinj hst hW hW64 (fun P => bindCs_sk (jB) P) (fun P => bindCs_and (jB) P)
    (fun P => bindCs_rbr (jB) P) (fun P => bindCs_eps (jB) εmax hε P)
    (bindW_fam U hbij R Ks st hinj hst off key domain hs hL Wf hW hW64 sh hn hnQ mw e kr B wT a₁ a₂ kk xOf tags h64 A
      nA dA dH pos rows coef Pb xW2 sEnt hsa (Wd.root w) labA labH haR hhR)
    h0 hsh n hhb hw

end Bind

/-! ## 4. The first-rung window on `c_T` -/

section Ct

open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT csT_sk csT_and csT_rbr csT_eps)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (ctFam)

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **THE FIRST-RUNG WINDOW ON `c_T` IS `WinOK`** (cap `εmax`, at most `n` items): `FirstCtSub`'s schedule facts
and `FirstCtStab.ctFam`. -/
theorem winOK_ct [NeZero J.p] {d : ℕ} (henc : Function.Injective J.enc) (hdm : Code.MinDist (LinearMap.range J.enc) d)
    (h2 : 2 * J.e < d) (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B) (hh : J.h ≤ 64) (ha : aT ≤ a₃)
    (hε : J.errR ≤ εmax) (hs1 : 1 ≤ sEnt)
    (hgy : ∀ WR : UInt64 → ℕ, JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)) (toTFK R Ks L off)
      (stepsF R Ks L off Wf hW hW64) sEnt (fun P Lr => (cRd J.R₂h WR (Lr.drop aT)).map
        (fun st => (st.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))))
    (h0 : 0 < sHd) (hsh : HdShape hdw (stepsF R Ks L off Wf hW hW64) sHd sEnt) (n : ℕ)
    (hhb : ∀ a, ((hdw a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w :=
  winOK_lK2 hinj hst hW hW64 (fun P => csT_sk J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)
    (fun P => csT_and J R Ks off st hinj hst A iP iA f lbl aT a₃ labB ha P)
    (fun P => csT_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hdm h2 hmca a₃ labB hh P)
    (fun P => csT_eps J R Ks off st hinj hst A iP iA f lbl aT a₃ labB εmax hε P)
    (ctFam J R Ks off st hinj hst A iP iA f lbl aT a₃ labB Wf hW hW64 (Wd.root w) sEnt hs1 hgy)
    h0 hsh n hhb hw

end Ct

/-! ## 5. The later-rungs window -/

section Lj

open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF ljFamJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL ljSix_sk ljSix_and ljSix_eps)
open ZK60.Circuit (GF gP)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L} {εmax : ℝ≥0∞}
  {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **THE LATER-RUNGS WINDOW IS `WinOK`** (cap `εmax`, at most `n` items) at J's schedule `ljCsF` with skeleton the
schedule's own at the empty log: `LaterPlug.ljSix_sk` / `ljSix_and` / `ljSix_eps`, `LaterFamJ.ljFamJ`. The members'
round facts `hRl` are named (source: `LaterSix.six_rbr` at J's rung codes and BASE's `lbaseCSub_rbr`). -/
theorem winOK_lj
    (hRl : ∀ P, ∀ c ∈ ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
      b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      ((ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map
          CSub.sk)
      εmax sHd (a2 - 1) Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  refine winOK_lK2 hinj hst hW hW64 (fun P => ?_) (fun P => ?_) hRl (fun P c hc => le_trans ?_ hcap)
    (ljFamJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
      aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW hW64
      (Wd.root w) ha2 hM0)
    hs0 hsh n hhb hw
  · unfold ljCsF
    apply ljSix_sk
  · unfold ljCsF
    apply ljSix_and <;> assumption
  · unfold ljCsF at hc
    revert c
    apply ljSix_eps

end Lj

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound

/-- One squeeze head of width two (`LaterKWin2.lk2S`). -/
def fxHd : Unit → List (ItB 64) := fun _ => [sq1 0]

/-- **The guard keeps a one-head list of two items at bound `2`**, and the head shape (`sHd = 1`, `sEnt = 2`)
survives it. -/
theorem fxT_keep : gHd LaterKWin2.lk2S 2 fxHd () = fxHd ()
    ∧ HdShape (gHd LaterKWin2.lk2S 2 fxHd) LaterKWin2.lk2S 1 2 :=
  ⟨gHd_of _ 2 fxHd () (le_of_eq LaterKWin2.lk2_len),
    hdShape_gHd LaterKWin2.lk2S 2 fxHd 1 2 BindEvJ.bvHd_ok⟩

/-- **Failure fixture**: at bound `1` the guard drops the same heads, whose two items exceed it; without the guard
the heads' count is not bounded by `1`. -/
theorem fxT_drop : gHd LaterKWin2.lk2S 1 fxHd () = []
    ∧ ¬ (((fxHd ()).flatMap LaterKWin2.lk2S.items).length ≤ 1) := by
  have h2 : ((fxHd ()).flatMap LaterKWin2.lk2S.items).length = 2 := LaterKWin2.lk2_len
  refine ⟨?_, by rw [h2]; decide⟩
  have hn : ¬ (((fxHd ()).flatMap LaterKWin2.lk2S.items).length ≤ 1) := by rw [h2]; decide
  unfold gHd CBGrd.gL
  rw [ite_eq_right_iff]
  exact fun h => absurd h hn

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := gHd LaterKWin2.lk2S 2 fxHd () = fxHd ()
    ∧ HdShape (gHd LaterKWin2.lk2S 2 fxHd) LaterKWin2.lk2S 1 2
  honestAccepts _ := gHd LaterKWin2.lk2S 1 fxHd () = []
    ∧ ¬ (((fxHd ()).flatMap LaterKWin2.lk2S.items).length ≤ 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxT_keep, fxT_drop⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw
