/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L30b: **`hfam` at J's
later-rungs window with J's cut readers** (record item 1 of session 13), hence RunFS's `hstab` at the two-start window
(`LaterKWin2.lK2_stabF` at the entry start `sEnt = a2 − 1`, ruling (a')).

**The readers.** Every log reader of J's later-rungs schedule is a CUT READER at the root its value names: the
extractor (a parameter: the closure lanes plug in the Merkle column extractors) applied to the prover's log cut at the
root's first keyed absorption under ANY label (`absAny`, `cutRdD`; `oRd` for a header value that may be missing):
* `Vn`, `un` (W3's table and U row) at W2's round-`k + 1` message, `Dn` (BASE's data row) at W3's;
* W2's table and U row (`w2Dat`'s `Vr`, `ur`) at the W2 root W2's statement reads by position (`a2 − 2`);
* BASE's mask row `Mn` at `zOf hdr := absAt hdr (aB − 1)`, BASE's mask root by position.
The cut is label-free because a header reader sees bytes only (`Block.absAt`); `absAny_of_absK` makes every keyed absorb
an `absAny` absorption, and the Merkle extraction bounds are uniform in the cut's reader (`B6bFirstW2.firstW2_extract_fail`
takes any `absOf`), so the extraction events stay the closure lanes' ones at `absOf := absAny`.

**Why they freeze on the step family.** A round message a reader has read is a logged absorb (`LaterFamRd.lf_fam_msg`,
`cutRdD_msg`); a header absorb before the logged length is one (`LaterFamRd.lf_fam_take`, `oRd_abs`). W2's root sits at
`a2 − 2 < a2 − 1 = sEnt ≤ |τ|` (the entry start, ruling (a')); BASE's mask root at `aB − 1` is read only after BASE's
round-0 message, and then `aB < |τ|` (`LaterCut.lf_fam_rd_lt`). The family is closed under `take` (`First3`'s `jfam_take`).

**What is proved.** `absAny`, `absAny_of_absK`, `cutRdD`, `oRd`, `cutRdD_of_mem`, **`cutRdD_msg`**, **`oRd_abs`**,
`ljCsF` (J's schedule at the log `P` with these readers); **`ljFamJ`** (`hfam`: `JFamEq` of the combined
state at the entry start `a2 − 1`, from `LaterMem.ljSix_mem` and `LaterCut.lf_fam2`); **`ljStabJ`** (RunFS's `hstab`
at a two-start window `IsLWinK2` whose schedule is `ljCsF` and entry start `a2 − 1`). Named premises (none carrying a
conclusion): `ha2 : 2 ≤ a2` (W2's window past its two header absorbs: at J `a2 = |pre| + 4`), `hM0 : hasMsgB 0 = true`
(BASE's round 0 has a message; `ljSix_pos`'s `hM0`). No probability bound.

Witness (`nonVacuity`): `oRd` at a missing header value is the default for every log; and a cut reader at bytes that
name no digest (`[7, 8]`) is the default whatever the log (`cutRdD_short`); failure fixture `lfj_absFail`: the
positional reader returns nothing at a squeeze (`Block.absAt`), so the root's position premise is a real check. No
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterMem

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_stabF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamRd (lf_fam_msg lf_fam_take)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK lc_absorb_logged lf_fam2 lf_fam_rd_lt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (w2X w2BIn w2Dat SxW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterMem (ljSix_mem)
open ZK60.Circuit (GF gP)

/-! ## 1. The label-free cut reader -/

section Cut

/-- **The digest a query absorbs under any keyed label** (32 bytes of data). -/
def absAny {L : ℕ} (y : QB L) : Option Dig :=
  match decodeLink y.2.1 with
  | some (_, ⟨.absorb _ x, _⟩) => digOf? x
  | _ => none

/-- A keyed absorb under one label is an absorb under some label. -/
theorem absAny_of_absK (lbl : List UInt8) {L : ℕ} (y : QB L) (r : Dig) (h : absK lbl y = some r) : absAny y = some r := by
  unfold absK at h
  unfold absAny
  split at h
  · rename_i l x _ hd
    rw [hd]
    by_cases hl : keyBytes y.1 ++ l = lbl
    · simp only [hl, ↓reduceIte] at h
      exact h
    · simp [hl] at h
  all_goals cases h

variable {L : ℕ} {γ β : Type} (A : OC (QB L) Dig γ)

/-- **A label-free cut reader**: at the root `r` the bytes `m` name, the extractor `x` applied to the prover's log cut
at `r`'s first absorption (any label); `dflt` if `m` names no root. -/
def cutRdD (x : List (QB L × Dig) → Dig → β) (dflt : β) (P : List (QB L × Dig)) (m : List UInt8) : β :=
  match digOf? m with
  | some r => x (cutAt absAny r (proverLog A P)) r
  | none => dflt

/-- **A cut reader at a header value that may be missing** (`dflt` without one). -/
def oRd (x : List (QB L × Dig) → Dig → β) (dflt : β) (P : List (QB L × Dig)) : Option (List UInt8) → β
  | some m => cutRdD A x dflt P m
  | none => dflt

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **A label-free cut reader at an absorb of the logged chain is frozen.** -/
theorem cutRdD_of_mem (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (lbl m : List UInt8) (d : Dig)
    (hm : (TItem.absorb lbl m, d) ∈ τ.map (toTE (toTFK R Ks L off))) :
    cutRdD A x dflt P' m = cutRdD A x dflt P m := by
  unfold cutRdD
  rcases hr : digOf? m with _ | r
  · rfl
  · simp only
    obtain ⟨y, hy, hy'⟩ := lc_absorb_logged R Ks L off st hinj hst G c lbl m r hr hc d hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hq y hy)
    rw [cutAt_proverLog_stable A absAny r P P' hpre ⟨e, he, absAny_of_absK lbl e.1 r hy'⟩]

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **A label-free cut reader at a round message read on a reading of the step family is frozen.** -/
theorem cutRdD_msg (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (Rr : Rounds) (W : UInt64 → ℕ) (a : ℕ)
    {ptr : List (List UInt8 × List Dig)} {pm : Option (List UInt8)} {ds : List Dig}
    (h : cRd Rr W (Lr.drop a) = some (ptr, pm, ds)) (i : ℕ) (m : List UInt8) (ds' : List Dig)
    (hi : ptr[i]? = some (m, ds')) (hm : Rr.hasMsg i = true) :
    cutRdD A x dflt P' m = cutRdD A x dflt P m := by
  obtain ⟨d, hd⟩ := lf_fam_msg R Ks L off Wf hW hW64 τ Lr hL Rr W a h i m ds' hi hm
  exact cutRdD_of_mem A R Ks off st hinj hst x dflt G c hc P P' hq hpre (Rr.lab i) m d hd

/-- **A cut reader at the absorb a family reading holds at a position before the logged length is frozen.** -/
theorem oRd_abs (x : List (QB L × Dig) → Dig → β) (dflt : β) (G : QB L → Dig) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)} (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (P P' : List (QB L × Dig)) (hq : ∀ y ∈ qs, y ∈ P.map Prod.fst) (hpre : P <+: P') (Lr : List (TItem × Dig))
    (hL : JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr) (p : ℕ) (hp : p < τ.length) :
    oRd A x dflt P' (Block.absAt Lr p) = oRd A x dflt P (Block.absAt Lr p) := by
  unfold Block.absAt
  rcases he : Lr[p]? with _ | ⟨it, d⟩
  · rfl
  · cases it with
    | squeeze k => rfl
    | absorb lbl m =>
      show cutRdD A x dflt P' m = cutRdD A x dflt P m
      have hpf := lf_fam_take R Ks L off Wf hW hW64 τ Lr hL (p + 1) hp
      have he' : (Lr.take (p + 1))[p]? = some (TItem.absorb lbl m, d) := by
        rw [List.getElem?_take_of_lt (by omega)]
        exact he
      exact cutRdD_of_mem A R Ks off st hinj hst x dflt G c hc P P' hq hpre lbl m d
        (hpf.subset (List.mem_of_getElem? he'))

end Cut

/-! ## 2. `hfam` and `hstab` at J's later-rungs window -/

section Inst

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

/-- **J's later-rungs schedule at the log `P`**: `LaterSixJ.ljSixCs` at J's reader instance (`ljSix_pos`'s: W2's
statement `w2X`, incoming batch `w2BIn`, data `w2Dat`, BASE's message extension `extB`) with the cut readers: `Vn`,
`un`, `Dn` at the messages, W2's `Vr`, `ur` at the W2 root, `Mn` at BASE's mask root (`zOf hdr := absAt hdr (aB − 1)`).
-/
noncomputable def ljCsF (P : List (QB L × Dig)) : List (CSub Dig) :=
  ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2) nttLog
    (cutRdD Adv xVn dVn P) (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB (cutRdD Adv xDn dDn P) hqB
    (w2Dat U (oRd Adv xVr dVr P) (oRd Adv xur dur P)) (cutRdD Adv xun dun P) (oRd Adv xMn dMn P) A eA aB hasMsgB
    labB (fun hdr => Block.absAt hdr (aB - 1)) relB aP hmP labP LaterBaseRd.extB

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **`hfam` AT J'S LATER-RUNGS WINDOW**: the combined state of J's schedule with the cut readers is frozen on the
step family at the entry start `a2 − 1` (ruling (a')), for every forest root `c`. Premises: `ha2` (W2's window past
its two header absorbs), `hM0` (BASE's round 0 has a message). -/
theorem ljFamJ (c : ι) (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) (a2 - 1)
      (fun P X => allSt Wf (handL Wf (ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3
        Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn
          dMn P)) X) := by
  refine lf_fam2 Wf _ _ _ (a2 - 1) _ (fun H P P' τ qs hc hs hq hpre _ Lr hLr => ?_)
  have hp2 : a2 - 2 < τ.length := by omega
  refine ljSix_mem (JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ) (fun X n hX => jfam_take _ _ τ X n hX)
    _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ hM0 Lr hLr
  · -- W2's data at the W2 root
    intro X hX
    have h1 := oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xVr dVr H c hc P P' hq hpre X hX (a2 - 2) hp2
    have h2 := oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xur dur H c hc P P' hq hpre X hX (a2 - 2) hp2
    simp only [w2Dat, w2X, h1, h2]
  · -- `Vn`, `un` at W2's round-`k + 1` message
    intro X ptr pm ds m ds' hX hcr hm
    exact ⟨(cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xVn dVn H c hc P P' hq hpre X hX _ Wf a2 hcr
        (s2.rowVars + 1) m ds' hm rfl).symm,
      (cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xun dun H c hc P P' hq hpre X hX _ Wf a2 hcr
        (s2.rowVars + 1) m ds' hm rfl).symm⟩
  · -- `Dn` at W3's round-`k + 1` message
    intro X ptr pm ds m ds' hX hcr hm
    exact (cutRdD_msg Adv R Ks off st hinj hst Wf hW hW64 xDn dDn H c hc P P' hq hpre X hX _ Wf a3 hcr
      (s3.rowVars + 1) m ds' hm rfl).symm
  · -- `Mn` at BASE's mask root, once BASE has read its round-0 message
    intro X ptr pm ds m ds' Rr hX hcr hm h0 X' hX'
    have hlt := lf_fam_rd_lt R Ks off Wf hW hW64 X hX Rr Wf aB hcr 0 m ds' hm h0
    exact (oRd_abs Adv R Ks off st hinj hst Wf hW hW64 xMn dMn H c hc P P' hq hpre X' hX' (aB - 1) (by omega)).symm

/-- **RunFS's `hstab` at J's later-rungs window**: at a two-start window (`IsLWinK2`) whose schedule is `ljCsF` and
whose entry start is `a2 − 1`, the window's state is frozen (`LaterKWin2.lK2_stabF` with `ljFamJ`). -/
theorem ljStabJ {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
    {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
    {w : W} (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
        hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      sk εmax sHd (a2 - 1) Wd hd w) :
    ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) →
        (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : ItF R Ks L) (ds : List Dig),
          (Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)
            ↔ Wd.St w P' (τ ++ (stepsF R Ks L off Wf hW hW64).ents it ds)) :=
  lK2_stabF hw (ljFamJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
    hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW
      hW64 (Wd.root w) ha2 hM0)

end Inst

/-! ## 3. Fixtures -/

section NonVac

/-- The fixture header: one absorb, then one squeeze. -/
def lfjHdr : List (TItem × Dig) := [(.absorb [1] [7, 8], zeroDig), (.squeeze 0, zeroDig)]

/-- **Failure fixture**: the positional reader returns nothing at a squeeze (position `1`), so a header reader needs
the root's position to hold an absorb. -/
theorem lfj_absFail : Block.absAt lfjHdr 1 = none := rfl

/-- Bytes that name no digest (`[7, 8]` is not 32 bytes long). -/
theorem lfj_noDig : digOf? ([7, 8] : List UInt8) = none := rfl

/-- **A cut reader at bytes that name no digest is the default, whatever the log.** -/
theorem cutRdD_short {L : ℕ} {γ β : Type} (A : OC (QB L) Dig γ) (x : List (QB L × Dig) → Dig → β) (dflt : β)
    (P : List (QB L × Dig)) : cutRdD A x dflt P [7, 8] = dflt := by
  unfold cutRdD
  rw [lfj_noDig]

/-- The component's non-vacuity (gate convention): at the fixture header the positional reader returns the absorb's
bytes at position `0` and `oRd` there is the default for every log (the bytes name no digest, `cutRdD_short`);
failure fixture `lfj_absFail` (nothing at the squeeze). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := Block.absAt lfjHdr 1 = none
  honestAccepts _ := Block.absAt lfjHdr 0 = some [7, 8]
    ∧ ∀ (A : OC (QB 64) Dig Unit) (P : List (QB 64 × Dig)),
        oRd A (fun _ _ => (1 : ℕ)) 0 P (Block.absAt lfjHdr 0) = 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lfj_absFail, rfl, fun A P => cutRdD_short A (fun _ _ => (1 : ℕ)) 0 P⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ
