/-
D108, the S bundle's shared window system (one owner, the J7 instance lane), piece 3: **the bundle's generic window
fields at S's forest and S's step rule** (`hroot`, `he`, `hround`, `hstab`, `hdis`, `hRw`, `hRbud`, `hcovL`), for
`BundleSG.J7DataTQS` / `SBVdS.J7RestS` at

* the forest `fS := WdJ.fJ (fun _ => false) h64 key kO domain hs hL hkey` (roots `ForestJT.JRootT`, starts `stT`, keys
  `KsT key kO`, no mask rule: `Rm := fun _ => false`);
* the steps `stpS := WinSt.stepsF (fun _ => false) (KsT key kO) L (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64`
  (`WinSWf`'s rule and offsets);
* the family `HdisJ.wdB gS g hi` for ANY stage components `gS` (the IN-C / OUT-C stage windows, from the stage lane)
  and ANY block components `g` (the 26 blocks' eight kinds).

What each field needs from the components (the exact premises the stage lane and the block lane supply):

* **`wdS_ok`**: every window `WinOK` at `(εOfJ εS εB, nOfJ nS nB)` from `hSok` (stage components), `hBok` (block
  components) and the bind cut `hnb : nB k .bind < hi k`;
* **`hroot_WS`**: stage components on `.run`, block kinds on `.tower` exactly when `onT`;
* **`he_WS`**: `wdS_ok` and the caps `εS s ≤ εJ (.inl s)`, `εB k j ≤ εJ (.inr (k, j))`;
* **`hround_WS`**, **`hstab_WS`**: `wdS_ok` only;
* **`hdis_WS`**: the components' ranges (run-root block kinds other than the bind in `[lo k, hi k)`, the bind from
  `lo k`, OUT-C's two windows from `loT`), the spans' order `hrg`, `hi k ≤ loT`;
* **`hRw_WS`**: `RwJ.EPot` at `RbudJ.bRJ NdI NdO` for every run-root component;
* **`hRbud_WS`**: `NdI ≤ 1048000`, `NdO ≤ 1048000` (the stage slot-and-define counts);
* **`hcovL_WS`**: `wdS_ok`'s premises, the rung kinds on `.tower`, and `HcovJ.RungTr` on the rung kinds (a fact of
  the verifier's own run at one oracle).

None of these premises carries a conclusion: they are per-component window facts, public counts and facts of the
verifier's deterministic run. No probability bound here; the caps are `ConstJ.εJ`'s, the constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's forest and steps at concrete keys (`some litRunJ`, `litOpenJ`),
the development domain and `WfS 0 0 0 2 3 []`, the family of census components (rung kinds on `.tower`) with the bind
cut at `hi = 1` meets `wdS_ok`'s premises, so `he_WS` and `hroot_WS` hold there (`fxS_he`, `fxS_root`); failure
control `fxS_fail`: a component of cap `1` on the census window does not meet the cap premise (`εJ (.inl .census) = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HcovJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWS

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT stT_inj stT_hst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK wd_round wd_stab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT wdJT_ok wdJT_root εOfJ nOfJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB wdB_ok wdB_hdis)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RwJ (EPot ePot_wdB hRw_of_ePot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ (bRJ hRbudJ budNC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (cW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ (RungTr hcovL_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (fJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS hWf_S hW64_S)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR)
open scoped ENNReal

section S

variable {L : ℕ} (h64 : 64 ≤ L) (key : Option Dig) (kO : Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hkey : key ≠ some kO)
variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64)
variable {α : Type}

/-- S's forest items (no mask rule, keys `KsT key kO`). -/
abbrev ItS (L : ℕ) (key : Option Dig) (kO : Dig) : Type := ItF (fun _ => false) (KsT key kO) L

/-- **S's forest**: `WdJ.fJ` at `Rm := fun _ => false`. -/
noncomputable abbrev fS : ChainEncF JRootT (ItS L key kO) (QB L) Dig :=
  fJ (fun _ => false) h64 key kO domain hs hL hkey

/-- **S's steps**: `stepsF` at `WinSWf`'s rule `WfS` and offsets `offS`. -/
abbrev stpS : Steps (ItS L key kO) :=
  stepsF (fun _ => false) (KsT key kO) L (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64

variable (gS : JStW4 → Wins Unit JRootT (ItS L key kO) (QB L) Dig α)
  (g : Fin blocks → JBW8 → Wins Unit JRootT (ItS L key kO) (QB L) Dig α) (hi : ℕ → ℕ)
  (εS : JStW4 → ℝ≥0∞) (εB : Fin blocks → JBW8 → ℝ≥0∞) (nS : JStW4 → ℕ) (nB : Fin blocks → JBW8 → ℕ)
variable (hSok : ∀ s, WinOK (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) (gS s)
    (εS s) (nS s) ())
  (hBok : ∀ k j, WinOK (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) (g k j)
    (εB k j) (nB k j) ())
  (hnb : ∀ k : Fin blocks, nB k .bind < hi k.1)

include hSok hBok hnb in
/-- **EVERY WINDOW OF S'S FAMILY IS `WinOK`** at S's forest and steps, from the components'. -/
theorem wdS_ok :
    ∀ w, WinOK (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) (wdB gS g hi)
      (εOfJ εS εB w) (nOfJ nS nB w) w :=
  wdB_ok gS g hi _ _ _ _ (wdJT_ok gS g _ _ εS εB nS nB hSok hBok) hnb

/-- **`hroot`** at `cR := .run`, `cT := .tower`. -/
theorem hroot_WS (hSr : ∀ s, (gS s).root () = JRootT.run)
    (hBr : ∀ k j, (g k j).root () = if onT j then JRootT.tower else JRootT.run) :
    ∀ w, (wdB gS g hi).root w = rtJ JRootT.run JRootT.tower w :=
  wdJT_root gS g _ _ hSr hBr

include hSok hBok hnb in
/-- **`he` at `εJ`**, from the components' caps. -/
theorem he_WS (hcS : ∀ s, εS s ≤ εJ (.inl s)) (hcB : ∀ k j, εB k j ≤ εJ (.inr (k, j))) :
    ∀ w τ it, (wdB gS g hi).e w τ it ≤ εJ w := by
  intro w τ it
  refine ((wdS_ok h64 key kO domain hs hL hkey cIn gO kr m2 wB lat hW hW64 gS g hi εS εB nS nB hSok hBok hnb
    w).e τ it).trans ?_
  rcases w with s | ⟨k, j⟩
  · exact hcS s
  · exact hcB k j

include hSok hBok hnb in
/-- **`hround`** in the bundle's form. -/
theorem hround_WS :
    ∀ w P τ it, (wdB gS g hi).inW w (τ.map Prod.fst) →
      (∃ hs' : List (ItS L key kO),
        τ.map Prod.fst = hs'.flatMap (stpS key kO cIn gO kr m2 wB lat hW hW64).items) →
      ¬ (wdB gS g hi).St w P τ →
      (PMF.uniformOfFintype (Fin ((stpS key kO cIn gO kr m2 wB lat hW hW64).wd it) → Dig)).toOuterMeasure
        {b | (wdB gS g hi).St w P (τ ++ (stpS key kO cIn gO kr m2 wB lat hW hW64).ents it (List.ofFn b))}
        ≤ (wdB gS g hi).e w τ it :=
  wd_round _ _ (wdB gS g hi) _ _
    (wdS_ok h64 key kO domain hs hL hkey cIn gO kr m2 wB lat hW hW64 gS g hi εS εB nS nB hSok hBok hnb)

include hSok hBok hnb in
/-- **`hstab`** in the bundle's form. -/
theorem hstab_WS :
    ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItS L key kO × Dig)) (qs : List (QB L)),
      ((fS h64 key kO domain hs hL hkey).toEnc ((wdB gS g hi).root w)).Chain H τ qs →
      (wdB gS g hi).inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      ((wdB gS g hi).St w P τ ↔ (wdB gS g hi).St w P' τ) ∧ ∀ (it : ItS L key kO) (ds : List Dig),
        ((wdB gS g hi).St w P (τ ++ (stpS key kO cIn gO kr m2 wB lat hW hW64).ents it ds) ↔
          (wdB gS g hi).St w P' (τ ++ (stpS key kO cIn gO kr m2 wB lat hW hW64).ents it ds)) :=
  wd_stab _ _ (wdB gS g hi) _ _
    (wdS_ok h64 key kO domain hs hL hkey cIn gO kr m2 wB lat hW hW64 gS g hi εS εB nS nB hSok hBok hnb)

/-- **`hdis`** on the run root, from the components' ranges. -/
theorem hdis_WS (lo : ℕ → ℕ) (loT : ℕ)
    (hgr : ∀ (k : Fin blocks) (j : JBW8) (its : List (ItS L key kO)), onT j = false → j ≠ .bind →
      (g k j).inW () its → lo k.1 ≤ its.length ∧ its.length < hi k.1)
    (hgb : ∀ (k : Fin blocks) (its : List (ItS L key kO)), (g k .bind).inW () its → lo k.1 ≤ its.length)
    (hgO : ∀ (s : JStW4) (its : List (ItS L key kO)), (s = .outLk ∨ s = .outSd) → (gS s).inW () its →
      loT ≤ its.length)
    (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) (htop : ∀ k : Fin blocks, hi k.1 ≤ loT) :
    ∀ (τ : List (ItS L key kO × Dig)) w w' a b, (wdB gS g hi).root w = JRootT.run →
      (wdB gS g hi).root w' = JRootT.run → sgJB w = some a → sgJB w' = some b →
      (wdB gS g hi).inW w (τ.map Prod.fst) → (wdB gS g hi).inW w' (τ.map Prod.fst) → a = b :=
  fun τ => wdB_hdis gS g JRootT.run lo hi loT hgr hgb hgO hrg htop τ

/-- **`hRw`** at `bR := bRJ NdI NdO`, from every run-root component's `EPot`. -/
theorem hRw_WS (NdI NdO : ℕ)
    (hSe : ∀ s, (gS s).root () = JRootT.run → EPot (gS s) () (bRJ NdI NdO (.inl s)))
    (hBe : ∀ k j, (g k j).root () = JRootT.run → EPot (g k j) () (bRJ NdI NdO (.inr (k, j))))
    (hd : (QB L → Dig) → List (ItS L key kO)) :
    ∀ G w, (wdB gS g hi).root w = JRootT.run →
      cW (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) (wdB gS g hi) G w
        (JRootT.run, hd G) ≤ bRJ NdI NdO w :=
  hRw_of_ePot _ _ (wdB gS g hi) JRootT.run hd (bRJ NdI NdO)
    (ePot_wdB gS g hi JRootT.run (bRJ NdI NdO) hSe hBe)

/-- **`hRbud`** at `bR := bRJ NdI NdO`. -/
theorem hRbud_WS (NdI NdO : ℕ) (hI : NdI ≤ 1048000) (hO : NdO ≤ 1048000) :
    ∀ w, (wdB gS g hi).root w = JRootT.run → bRJ NdI NdO w ≤ (budNC w : ℝ≥0∞) * uJ :=
  fun w _ => hRbudJ NdI NdO hI hO w

include hSok hBok hnb in
/-- **`hcovL`** at S's forest and steps: from `wdS_ok`'s premises, the rung kinds on `.tower` and `RungTr` on the rung
kinds, at `ctP k := ctInWR … k.1` (anchor root `.anchor`, plan root `.plan`). -/
theorem hcovL_WS (A : OC (QB L) Dig α) (chs : α → List (JRootT × List (ItS L key kO))) (iP iA f : ℕ)
    (lbl : List UInt8) (lo : ℕ → ℕ)
    (hrT : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → (wdB gS g hi).root (.inr (k, j)) = JRootT.tower)
    (hTr : ∀ (k : Fin blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ H,
      RungTr (fun _ => false) (KsT key kO) (offS kO cIn gO) (stT key domain hL kO h64)
        (stT_inj key domain hL kO h64 hkey) (stT_hst key domain hL kO h64 hs)
        (stpS key kO cIn gO kr m2 wB lat hW hW64) (wdB gS g hi) A iP iA f lbl JRootT.run JRootT.tower
        JRootT.anchor JRootT.plan lo hi k (.inr (k, j)) H) :
    ∀ w (H : QB L → Dig) (P : List (QB L × Dig)) (τ : List (ItS L key kO × Dig)) (qs : List (QB L))
      (pre : List (ItS L key kO)) (it : ItS L key kO) (post : List (ItS L key kO)),
      ¬ FreshHitQ (guessTgtJ (fun _ => false) (KsT key kO) (stT key domain hL kO h64)
          (stT_inj key domain hL kO h64 hkey) (stT_hst key domain hL kO h64 hs))
        (OC.runLog H (runF (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) A chs)).2 →
      NoCollL (OC.runLog H (runF (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) A
        chs)).2 →
      ((fS h64 key kO domain hs hL hkey).toEnc ((wdB gS g hi).root w)).Chain H τ qs →
      (wdB gS g hi).heads w (OC.run H A) = pre ++ it :: post → (wdB gS g hi).s w ≤ pre.length →
      τ = ((fS h64 key kO domain hs hL hkey).toEnc ((wdB gS g hi).root w)).chainFrom H []
        (pre.flatMap (stpS key kO cIn gO kr m2 wB lat hW hW64).items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) →
      P <+: (OC.runLog H (runF (fS h64 key kO domain hs hL hkey) (stpS key kO cIn gO kr m2 wB lat hW hW64) A
        chs)).2 →
      (wdCT (wdB gS g hi) (fun k => ctInWR (fS h64 key kO domain hs hL hkey)
        (toTFK (fun _ => false) (KsT key kO) L (offS kO cIn gO)) iP iA f lbl JRootT.run lo hi k.1)).inW w P τ :=
  hcovL_J (fun _ => false) (KsT key kO) (offS kO cIn gO) (stT key domain hL kO h64)
    (stT_inj key domain hL kO h64 hkey) (stT_hst key domain hL kO h64 hs) (stpS key kO cIn gO kr m2 wB lat hW hW64)
    (wdB gS g hi) A iP iA f lbl JRootT.run JRootT.tower JRootT.anchor JRootT.plan lo hi chs _ _
    (wdS_ok h64 key kO domain hs hL hkey cIn gO kr m2 wB lat hW hW64 gS g hi εS εB nS nB hSok hBok hnb) hrT hTr

end S

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.KeySepJ (litRunJ litOpenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (keyJ_ne)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (wCen wCen_ok)

theorem fx_rungG_len : (startMsg rungGDomain).length ≤ 64 := by decide

theorem fx_hW : ∀ k, 0 < WfS 0 0 0 2 3 [] k := hWf_S 0 0 0 2 3 [] (by norm_num) (by norm_num) (by simp)

theorem fx_hW64 : ∀ k, WfS 0 0 0 2 3 [] k ≤ 2 ^ 64 := hW64_S 0 0 0 2 3 [] (by norm_num) (by norm_num) (by simp)

/-- The census components (stage windows on `.run`, block kinds on their roots). -/
def fxGS : JStW4 → Wins Unit JRootT (ItS 64 (some litRunJ) litOpenJ) (QB 64) Dig Unit := fun _ => wCen JRootT.run

def fxGB : Fin blocks → JBW8 → Wins Unit JRootT (ItS 64 (some litRunJ) litOpenJ) (QB 64) Dig Unit :=
  fun _ j => wCen (if onT j then JRootT.tower else JRootT.run)

/-- **Witness**: at S's forest and steps (concrete keys, the development domain, `WfS 0 0 0 2 3 []`), the census
family with the bind cut at `1` meets every premise of `he_WS`, which then holds. -/
theorem fxS_he : ∀ w τ it, (wdB fxGS fxGB (fun _ => 1)).e w τ it ≤ εJ w :=
  he_WS le_rfl (some litRunJ) litOpenJ rungGDomain startMsg_ok_rungG fx_rungG_len keyJ_ne 0 0 0 2 3 [] fx_hW fx_hW64
    fxGS fxGB (fun _ => 1) (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0)
    (fun _ => wCen_ok _ _ _) (fun _ _ => wCen_ok _ _ _) (fun _ => Nat.one_pos)
    (fun _ => zero_le) (fun _ _ => zero_le)

theorem fxS_root : ∀ w, (wdB fxGS fxGB (fun _ => 1)).root w = rtJ JRootT.run JRootT.tower w :=
  hroot_WS (L := 64) (some litRunJ) litOpenJ fxGS fxGB (fun _ => 1) (fun _ => rfl) (fun _ _ => rfl)

/-- **Failure control**: a component of cap `1` on the census window misses `he_WS`'s cap premise. -/
theorem fxS_fail : ¬ ((1 : ℝ≥0∞) ≤ εJ (.inl .census)) := by
  show ¬ ((1 : ℝ≥0∞) ≤ ((0 : ℕ) : ℝ≥0∞) * uJ)
  simp

/-- The component's non-vacuity (gate convention): `fxS_he`, `fxS_root`; failure control `fxS_fail`. No probability
bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (∀ k : Fin blocks, (0 : ℕ) < (fun _ => 1) k.1) ∧ ¬ ((1 : ℝ≥0∞) ≤ εJ (.inl .census))
  honestAccepts _ := (∀ w τ it, (wdB fxGS fxGB (fun _ => 1)).e w τ it ≤ εJ w)
    ∧ ∀ w, (wdB fxGS fxGB (fun _ => 1)).root w = rtJ JRootT.run JRootT.tower w

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fun _ => Nat.one_pos, fxS_fail⟩, fxS_he, fxS_root⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWS
