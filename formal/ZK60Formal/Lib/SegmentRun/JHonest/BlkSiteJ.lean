/-
Item 4 of the J8 lane record, block `openingInput`, part 2 (generic): the block source map's per-claim check
`BlockSources.oneSite` accepts every claim J's honest block loop pushes, with the claim's reserved-pair site as its
ordinal, so `siteClaims` accepts the loop's `A` / `H` lists.

* `mapM_isSome`, `dataPart_some`; **`oneSite_of`** (a claim of the reserved-pair shape), **`oneSite_built`** (a built
  claim of a ranged, aligned `A` / `H` table at row log `14`: ordinal `(maskRow - dataRows) / 2`).
* `SiteAt` (the `j`-th claim, at a canonical value, is site `j`), `siteAt_snoc`, `mapM_ord`, **`siteClaims_of`**.
* `SiteFacts`, **`siteAt_built`** (a slot's built claims at consecutive sites), `rows_at`.
* `jStSlotProve_esRho`, **`advance_site`** (one step, with a canonical `ρ`), `SlotSiteOk`, **`loop_siteAt`**.

Non-vacuity: `siteClaims` accepts a one-claim list at a one-site layout; failure control: the same claim twice at a
two-site layout is refused (both carry ordinal `0`), so the ordinal uniqueness the invariant tracks is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkRangeJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
import ZK60Formal.HonestShieldAuditDet
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ
import ZK60Formal.B6bTowerExecSpec

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSiteJ

open ZK60 ZK60.Exec ZK60.Exec.Block
open ZK60.B6b.TowerExec (TermJ canon canon_iff)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JHonest.BlkRangeJ (RangeSpec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ (privAlE sliceAlB_spec)
open ZK60.HonestShield (fp2_mul_one fp2_mul_ne_zero fp2_one_ne_zero maskCoef_ne_zero_of_noDeg canon_fp2U)
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-! ## 1. One site -/

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome = true) → ∃ m, l.mapM f = some m
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    obtain ⟨m, hm⟩ := mapM_isSome f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: m, by simp [List.mapM_cons, hb, hm]⟩

theorem dataPart_some (g : SourceLayout) (q : Block.ZPart) (h64 : q.logSize < 64)
    (hin : q.offset + 2 ^ q.logSize ≤ g.messageWords) (hpl : q.point.length = q.logSize) (hc : q.coef.Canon)
    (hpc : ∀ a ∈ q.point, a.Canon) : (dataPart g q true).isSome = true := by
  have hc' : canon q.coef = true := (canon_iff _).mpr hc
  have hpc' : q.point.all canon = true := List.all_eq_true.mpr (fun a ha => (canon_iff _).mpr (hpc a ha))
  unfold dataPart
  simp [h64, hin, hpl, hc', hpc']

/-- **`oneSite` accepts** a claim of the reserved-pair shape. -/
theorem oneSite_of (g : SourceLayout) (z : Block.ZClaim) (main re im : Block.ZPart) (rest : List Block.ZPart)
    (hz : z.parts = main :: rest ++ [re, im]) (hv : z.value.Canon)
    (hmw : g.messageWords ≤ re.offset)
    (hev : (re.offset - g.messageWords) / g.legacyWidth % 2 = 0)
    (hord : (re.offset - g.messageWords) / g.legacyWidth / 2 < g.count)
    (hcol : re.offset % g.legacyWidth = (if main.logSize < g.legacyLog then main.offset % g.legacyWidth else 0))
    (him : im.offset = re.offset + g.legacyWidth)
    (hrl : re.logSize = min main.logSize g.legacyLog) (hil : im.logSize = min main.logSize g.legacyLog)
    (hmpl : main.point.length = main.logSize)
    (hrp : re.point = main.point.drop (main.logSize - min main.logSize g.legacyLog)) (hip : im.point = re.point)
    (hfit : (if main.logSize < g.legacyLog then main.offset % g.legacyWidth else 0) + 2 ^ min main.logSize g.legacyLog
      ≤ g.legacyWidth)
    (hre0 : re.coef ≠ Fp2.zero) (himc : im.coef = re.coef.mul fp2U) (hrec : re.coef.Canon)
    (hdat : ∀ q ∈ main :: rest, q.logSize = main.logSize ∧ q.point = main.point)
    (hdp : ∀ q ∈ main :: rest, (dataPart g q true).isSome = true) :
    ∃ ts, oneSite g z = some ((re.offset - g.messageWords) / g.legacyWidth / 2, ts, z.value) := by
  obtain ⟨ds, hds⟩ := mapM_isSome (fun q => dataPart g q true) (main :: rest) hdp
  have hn : z.parts.length - 2 = (main :: rest).length := by rw [hz]; simp
  have htake : z.parts.take (z.parts.length - 2) = main :: rest := by
    rw [hn, hz]; exact List.take_left' rfl
  have hdrop : z.parts.drop (z.parts.length - 2) = [re, im] := by
    rw [hn, hz]; exact List.drop_left' rfl
  have hv' : canon z.value = true := (canon_iff _).mpr hv
  have hrec' : canon re.coef = true := (canon_iff _).mpr hrec
  have hrest : ∀ x ∈ rest, x.logSize = main.logSize ∧ x.point = main.point :=
    fun x hx => hdat x (List.mem_cons_of_mem _ hx)
  unfold oneSite
  simp only [htake, hdrop, hv', List.head?_cons, hds]
  simp [hmw, hev, hord, hcol, him, hrl, hil, hmpl, hrp, hip, hfit, hre0, himc, hrec']
  exact ⟨_, by simp only [guard]; rw [ite_eq_left hrest]; rfl⟩

/-- **`oneSite` accepts a built claim** of a ranged, aligned `A` / `H` table at row log `14`, canonical point,
non-degenerate canonical extension challenges and a canonical value; its ordinal is the table's reserved pair. -/
theorem oneSite_built (g : SourceLayout) (hg : g.legacyLog = 14) (P : BlockParams) (p : Priv) (rho es : List Fp2)
    (v : Fp2) (hcm : p.cm = Cm.a ∨ p.cm = Cm.h) (hlog : P.logCols = 14)
    (hr : RangeSpec g.dataRows (g.dataRows + 2 * g.count) p) (hal : privAlE p = true)
    (hpc : ∀ a ∈ claimPoint p rho, a.Canon)
    (hesC : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) (hext : p.extRound < es.length) (hv : v.Canon) :
    ∃ ts, oneSite g (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v)
      = some ((p.maskRow - g.dataRows) / 2, ts, v) := by
  have hrl : rowLog P p.cm = 14 := by rcases hcm with h | h <;> rw [h] <;> exact hlog
  have hW : g.legacyWidth = 16384 := by unfold SourceLayout.legacyWidth; rw [hg]; rfl
  have hMW : g.messageWords = g.dataRows * 16384 := by unfold SourceLayout.messageWords; rw [hW]
  obtain ⟨hcmC, hcm0⟩ := maskCoef_ne_zero_of_noDeg es p.extRound hext (fun e he => (hesC e he).1)
    (fun e he => (hesC e he).2)
  obtain ⟨s0, ss, hs⟩ := List.exists_cons_of_ne_nil hr.ne
  have hpl : (claimPoint p rho).length = p.log := by unfold claimPoint; rw [List.length_map, hr.coords]
  have hall : p.slices.all (fun s => ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.sliceAlB p.log
      (p.slices.headD (0, Fp2.zero)).1 s.1) = true := by
    unfold privAlE at hal
    have hn : (!(decide (p.cm = Cm.a) || decide (p.cm = Cm.h))) = false := by
      rcases hcm with h | h <;> simp [h]
    rw [hn, Bool.false_or] at hal
    exact hal
  have hs0 := sliceAlB_spec (List.all_eq_true.mp hall s0 (by rw [hs]; exact List.mem_cons_self))
  rw [hs, List.headD_cons] at hs0
  have hc0 : privC0 P p = if p.log < 14 then s0.1 % 16384 else 0 := by
    unfold privC0; rw [hrl, hs, List.headD_cons]; rfl
  have hc0lt : privC0 P p < 16384 := by
    rw [hc0]; split_ifs
    · exact Nat.mod_lt _ (by norm_num)
    · norm_num
  have hfit0 : (if p.log < 14 then s0.1 % 16384 else 0) + 2 ^ min p.log 14 ≤ 16384 := by
    by_cases hl : p.log < 14
    · rw [ite_eq_left hl, Nat.min_eq_left (Nat.le_of_lt hl)]; exact (hs0.2 hl).1
    · rw [ite_eq_right hl, Nat.min_eq_right (by omega)]; norm_num
  have hlo := hr.rowLo
  have hhi := hr.rowHi
  have hev := hr.even
  have hoff : p.maskRow * 2 ^ 14 + privC0 P p - g.dataRows * 16384 = (p.maskRow - g.dataRows) * 16384 + privC0 P p := by
    rw [show (2 : ℕ) ^ 14 = 16384 from rfl, Nat.sub_mul]; omega
  have hdiv : (p.maskRow * 2 ^ 14 + privC0 P p - g.dataRows * 16384) / 16384 = p.maskRow - g.dataRows := by
    rw [hoff]; omega
  obtain ⟨ts, hts⟩ := oneSite_of g (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) v)
    ⟨s0.1, p.log, s0.2.mul (oneMinusProd es), claimPoint p rho⟩
    ⟨p.maskRow * 2 ^ 14 + privC0 P p, min p.log 14, (maskCoef es p.extRound).mul Fp2.one,
      (claimPoint p rho).drop (p.log - min p.log 14)⟩
    ⟨(p.maskRow + 1) * 2 ^ 14 + privC0 P p, min p.log 14, (maskCoef es p.extRound).mul fp2U,
      (claimPoint p rho).drop (p.log - min p.log 14)⟩
    (ss.map (fun sc => (⟨sc.1, p.log, sc.2.mul (oneMinusProd es), claimPoint p rho⟩ : Block.ZPart)))
    (by rw [buildClaim_parts, hs, hrl]; rfl) hv
    (by show g.messageWords ≤ p.maskRow * 2 ^ 14 + privC0 P p; rw [hMW, show (2 : ℕ) ^ 14 = 16384 from rfl]; omega)
    (by show (p.maskRow * 2 ^ 14 + privC0 P p - g.messageWords) / g.legacyWidth % 2 = 0
        rw [hMW, hW, hdiv]; exact hev)
    (by show (p.maskRow * 2 ^ 14 + privC0 P p - g.messageWords) / g.legacyWidth / 2 < g.count
        rw [hMW, hW, hdiv]; omega)
    (by show (p.maskRow * 2 ^ 14 + privC0 P p) % g.legacyWidth = (if p.log < g.legacyLog then s0.1 % g.legacyWidth else 0)
        rw [hW, hg, ← hc0, show (2 : ℕ) ^ 14 = 16384 from rfl]; omega)
    (by show (p.maskRow + 1) * 2 ^ 14 + privC0 P p = p.maskRow * 2 ^ 14 + privC0 P p + g.legacyWidth
        rw [hW, show (2 : ℕ) ^ 14 = 16384 from rfl]; ring)
    (by show min p.log 14 = min p.log g.legacyLog; rw [hg])
    (by show min p.log 14 = min p.log g.legacyLog; rw [hg])
    hpl
    (by show (claimPoint p rho).drop (p.log - min p.log 14) = (claimPoint p rho).drop (p.log - min p.log g.legacyLog)
        rw [hg])
    rfl
    (by show (if p.log < g.legacyLog then s0.1 % g.legacyWidth else 0) + 2 ^ min p.log g.legacyLog ≤ g.legacyWidth
        rw [hW, hg]; exact hfit0)
    (fp2_mul_ne_zero _ _ hcmC Fp2.canon_one hcm0 fp2_one_ne_zero)
    (by show (maskCoef es p.extRound).mul fp2U = ((maskCoef es p.extRound).mul Fp2.one).mul fp2U
        rw [fp2_mul_one _ hcmC])
    (Fp2.canon_mul _ _)
    (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨rfl, rfl⟩
      · obtain ⟨sc, -, rfl⟩ := List.mem_map.mp hq
        exact ⟨rfl, rfl⟩)
    (by
      have hsl := hr.slices
      rw [hs] at hsl
      intro q hq
      have hq' : ∃ sc ∈ s0 :: ss, q = ⟨sc.1, p.log, sc.2.mul (oneMinusProd es), claimPoint p rho⟩ := by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨s0, List.mem_cons_self, rfl⟩
        · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hq
          exact ⟨sc, List.mem_cons_of_mem _ hsc, rfl⟩
      obtain ⟨sc, hsc, rfl⟩ := hq'
      exact dataPart_some g _ hr.log64 (by show sc.1 + 2 ^ p.log ≤ g.messageWords; rw [hMW]; exact hsl sc hsc)
        hpl (Fp2.canon_mul _ _) hpc)
  refine ⟨ts, ?_⟩
  rw [hts]
  congr 2
  show (p.maskRow * 2 ^ 14 + privC0 P p - g.messageWords) / g.legacyWidth / 2 = (p.maskRow - g.dataRows) / 2
  rw [hMW, hW, hdiv]

/-! ## 2. The site map from per-index sites -/

/-- **The site invariant**: the `j`-th claim, if its value is canonical, is accepted by `oneSite` with ordinal `j`. -/
def SiteAt (g : SourceLayout) (cl : List Block.ZClaim) : Prop :=
  ∀ (j : ℕ) (c : Block.ZClaim), cl[j]? = some c → c.value.Canon → ∃ ts, oneSite g c = some (j, ts, c.value)

theorem siteAt_nil (g : SourceLayout) : SiteAt g [] := fun j c h => by simp at h

theorem siteAt_snoc (g : SourceLayout) (cl : List Block.ZClaim) (c : Block.ZClaim) (hinv : SiteAt g cl)
    (hc : c.value.Canon → ∃ ts, oneSite g c = some (cl.length, ts, c.value)) : SiteAt g (cl ++ [c]) := by
  intro j c' hj hv
  by_cases hlt : j < cl.length
  · rw [List.getElem?_append_left hlt] at hj
    exact hinv j c' hj hv
  · rw [List.getElem?_append_right (by omega)] at hj
    have h0 : j - cl.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj
    rw [h0] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    rw [show j = cl.length by omega]
    exact hc hv

theorem mapM_ord {β : Type} (f : Block.ZClaim → Option (ℕ × β)) :
    ∀ (l : List Block.ZClaim) (o : ℕ), (∀ j c, l[j]? = some c → ∃ x, f c = some (o + j, x)) →
      ∃ m, l.mapM f = some m ∧ m.map Prod.fst = List.range' o l.length
  | [], _, _ => ⟨[], rfl, rfl⟩
  | c :: l, o, h => by
    obtain ⟨x, hx⟩ := h 0 c rfl
    obtain ⟨m, hm, hmo⟩ := mapM_ord f l (o + 1) (fun j c' hc' => by
      obtain ⟨y, hy⟩ := h (j + 1) c' (by simpa using hc')
      exact ⟨y, by rw [hy, show o + (j + 1) = o + 1 + j by omega]⟩)
    rw [Nat.add_zero] at hx
    refine ⟨(o, x) :: m, by simp [List.mapM_cons, hx, hm], ?_⟩
    simp [hmo, List.range'_succ]

/-- **`siteClaims` accepts** a list of the layout's count whose claims are site-ordered and of canonical values. -/
theorem siteClaims_of (g : SourceLayout) (cl : List Block.ZClaim) (hlen : cl.length = g.count) (h : SiteAt g cl)
    (hv : ∀ c ∈ cl, c.value.Canon) : ∃ out, siteClaims g cl = some out := by
  obtain ⟨m, hm, hmo⟩ := mapM_ord (oneSite g) cl 0 (fun j c hc => by
    obtain ⟨ts, hts⟩ := h j c hc (hv c (List.mem_of_getElem? hc))
    exact ⟨(ts, c.value), by rw [hts, Nat.zero_add]⟩)
  have hnd : (m.map Prod.fst).Nodup := by rw [hmo]; exact List.nodup_range'
  refine ⟨m.map Prod.snd, ?_⟩
  unfold siteClaims
  simp only [guard]
  rw [ite_eq_left hlen]
  simp [hm, hnd]

/-! ## 3. One slot's built claims -/

/-- The facts `oneSite_built` reads of a pushed table, at extension length `e`. -/
def SiteFacts (g : SourceLayout) (e : ℕ) (p : Priv) : Prop :=
  (p.cm = Cm.a ∨ p.cm = Cm.h) ∧ RangeSpec g.dataRows (g.dataRows + 2 * g.count) p ∧ privAlE p = true ∧
    (∀ c ∈ p.coords, ∀ v, c = Coord.fixed v → v.Canon) ∧ p.extRound < e

open ZK60.Lib.SegmentRun.JHonest.AuditJ (Built pushedPrivs jSlotClaims_built)

/-- **A slot's built claims keep the site invariant**, their tables' pairs the next consecutive sites. -/
theorem siteAt_built (g : SourceLayout) (hg : g.legacyLog = 14) (P : BlockParams) (hlog : P.logCols = 14)
    (rho es : List Fp2) (hrc : ∀ a ∈ rho, a.Canon) (hesC : ∀ e ∈ es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one)
    (ps : List Priv) (L : List Block.ZClaim) (hb : List.Forall₂ (Built P rho es) ps L) :
    ∀ cl : List Block.ZClaim, SiteAt g cl →
      (∀ i p, ps[i]? = some p → p.maskRow = g.dataRows + 2 * (cl.length + i)) →
      (∀ p ∈ ps, SiteFacts g es.length p) → SiteAt g (cl ++ L) := by
  induction hb with
  | nil => intro cl h _ _; rw [List.append_nil]; exact h
  | @cons p c ps L hpc _ ih =>
    intro cl hinv hrows hps
    obtain ⟨hcm, hr, hal, hfx, hext⟩ := hps p List.mem_cons_self
    have hrow0 := hrows 0 p rfl
    rw [Nat.add_zero] at hrow0
    have h1 : SiteAt g (cl ++ [c]) := by
      refine siteAt_snoc g cl c hinv (fun hv => ?_)
      obtain ⟨v, rfl⟩ := hpc
      obtain ⟨ts, hts⟩ := oneSite_built g hg P p rho es v hcm hlog hr hal
        (ZK60.Lib.SegmentRun.JHonest.BlkGhostJ.claimPoint_canon p rho hrc hfx) hesC hext hv
      refine ⟨ts, ?_⟩
      rw [hts, hrow0, show g.dataRows + 2 * cl.length - g.dataRows = 2 * cl.length by omega,
        Nat.mul_div_cancel_left _ (by norm_num)]
      rfl
    have h2 := ih (cl ++ [c]) h1 (fun i q hq => by
      rw [hrows (i + 1) q (by simpa using hq), List.length_append, List.length_singleton]
      omega) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    rw [List.append_assoc, List.singleton_append] at h2
    exact h2

theorem rows_at (g : SourceLayout) (ps : List Priv) (pre c : ℕ)
    (hrows : ps.map Priv.maskRow = (List.range c).map (fun j => g.dataRows + 2 * (pre + j))) :
    ∀ i p, ps[i]? = some p → p.maskRow = g.dataRows + 2 * (pre + i) := by
  intro i p hp
  have e := congrArg (fun l => l[i]?) hrows
  simp only [List.getElem?_map, hp, Option.map_some] at e
  have hi : i < c := by
    have hl := congrArg List.length hrows
    simp only [List.length_map, List.length_range] at hl
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega
  rw [List.getElem?_range hi, Option.map_some, Option.some.injEq] at e
  exact e

/-! ## 4. Through J's loop -/

open ZK60.J ZK60.J.Run ZK60.Exec.StageV
open ZK60.HonestClassify (SlotData slotProve slotRho)
open ZK60.HonestShield (slotProve_ok_struct)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (jStSlotProve_claims)
open ZK60.J.Blk (jSlotClaims)

section Step

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- J's routed slot's record: canonical extension challenges off `0` and `1` of the schedule's length, and a
canonical `ρ` (the sumcheck squeezes). -/
theorem jStSlotProve_esRho (P' : BlockParams) (D' : SlotData P') (sl : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P' D' sl s hist acc t = .ok out) :
    (∀ e ∈ out.2.1.es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) ∧ out.2.1.es.length = (slotShape P' s).2.1 ∧
      ∀ a ∈ out.2.1.rho, a.Canon := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      obtain ⟨df, _, _, hrho, _, he, heL, _⟩ := slotProve_ok_struct H P' D' s hist acc t sp₁ r₁ a₁ t₁ hslot
      have hrc : ∀ a ∈ r₁.rho, a.Canon := by
        intro a ha
        rw [hrho] at ha
        exact scChal_canon H _ _ a (List.mem_of_mem_take ha)
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨he, heL, hrc⟩

/-- **One step of the loop**, with the record's canonical `ρ`. -/
theorem advance_site (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ (r : SlotRec) (df : SlotDef),
      (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df ∧
      (∃ new, jSlotClaims (atLog P (elog s)) (sel s) r.rho r.es r.terms df.tabs 0 before.acc.claims [] =
        .ok (next.acc.claims, new)) ∧
      (∀ e ∈ r.es, e.Canon ∧ e ≠ Fp2.zero ∧ e ≠ Fp2.one) ∧
      r.es.length = (slotShape (atLog P (elog s)) s).2.1 ∧ ∀ a ∈ r.rho, a.Canon := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ none s _ _ _ r hr
    obtain ⟨he, heL, hrc⟩ := jStSlotProve_esRho H _ _ none s _ _ _ r hr
    refine ⟨r.2.1, df, hdf, ⟨new, ?_⟩, he, heL, hrc⟩
    rw [hn]
    exact hcl
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨df, hdf, new, hcl⟩ := jStSlotProve_claims H _ _ (some lane) s _ _ _ _ hj
    obtain ⟨he, heL, hrc⟩ := jStSlotProve_esRho H _ _ (some lane) s _ _ _ _ hj
    refine ⟨z.slot.2.1, df, hdf, ⟨new, ?_⟩, he, heL, hrc⟩
    rw [hn]
    exact hcl

end Step

/-- **A slot's site facts**: wherever its definition accepts, the pushed `A` (`H`) tables' pairs are the slot's
consecutive sites from the prefix `preA s` (`preH s`), and each pushed table has the facts `oneSite_built` reads. -/
def SlotSiteOk (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (gA gH : SourceLayout)
    (preA preH : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ (hist : Hist) (t : Tr) (df : SlotDef),
    (atLog P (elog s)).define s hist (t.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
    (pushedPrivs (sel s) .a df.tabs).map Priv.maskRow =
        (List.range (preA (s + 1) - preA s)).map (fun j => gA.dataRows + 2 * (preA s + j)) ∧
      (pushedPrivs (sel s) .h df.tabs).map Priv.maskRow =
        (List.range (preH (s + 1) - preH s)).map (fun j => gH.dataRows + 2 * (preH s + j)) ∧
      (∀ p ∈ pushedPrivs (sel s) .a df.tabs, SiteFacts gA (slotShape (atLog P (elog s)) s).2.1 p) ∧
      (∀ p ∈ pushedPrivs (sel s) .h df.tabs, SiteFacts gH (slotShape (atLog P (elog s)) s).2.1 p)

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

theorem len_of_rows (g : SourceLayout) (ps : List Priv) (L : List Block.ZClaim) {R : Priv → Block.ZClaim → Prop}
    (hb : List.Forall₂ R ps L) (pre c : ℕ)
    (hrows : ps.map Priv.maskRow = (List.range c).map (fun j => g.dataRows + 2 * (pre + j))) : L.length = c := by
  rw [← hb.length_eq]
  have := congrArg List.length hrows
  simpa using this

/-- **The site invariant through the loop**, both commitments. -/
theorem loop_siteAt (gA gH : SourceLayout) (hgA : gA.legacyLog = 14) (hgH : gH.legacyLog = 14)
    (hlog : P.logCols = 14) (preA preH : ℕ → ℕ)
    (hmA : ∀ s, preA s ≤ preA (s + 1)) (hmH : ∀ s, preH s ≤ preH (s + 1))
    (hslot : ∀ s, SlotSiteOk H P elog sel gA gH preA preH s) :
    ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof),
      SiteAt gA cur.acc.claims.a → cur.acc.claims.a.length = preA s →
      SiteAt gH cur.acc.claims.h → cur.acc.claims.h.length = preH s →
      proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
      SiteAt gA cur1.acc.claims.a ∧ cur1.acc.claims.a.length = preA (s + n) ∧
        SiteAt gH cur1.acc.claims.h ∧ cur1.acc.claims.h.length = preH (s + n)
  | 0, s, cur, cur1, slots, ia, la, ih, lh, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨ia, la, ih, lh⟩
  | n + 1, s, cur, cur1, slots, ia, la, ih, lh, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    obtain ⟨r, df, hdf, ⟨new, hcl⟩, hesC, hesL, hrc⟩ :=
      advance_site H P elog sel D prepared stage beta gamma alpha s cur next sp hf
    obtain ⟨hrA, hrH, hfA, hfH⟩ := hslot s _ _ df hdf
    obtain ⟨La, Lh, hLa, hLh, hsa, hsh⟩ := jSlotClaims_built (atLog P (elog s)) (sel s) r.rho r.es r.terms
      df.tabs 0 cur.acc.claims [] next.acc.claims new hcl
    rw [← hesL] at hfA hfH
    have iA := siteAt_built gA hgA (atLog P (elog s)) hlog r.rho r.es hrc hesC _ _ hsa cur.acc.claims.a ia
      (fun i p hp => by rw [la]; exact rows_at gA _ _ _ hrA i p hp) hfA
    have iH := siteAt_built gH hgH (atLog P (elog s)) hlog r.rho r.es hrc hesC _ _ hsh cur.acc.claims.h ih
      (fun i p hp => by rw [lh]; exact rows_at gH _ _ _ hrH i p hp) hfH
    have lA' : next.acc.claims.a.length = preA (s + 1) := by
      rw [hLa, List.length_append, la, len_of_rows gA _ _ hsa _ _ hrA]; have := hmA s; omega
    have lH' : next.acc.claims.h.length = preH (s + 1) := by
      rw [hLh, List.length_append, lh, len_of_rows gH _ _ hsh _ _ hrH]; have := hmH s; omega
    rw [← hLa] at iA
    rw [← hLh] at iH
    obtain ⟨r1, r2, r3, r4⟩ := loop_siteAt gA gH hgA hgH hlog preA preH hmA hmH hslot n (s + 1) next last tail
      iA lA' iH lH' hr
    rw [show s + (n + 1) = s + 1 + n by omega]
    exact ⟨r1, r2, r3, r4⟩

end Loop

/-! ## Non-vacuity -/

private def nvG (n : ℕ) : SourceLayout := ⟨3, 1, n, 2⟩

private def nvZ : Block.ZClaim :=
  ⟨[⟨3, 1, Fp2.one, [Fp2.one]⟩, ⟨11, 1, Fp2.one, [Fp2.one]⟩, ⟨19, 1, Fp2.one.mul fp2U, [Fp2.one]⟩], Fp2.one⟩

/-- Non-vacuity. Fixture: a one-slice claim with its reserved pair at site `0` of a one-site layout (`siteClaims`
accepts). Failure control: the claim twice at a two-site layout is refused (duplicate ordinal). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Block.ZClaim
  premises z := z = nvZ
  honestAccepts z := (siteClaims (nvG 1) [z]).isSome = true ∧ siteClaims (nvG 2) [z, z] = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨_, rfl, by decide +kernel, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.BlkSiteJ
