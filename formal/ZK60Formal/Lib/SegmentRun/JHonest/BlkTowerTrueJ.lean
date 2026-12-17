/-
Item 3 of the J8 lane record (`TowerClaimsJ`, block part), stage piece: **J's honest block loop's source claims are
true on the committed packed sources and well formed**, except the LogUp balance's truth (a sampler fact, below).

* `mapM_mem_rev`, `mapM_map_eq`, **`siteClaims_facts`** (a site map's claims come from `oneSite` on the loop's claims,
  one per layout site, valued at the claims' values), `mapShield_facts`, `openingInput_facts`, `readLogical_canon`;
* `ValRead`, **`blk_valRead`** (every `A` / `H` claim of the honest block loop is valued at `ofK` of its legacy read,
  from `ValCanonJ.loop_ofK`);
* `getD_map_fromBase`, `getD_left`, `getD_right`; **`sites_true`** (the site claims of both lists are true on the union
  of the packed sources, A at row base `0`, H at the A rows: `BlkDotJ.site_dot` and the reads);
* `termOk_of`, **`sites_wf`**, `bal_wf` (well-formedness on the union shape);
* `blockSourceA_data`, `blockSourceH_data` (the installed commitments hold the packed words);
* **`blk_claimsTrue_J`**: at the deployed instance, after the honest block loop and `openingInput`, with both sources
  committed: the `A` claims are true, the `H` site claims are true, the source claims are well formed
  (`BlockClaimsWellFormed`), and the H list is the site claims followed by the balance's point-free terms with value
  `0`;
* `balSum` (the point-free reading of parts on the legacy words), `bal_termSum`, **`bal_true`** (the balance's packed
  `dot` is its point-free reading, so it is true when that reading is `0`); **`blk_hTrue_J`**: with the sampler fact
  `hBal` (the balance's point-free reading on the honest H words is `0`), the whole H list is true, so the block part of
  `TowerClaimsJ` holds.

Premises: the empty start only (the geometry pins of `blockGeoJ` are closed, `decide`; no public fact is used). The
balance's truth (`dot` of its terms with the H words is `0`) is the remaining sampler fact of the block part (the LogUp
sum is zero on the honest H table: `HonestShieldU1.blkU1_logupSumClaim_true` through the reader bridge `BlkReadJ` and
`BlkGhostJ.wordsH`). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `getD_map_fromBase` on the one-word list `[5]` at index `0` gives the
lifted word; failure control: at index `1` (past the list) the lift of the default differs from the word.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkDotJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSiteStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInputK

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ

open ZK60 ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (shdP_U shdP_hU shdP_hbij)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.B6b.TowerExec (TermJ BlockSrc FirstGeo Shp canon canon_iff guard_some_iff claimTerms dot)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Exec.Block (SlotProof)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor proveLoop)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jBlkAssign)
open ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ (AllQ allQ_empty)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Circuit (GF)
open private dataPart oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private commitA commitH from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. Lists and maps -/

theorem mapM_mem_rev {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hb
  | x :: l, r, h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, List.mem_cons_self, ht⟩
    · obtain ⟨a, ha, hfa⟩ := mapM_mem_rev f l r' hr' b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem mapM_map_eq {α β γ : Type} (f : α → Option β) (gb : β → γ) (ga : α → γ)
    (hfg : ∀ a b, f a = some b → gb b = ga a) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.map gb = l.map ga
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    rw [List.map_cons, List.map_cons, hfg x t ht, mapM_map_eq f gb ga hfg l r' hr']

/-- **A site map's claims**: one per layout site, each `oneSite` of one of the claims, valued at the claims' values. -/
theorem siteClaims_facts {g : SourceLayout} {cs : List Block.ZClaim} {L : List (List TermJ × Fp2)}
    (h : siteClaims g cs = some L) :
    L.length = g.count ∧ (∀ e ∈ L, ∃ z ∈ cs, ∃ o, oneSite g z = some (o, e.1, e.2)) ∧
      L.map Prod.snd = cs.map Block.ZClaim.value := by
  unfold siteClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, hlen, mapped, hm, -, -, rfl⟩ := h
  have hv : mapped.map (fun q => q.2.2) = cs.map Block.ZClaim.value :=
    mapM_map_eq (oneSite g) (fun q => q.2.2) Block.ZClaim.value (fun z q hq => by
      obtain ⟨-, -, -, -, -, -, -, -, hx, -⟩ :=
        BlkDotJ.oneSite_facts g (o := q.1) (ts := q.2.1) (x := q.2.2) hq
      exact hx) cs mapped hm
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg List.length hv
    rw [List.length_map, List.length_map] at this
    rw [List.length_map, this, hlen]
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨z, hz, hzq⟩ := mapM_mem_rev _ cs mapped hm q hq
    exact ⟨z, hz, q.1, hzq⟩
  · rw [List.map_map]
    exact hv

/-- **The block source map's output**: the two site maps and the balance's point-free terms with value `0`. -/
theorem mapShield_facts {ac hc : List Block.ZClaim} {bal : Block.ZClaim} {src : BlockSrc}
    (h : mapShieldClaims ac hc bal = some src) :
    ∃ sa sh terms, siteClaims shieldA ac = some sa ∧ siteClaims shieldH hc = some sh ∧ bal.value = Fp2.zero ∧
      bal.parts.mapM (fun p => dataPart shieldH p false) = some terms ∧
      src = ⟨sa, sh ++ [(terms.flatten, Fp2.zero)], true⟩ := by
  unfold mapShieldClaims mapBlockClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨sa, ha, sh, hh, -, ⟨hv, -⟩, terms, ht, rfl⟩ := h
  exact ⟨sa, sh, terms, ha, hh, hv, ht, rfl⟩

/-- **`openingInput`'s output** on a claim list ending with the balance. -/
theorem openingInput_facts {SrcC : Type} (eval : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (csA hs : List Block.ZClaim) (bal : Block.ZClaim) (src : SrcC) (va vh : List Fp2)
    (h : OwnedBlock.openingInput eval csA (hs ++ [bal]) = .ok (src, va, vh)) :
    eval csA hs bal = some src ∧ va = csA.map Block.ZClaim.value ∧
      vh = hs.map Block.ZClaim.value ++ [Fp2.zero] := by
  unfold OwnedBlock.openingInput at h
  rw [BlkBalJ.splitLast_snoc] at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨x, hx, h⟩ := h
  simp only [Except.ok.injEq] at hx
  subst hx
  dsimp only at h
  split at h
  · cases h
  · cases he : eval csA hs bal with
    | none => simp [he] at h; cases h
    | some s =>
      simp only [he] at h
      simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩

/-- A legacy read's value is canonical. -/
theorem readLogical_canon {g : SourceLayout} {v : SourceWords} {z : Block.ZClaim} {r : Fp2}
    (h : readLogical g v z = some r) : r.Canon := by
  unfold readLogical at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨terms, -, rfl⟩ := h
  exact BlkDotJ.foldlAdd_canon _ _ Fp2.canon_zero

/-! ## 2. The loop's values -/

/-- The block loop's `A` / `H` claim values are the field words of their legacy reads. -/
def ValRead (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) (cm : Block.Cm) (z : Block.ZClaim) : Prop :=
  (cm = .a → z.value = ofK shdP_U shdP_hbij (((readLogical shieldA ms.a z).getD Fp2.zero).toK shdP_U)) ∧
    (cm = .h → z.value = ofK shdP_U shdP_hbij (((readLogical shieldH (ms.h bga) z).getD Fp2.zero).toK shdP_U))

/-- **The honest block loop's claims are valued at their legacy reads** (from an empty start). -/
theorem blk_valRead (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1)) :
    AllQ (ValRead (smp.middle k) (b, g, a)) cur1.acc.claims := by
  have hD : (cfgAlgs P).blockSlot smp k = ClaimTrueJ.csD ((cfgAlgs P).middle k).P
      (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val) (jBlkAssign smp k)
      (ConcreteSlots.scheduledPlane smp.prepared (.block k.val)) (smp.middle k).mask := by
    funext ix pair
    rfl
  rw [hD] at hl
  exact ValCanonJ.loop_ofK P.H _ _ _ _ _ _ smp.prepared _ b g a (ValRead (smp.middle k) (b, g, a))
    (fun recs cm ps v hv => ⟨fun hcm => by subst hcm; rw [hv]; rfl, fun hcm => by subst hcm; rw [hv]; rfl⟩)
    23 0 cur0 cur1 slots (by rw [hc0]; exact allQ_empty _) hl

/-! ## 3. Truth on the packed union -/

theorem getD_map_fromBase (l : List Fp) (φ : ℕ) (h : φ < l.length) :
    (l.map Fp2.fromBase).getD φ Fp2.zero = Fp2.fromBase (l.getD φ Fp.zero) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem getD_left (A B : List Fp2) (n : ℕ) (h : n < A.length) : (A ++ B).getD n Fp2.zero = A.getD n Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_right (A B : List Fp2) (n : ℕ) : (A ++ B).getD (A.length + n) Fp2.zero = B.getD n Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

/-- The union shape's width and rows. -/
theorem union_dims (G : FirstGeo) :
    (ProverBlockTower.unionShape G).width = G.a.width ∧ (ProverBlockTower.unionShape G).rows = G.a.rows + G.h.rows :=
  ⟨rfl, rfl⟩

/-- **The site claims of both lists are true on the union of the packed sources**: A's at row base `0`, H's at the A
rows. -/
theorem sites_true (ms : NativeWiring.NativeBlockSample) (bga : Fp2 × Fp2 × Fp2) (G : FirstGeo)
    (hGa : G.a.rows = shieldA.rows) (hGh : G.h.rows = shieldH.rows) (hGw : G.a.width = shieldA.width)
    (ca ch : ProverTower.Committed) (pa ph : List Fp) (hpa : packSource shieldA ms.a = some pa)
    (hph : packSource shieldH (ms.h bga) = some ph) (hca : ca.source.data = pa.map Fp2.fromBase)
    (hch : ch.source.data = ph.map Fp2.fromBase) (csA hs : List Block.ZClaim)
    (hvA : ∀ z ∈ csA, ValRead ms bga .a z) (hvH : ∀ z ∈ hs, ValRead ms bga .h z)
    (sa sh : List (List TermJ × Fp2)) (hsa : siteClaims shieldA csA = some sa) (hsh : siteClaims shieldH hs = some sh) :
    TowerClaimsTrue (ProverBlockTower.unionShape G) (ca.source.data ++ ch.source.data) 0 sa ∧
      TowerClaimsTrue (ProverBlockTower.unionShape G) (ca.source.data ++ ch.source.data) G.a.rows sh := by
  have hWH : shieldH.width = shieldA.width := rfl
  obtain ⟨-, -, -, hpaL, -⟩ := BlkDotJ.packSource_ok hpa
  obtain ⟨-, -, -, hphL, -⟩ := BlkDotJ.packSource_ok hph
  have hcaL : ca.source.data.length = shieldA.rows * shieldA.width := by
    rw [hca, List.length_map, hpaL]
    rfl
  have hchL : ch.source.data.length = shieldH.rows * shieldA.width := by
    rw [hch, List.length_map, hphL]
    rfl
  have hD : (ca.source.data ++ ch.source.data).length =
      (ProverBlockTower.unionShape G).rows * (ProverBlockTower.unionShape G).width := by
    rw [List.length_append, hcaL, hchL, (union_dims G).1, (union_dims G).2, hGa, hGh, hGw, Nat.add_mul]
  have hval : ∀ (gl : SourceLayout) (v : SourceWords) (z : Block.ZClaim) (r : Fp2),
      readLogical gl v z = some r →
      z.value = ofK shdP_U shdP_hbij (((readLogical gl v z).getD Fp2.zero).toK shdP_U) → z.value = r := by
    intro gl v z r hr hz
    rw [hz, hr, Option.getD_some]
    exact Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) (readLogical_canon hr)
      (toK_ofK shdP_U shdP_hbij _)
  constructor
  · intro c hc
    obtain ⟨-, hmem, -⟩ := siteClaims_facts hsa
    obtain ⟨z, hz, o, hzo⟩ := hmem c hc
    obtain ⟨w, r, hw, hr, hdot⟩ := BlkDotJ.site_dot shdP_U shdP_hU (ProverBlockTower.unionShape G) shieldA ms.a pa hpa
      0 _ hD (by rw [(union_dims G).1, hGw]) (by rw [(union_dims G).2, hGa]; omega)
      (fun φ hφ => by
        rw [Nat.zero_mul, Nat.zero_add, getD_left _ _ _ (by rw [hcaL]; exact hφ), hca,
          getD_map_fromBase _ _ (by rw [hpaL]; exact hφ)]) hzo
    refine ⟨w, hw, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hx, -⟩ := BlkDotJ.oneSite_facts shieldA hzo
    rw [hdot, hx]
    exact (hval shieldA ms.a z r hr ((hvA z hz).1 rfl)).symm
  · intro c hc
    obtain ⟨-, hmem, -⟩ := siteClaims_facts hsh
    obtain ⟨z, hz, o, hzo⟩ := hmem c hc
    obtain ⟨w, r, hw, hr, hdot⟩ := BlkDotJ.site_dot shdP_U shdP_hU (ProverBlockTower.unionShape G) shieldH (ms.h bga)
      ph hph G.a.rows _ hD (by rw [(union_dims G).1, hGw]; rfl) (by rw [(union_dims G).2, hGh])
      (fun φ hφ => by
        have e : G.a.rows * shieldH.width + φ = ca.source.data.length + φ := by rw [hcaL, hGa]; rfl
        rw [e, getD_right, hch, getD_map_fromBase _ _ (by rw [hphL]; exact hφ)]) hzo
    refine ⟨w, hw, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hx, -⟩ := BlkDotJ.oneSite_facts shieldH hzo
    rw [hdot, hx]
    exact (hval shieldH (ms.h bga) z r hr ((hvH z hz).2 rfl)).symm

/-! ## 4. Well-formedness -/

/-- A term inside the source's rows past `base`, its span inside a row, with a canonical point of its span's log, is
well formed on a shape holding the source at `base`. -/
theorem termOk_of (sh : Shp) (g : SourceLayout) (base : ℕ) (m : TermJ) (hrows : base + g.rows ≤ sh.rows)
    (hW : g.width = sh.width)
    (h : m.row < g.rows ∧ m.column + 2 ^ m.log ≤ g.width ∧
      ∀ q, m.point = some q → q.length = m.log ∧ ∀ a ∈ q, a.Canon) :
    TermOk sh base m := by
  have h1 := h.1
  refine ⟨by omega, by rw [← hW]; exact h.2.1, fun pt hpt => ⟨(h.2.2 pt hpt).1, fun x hx => ?_⟩⟩
  exact (canon_iff x).mpr ((h.2.2 pt hpt).2 x hx)

/-- **A site map's claims are well formed** on a shape holding the source at `base`. -/
theorem sites_wf (sh : Shp) (g : SourceLayout) (base : ℕ) (hrows : base + g.rows ≤ sh.rows) (hW : g.width = sh.width)
    {cs : List Block.ZClaim} {L : List (List TermJ × Fp2)} (hL : siteClaims g cs = some L) :
    ClaimsWellFormed sh base L := by
  intro c hc
  obtain ⟨-, hmem, -⟩ := siteClaims_facts hL
  obtain ⟨z, -, o, hzo⟩ := hmem c hc
  obtain ⟨-, -, -, -, -, -, -, -, hx, hcv, -⟩ := BlkDotJ.oneSite_facts g hzo
  exact ⟨by rw [hx]; exact hcv, fun m hm => termOk_of sh g base m hrows hW (BlkDotJ.site_terms_ok g hzo m hm)⟩

/-- **The balance's point-free terms with value `0` are well formed.** -/
theorem bal_wf (sh : Shp) (g : SourceLayout) (base : ℕ) (hrows : base + g.rows ≤ sh.rows) (hW : g.width = sh.width)
    {ps : List Block.ZPart} {terms : List (List TermJ)} (ht : ps.mapM (fun p => dataPart g p false) = some terms) :
    ClaimsWellFormed sh base [(terms.flatten, Fp2.zero)] := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  refine ⟨show canon Fp2.zero = true by decide, fun m hm => ?_⟩
  obtain ⟨p, -, t, hpt, hmt⟩ := BlkDotJ.mapM_flatten_mem _ ps terms ht m hm
  exact termOk_of sh g base m hrows hW (BlkDotJ.dataTerms_ok hpt m hmt)

/-! ## 5. The installed commitments -/

/-- The installed A commitment holds the packed A words. -/
theorem blockSourceA_data (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (ca : ProverTower.Committed) (h : blockSourceA P smp k = some ca) :
    ∃ pa, packSource shieldA (smp.middle k).a = some pa ∧ ca.source.data = pa.map Fp2.fromBase := by
  unfold blockSourceA commitA at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ProverBlockTower.commitA, ProverTower.commitSource,
    Option.map_eq_some_iff] at h
  obtain ⟨pa, hpa, o, -, rfl⟩ := h
  exact ⟨pa, hpa, rfl⟩

/-- The installed H commitment at the draws holds the packed H words. -/
theorem blockSourceH_data (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) (ch : ProverTower.Committed) (h : blockSourceH P smp k bga = some ch) :
    ∃ ph, packSource shieldH ((smp.middle k).h bga) = some ph ∧ ch.source.data = ph.map Fp2.fromBase := by
  unfold blockSourceH commitH at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ProverBlockTower.commitH, Option.map_eq_some_iff] at h
  obtain ⟨ph, hph, o, -, rfl⟩ := h
  exact ⟨ph, hph, rfl⟩

/-! ## 6. At J -/

theorem geoJ_dims (P : NativeWiring.ShieldInstance) :
    (blockGeoJ P).a.rows = shieldA.rows ∧ (blockGeoJ P).h.rows = shieldH.rows ∧
      (blockGeoJ P).a.width = shieldA.width := by
  show ZK60.J.Blk.shpAV2.rows = shieldA.rows ∧ ZK60.J.Blk.shpHV2.rows = shieldH.rows ∧
    ZK60.J.Blk.shpAV2.width = shieldA.width
  decide

/-- **The honest block source claims at J**: after the honest block loop (empty start) and `openingInput`, with both
installed sources committed, the `A` claims are true on the packed union at row base `0`; the `H` list is the `H` site
claims, true at the A rows, followed by the balance's point-free terms with value `0`; and the source claims are well
formed. Premise: the empty start (the geometry is closed). -/
theorem blk_claimsTrue_J (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1))
    (src : BlockSrc) (va vh : List Fp2)
    (hop : OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh))
    (ca ch : ProverTower.Committed) (hA : blockSourceA P smp k = some ca)
    (hH : blockSourceH P smp k (b, g, a) = some ch) :
    TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
      (∃ sh terms, src.h = sh ++ [(terms.flatten, Fp2.zero)] ∧
        TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
          (blockGeoJ P).a.rows sh ∧
        ((cfgAlgs P).middle k).P.logupSumClaim.parts.mapM (fun p => dataPart shieldH p false) = some terms) ∧
      BlockClaimsWellFormed (blockGeoJ P) src va vh := by
  have hv := blk_valRead P smp k b g a cur0 cur1 slots hc0 hl
  obtain ⟨hev, rfl, rfl⟩ := openingInput_facts _ _ _ _ _ _ _ hop
  have hev' : mapShieldClaims cur1.acc.claims.a cur1.acc.claims.h ((cfgAlgs P).middle k).P.logupSumClaim =
      some src := hev
  obtain ⟨sa, sh, terms, hsa, hsh, -, ht, rfl⟩ := mapShield_facts hev'
  obtain ⟨pa, hpa, hca⟩ := blockSourceA_data P smp k ca hA
  obtain ⟨ph, hph, hch⟩ := blockSourceH_data P smp k (b, g, a) ch hH
  obtain ⟨hGa, hGh, hGw⟩ := geoJ_dims P
  obtain ⟨hTa, hTh⟩ := sites_true (smp.middle k) (b, g, a) (blockGeoJ P) hGa hGh hGw ca ch pa ph hpa hph hca hch
    cur1.acc.claims.a cur1.acc.claims.h hv.1 hv.2.1 sa sh hsa hsh
  obtain ⟨hlA, -, hvA⟩ := siteClaims_facts hsa
  obtain ⟨-, -, hvH⟩ := siteClaims_facts hsh
  have hrA : 0 + shieldA.rows ≤ (ProverBlockTower.unionShape (blockGeoJ P)).rows := by
    rw [(union_dims _).2, hGa]
    omega
  have hrH : (blockGeoJ P).a.rows + shieldH.rows ≤ (ProverBlockTower.unionShape (blockGeoJ P)).rows := by
    rw [(union_dims _).2, hGh]
  have hwA : shieldA.width = (ProverBlockTower.unionShape (blockGeoJ P)).width := by rw [(union_dims _).1, hGw]
  have hwH : shieldH.width = (ProverBlockTower.unionShape (blockGeoJ P)).width := by
    rw [(union_dims _).1, hGw]
    rfl
  refine ⟨hTa, ⟨sh, terms, rfl, hTh, ht⟩, ?_, ?_, rfl, hvA, ?_, sites_wf _ shieldA 0 hrA hwA hsa, ?_⟩
  · apply List.ne_nil_of_length_pos
    rw [hlA]
    decide
  · simp
  · show (sh ++ [(terms.flatten, Fp2.zero)]).map Prod.snd = _
    rw [List.map_append, hvH]
    rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact sites_wf _ shieldH _ hrH hwH hsh c hc
    · exact bal_wf _ shieldH _ hrH hwH ht c hc

/-! ## 7. The balance -/

section Bal

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **The point-free reading** of parts on a source's legacy words: `Σ_parts coef·Σ_d word(offset + d)`. -/
noncomputable def balSum (g : SourceLayout) (v : SourceWords) (ps : List Block.ZPart) : K :=
  (ps.map fun p => p.coef.toK U * ∑ d ∈ Finset.range (2 ^ p.logSize),
    algebraMap GF K (BlkReadJ.wAt g v (p.offset + d)).toGF).sum

include hU in
/-- Point-free parts' `dataPart` terms collect their point-free reading. -/
theorem bal_termSum (g : SourceLayout) (v : SourceWords) (packed : List Fp) (hpk : packSource g v = some packed)
    (base : ℕ) (y : ℕ → K)
    (hy : ∀ φ < g.capacity, y (base * g.width + φ) = algebraMap GF K (packed.getD φ Fp.zero).toGF) :
    ∀ (ps : List Block.ZPart) (terms : List (List TermJ)), ps.mapM (fun p => dataPart g p false) = some terms →
      ((ZK60.Lib.SegmentRun.JTowerSound.TermTab.rawTerms base terms.flatten).map
        (TowerDense.termSum U g.width y)).sum = balSum U g v ps
  | [], terms, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [balSum, ZK60.Lib.SegmentRun.JTowerSound.TermTab.rawTerms]
  | p :: ps, terms, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, r', hr', rfl⟩ := h
    have ih := bal_termSum g v packed hpk base y hy ps r' hr'
    obtain ⟨hb, -, -, -, -⟩ := ZK60.Lib.SegmentRun.JTowerSound.DySplit.dataPart_ok ht
    have hcap : g.messageWords ≤ g.capacity :=
      le_trans (Nat.le_add_right _ _) (ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4.jcUsed_le_cap g)
    have hRr : p.offset + 2 ^ p.logSize ≤ g.rows * g.width := le_trans hb hcap
    rw [List.flatten_cons, BlkDotJ.rawTerms_append, List.map_append, List.sum_append, ih,
      BlkDotJ.dataPart_termSum U hU g base g.rows y ht hRr]
    unfold balSum
    rw [List.map_cons, List.sum_cons]
    congr 2
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_range.mp hd
    rw [if_neg Bool.false_ne_true, ZK60.Lib.SegmentRun.JTowerSound.DySplit.ptW_none, one_mul, hy _ (by omega)]
    unfold BlkReadJ.wAt
    rw [BlkDotJ.legacyWord_data hpk _ (by omega), Option.getD_some]

include hU in
/-- **The balance's packed dot product is its point-free reading**, and it is true (value `0`) when that reading is
`0`. -/
theorem bal_true (s : Shp) (g : SourceLayout) (v : SourceWords) (packed : List Fp)
    (hpk : packSource g v = some packed) (base : ℕ) (D : List Fp2) (hD : D.length = s.rows * s.width)
    (hW : s.width = g.width) (hrows : base + g.rows ≤ s.rows)
    (hDat : ∀ φ < g.capacity, D.getD (base * g.width + φ) Fp2.zero = Fp2.fromBase (packed.getD φ Fp.zero))
    {ps : List Block.ZPart} {terms : List (List TermJ)} (ht : ps.mapM (fun p => dataPart g p false) = some terms)
    (hz : balSum U g v ps = 0) :
    TowerClaimsTrue s D base [(terms.flatten, Fp2.zero)] := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  have hb : ∀ t ∈ claimTerms base Fp2.one terms.flatten, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width := by
    intro t htm
    unfold claimTerms at htm
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp htm
    obtain ⟨p, -, tp, hpt, hmt⟩ := BlkDotJ.mapM_flatten_mem _ ps terms ht m hm
    obtain ⟨h1, h2, -⟩ := BlkDotJ.dataTerms_ok hpt m hmt
    exact ⟨by dsimp only; omega, by dsimp only; rw [hW]; exact h2⟩
  obtain ⟨w, hw⟩ := BlkDotJ.initialWeights_some s _ hb
  have hts : ∀ t ∈ claimTerms base Fp2.one terms.flatten, t.2.2.2.2.Canon := by
    intro t htm
    unfold claimTerms at htm
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp htm
    exact Fp2.canon_mul _ _
  obtain ⟨hwl, -, hdk⟩ := TowerDense.dotK_initialWeights U s _ w hw hts (fun n => (D.getD n Fp2.zero).toK U)
  have hy : ∀ φ < g.capacity, (fun n => (D.getD n Fp2.zero).toK U) (base * g.width + φ) =
      algebraMap GF K (packed.getD φ Fp.zero).toGF := by
    intro φ hφ
    show (D.getD _ Fp2.zero).toK U = _
    rw [hDat φ hφ, Fp2.toK_fromBase]
  have hsum := bal_termSum U hU g v packed hpk base (fun n => (D.getD n Fp2.zero).toK U) hy ps terms ht
  refine ⟨w, hw, ?_⟩
  obtain ⟨hdot, hdc⟩ := ZK60.B6b.TowerExec.toK_dot U hU w D (by rw [hwl, hD])
  apply Fp2.toK_injective U hU hdc Fp2.canon_zero
  have hmap : (claimTerms base Fp2.one terms.flatten).map
      (TowerDense.termSum U s.width (fun n => (D.getD n Fp2.zero).toK U)) =
      (ZK60.Lib.SegmentRun.JTowerSound.TermTab.rawTerms base terms.flatten).map
        (TowerDense.termSum U g.width (fun n => (D.getD n Fp2.zero).toK U)) := by
    rw [BlkDotJ.claimTerms_one, List.map_map, hW]
    exact List.map_congr_left fun t _ => BlkDotJ.termSum_scaleOne U hU g.width _ t
  rw [hdot, Fp2.toK_zero U, ← hz, ← hsum, ← hmap, ← hdk]
  rfl

end Bal

/-- **The block's whole H list is true at J** when the balance's point-free reading on the honest H words is `0` (the
sampler fact `hBal`: the LogUp sum on the honest H table). -/
theorem blk_hTrue_J (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample)
    (k : Fin blocks) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hc0 : cur0.acc.claims = {})
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a 23 0 cur0 =
        .ok (slots, cur1))
    (src : BlockSrc) (va vh : List Fp2)
    (hop : OwnedBlock.openingInput ((cfgAlgs P).middle k).srcEval cur1.acc.claims.a
      (cur1.acc.claims.h ++ [((cfgAlgs P).middle k).P.logupSumClaim]) = .ok (src, va, vh))
    (ca ch : ProverTower.Committed) (hA : blockSourceA P smp k = some ca)
    (hH : blockSourceH P smp k (b, g, a) = some ch)
    (hBal : balSum shdP_U shieldH ((smp.middle k).h (b, g, a)) ((cfgAlgs P).middle k).P.logupSumClaim.parts = 0) :
    TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a ∧
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
        (blockGeoJ P).a.rows src.h ∧
      BlockClaimsWellFormed (blockGeoJ P) src va vh := by
  obtain ⟨hTa, ⟨sh, terms, hsrc, hTh, ht⟩, hwf⟩ :=
    blk_claimsTrue_J P smp k b g a cur0 cur1 slots hc0 hl src va vh hop ca ch hA hH
  refine ⟨hTa, ?_, hwf⟩
  obtain ⟨pa, hpa, hca⟩ := blockSourceA_data P smp k ca hA
  obtain ⟨ph, hph, hch⟩ := blockSourceH_data P smp k (b, g, a) ch hH
  obtain ⟨hGa, hGh, hGw⟩ := geoJ_dims P
  obtain ⟨-, -, -, hpaL, -⟩ := BlkDotJ.packSource_ok hpa
  obtain ⟨-, -, -, hphL, -⟩ := BlkDotJ.packSource_ok hph
  have hcaL : ca.source.data.length = shieldA.rows * shieldA.width := by
    rw [hca, List.length_map, hpaL]
    rfl
  have hchL : ch.source.data.length = shieldH.rows * shieldA.width := by
    rw [hch, List.length_map, hphL]
    rfl
  have hD : (ca.source.data ++ ch.source.data).length =
      (ProverBlockTower.unionShape (blockGeoJ P)).rows * (ProverBlockTower.unionShape (blockGeoJ P)).width := by
    rw [List.length_append, hcaL, hchL, (union_dims _).1, (union_dims _).2, hGa, hGh, hGw, Nat.add_mul]
  have hbt := bal_true shdP_U shdP_hU (ProverBlockTower.unionShape (blockGeoJ P)) shieldH ((smp.middle k).h (b, g, a))
    ph hph (blockGeoJ P).a.rows _ hD (by rw [(union_dims _).1, hGw]; rfl) (by rw [(union_dims _).2, hGh])
    (fun φ hφ => by
      have e : (blockGeoJ P).a.rows * shieldH.width + φ = ca.source.data.length + φ := by rw [hcaL, hGa]; rfl
      rw [e, getD_right, hch, getD_map_fromBase _ _ (by rw [hphL]; exact hφ)]) ht hBal
  rw [hsrc]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hTh c hc
  · exact hbt c hc


/-! ## Non-vacuity -/

/-- Witness: the lifted one-word list `[5]` read at index `0` is the lifted word; failure control: at index `1` (past
the list) the read is the default `0`, not the word. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := ([Fp.new 5].map Fp2.fromBase).getD n Fp2.zero = Fp2.fromBase (Fp.new 5) ∧
    ([Fp.new 5].map Fp2.fromBase).getD 1 Fp2.zero ≠ Fp2.fromBase (Fp.new 5)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_, ?_⟩
  · exact getD_map_fromBase [Fp.new 5] 0 (by decide)
  · decide

end ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ
