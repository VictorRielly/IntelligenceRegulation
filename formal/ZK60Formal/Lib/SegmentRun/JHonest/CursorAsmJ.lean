/-
Item 4 of the J8 lane record, the assembly: `CursorJGC.HonestCursorJG3` (every conjunct of `hInDet`, `hBlkDet`,
`hOutDet`) HOLDS at the sampler's sample, from the session 13-23 pieces and the block's `inp` / `out` conjunct proved
here.

* `pushedPrivs_nil_count`, `pushedPrivs_nil_sel`; closed evaluation `rawIo_zero` (the raw block program's `inp` / `out`
  tables sit only at slots `21` / `22`), `raw_io_count`, `blk_noPush`, **`blk_io_nil_J`**.
* **`cursorJG3_fromAdmissible`** (premises: public pins `hEmb`, `hV`; sampler facts `hPair`, `hSumIn`, `hSumOut`,
  `hHt`); **`sampler_facts`** discharges `hSumIn` (admissible tokens below `131072`), `hSumOut`, `hHt` (by `rfl`);
  **`cursorJG3_fromAdmissible'`** (premises `hEmb`, `hV`, `hPair`).
* **`cursorJG3_dSample`**: at the deployed sample `dSample` (the form of `SealedFreshGC.jDeployed_complete_G3`'s
  `hCur`), `hPair` discharged by `HonestSampleData.dDraws_coins`; premises: the two public pins only.

No new probability term.

Non-vacuity: the raw block program's slot `21` has one `inp` table (recorded as the selected input lane); failure
control: slot `20` has none, so the IO-slot selection is what keeps `claims.inp` empty.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSiteStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.CursorJGC
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoWireJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteIncJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteOutJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteBlkJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelCJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSelJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSelJ
import ZK60Formal.Lib.SegmentRun.JHonest.FsLenJ
import ZK60Formal.Lib.SegmentRun.JHonest.InAuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutAuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.InKeysJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutKeysJ
import ZK60Formal.Lib.SegmentRun.JHonest.IoClaimsJ
import ZK60Formal.Lib.SegmentRun.JHonest.InpClaimJ
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimTrueStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncLoopJ
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshGC
import ZK60Formal.HonestShieldZKProgHelpers

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.CursorAsmJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify ZK60.HonestClassify ZK60.HonestOpen
open ZK60.HonestShield ZK60.HonestShieldU1
open ZK60.Exec.Block.DefW16 (progW16 cfgShieldU1 numTabs_cm rawProg)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.CursorJGC (HonestCursorJG3)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.BlkSiteStagesJ (blk_defineS_eq numProg_slotTabs preS_congr getD_tabs_congr
  rawProg_tabs rawProg_len)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (smpA)

/-! ## 1. The block's `inp` / `out` claims -/

theorem pushedPrivs_nil_count (sel : Option Lane) (cm : Cm) :
    ∀ ts : List Tab, cmCount cm ts = 0 → pushedPrivs sel cm ts = []
  | [], _ => rfl
  | .eq _ _ :: ts, h => pushedPrivs_nil_count sel cm ts h
  | .pub _ :: ts, h => pushedPrivs_nil_count sel cm ts h
  | .priv p :: ts, h => by
    simp only [cmCount] at h
    have hne : p.cm ≠ cm := fun e => by rw [ite_eq_left e] at h; omega
    have hr : cmCount cm ts = 0 := by rw [ite_eq_right hne] at h; omega
    simp [pushedPrivs, hne, pushedPrivs_nil_count sel cm ts hr]

theorem pushedPrivs_nil_sel (lane : Lane) (cm : Cm) (h : ioLane cm = some lane) :
    ∀ ts : List Tab, pushedPrivs (some lane) cm ts = []
  | [] => rfl
  | .eq _ _ :: ts => pushedPrivs_nil_sel lane cm h ts
  | .pub _ :: ts => pushedPrivs_nil_sel lane cm h ts
  | .priv p :: ts => by
    by_cases hc : p.cm = cm
    · simp [pushedPrivs, recB, hc, h, pushedPrivs_nil_sel lane cm h ts]
    · simp [pushedPrivs, hc, pushedPrivs_nil_sel lane cm h ts]

set_option maxRecDepth 16000 in
/-- **The raw block program's `inp` / `out` tables** sit only at the IO slots `21` / `22` (closed evaluation). -/
theorem rawIo_zero : (List.range 23).all (fun i =>
    (i == 21 || cmCountS .inp ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs == 0) &&
      (i == 22 || cmCountS .out ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs == 0)) = true := by
  decide +kernel

theorem raw_io_count (i : ℕ) (cm : Cm) (hcm : cm = .inp ∨ cm = .out) (h21 : ¬ (i = 21 ∧ cm = .inp))
    (h22 : ¬ (i = 22 ∧ cm = .out)) : cmCountS cm ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs = 0 := by
  by_cases hi : i < 23
  · have h := List.all_eq_true.mp rawIo_zero i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases hcm with rfl | rfl
    · rcases h.1 with h' | h'
      · exact absurd ⟨h', rfl⟩ h21
      · exact h'
    · rcases h.2 with h' | h'
      · exact absurd ⟨h', rfl⟩ h22
      · exact h'
  · rw [List.getD_eq_default (rawProg (cfgShieldU1 0 0)) SlotS.empty (by rw [rawProg_len]; omega)]
    rfl

/-- **No block slot pushes an `inp` or `out` claim** (the IO slots record theirs). -/
theorem blk_noPush (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (cm : Cm)
    (hcm : cm = .inp ∨ cm = .out) (i : ℕ) :
    IoClaimsJ.NoPushOk P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) cm i := by
  intro hist t df hdf
  by_cases h21 : i = 21 ∧ cm = .inp
  · obtain ⟨rfl, rfl⟩ := h21
    rw [BlkIoWireJ.blk_sel21 k]
    exact pushedPrivs_nil_sel _ _ rfl _
  by_cases h22 : i = 22 ∧ cm = .out
  · obtain ⟨rfl, rfl⟩ := h22
    rw [BlkIoWireJ.blk_sel22 k]
    exact pushedPrivs_nil_sel _ _ rfl _
  obtain ⟨pubs, hpe⟩ := blk_defineS_eq P hR k ((cfgAlgs P).middle k).P.endpointLogN
  rw [hpe] at hdf
  have htabs := congrArg SlotDef.tabs (defineS_ok hdf).2
  dsimp only at htabs
  apply pushedPrivs_nil_count
  rw [htabs, cmCount_eval]
  unfold progW16
  rw [numProg_slotTabs, numTabs_cm, getD_tabs_congr _ _ i (rawProg_tabs _ _)]
  exact raw_io_count i cm hcm h21 h22

/-- **After the honest block loop, no `inp` and no `out` claim.** -/
theorem blk_io_nil_J (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hI0 : cur0.acc.claims.inp = []) (hO0 : cur0.acc.claims.out = [])
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) D prepared (.block k.val) b g a 23 0 cur0 = .ok (slots, cur1)) :
    cur1.acc.claims.inp = [] ∧ cur1.acc.claims.out = [] := by
  refine ⟨?_, ?_⟩
  · rw [IoClaimsJ.loop_keep P.H _ _ _ D prepared _ b g a .inp Claims4.inp
      (fun c cm' z h => IoClaimsJ.get_inp c cm' z h) (blk_noPush P hR k .inp (Or.inl rfl)) 23 0 cur0 cur1 slots hl, hI0]
  · rw [IoClaimsJ.loop_keep P.H _ _ _ D prepared _ b g a .out Claims4.out
      (fun c cm' z h => IoClaimsJ.get_out c cm' z h) (blk_noPush P hR k .out (Or.inr rfl)) 23 0 cur0 cur1 slots hl, hO0]

/-! ## 2. `HonestCursorJG3` at the sampler's sample -/

section J

variable (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
  (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- **The guarded cursor clauses hold at the sampler's sample.** Premises: public facts `hEmb`, `hV`; sampler facts
`hPair` (the sampled pair limbs below the modulus), `hSumIn` / `hSumOut` (the LogUp sum claims true on the sample's
`H` rows), `hHt` (the sample's OUT-C `H` table reads only the first two head draws). -/
theorem cursorJG3_fromAdmissible (t0 : Tr)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (hV : P.statement.inp.V = 131072)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64)
    (hSumIn : ∀ ch, ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).input.h ch).rows
      (toZClaim (inInstanceV P).lay.logupSumClaim))
    (hSumOut : ∀ ch, ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).output.h ch).rows
      (toZClaim (outInstanceV P).lay.logupSumClaim))
    (hHt : ∀ ch, (smpA P hR hWeights hIn hOut tok hv d).output.h [ch.getD 0 Fp2.zero, ch.getD 1 Fp2.zero] =
      (smpA P hR hWeights hIn hOut tok hv d).output.h ch) :
    HonestCursorJG3 P t0 (smpA P hR hWeights hIn hOut tok hv d) where
  hInDet := by
    intro tr0 pairs census bind srcRoot h1 h2 h3 h4 h5 vi head bp cur0 hg
    have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
    obtain ⟨hchLen, hchCan⟩ := IncLoopJ.incHead_draws P ((cfgAlgs P).inRoots (smpA P hR hWeights hIn hOut tok hv d))
      (jBindRootC P.H P.statementDigest bind srcRoot tr0)
    obtain ⟨LA, MT⟩ := StageSampleJ.inc_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d hEmb hV hPair head
      hchLen hchCan hg pairs census h2 h4
    refine ⟨LA, fun i _ cur hcur => ⟨RouteIncJ.inc_route_forall P hEmb head.draws i cur.recs cur.tr,
      IncSelCJ.inc_sel_J P hEmb _ hPC head.draws hchLen hchCan cur0 h2 h3 h4 i cur hcur⟩, fun slots cur1 hl => ?_⟩
    obtain ⟨cA, cH, cI⟩ := ClaimTrueStagesJ.inc_claimTrue_conj P _ head.draws _ _ _ cur0 cur1 slots rfl
      (hSumIn head.draws) hl
    obtain ⟨auA, auH, lA, lH⟩ := InAuditJ.inc_audit_J P _ _ _ _ _ _ cur0 cur1 slots rfl rfl hl
    obtain ⟨⟨gA, g1, g2, g3⟩, ⟨gH, k1, k2, k3⟩⟩ := InKeysJ.inc_groups_J P _ _ _ _ _ _ cur0 cur1 slots rfl rfl rfl hl
    exact ⟨FsLenJ.inc_fs_J P _ _ _ _ _ _ cur0 cur1 slots rfl rfl hl, MT slots cur1 hl, cA, cH, cI, by omega,
      by rw [List.length_append, lH, List.length_singleton]; omega, IoClaimsJ.inc_out_nil_J P _ _ _ _ _ _ cur0 cur1 slots rfl hl,
      InpClaimJ.inc_inp_J P _ _ _ _ _ _ cur0 cur1 slots rfl hl, ⟨gA, auA, g1, g2, g3⟩, ⟨gH, auH, k1, k2, k3⟩⟩
  hBlkDet := by
    intro k trIn pairs census h1 h2 h3 h4 h5 v ro skim trAbs bga core cur0 hg
    have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
    obtain ⟨hβ, hα⟩ := RouteBlkJ.jBga_canon P.H v skim trAbs
    obtain ⟨LA, MT⟩ := BlkIoWireJ.blk_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d k hPair bga hβ hα hg
      cur0 h2 h4 rfl rfl
    refine ⟨LA, fun i _ cur hcur => ⟨RouteBlkJ.blk_route_cursor P hR k v skim trAbs _ _ _ cur0 rfl i cur hcur,
      BlkSelJ.blk_sel_J P hR k _ hPC _ _ _ cur0 h2 h3 h4 i cur hcur⟩, fun slots cur1 hl => ?_⟩
    obtain ⟨hI, hO⟩ := blk_io_nil_J P hR k _ _ _ _ _ cur0 cur1 slots rfl rfl hl
    exact ⟨FsLenJ.blk_fs_J P hR k _ _ _ _ _ cur0 cur1 slots rfl rfl hl, MT slots cur1 hl, hI, hO,
      BlkSiteStagesJ.blk_openingInput_J P _ hR k _ _ _ cur0 cur1 slots rfl hl⟩
  hOutDet := by
    intro trIn pairs census h1 h2 h3 h4 h5 vo head bga cur0 hg
    have hPC := StageSampleJ.fromAdmissible_pairsCanon P hR hWeights hIn hOut tok hv d hPair
    have hchCan := StageSampleJ.outcHead_draws_canon P ((cfgAlgs P).outRoots (smpA P hR hWeights hIn hOut tok hv d))
      trIn
    obtain ⟨LA, MT⟩ := StageSampleJ.outc_cursor_arith_fromAdmissible P hR hWeights hIn hOut tok hv d hPair head
      hchCan hg pairs census h2 h4
    refine ⟨LA, fun i _ cur hcur => ⟨RouteOutJ.outc_route_J P i _ cur.tr,
      OutcSelJ.outc_sel_J P _ hPC _ _ _ cur0 h2 h3 h4 i cur hcur⟩, fun slots cur1 hl => ?_⟩
    obtain ⟨cA, cH⟩ := ClaimTrueStagesJ.outc_claimTrue_conj P _ head.draws cur0 cur1 slots rfl (hHt head.draws)
      (hSumOut head.draws) hl
    obtain ⟨auA, auH, lA, lH⟩ := OutAuditJ.outc_audit_J P _ _ _ _ _ cur0 cur1 slots rfl rfl hl
    obtain ⟨⟨gA, g1, g2, g3⟩, ⟨gH, k1, k2, k3⟩⟩ := OutKeysJ.outc_groups_J P _ _ _ _ _ cur0 cur1 slots rfl rfl rfl hl
    obtain ⟨hI, hO⟩ := IoClaimsJ.outc_io_nil_J P _ _ _ _ _ cur0 cur1 slots rfl rfl hl
    exact ⟨FsLenJ.outc_fs_J P _ _ _ _ _ cur0 cur1 slots rfl rfl hl, MT slots cur1 hl, cA, cH, by omega,
      by rw [List.length_append, lH, List.length_singleton]; omega, hI, hO, ⟨gA, auA, g1, g2, g3⟩, ⟨gH, auH, k1, k2, k3⟩⟩

/-- **The sampler facts at the sample**: the LogUp sum claims are true on the sample's `H` rows (IN-C from the
tokens' admissibility bound, `HonestShield.shdP_inc_logupSumClaim_true`; OUT-C `shdP_outc_logupSumClaim_true`), and the
sample's OUT-C `H` table reads only the first two head draws (`NativeWiring.outOfWitness`, by `rfl`). -/
theorem sampler_facts (hEmb : P.embeddingFold = embFoldL P.statement.inp) (hV : P.statement.inp.V = 131072) :
    (∀ ch, ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).input.h ch).rows
      (toZClaim (inInstanceV P).lay.logupSumClaim)) ∧
    (∀ ch, ClaimTrue shdP_U (2 ^ 12) 12 ((smpA P hR hWeights hIn hOut tok hv d).output.h ch).rows
      (toZClaim (outInstanceV P).lay.logupSumClaim)) ∧
    (∀ ch, (smpA P hR hWeights hIn hOut tok hv d).output.h [ch.getD 0 Fp2.zero, ch.getD 1 Fp2.zero] =
      (smpA P hR hWeights hIn hOut tok hv d).output.h ch) := by
  refine ⟨fun ch => ?_, fun ch => ?_, fun ch => rfl⟩
  · rw [IncSlotsJ.inInstanceV_eq P hEmb]
    exact shdP_inc_logupSumClaim_true P.stageTag P.statement P.embeddingDigest P.inRow tok
      (fun t => hV ▸ adm_tok_lt ⟨P.verdict, hv⟩ t) d.input.toR13 ch
  · exact shdP_outc_logupSumClaim_true P.stageTag P.statement P.weightsDigest P.outRow P.verdict _ d.output ch

/-- **`HonestCursorJG3` at the sampler's sample** from the public pins `hEmb`, `hV` and the sampled pair limbs. -/
theorem cursorJG3_fromAdmissible' (t0 : Tr)
    (hEmb : P.embeddingFold = embFoldL P.statement.inp) (hV : P.statement.inp.V = 131072)
    (hPair : ∀ i : Fin sites, (d.pairs i).c0.v < P64 ∧ (d.pairs i).c1.v < P64) :
    HonestCursorJG3 P t0 (smpA P hR hWeights hIn hOut tok hv d) :=
  let h := sampler_facts P hR hWeights hIn hOut tok hv d hEmb hV
  cursorJG3_fromAdmissible P hR hWeights hIn hOut tok hv d t0 hEmb hV hPair h.1 h.2.1 h.2.2

end J

/-! ## 3. At the deployed sampler -/

open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Sealed
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal (dInst dStmt dSample)

/-- **`HonestCursorJG3` at the deployed sample** (`dSample`, the form of `SealedFreshGC.jDeployed_complete_G3`'s
`hCur`), at any start transcript. Premises: the two public pins of the instance. -/
theorem cursorJG3_dSample {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R) (dBase : ShieldSample.Draws)
    {rJ : Level1View.JJointFirstRung} {tJ : Level1View.JJointTailChain}
    {rB : Fin blocks → Level1View.JBlkFirstRung} {tB : Fin blocks → Level1View.JBlkTailChain}
    (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (t0 : Tr)
    (hEmb : (dInst Lq hL20 cfg tok v G cs).embeddingFold = embFoldL (dInst Lq hL20 cfg tok v G cs).statement.inp)
    (hV : (dInst Lq hL20 cfg tok v G cs).statement.inp.V = 131072) :
    HonestCursorJG3 (dInst Lq hL20 cfg tok v G cs) t0 (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs) := by
  unfold dSample
  exact cursorJG3_fromAdmissible' _ _ _ _ _ _ _ _ t0 hEmb hV (HonestSampleData.dDraws_coins dBase cs).1

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: slot `21` of the raw block program has one `inp` table. Failure control: slot `20` has
none (the closed check `rawIo_zero` is about the IO slots only). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 21
  honestAccepts i := cmCountS .inp ((rawProg (cfgShieldU1 0 0)).getD i SlotS.empty).tabs = 1 ∧
    cmCountS .inp ((rawProg (cfgShieldU1 0 0)).getD 20 SlotS.empty).tabs = 0

set_option maxRecDepth 16000 in
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(21 : ℕ), rfl, by decide +kernel, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.CursorAsmJ
