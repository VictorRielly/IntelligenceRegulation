/-
Claim readers of the current native sample, with explicit row and log normal forms.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DStepWords

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DNativeReaders

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Sound ZK60.HonestShield ZK60.HonestShieldU1 ZK60.HonestClassify ZK60.HonestOpen ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStepWords (nativeInputReader nativeOutputReader)
open IncSlotsJ (incCsL)
open OutcSlotsJ (outcCsL outcCs_inp_tb0)
open private readTable readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
open private fromAdmissible_input_eq fromAdmissible_output_eq fromAdmissible_token_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open private fromAdmissible_congr from ZK60Formal.Lib.SegmentRun.JPrivacy.B1RunProg

/-- Native readTable uses the exact number of rows, once its length is proved. -/
theorem native_table_claim_rows (T : Table) (r log : ℕ) (hr : T.rows.length = r) (z : Block.ZClaim) :
    readTable shdP_U log T z = Link.claimSem shdP_U r log 0 (tabMat r log T.rows) z := by
  unfold readTable
  rw [hr]

/-- One-sided current-rule input public logs; no legacy verifier is compared. -/
theorem current_input_logs (P : ShieldInstance) :
    (shieldConfigR lrV2 P).input.pub.lt = 12 ∧ (shieldConfigR lrV2 P).input.pub.epLogN = 8 := by
  rw [ZkSD2InC.jInV_eq,ZkSD2InC.incVR_pub_nf]
  exact ⟨rfl,rfl⟩

/-- One-sided current-rule output table log. -/
theorem current_output_log (P : ShieldInstance) : (shieldConfigR lrV2 P).output.pub.lt = 12 := by
  rw [ZkSD2OutV.jOutV_eq,ZkSD2OutV.outcVR_pub_nf]
  rfl

section Sample
variable (P : ShieldInstance) (hR : ShieldU1Run P.statement)
  (hW : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
  (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)

/-- The current native input reader agrees with incCsL on EVERY off-OUT claim.
The boundary reader is handled by the selected polynomial theorem. -/
theorem sampled_input_reader (ch : List Fp2) (hist : Hist) (cm : Cm) (hne : cm ≠ .out) (z : Block.ZClaim) :
    nativeInputReader (shieldConfigR lrV2 P) (ShieldSample.fromAdmissible P hR hW hIn hOut tok hv d) ch hist cm z =
      incCsL P.stageTag P.statement P.embeddingDigest tok d.token d.input.toR13 ch cm z := by
  cases cm with
  | a =>
    unfold nativeInputReader
    rw [fromAdmissible_input_eq]
    change readTable shdP_U _ (shdP_incTA tok d.input.toR13) z = _
    rw [(current_input_logs P).1,native_table_claim_rows _ 41 12 (shdP_incTA_rows_len _ _) z]
    rfl
  | h =>
    unfold nativeInputReader
    rw [fromAdmissible_input_eq]
    change readTable shdP_U _ (shdP_incTH P.statement P.embeddingDigest tok d.input.toR13 ch) z = _
    rw [(current_input_logs P).1,native_table_claim_rows _ 76 12 (shdP_incTH_rows_len _ _ _ _ _) z]
    rfl
  | inp =>
    unfold nativeInputReader
    rw [fromAdmissible_token_eq]
    change readTable shdP_U _ (shdP_epTable (Hdr := Unit) P.stageTag tok d.token) z = _
    rw [(current_input_logs P).2,native_table_claim_rows _ 6 8 (shdP_epTable_rows_length _ _ _) z]
    rfl
  | out => exact (hne rfl).elim

/-- The entire current native output reader is the existing outcCsL at the
actual history's gamma/alpha, on EVERY claim of EVERY commitment. -/
theorem sampled_output_reader (hist : Hist) :
    nativeOutputReader (shieldConfigR lrV2 P) (ShieldSample.fromAdmissible P hR hW hIn hOut tok hv d) hist =
      outcCsL P.statement (outcWitness_of_adm P.statement hOut tok ⟨P.verdict,hv⟩) d.output hist.gamma hist.alpha := by
  funext cm z
  cases cm with
  | a =>
    unfold nativeOutputReader
    rw [fromAdmissible_output_eq]
    change readTable shdP_U _ (shdP_outcTA P.statement _ d.output) z = _
    rw [current_output_log P,native_table_claim_rows _ 76 12 (shdP_outcTA_rows_len _ _ _) z]
    rfl
  | h =>
    unfold nativeOutputReader
    rw [fromAdmissible_output_eq]
    change readTable shdP_U _ (shdP_outcTH P.statement _ d.output hist.gamma hist.alpha) z = _
    rw [current_output_log P,native_table_claim_rows _ 38 12 (shdP_outcTH_rows_len _ _ _ _ _) z]
    rfl
  | inp => exact (outcCs_inp_tb0 _ _ z).symm
  | out => rfl

/-- The current sampled block reader is EXACTLY the existing native blkRdJ. -/
theorem sampled_block_reader (k : Fin blocks) :
    readBlock shdP_U ((ShieldSample.fromAdmissible P hR hW hIn hOut tok hv d).middle k) =
      BlkSlotsJ.blkRdJ (shdU1_blkWitnessAt P.statement hR hW hIn (fun b hb => (hW b hb).act0)
        tok ⟨P.verdict,hv⟩ k.val k.isLt) (d.block k) (d.compact k) := rfl

end Sample

open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstallCompleteDraws_token jInstallCompleteDraws_input
  jInstallCompleteDraws_output jIncCoinsToRand jOutcCoinsToRand jTeCoinsToEpx)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (jInstallFullSaltedDrawsS JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues (sourcePads_input sourcePads_output)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic dInstStatic verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incAsgL1 incChU incRndL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outAsgL1 outHistU outRndL1)
open ZK60.B6b (ChainAt)

section Draws
variable (d : ShieldSample.Draws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain} (cs : JFullSaltedCoins rJ tJ rB tB)

/-- The current source-pad installation preserves the original endpoint input draws. -/
theorem installed_reader_input_draws : (jInstallFullSaltedDrawsS d cs).input =
    jIncCoinsToRand d.input cs.1.1.1.2.1 (cs.1.2 ⟨0,by decide⟩) := by
  unfold jInstallFullSaltedDrawsS
  rw [sourcePads_input]
  rw [jInstallFullSaltedDraws,jInstallCompleteDraws_input]
  rfl

/-- The current output draws are the same installed endpoint and original mask coins. -/
theorem installed_reader_output_draws : (jInstallFullSaltedDrawsS d cs).output =
    jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27,by decide⟩) := by
  unfold jInstallFullSaltedDrawsS
  rw [sourcePads_output]
  exact jInstallCompleteDraws_output _ _

/-- The current token draw is the original endpoint token coin. -/
theorem installed_reader_token_draws : (jInstallFullSaltedDrawsS d cs).token = jTeCoinsToEpx cs.1.1.1.1 := by
  change (jInstallFullSaltedDraws d cs).token = _
  exact jInstallCompleteDraws_token _ _

end Draws

/-- The admissible-input subtype fixes the same original verdict. -/
theorem reader_adm_verdict {R : ClassifyRunPublicP shieldS0} {vd : ℕ} (y : AdmissibleFor R vd) :
    verdictOf (admOf y) = vd := Option.some.inj ((hvOf (admOf y)).symm.trans y.2)

/-- A source normalization of the deployed sample at that actual verdict. -/
theorem reader_sample_nf {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
    (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
    (cfg : JDeployedConfigS Hdr PB Theta R) (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    {vd : ℕ} (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB) :
    dSampleStatic R hR hW hIn hOut cfg d (admOf y) cs =
      ShieldSample.fromAdmissible (dInstStatic cfg vd) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
        (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.1 (cfg.hStmt₀.symm ▸ y.2) (jInstallFullSaltedDrawsS d cs) := by
  unfold dSampleStatic
  dsimp only
  exact fromAdmissible_congr (dInstStatic cfg (verdictOf (admOf y))) (dInstStatic cfg vd)
    rfl (reader_adm_verdict y) rfl rfl _ _ _ _ y.1 _ _

/-- outcCsL depends on the public statement and admissible token, not the
choice of proofs used to construct its honest output witness. -/
theorem output_public_reader_congr (R T : ClassifyRunPublicP shieldS0) (hT : T = R)
    (hoT : T.out.Valid) (hoR : R.out.Valid) (tok : shieldS0.Tok → ℕ)
    (hxT : (classifyModelP T).admissible tok) (hxR : (classifyModelP R).admissible tok)
    (rnd : OutcRand) (gamma alpha : Fp2) :
    outcCsL T (outcWitness_of_adm T hoT tok hxT) rnd gamma alpha =
      outcCsL R (outcWitness_of_adm R hoR tok hxR) rnd gamma alpha := by
  cases hT
  rfl

section InputPolynomials
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ (recB)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (PlaneIsEmb inc_slot1_poly_eq incDefQZC_regeo)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (vBp_eq vElog_eq draws_withV define_withV slotPolynomial_withV)

/-- With no selected lane, every private table occurs in its own pushed list. -/
theorem private_mem_pushed_none (p : Priv) : ∀ ts : List Tab,
    Tab.priv p ∈ ts → p ∈ pushedPrivs none p.cm ts
  | [],h => by cases h
  | .eq r e :: ts,h => by
    apply private_mem_pushed_none p ts
    simpa only [List.mem_cons,reduceCtorEq,false_or] using h
  | .pub r :: ts,h => by
    apply private_mem_pushed_none p ts
    simpa only [List.mem_cons,reduceCtorEq,false_or] using h
  | .priv q :: ts,h => by
    simp only [List.mem_cons,Tab.priv.injEq] at h
    rcases h with rfl | h
    · simp [pushedPrivs,recB]
    · simp only [pushedPrivs,List.mem_append]
      exact Or.inr (private_mem_pushed_none p ts h)

/-- A slot with no OUT pushed table and no selection cannot read an OUT private table. -/
theorem private_not_out (ts : List Tab) (hno : pushedPrivs none .out ts = [])
    (p : Priv) (hp : Tab.priv p ∈ ts) : p.cm ≠ .out := by
  intro hc
  have h := private_mem_pushed_none p ts hp
  rw [hc,hno] at h
  cases h

/-- Matching readers at every private table gives the WHOLE native polynomial. -/
theorem slot_poly_readers_tabs (P : BlockParams) (a b : Cm → Block.ZClaim → shdP_K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (t : ℕ) (df : SlotDef)
    (hcs : ∀ p, Tab.priv p ∈ df.tabs → ∀ z, a p.cm z = b p.cm z) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P a sel plane pair t df =
      ConcreteSlots.slotPolynomial shdP_U shdP_hbij P b sel plane pair t df := by
  funext x
  unfold ConcreteSlots.slotPolynomial ConcreteSlots.privateWords
  dsimp only
  rw [LoopArithJ.stgPrivVals_congr P a b _ _ df.tabs hcs]

variable (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (ed : Dig) (row : ℕ) (V : IncV)
  (hp : V.pub = (shdVi tag Rp ed row).pub) (hg : V.geo = (shdVi tag Rp ed row).geo)
  (hb : V.blk = (shdVi tag Rp ed row).blk)
  (tok : shieldS0.Tok → ℕ) (ep : EpxSalt 6) (rnd : IncRand) (ch : List Fp2)
  (hcl : ch.length = 15) (hcc : ∀ a ∈ ch, a.Canon)
  (assign : Cm → Block.ZClaim → shdP_K)
  (hcs : ∀ cm z, cm ≠ .out → assign cm z = incCsL tag Rp ed tok ep rnd ch cm z)

include hp hg hb hcl hcc hcs in
/-- At the selected slot both readers have the SAME ghost polynomial, at
EVERY evaluation vector; the native zero OUT reader is never equated to TB. -/
theorem selected_input_poly_reader (hist : Hist) (dr : List Fp2) (hdr : dr.length = (V.bp (incCtx V.pub ch)).draws 1)
    (hdc : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)).define 1 hist dr = .ok df)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .output).length) (hPl : PlaneIsEmb Rp tok (plane .output))
    (pair : Fp2) (hpair : pair.Canon) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)) assign (jIncSel 1) plane pair 1 df =
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1))
      (incCsL tag Rp ed tok ep rnd ch) (jIncSel 1) plane pair 1 df := by
  rw [vBp_eq tag Rp ed row V hp hg hb ch,draws_withV] at hdr
  rw [vBp_eq tag Rp ed row V hp hg hb ch,vElog_eq tag Rp ed row V hp hg,define_withV] at hdf
  rw [vBp_eq tag Rp ed row V hp hg hb ch,vElog_eq tag Rp ed row V hp hg]
  rw [slotPolynomial_withV (B := (shdVi tag Rp ed row).bp (incCtx (shdVi tag Rp ed row).pub ch))
    (mv := V.maskVerify) (pv := V.pcsVerify) (assign := assign),
    slotPolynomial_withV (B := (shdVi tag Rp ed row).bp (incCtx (shdVi tag Rp ed row).pub ch))
      (mv := V.maskVerify) (pv := V.pcsVerify) (assign := incCsL tag Rp ed tok ep rnd ch)]
  let I := (shdVi tag Rp ed row).pub
  let cx := incCtx I ch
  have hti : I.tiLog = 12 := (shdP_incPub_logs Rp ed (embFoldL Rp.inp)).1
  have hdl : dr.length = 17 := by
    rw [hdr]
    show incDraws I 1 = 17
    simp [incDraws,hti]
  have hd : incDefQZC I (shdP_incGeo row) cx dr = .ok df := hdf
  obtain ⟨df',hd'⟩ := incDefQZC_regeo I (shdP_incGeo row) (shdP_incGeo 32) cx dr hdl hdc hti df hd
  have ha := inc_slot1_poly_eq tag Rp ed row tok ep rnd ch hcl hcc assign hcs plane hfit hPl pair hpair dr hdl hdc
    df df' hd hd'
  have hb' := inc_slot1_poly_eq tag Rp ed row tok ep rnd ch hcl hcc (incCsL tag Rp ed tok ep rnd ch)
    (fun _ _ _ => rfl) plane hfit hPl pair hpair dr hdl hdc df df' hd hd'
  exact ha.trans hb'.symm

include hp hcs in
/-- All unselected input slots have no OUT private table, derived from
actual canonical define success, so the WHOLE readers' polynomials agree. -/
theorem unselected_input_poly_reader (t : ℕ) (ht : t ≠ 1) (hist : Hist) (dr : List Fp2)
    (hdr : dr.length = (V.bp (incCtx V.pub ch)).draws t) (hdc : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN t)).define t hist dr = .ok df)
    (plane : Lane → List Fp) (pair : Fp2) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN t)) assign (jIncSel t) plane pair t df =
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN t))
      (incCsL tag Rp ed tok ep rnd ch) (jIncSel t) plane pair t df := by
  have hti : V.pub.tiLog = 12 := by rw [hp]; exact (shdP_incPub_logs Rp ed (embFoldL Rp.inp)).1
  have hvo : V.pub.vocLog = 17 := by rw [hp]; exact (shdP_incPub_logs Rp ed (embFoldL Rp.inp)).2.1
  have hno := SolB1DEpReads.canonical_inc_noOut V (incCtx V.pub ch) hti hvo t hist dr df hdr hdc hdf
  have hsel : jIncSel t = none := by unfold jIncSel; rw [ite_eq_right ht]
  rw [hsel] at hno
  apply slot_poly_readers_tabs
  intro p hpm z
  exact hcs p.cm z (private_not_out df.tabs hno p hpm)

end InputPolynomials

/-- A native block reader consumes only the compact pairs and unused cells;
compact pads, salts and tower coefficients do not enter this claim reader. -/
theorem block_compact_reader_congr {Ly : ShieldLayer} {Pb : ZK60.Block.BlockPublic (shieldShape Ly)}
    {xIn xOut : shieldS0.Pos → ℤ} (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand)
    (a b : NativeWiring.CompactBlockCoins) (hap : a.aPairs = b.aPairs) (hau : a.aUnused = b.aUnused)
    (hhp : a.hPairs = b.hPairs) (hhu : a.hUnused = b.hUnused) :
    BlkSlotsJ.blkRdJ w rnd a = BlkSlotsJ.blkRdJ w rnd b := by
  apply ZkSD2BlkL2.readBlock_congr
  · dsimp only [NativeWiring.blockOfWitness]
    rw [hap,hau]
  · dsimp only [NativeWiring.blockOfWitness]
    rw [hhp,hhu]

/-- Block witness construction is unchanged by the statement/proof transport. -/
theorem block_public_reader_congr (R T : ClassifyRunPublicP shieldS0) (hT : T = R)
    (hRT : ShieldU1Run T) (hWT : ∀ b ∈ T.blks, b.pub.Valid) (hIT : T.inp.Valid)
    (hRR : ShieldU1Run R) (hWR : ∀ b ∈ R.blks, b.pub.Valid) (hIR : R.inp.Valid)
    (tok : shieldS0.Tok → ℕ) (hxT : (classifyModelP T).admissible tok) (hxR : (classifyModelP R).admissible tok)
    (k : Fin blocks) (rnd : BlkU1Rand) (c : NativeWiring.CompactBlockCoins) :
    BlkSlotsJ.blkRdJ (shdU1_blkWitnessAt T hRT hWT hIT (fun b hb => (hWT b hb).act0) tok hxT k.val k.isLt) rnd c =
      BlkSlotsJ.blkRdJ (shdU1_blkWitnessAt R hRR hWR hIR (fun b hb => (hWR b hb).act0) tok hxR k.val k.isLt) rnd c := by
  cases hT
  rfl

/-- An unselected native polynomial is independent of the unused pair. -/
theorem slot_poly_none_pair (P : BlockParams) (rd : Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp)
    (a b : Fp2) (t : ℕ) (df : SlotDef) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij P rd none plane a t df =
      ConcreteSlots.slotPolynomial shdP_U shdP_hbij P rd none plane b t df := by
  funext x
  unfold ConcreteSlots.slotPolynomial ConcreteSlots.privateWords
  dsimp only
  simp only [ConcreteSlots.patchSelected]

/-- Equal private-table reads preserve the complete native word vector. -/
theorem private_words_readers_tabs (P : BlockParams) (a b : Cm → Block.ZClaim → shdP_K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (df : SlotDef) (rho es : List Fp2)
    (hcs : ∀ p, Tab.priv p ∈ df.tabs → ∀ z, a p.cm z = b p.cm z) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P a sel plane pair df rho es =
      ConcreteSlots.privateWords shdP_U shdP_hbij P b sel plane pair df rho es := by
  unfold ConcreteSlots.privateWords
  rw [LoopArithJ.stgPrivVals_congr P a b rho es df.tabs hcs]

/-- After the unique selected word is replaced by its canonical terminal,
only off-lane reader values contribute to the complete word vector. -/
theorem selected_words_readers (P : BlockParams) (a b : Cm → Block.ZClaim → shdP_K)
    (lane : Lane) (plane : Lane → List Fp) (pair : Fp2) (df : SlotDef) (rho es : List Fp2)
    (idx : ℕ) (p : Priv) (T : SelectedTerminal)
    (hs : OwnedSlot.selectedPrivate lane 0 df.tabs = some (idx,p))
    (hT : OwnedSlot.terminalFor (plane lane) p rho es = some T)
    (hf : df.tabs.filter (PlaneTermJ.lanePriv lane) = [.priv p]) (hTc : (T.value pair).Canon)
    (hcs : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, a q.cm z = b q.cm z) :
    ConcreteSlots.privateWords shdP_U shdP_hbij P a (some lane) plane pair df rho es =
      ConcreteSlots.privateWords shdP_U shdP_hbij P b (some lane) plane pair df rho es := by
  let mid : Cm → Block.ZClaim → shdP_K := fun cm z =>
    if Blk.ioLane cm = some lane then (T.value pair).toK shdP_U else a cm z
  have hpl : Blk.ioLane p.cm = some lane := by
    have hm : Tab.priv p ∈ df.tabs.filter (PlaneTermJ.lanePriv lane) := by
      rw [hf]
      exact List.mem_cons_self
    simpa [PlaneTermJ.lanePriv] using (List.mem_filter.mp hm).2
  have hv : ∀ z, ofK shdP_U shdP_hbij (mid p.cm z) = T.value pair := by
    intro z
    simp only [mid,ite_eq_left hpl]
    exact Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) hTc
      (toK_ofK shdP_U shdP_hbij _)
  have ha : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, a q.cm z = mid q.cm z := by
    intro q _ hq z
    simp only [mid,ite_eq_right hq]
  have hb : ∀ q, Tab.priv q ∈ df.tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, b q.cm z = mid q.cm z := by
    intro q hq hn z
    simp only [mid,ite_eq_right hn]
    exact (hcs q hq hn z).symm
  unfold ConcreteSlots.privateWords
  exact (PlaneTermJ.patchSelected_eq P lane plane pair df.tabs rho es a mid idx p T hs hT hf ha (hv _)).trans
    (PlaneTermJ.patchSelected_eq P lane plane pair df.tabs rho es b mid idx p T hs hT hf hb (hv _)).symm

/-- The selected input word vector is independent of its boundary reader.
Canonical terminal replacement discharges the differing boundary value. -/
theorem selected_input_words_reader (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (ed : Dig) (row : ℕ) (V : IncV)
    (hp : V.pub = (shdVi tag Rp ed row).pub) (hg : V.geo = (shdVi tag Rp ed row).geo)
    (hb : V.blk = (shdVi tag Rp ed row).blk) (ch : List Fp2)
    (hcl : ch.length = 15) (hcc : ∀ a ∈ ch, a.Canon)
    (a b : Cm → Block.ZClaim → shdP_K) (hcs : ∀ cm, cm ≠ .out → ∀ z, a cm z = b cm z)
    (hist : Hist) (dr : List Fp2) (hdr : dr.length = (V.bp (incCtx V.pub ch)).draws 1)
    (hdc : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hd : (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)).define 1 hist dr = .ok df)
    (plane : Lane → List Fp) (hfit : 524288 ≤ (plane .output).length) (pair : Fp2) (hpair : pair.Canon)
    (rhoFull : List Fp2) (hlen : rhoFull.length = slotN (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)) 1)
    (hcan : ∀ a ∈ rhoFull, a.Canon) :
    let P := atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN 1)
    ConcreteSlots.privateWords shdP_U shdP_hbij P a (jIncSel 1) plane pair df
      (rhoFull.take (slotShape P 1).1) (rhoFull.drop (slotShape P 1).1) =
    ConcreteSlots.privateWords shdP_U shdP_hbij P b (jIncSel 1) plane pair df
      (rhoFull.take (slotShape P 1).1) (rhoFull.drop (slotShape P 1).1) := by
  intro P
  obtain ⟨l,p,htabs,hpcm,hsl,hlog,hext0,hplen,hpcan,hlcm⟩ :=
    ZkSD2TIn.v_slot1_tabs tag Rp ed row V hp hg hb ch hcl hcc hist dr hdr hdc df hd
  have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some .output := by
    intro q hq h
    rcases hlcm q hq with hc | hc <;> rw [hc] at h <;> cases h
  have hs := ZkSD2TGn.sel_last .output l p (by rw [hpcm]; rfl) hl
  rw [← htabs] at hs
  have hext : p.extRound < (rhoFull.drop (slotShape P 1).1).length := by
    rw [hext0,List.length_drop,hlen]
    unfold slotN
    rw [ZkSD2TIn.v_slot1_shape tag Rp ed row V hp hg hb ch]
    decide
  obtain ⟨T,hT,hTc⟩ := ZkSD2TGn.terminal_exists (plane .output) p
    (rhoFull.take (slotShape P 1).1) (rhoFull.drop (slotShape P 1).1) pair hsl
    ((hplen _).trans hlog.symm) (by rw [hlog]; exact hfit)
    (hpcan _ fun a ha => hcan a (List.mem_of_mem_take ha))
    (fun a ha => hcan a (List.mem_of_mem_drop ha)) hext hpair
  exact selected_words_readers P a b .output plane pair df _ _ _ p T hs.1 hT hs.2 hTc
    (fun q _ hn => hcs q.cm (by intro hc; rw [hc] at hn; exact hn rfl))

section ActualReaders
variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
  {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
  (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
  (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
  (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- The actual deployed IN reader is incAsgL1 on EVERY off-OUT claim,
with endpoint transport, token and full installed draws proved internally. -/
theorem actual_input_reader (u : ℕ → Dig) (hist : Hist) (cm : Cm) (hne : cm ≠ .out) (z : Block.ZClaim) :
    nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist cm z =
      incAsgL1 cfg dBase (cs.1.2 ⟨0,by decide⟩) vd y (jL1CoinsEquiv hJ hB cs.1.1) u cm z := by
  rw [reader_sample_nf]
  have hr := sampled_input_reader (dInstStatic cfg vd) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.1 (cfg.hStmt₀.symm ▸ y.2)
    (jInstallFullSaltedDrawsS dBase cs) (incChU u) hist cm hne z
  rw [installed_reader_input_draws,installed_reader_token_draws] at hr
  have he := SolB1DEndReaders.l1_endpoint_coins hJ hB cs.1.1
  have hc : (jL1CoinsEquiv hJ hB cs.1.1).1 = cs.1.1.1 := he
  unfold incAsgL1 incRndL1
  rw [hc]
  exact hr

/-- The actual deployed OUT reader at its original public history is the
EXISTING outAsgL1 as a WHOLE reader, with no queried-claim restriction. -/
theorem actual_output_reader (u : ℕ → Dig) (t : ℕ) :
    nativeOutputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs)
      (outHistU cfg vd u t) =
    outAsgL1 hOut dBase cs.1.2 vd y (jL1CoinsEquiv hJ hB cs.1.1) u := by
  rw [reader_sample_nf]
  have hr := sampled_output_reader (dInstStatic cfg vd) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.1 (cfg.hStmt₀.symm ▸ y.2)
    (jInstallFullSaltedDrawsS dBase cs) (outHistU cfg vd u t)
  rw [installed_reader_output_draws] at hr
  have hp := output_public_reader_congr R (dInstStatic cfg vd).statement cfg.hStmt₀
    (cfg.hStmt₀.symm ▸ hOut) hOut y.1 ⟨vd,cfg.hStmt₀.symm ▸ y.2⟩ ⟨vd,y.2⟩
    (jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27,by decide⟩))
    (outHistU cfg vd u t).gamma (outHistU cfg vd u t).alpha
  have he := SolB1DEndReaders.l1_endpoint_coins hJ hB cs.1.1
  have hc : (jL1CoinsEquiv hJ hB cs.1.1).1 = cs.1.1.1 := he
  have ho : outRndL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) =
      jOutcCoinsToRand cs.1.1.1.2.2 (cs.1.2 ⟨27,by decide⟩) := by
    change jOutcCoinsToRand (jL1CoinsEquiv hJ hB cs.1.1).1.2.2 (cs.1.2 ⟨27,by decide⟩) = _
    rw [hc]
  unfold outAsgL1
  rw [ho]
  exact hr.trans hp

open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incBp incEl incB0 incDfU incPolyL1 incPlaneL1 incPairL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outBp outDfU outPolyL1 outPlaneL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)

/-- At the ACTUAL deployed native input source and accepted definitions,
the WHOLE uncast polynomial is D2's existing incPolyL1. All reader,
geometry, define, canonicality and selected-plane facts are discharged. -/
theorem actual_input_poly_reader {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hPins : JConfigPinsS R cfg) (t : Fin (shdSegNS ⟨0,by decide⟩)) (hist : Hist) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (incBp cfg vd u) (incEl cfg vd t.val))
      (nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist)
      (jIncSel t.val) (incPlaneL1 hR hW hIn vd y w) (incPairL1 w) t.val (incDfU cfg vd u t.val) =
    incPolyL1 hR hW hIn cfg dBase (cs.1.2 ⟨0,by decide⟩) vd y w u t.val := by
  intro u w
  let Pi := dInstStatic cfg vd
  let assign := nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist
  have hcs : ∀ cm z, cm ≠ .out → assign cm z =
      incCsL Pi.stageTag Pi.statement Pi.embeddingDigest y.1 (jTeCoinsToEpx w.1.1)
        (incRndL1 dBase (cs.1.2 ⟨0,by decide⟩) w) (incChU u) cm z := by
    intro cm z hne
    exact actual_input_reader hR hW hIn hOut cfg dBase hJ hB vd y cs u hist cm hne z
  obtain ⟨hp,hg,hb⟩ := ZkSD2IncF.inc_premises cfg hPins vd
  obtain ⟨_,hdefs⟩ := ZkSD2IncF.inc_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y
  have hd := loopDf_spec (hdefs t.val t.isLt)
  rw [Nat.zero_add] at hd
  have hrlen := ZkSD2IncF.slotDr_len (incBp cfg vd u) u (incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val) t.val
  have hrcan := ZkSD2IncF.slotDr_canon (incBp cfg vd u) u (incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val) t.val
  change ConcreteSlots.slotPolynomial shdP_U shdP_hbij _ assign _ _ _ _ _ = _
  unfold incPolyL1
  by_cases ht : t.val = 1
  · have he : t = ⟨1,by decide⟩ := Fin.ext ht
    subst he
    have hpl : IncSlot1J.PlaneIsEmb Pi.statement y.1 (incPlaneL1 hR hW hIn vd y w .output) := by
      rw [ZkSD2IncF.dInst_stmt]
      exact (ZkSD2IncF.incPlaneL1_emb hR hW hIn vd y w).1
    exact selected_input_poly_reader (tag := Pi.stageTag) (Rp := Pi.statement) (ed := Pi.embeddingDigest)
      (row := Pi.inRow) (V := (incCfg cfg vd).input) (hp := hp) (hg := hg) (hb := hb)
      (tok := y.1) (ep := jTeCoinsToEpx w.1.1) (rnd := incRndL1 dBase (cs.1.2 ⟨0,by decide⟩) w)
      (ch := incChU u) (hcl := ZkSD2IncF.incChU_len u) (hcc := ZkSD2IncF.incChU_canon u) (assign := assign) (hcs := hcs)
      (hdr := hrlen) (hdc := hrcan) (hdf := hd) (hfit := (ZkSD2IncF.incPlaneL1_emb hR hW hIn vd y w).2)
      (hPl := hpl) (hpair := ZkSD2IncF.incPairL1_canon w)
  · exact unselected_input_poly_reader (tag := Pi.stageTag) (Rp := Pi.statement) (ed := Pi.embeddingDigest)
      (row := Pi.inRow) (V := (incCfg cfg vd).input) (hp := hp)
      (tok := y.1) (ep := jTeCoinsToEpx w.1.1) (rnd := incRndL1 dBase (cs.1.2 ⟨0,by decide⟩) w)
      (ch := incChU u) (assign := assign) (hcs := hcs) (ht := ht) (hdr := hrlen) (hdc := hrcan) (hdf := hd)
      (plane := incPlaneL1 hR hW hIn vd y w) (pair := incPairL1 w)

/-- OUT's ACTUAL native reader gives D2's WHOLE uncast polynomial, at
its original history, source plane, selected pair and answer-derived df. -/
theorem actual_output_poly_reader (u : ℕ → Dig) (t : ℕ) :
    let w := jL1CoinsEquiv hJ hB cs.1.1
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (outBp cfg vd) (outBp cfg vd).endpointLogN)
      (nativeOutputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (outHistU cfg vd u t))
      (jOutcSel t) (outPlaneL1 hR hW hIn vd y w) (pairAt w .outC (jOutcSel t)) t (outDfU cfg vd u t) =
    outPolyL1 hR hW hIn hOut cfg dBase cs.1.2 vd y w u t := by
  intro w
  rw [actual_output_reader]
  rfl

/-- The accepted deployed IN polynomial at the ORIGINAL raw pairAt is
D2's same whole incPolyL1; unselected zero pairs are erased explicitly. -/
theorem actual_input_poly_pairAt {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hPins : JConfigPinsS R cfg) (t : Fin (shdSegNS ⟨0,by decide⟩)) (hist : Hist) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (incBp cfg vd u) (incEl cfg vd t.val))
      (nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist)
      (jIncSel t.val) (incPlaneL1 hR hW hIn vd y w) (pairAt w .inC (jIncSel t.val)) t.val (incDfU cfg vd u t.val) =
    incPolyL1 hR hW hIn cfg dBase (cs.1.2 ⟨0,by decide⟩) vd y w u t.val := by
  intro u w
  have hp := actual_input_poly_reader hR hW hIn hOut cfg dBase hJ hB vd y cs hL hdom hsh hx0 v ha hPins t hist
  by_cases ht : t.val = 1
  · have hs : jIncSel t.val = some .output := by rw [ht]; rfl
    rw [hs,← ZkSD2Pln.incPairL1_eq]
    rw [hs] at hp
    exact hp
  · have hs : jIncSel t.val = none := by unfold jIncSel; rw [ite_eq_right ht]
    have he := slot_poly_none_pair (atLog (incBp cfg vd u) (incEl cfg vd t.val))
      (nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist)
      (incPlaneL1 hR hW hIn vd y w) (pairAt w .inC (jIncSel t.val)) (incPairL1 w) t.val (incDfU cfg vd u t.val)
    rw [hs] at hp ⊢
    exact he.trans hp

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (drL1 blkW blkHistU blkPolyL1 blkDfU blkPlaneL1 blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBCen (fillA fillH)

/-- Transported block coins keep the complete source pairs and unused cells. -/
theorem reader_block_coin_fields (k : Fin blocks) :
    ((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).1 = (cs.1.1.2.2 k).1 ∧
    ((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).2.1 = (cs.1.1.2.2 k).2.1 := ⟨rfl,rfl⟩

/-- The two installed compact records agree on ALL four fields that the
native claim reader actually consumes. Other compact fields are not compared. -/
theorem reader_block_compact_fields (k : Fin blocks) :
    let a := (jInstallFullSaltedDrawsS dBase cs).compact k
    let b := (drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).compact k
    a.aPairs = b.aPairs ∧ a.aUnused = b.aUnused ∧ a.hPairs = b.hPairs ∧ a.hUnused = b.hUnused := by
  intro a b
  have hf := (reader_block_coin_fields hJ hB cs k).1
  have hp := (reader_block_coin_fields hJ hB cs k).2
  have ha : b.aPairs = fun o => pairToFp2 (((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).2.1 (Fin.castAdd 44 o)) := rfl
  have hh : b.hPairs = fun o => pairToFp2 (((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).2.1 (Fin.natAdd 111 o)) := rfl
  have hau : b.aUnused = Fp.ofGF ∘ fun i => ((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).1.1 (Fin.cast fillA.symm i) := rfl
  have hhu : b.hUnused = Fp.ofGF ∘ fun i => ((jL1CoinsEquiv hJ hB cs.1.1).2.2 k).1.2 (Fin.cast fillH.symm i) := rfl
  rw [hp] at ha hh
  rw [hf] at hau hhu
  exact ⟨(ZkSDWords.instS_aPairs dBase cs k).trans ha.symm,(ZkSDWords.instS_aUnused dBase cs k).trans hau.symm,
    (ZkSDWords.instS_hPairs dBase cs k).trans hh.symm,(ZkSDWords.instS_hUnused dBase cs k).trans hhu.symm⟩

/-- Every actual deployed block source reader is EXACTLY D2's existing
blkRdJ at the transported coin and original Level-2 coins, as a WHOLE reader. -/
theorem actual_block_reader (k : Fin blocks) :
    readBlock shdP_U ((dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs).middle k) =
    BlkSlotsJ.blkRdJ (blkW hR hW hIn vd y k)
      ((drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).block k)
      ((drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).compact k) := by
  rw [reader_sample_nf]
  have hr := sampled_block_reader (dInstStatic cfg vd) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.1 (cfg.hStmt₀.symm ▸ y.2) (jInstallFullSaltedDrawsS dBase cs) k
  have hpub := block_public_reader_congr R (dInstStatic cfg vd).statement cfg.hStmt₀
    (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW) (cfg.hStmt₀.symm ▸ hIn) hR hW hIn y.1
    ⟨vd,cfg.hStmt₀.symm ▸ y.2⟩ ⟨vd,y.2⟩ k ((jInstallFullSaltedDrawsS dBase cs).block k)
    ((jInstallFullSaltedDrawsS dBase cs).compact k)
  have haM := (ZkSDBRaw.instS_block_aMask dBase cs k).trans (ZkSD2BlkL2.drL1_block_aMask dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) k).symm
  have haP := (ZkSDBRaw.instS_block_aProx dBase cs k).trans (ZkSD2BlkL2.drL1_block_aProx dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) k).symm
  have hhU := (ZkSDBRaw.instS_block_hURaw dBase cs k).trans (ZkSD2BlkL2.drL1_block_hURaw dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) k).symm
  have hhM := (ZkSDBRaw.instS_block_hMask dBase cs k).trans (ZkSD2BlkL2.drL1_block_hMask dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) k).symm
  have hhP := (ZkSDBRaw.instS_block_hProx dBase cs k).trans (ZkSD2BlkL2.drL1_block_hProx dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1) k).symm
  have hd := ZkSD2BlkL2.blkRdJ_congr (blkW hR hW hIn vd y k) ((jInstallFullSaltedDrawsS dBase cs).block k)
    ((drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).block k) ((jInstallFullSaltedDrawsS dBase cs).compact k)
    haM haP hhU hhM hhP
  obtain ⟨hap,hau,hhp,hhu⟩ := reader_block_compact_fields dBase hJ hB cs k
  have hc := block_compact_reader_congr (blkW hR hW hIn vd y k)
    ((drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).block k) ((jInstallFullSaltedDrawsS dBase cs).compact k)
    ((drL1 dBase cs.1.2 (jL1CoinsEquiv hJ hB cs.1.1)).compact k) hap hau hhp hhu
  exact hr.trans (hpub.trans (hd.trans hc))

/-- Actual deployed block polynomials coincide with EXISTING D2 blkPolyL1
at EVERY evaluation vector, with the public native history unchanged. -/
theorem actual_block_poly_reader (u : ℕ → Dig) (k : Fin blocks) (t : ℕ) :
    let w := jL1CoinsEquiv hJ hB cs.1.1
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij
      (atLog ((incCfg cfg vd).middle k) ((incCfg cfg vd).middle k).endpointLogN)
      (readBlock shdP_U ((dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs).middle k)
        (blkHistU cfg vd u k t))
      (Blk.selected k.val t) (blkPlaneL1 hR hW hIn vd y w k) (pairAt w (.block k.val) (Blk.selected k.val t)) t
      (blkDfU cfg vd u k t) = blkPolyL1 hR hW hIn cfg dBase cs.1.2 vd y w u k t := by
  intro w
  rw [actual_block_reader]
  rfl

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segRhos segRhos_length)

/-- At the actual deployed input sample, all original terminal WORDS
agree with the existing input assignment, including the selected boundary.
The terminal and all off-lane reads are derived from the same acceptance. -/
theorem actual_input_words_reader {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (v : Fin Schedule.jZKShape.pts → Dig)
    (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (hPins : JConfigPinsS R cfg) (t : Fin (shdSegNS ⟨0,by decide⟩)) (hist : Hist) :
    let u := extend v
    let w := jL1CoinsEquiv hJ hB cs.1.1
    ConcreteSlots.privateWords shdP_U shdP_hbij (atLog (incBp cfg vd u) (incEl cfg vd t.val))
      (nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist)
      (jIncSel t.val) (incPlaneL1 hR hW hIn vd y w) (pairAt w .inC (jIncSel t.val)) (incDfU cfg vd u t.val)
      ((segRhos u ⟨0,by decide⟩ t).take (slotShape (atLog (incBp cfg vd u) (incEl cfg vd t.val)) t.val).1)
      ((segRhos u ⟨0,by decide⟩ t).drop (slotShape (atLog (incBp cfg vd u) (incEl cfg vd t.val)) t.val).1) =
    ConcreteSlots.privateWords shdP_U shdP_hbij (atLog (incBp cfg vd u) (incEl cfg vd t.val))
      (incAsgL1 cfg dBase (cs.1.2 ⟨0,by decide⟩) vd y w u) (jIncSel t.val) (incPlaneL1 hR hW hIn vd y w)
      (pairAt w .inC (jIncSel t.val)) (incDfU cfg vd u t.val)
      ((segRhos u ⟨0,by decide⟩ t).take (slotShape (atLog (incBp cfg vd u) (incEl cfg vd t.val)) t.val).1)
      ((segRhos u ⟨0,by decide⟩ t).drop (slotShape (atLog (incBp cfg vd u) (incEl cfg vd t.val)) t.val).1) := by
  intro u w
  have hcs : ∀ cm, cm ≠ .out → ∀ z,
      nativeInputReader (incCfg cfg vd) (dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs) (incChU u) hist cm z =
        incAsgL1 cfg dBase (cs.1.2 ⟨0,by decide⟩) vd y w u cm z := by
    intro cm hn z
    exact actual_input_reader hR hW hIn hOut cfg dBase hJ hB vd y cs u hist cm hn z
  obtain ⟨hp,hg,hb⟩ := ZkSD2IncF.inc_premises cfg hPins vd
  obtain ⟨_,hdefs⟩ := ZkSD2IncF.inc_premises_of_jAccepts L hL hR hW hIn hOut cfg hdom hsh dBase hx0
    rJ tJ rB tB v ha vd y
  have hd := loopDf_spec (hdefs t.val t.isLt)
  rw [Nat.zero_add] at hd
  by_cases ht : t.val = 1
  · have he : t = ⟨1,by decide⟩ := Fin.ext ht
    subst he
    exact selected_input_words_reader (dInstStatic cfg vd).stageTag (dInstStatic cfg vd).statement
      (dInstStatic cfg vd).embeddingDigest (dInstStatic cfg vd).inRow (incCfg cfg vd).input hp hg hb (incChU u)
      (ZkSD2IncF.incChU_len _) (ZkSD2IncF.incChU_canon _) _ _ hcs _ _
      (ZkSD2IncF.slotDr_len _ _ _ _) (ZkSD2IncF.slotDr_canon _ _ _ _) _ hd
      (incPlaneL1 hR hW hIn vd y w) (ZkSD2IncF.incPlaneL1_emb hR hW hIn vd y w).2 _
      (ZkSD2BlkS.pairAt_canon w _ _) _
      ((segRhos_length _ _ _).trans (ZkSD2IncF.incN_eq cfg hPins vd u ⟨1,by decide⟩).symm)
      (ZkSD2TIn.segRhos_canon _ _ _)
  · have hti : (incCfg cfg vd).input.pub.tiLog = 12 := by
      rw [hp]
      exact (shdP_incPub_logs (dInstStatic cfg vd).statement (dInstStatic cfg vd).embeddingDigest _).1
    have hvo : (incCfg cfg vd).input.pub.vocLog = 17 := by
      rw [hp]
      exact (shdP_incPub_logs (dInstStatic cfg vd).statement (dInstStatic cfg vd).embeddingDigest _).2.1
    have hno := SolB1DEpReads.canonical_inc_noOut (incCfg cfg vd).input _ hti hvo t.val _ _ (incDfU cfg vd u t.val)
      (ZkSD2IncF.slotDr_len _ _ _ _) (ZkSD2IncF.slotDr_canon _ _ _ _) hd
    have hsel : jIncSel t.val = none := by unfold jIncSel; rw [ite_eq_right ht]
    rw [hsel] at hno
    apply private_words_readers_tabs
    intro p hp z
    exact hcs p.cm (private_not_out (incDfU cfg vd u t.val).tabs hno p hp) z

end ActualReaders

/-- Native input geometry for a reader-to-polynomial component control. -/
def readerFixtureP : BlockParams := ZkSD2Code.specBP ⟨0,by decide⟩

/-- One private H table and the original terminal-word lookup circuit. -/
def readerFixtureDf : SlotDef :=
  ⟨[.priv ⟨.h,[(0,Fp2.one)],0,[],0,0⟩], fun vals => vals.getD 0 Fp2.zero, []⟩

/-- The CURRENT native slot polynomial at a constant claim reader. -/
noncomputable def readerFixturePoly (a : shdP_K) : (Fin (slotN readerFixtureP 0) → shdP_K) → shdP_K :=
  ConcreteSlots.slotPolynomial shdP_U shdP_hbij readerFixtureP (fun _ _ => a) none (fun _ => []) Fp2.zero 0 readerFixtureDf

/-- The entire native polynomial retains the nonzero field value through
its actual canonical terminal words and native private-table circuit. -/
theorem reader_fixture_value (a : shdP_K) (x : Fin (slotN readerFixtureP 0) → shdP_K) :
    readerFixturePoly a x = a := by
  unfold readerFixturePoly ConcreteSlots.slotPolynomial ConcreteSlots.privateWords
  dsimp only
  simp only [readerFixtureDf,ConcreteSlots.patchSelected,stgPrivVals,Block.tabVals,Block.tabVal]
  exact toK_ofK shdP_U shdP_hbij a

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := shdP_K
  premises a := a = 1
  honestAccepts a := ∀ x, readerFixturePoly a x = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : shdP_K),rfl,?_⟩
  exact reader_fixture_value 1

/-- A zero claim reader changes the WHOLE actual native polynomial. -/
theorem nonVacuity_discriminates (x : Fin (slotN readerFixtureP 0) → shdP_K) :
    readerFixturePoly 0 x ≠ 1 := by
  rw [reader_fixture_value]
  exact zero_ne_one

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DNativeReaders
