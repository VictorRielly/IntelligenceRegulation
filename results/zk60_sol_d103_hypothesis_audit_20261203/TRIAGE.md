# D103 head triage

All **101** distinct `NO_NAMED_PRODUCER` heads are classified below, covering **10,288** typed binder rows in the merged-report snapshot. Report SHA-256 is `eae3f02c158eb2d295555a220f70930e2945ea9c8145be34c0afd00dc9eb7722` (integrated `cargo zk lean` run `lean-1796350617-47488`, checker at `88dc71306`).

| Disposition | Heads | Binder rows |
| --- | ---: | ---: |
| Generic | 23 | 751 |
| Generic — external | 17 | 8,608 |
| Generic — legacy | 1 | 14 |
| Generic — root obligation | 1 | 99 |
| Inline | 58 | 797 |
| Suspicious — finite impossibility | 1 | 19 |

`Inline` means at least one actual construction, not that every index used at every call site is inhabited. `Generic` denotes externally supplied data, a validity interface, or a premise intentionally abstracted over by its caller. The **Root uses** column reports head occurrences on theorem signatures reached from the four registered proof roots. It is **not** a list of proven or unproven top-level premises. Names of the form `root=declaration` identify a constructor site on that root’s declaration slice.

## Findings

- **FSEnc has a real conditional impossibility.** [FSEncAudit.lean](FSEncAudit.lean) proves it for finite query types with nonempty statement, message and challenge types. The empty-challenge witness is a control. The 19 occurrences and the four-root reachability result are unchanged. This does not imply that all `FSEnc` instances, or all Fiat–Shamir encoding models, are empty.
- **KeySep has concrete witnesses for the R13 and W16R2 Shieldstral T128 shape profiles.** The run transcript uses the shape's transcript tag. The native verifier's Merkle/opening path gets its tag from that same shape. The four derivation outputs have pairwise-distinct first bytes for each profile (R13 `01 b9 a7 6d`, W16R2 `cc ae de 12`, in transcript/column/leaf/node order). Independent one-chunk BLAKE3 readback matches the eight development-key pins in the Rust unit test before deriving these two sets. This does not prove separation for arbitrary profiles or make a universal Lean premise disappear. [KeySep](../../formal/ZK60Formal/HonestShieldZKVis.lean#L495), [run transcript](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs#L1862), [shape tags](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/shape.rs#L2412), [key derivation and pins](../../ops/zkp-mvp/gpu-metal/zkp-core/src/hashtag.rs#L90), [exact bytes](PROFILE_TAGS.tsv)
- **Legacy RdBlkR13 is inhabited at productive indices, with a reindexed schedule.** The Lean witness takes concrete `ShieldBlkRunData` and returns the exact old record at the same transcript, public block, and boundary planes. It freezes the observed header and reindexes the schedule lists. It does not prove the new schedule’s `RtKData.Valid` or discharge the old universal `hlink`. The legacy head is outside the four registered root slices. For transcripts shorter than four items, its explicit length field rules out an inhabitant. [Checked witness](LegacyR13.lean), [guard and axioms](LEGACY_CHECK.txt), [legacy bundle](../../formal/ZK60Formal/RunDoomBlk.lean#L359).
- The separate finite `ChainEnc (PItem …)` result is **not one of these 101** because that head has nominal producers. A recorded constructor and an impossible specialization can coexist. [FiniteChainAudit.lean](FiniteChainAudit.lean)

## Evidence boundary

The integrated report supplies exact head names, counts, and production reachability/constructor sites. An independent positive-only pass over **821** compiled module objects (guard `0d881670fb41`, exit 0, 24.46 s, peak RSS 2.12 GiB) reads elaborated terms and checks applied constructors against their kernel arities. Generated recursors and constructor lemmas were excluded as evidence. Representative declarations are recorded below. No absence in the object scan is used to infer emptiness. Source review identifies the inline `SlotsTrace` record in [`slotsProveFixedProg_extract`](../../formal/ZK60Formal/HonestShieldZKTraceExtract.lean#L1100). Additional finite fixtures, when cited, establish only the stated inhabitants and not proof acceptance, privacy, or the validity of the installed configuration.

| Fully qualified head | Binder rows | Disposition | Root uses | Positive site or obligation |
| --- | ---: | --- | --- | --- |
| `AddCommGroup` | 5 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `AddCommMonoid` | 39 | Generic — external | J, R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `AddGroup` | 29 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `AddMonoidAlgebra` | 5 | Generic — external | — | Core/Mathlib data family with external constructors |
| `Algebra` | 3,189 | Generic — external | J, R13, W16R2, classifier | Core/Mathlib typeclass supplied by caller |
| `CommMonoid` | 6 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `CommRing` | 143 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `CommSemiring` | 1 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `Field` | 4,990 | Generic — external | J, R13, W16R2, classifier | Core/Mathlib typeclass supplied by caller |
| `LT` | 2 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `LinearOrder` | 15 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `Monoid` | 8 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `Ring` | 45 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `Semiring` | 1 | Generic — external | — | Core/Mathlib typeclass supplied by caller |
| `Sigma` | 116 | Generic — external | R13, W16R2 | Core/Mathlib data family with external constructors |
| `UniqueFactorizationMonoid` | 1 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
| `ZK60.Assembly.ColCommit` | 6 | Generic | — | Caller-supplied column commitment model; `Assembly.ColCommit.Opens` defines its opening predicate |
| `ZK60.B6b.LaterPub` | 22 | Generic | — | Public challenge/value data parameter of `B6b.laterView` and the tower view |
| `ZK60.B6b.TowerAt` | 11 | Generic | — | Caller tower and axis equivalences; `TowerAt.Ok` is a separate predicate |
| `ZK60.B6b.TowerExec.BaseP` | 7 | Inline | — | `J=ZK60.B6b.TowerExec.rdBase` |
| `ZK60.B6b.TowerExec.Batch` | 8 | Inline | — | `J=ZK60.B6b.TowerExec.replay` |
| `ZK60.B6b.TowerExec.BlockSrc` | 1 | Inline | — | `ZK60Formal.J5CorpusCheck`, `ZK60.B6b.TowerExec.CorpusCheck.firstOfBlock` |
| `ZK60.B6b.TowerExec.Col` | 32 | Inline | — | `J=ZK60.B6b.TowerExec.rdBody` |
| `ZK60.B6b.TowerExec.FirstGeo` | 2 | Inline | — | `ZK60Formal.J5CorpusCheck`, `ZK60.B6b.TowerExec.CorpusCheck.firstOfBlock` |
| `ZK60.B6b.TowerExec.FirstRungP` | 1 | Inline | — | `ZK60Formal.J5CorpusCheck`, `ZK60.B6b.TowerExec.CorpusCheck.PData.rung` |
| `ZK60.B6b.TowerExec.FoldP` | 10 | Inline | — | `J=ZK60.B6b.TowerExec.rdFold` |
| `ZK60.B6b.TowerExec.JointCfg` | 4 | Inline | — | `ZK60Formal.J5CorpusCheck`, `ZK60.B6b.TowerExec.CorpusCheck.leanCase` |
| `ZK60.B6b.TowerExec.JointGeo` | 6 | Inline | — | `ZK60Formal.J5CorpusCheck`, `ZK60.B6b.TowerExec.CorpusCheck.leanCase` |
| `ZK60.B6b.TowerExec.LaterP` | 12 | Inline | — | `J=ZK60.B6b.TowerExec.rdLater` |
| `ZK60.B6b.TowerExec.LaterTail` | 2 | Inline | — | `J=ZK60.B6b.TowerExec.rdTail` |
| `ZK60.B6b.TowerExec.Trans` | 2 | Inline | — | `J=ZK60.B6b.TowerExec.laterChain` |
| `ZK60.D76.LStmt` | 1 | Inline | — | `ZK60Formal.StatementsD76Leaky`, `ZK60.D76.leaky` |
| `ZK60.Exec.Block.Join.W16.LayW16` | 43 | Generic | — | No-padding axis hypothesis for the generic W16 join, with exact coordinate dimensions |
| `ZK60.Exec.Block.Join.W16.RungS` | 61 | Generic | — | Numeric W16R2 shape interface, input to the generic W16 join |
| `ZK60.Exec.Block.Segment` | 23 | Inline | R13, W16R2 | `R13=ZK60.HonestShield.shdP_blkSegP`; `W16R2=ZK60.HonestShieldU1.shdU1_blkSegP` |
| `ZK60.Exec.Block.SlotDef` | 156 | Inline | J, R13, W16R2 | `J=ZK60.Exec.Block.defineS`; `R13=ZK60.Exec.StageV.finishT`; `W16R2=ZK60.Exec.StageV.finishT` |
| `ZK60.Exec.HIn` | 11 | Inline | R13, W16R2 | `J=ZK60.Exec.Tr.absorb`; `R13=ZK60.Exec.Tr.squeeze`; `W16R2=ZK60.Exec.Tr.squeeze`; `classifier=ZK60.Exec.Tr.absorb` |
| `ZK60.Exec.L10.CRec` | 5 | Inline | — | `ZK60Formal.ExecOpeningCheck`, `ZK60.Exec.L10.parseC` |
| `ZK60.Exec.L10.MRec` | 5 | Inline | — | `ZK60Formal.ExecOpeningCheck`, `ZK60.Exec.L10.parseM` |
| `ZK60.Exec.L10.PRec` | 5 | Inline | — | `ZK60Formal.ExecOpeningCheck`, `ZK60.Exec.L10.parseP` |
| `ZK60.Exec.L17Open.CRec` | 5 | Inline | — | `ZK60Formal.CheckR13Open`, `ZK60.Exec.L17Open.parseC` |
| `ZK60.Exec.L17Open.MRec` | 5 | Inline | — | `ZK60Formal.CheckR13Open`, `ZK60.Exec.L17Open.parseM` |
| `ZK60.Exec.L17Open.PRec` | 5 | Inline | — | `ZK60Formal.CheckR13Open`, `ZK60.Exec.L17Open.parseP` |
| `ZK60.Exec.Link.IsRungR13` | 23 | Generic | — | R13 rung-profile shape hypothesis, not an acceptance assertion |
| `ZK60.Exec.Link.IsRungW16` | 29 | Generic | — | W16R2 rung-profile shape hypothesis, not an acceptance assertion |
| `ZK60.Exec.Link.IsShieldR13` | 27 | Inline | R13 | `R13=ZK60.ProtocolClassify.shdP_blkParams_shieldBlkAtD` |
| `ZK60.Exec.Link.RunAcc` | 12 | Inline | — | `ZK60Formal.LinkW16GlueW16`, `ZK60.Exec.Link.run_acc` |
| `ZK60.Exec.Slot.SlotDefW` | 3 | Inline | — | `ZK60Formal.CheckR13Slots`, `ZK60.Exec.L17Slots.St.endSlot` |
| `ZK60.Exec.Slot.SlotOutW` | 3 | Inline | — | `ZK60Formal.SlotW16Ir`, `ZK60.Exec.Slot.slotVerifyW` |
| `ZK60.Exec.Slot.SlotProofW` | 3 | Inline | — | `ZK60Formal.CheckR13Slots`, `ZK60.Exec.L17Slots.St.endSlot` |
| `ZK60.Exec.StageV.IncRun` | 10 | Inline | R13, W16R2 | `R13=ZK60.Exec.StageV.incProve`; `W16R2=ZK60.Exec.StageV.incProve` |
| `ZK60.Exec.StageV.OutcRun` | 9 | Inline | R13, W16R2 | `R13=ZK60.Exec.StageV.outcProve`; `W16R2=ZK60.Exec.StageV.outcProve` |
| `ZK60.Exec.StageV.SBS` | 18 | Inline | R13, W16R2 | `J=ZK60.Exec.StageV.hT`; `R13=ZK60.Exec.StageV.hT`; `W16R2=ZK60.Exec.StageV.hT` |
| `ZK60.Exec.StageV.StageSeg` | 47 | Inline | J, R13, W16R2 | `R13=ZK60.Exec.StageV.outcProve`; `W16R2=ZK60.Exec.StageV.outcProve` |
| `ZK60.Hiding.Weights` | 24 | Inline | R13, W16R2 | `R13=ZK60.HonestShield.stdPcsData_of_audit`; `W16R2=ZK60.HonestShieldU1.stdPcsData_of_audit_Q` |
| `ZK60.HonestClassify.CoreRun` | 12 | Inline | R13, W16R2 | `R13=ZK60.HonestClassify.coreProve`; `W16R2=ZK60.HonestClassify.coreProve` |
| `ZK60.HonestClassify.D12aBlockP` | 5 | Generic | — | Caller provides root, core data, boundary opening and ownership hook in `HonestClassifyRun.d12aBlockSegP`; `D12aBlockOK` is separate |
| `ZK60.HonestOracle.StartProg` | 1 | Inline | R13, W16R2 | `R13=ZK60.HonestShield.startSite`; `W16R2=ZK60.HonestShield.startSite` |
| `ZK60.HonestShield.BlkAccInv` | 14 | Inline | R13 | `R13=ZK60.HonestShield.shdP_blk_arith` |
| `ZK60.HonestShield.KeySep` | 99 | Generic — root obligation | R13, W16R2 | Caller supplies pairwise separated hash keys. Independent derivation witnesses the two T128 shape profiles in the profile-tag table |
| `ZK60.HonestShield.PcsAHSpec` | 18 | Inline | R13, W16R2 | `R13=ZK60.HonestShield.shdP_L1Spec`; `W16R2=ZK60.HonestShieldU1.shdU1_L1Spec` |
| `ZK60.HonestShield.ShdPolicy` | 27 | Generic | R13, W16R2 | Caller policy (one natural-number threshold) read by `HonestShieldHooks` |
| `ZK60.HonestShield.ShdRegTables` | 35 | Generic | R13, W16R2 | Caller registration metadata read by `HonestShieldHooks`. Existence of a record does not satisfy table authentication |
| `ZK60.HonestShield.SlotsTrace` | 11 | Inline | — | `HonestShieldZKTraceExtract.slotsProveFixedProg_extract` constructs the zero-slot and successor records in the extracted existential |
| `ZK60.HonestShieldU1.BlkU1AccInv` | 14 | Inline | W16R2 | `W16R2=ZK60.HonestShieldU1.shdU1_blk_arith` |
| `ZK60.J.Blk.JFrame` | 2 | Inline | J | `J=ZK60.J.Blk.jDecode_spec` |
| `ZK60.J.Blk.JMProf` | 38 | Generic | — | `JBlockM.JMProf` asks for three explicit length/counter bounds; a parameter of `run_accJ` and not a field-equality premise |
| `ZK60.J.Blk.RunAccJ` | 7 | Inline | — | `ZK60Formal.JBlockM`, `ZK60.J.Blk.run_accJ` |
| `ZK60.J.BlockRun` | 26 | Inline | J | `J=ZK60.J.blockStep_run` |
| `ZK60.J.Entry` | 45 | Generic | J | Caller entry record and prechecks in `JRunAccept`; a separate theorem premise concerns actual dispatch and acceptance |
| `ZK60.J.Run.BlkInst` | 8 | Generic | J | Caller `JRunSound.BlkInst` packages a block prover, public record, and extraction. The `BAcc` and W2 events are separate predicates |
| `ZK60.J.RunSteps` | 74 | Generic | J | Caller run-step hooks, used by `JRunAccept`; concrete dispatch may refuse |
| `ZK60.J.RunTrace` | 57 | Inline | J | `J=ZK60.J.accept_trace` |
| `ZK60.J.TermClaim` | 13 | Inline | J | `J=ZK60.J.record` |
| `ZK60.J.TermIn` | 1 | Inline | — | `ZK60Formal.J4CorpusCheck`, `ZK60.J.CorpusCheck.parseTerm` |
| `ZK60.Kernel.Bat.BatTerm` | 1 | Generic | — | Caller batch inputs to `BatKernel`, with a separate range/point condition `BatTerm.valid` |
| `ZK60.Kernel.FirstFold.FoldTerm` | 5 | Generic | — | Caller row term with arbitrary coefficient and weight function in `FirstFoldKernel` |
| `ZK60.Lib.ErrTerm` | 2 | Inline | — | `ZK60Formal.Lib.Budget`, `ZK60.Lib.budget_example` |
| `ZK60.Out.ArgRel` | 6 | Inline | — | `ZK60Formal.StageOutExtract`, `ZK60.StageX.out_sat_of_clauses` |
| `ZK60.Out.OutPublic` | 75 | Generic | — | Caller next-token output tables, `CircuitOut.OutPublic` |
| `ZK60.Out.OutPublic.Valid` | 19 | Generic | — | Explicit public-table, numeric and no-wrap bounds in `CircuitOut.OutPublic.Valid` |
| `ZK60.ProtocolClassify.RdBlkR13` | 14 | Generic — legacy | — | Checked witness `legacyWitnessOfShieldRunData`, at the same productive runtime indices with a reindexed schedule. Legacy universal `hlink` remains conditional. |
| `ZK60.ProtocolClassify.RhMW` | 11 | Inline | R13, W16R2 | `R13=ZK60.ProtocolClassify.rs_outc_M`; `W16R2=ZK60.ProtocolClassify.rs_outc_M` |
| `ZK60.ProtocolClassify.RhOpW` | 22 | Inline | R13, W16R2 | `R13=ZK60.ProtocolClassify.rs_outc_opHG`; `W16R2=ZK60.ProtocolClassify.rh_blk_opHG_seg` |
| `ZK60.ProtocolClassify.RhOpWM` | 22 | Inline | R13, W16R2 | `R13=ZK60.ProtocolClassify.eb_inc_opXG`; `W16R2=ZK60.ProtocolClassify.ex_inc_opXG` |
| `ZK60.ProtocolClassify.ShieldBlkRunData` | 2 | Inline | R13 | `R13=ZK60.ProtocolClassify.shield_hblkD` |
| `ZK60.ProtocolClassify.ShieldU1BlkRunData` | 2 | Inline | W16R2 | `W16R2=ZK60.ProtocolClassify.shdU1_hblk` |
| `ZK60.RunShape.RunBlock.Valid` | 3 | Inline | R13, W16R2 | `R13=ZK60.RunShape.Shield.shieldRun_valid`; `W16R2=ZK60.RunShape.ShieldU1.shieldU1Run_valid` |
| `ZK60.Sound.FSEnc` | 19 | Suspicious — finite impossibility | — | `FSEncAudit.lean` proves no inhabitant for finite Q with nonempty X, M and Ch; an empty-Ch counterexample shows the quantifier is necessary |
| `ZK60.Sound.MerkleOpening` | 30 | Inline | R13, W16R2, classifier | `R13=ZK60.Exec.PlaneCommit.Opens`; `W16R2=ZK60.Exec.PlaneCommit.Opens`; `classifier=ZK60.Exec.PlaneCommit.Opens` |
| `ZK60.StageX.FNormClauses` | 27 | Inline | R13, W16R2 | `R13=ZK60.StageX.outC_of_facts`; `W16R2=ZK60.StageX.outC_of_facts` |
| `ZK60.StageX.InCube` | 7 | Inline | R13, W16R2 | `R13=ZK60.StageX.incCube`; `W16R2=ZK60.StageX.incCube` |
| `ZK60.StageX.OutCClauses` | 3 | Inline | R13, W16R2 | `R13=ZK60.StageX.outC_of_facts`; `W16R2=ZK60.StageX.outC_of_facts` |
| `ZK60.StageX.OutClauses` | 7 | Inline | — | `ZK60Formal.StageOutWhole`, `ZK60.StageX.out_of_facts` |
| `ZK60.StageX.OutData` | 24 | Generic | — | `StageOutWhole.OutData` is caller-supplied column functions; `OutFacts` is checked separately |
| `ZK60.StageX.OutLayout` | 35 | Generic | — | `StageOutWhole.OutLayout` is the caller’s concrete axis/table consistency interface, not a claim of receipt acceptance |
| `ZK60.TokenRun.ClassifyRunPublic` | 151 | Generic | classifier | Caller statement passed to the generic classifier; the checked validity proof is constructed inside the classifier root (next row) |
| `ZK60.TokenRun.ClassifyRunPublic.Valid` | 13 | Inline | classifier | `classifier=ZK60.ProtocolClassify.classify_productionReady` |
| `ZK60.TokenRun.TokenRunPublic` | 8 | Generic | — | Caller statement of `CircuitTokenRun.tokenRun_iff` |
| `ZK60.TokenRun.TokenRunPublic.Valid` | 6 | Generic | — | Caller bounds on the input table and blocks and output table, distinct from admission of a particular prompt |
| `Zero` | 13 | Generic — external | R13, W16R2 | Core/Mathlib typeclass supplied by caller |
