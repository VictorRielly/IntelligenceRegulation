# Soundness position proofs at the salted instance

## Checkpoint 1: the actual tail listing

This checkpoint discharges the record-listing input of `SWTlS.tailPosT_S` on the verifier's actual reached block path. The pass's record entry is proved equal to that block's tail record; no tail-listing conclusion is assumed.

- `SolPosRecordJ.inPre_run_of_x1`, `recOC_of_path`, `jcRecOC_of_path`, `pass_record_of_path`: pin IN-C, the loop state and the decoded frame to the pass's actual path.
- `block_record_tmA`: the recording block emits the terminal record at its canonical source claims and pre-operation transcript.
- `SolPosTailJ.term_record_of_accept`, `pass_tail_record`: under the code's cap, decode and bind checks, that record is exactly `KeyTailS.tailT`'s record at the accepted plan digest.
- `SolPosListS.record_items_prefix`, `recS_tail`, `tailPosT_S_on_path`: specialize to S's actual `auLeaf lrV2OC.oc`, `jpS`, `firstOCTA lrV2OC`, `vOCS` and final `vOCSE2` record. The chosen chain is the actual `hTSE2` at the fixed rule and cap `NRS`. Parsing, fit and record-length bounds come from the existing gated S lemmas. Membership follows from `RepJ.repJ_memT`, including any extra run-root entry.
- `SolPosTermJ.termT_posOK_lst`: the position proof for the recording terminal at its actual anchor/plan listings; the tail-position input is requested only under the code's cap guard. This avoids asking for a tower tail when the terminal computation already refused on its cap.

The S path theorem holds for every oracle and every oracle computation `Adv` producing a statement and frames, hence for every adversary instance used by the final reduction. Its hypotheses are public domain/query bounds and reached path values / code checks. It has no new adversary soundness or listing premise. The final `hBlkS` assembly must split the terminal cap guard and supply these metadata facts from its own path.

## Validation

Focused `ssp-c6` PASS: guard `c1a508e9342c`, child exit 0, 3 seconds, peak RSS 4.29 GiB. All four printed actual-listing/terminal interfaces depend only on `propext`, `Classical.choice`, `Quot.sound`.

Full gate `ssp-g1`: **PASSED**. NONVACUITY: 1,388 owned typed witnesses. AXIOMS: 2,121 modules / 63,959 declarations, standard three only. The separate J4/J5 corpus declaration audits passed (64 / 140 declarations); archived raw corpus fixtures were absent/skipped by the standard wrapper, as was its advisory stage.

Gate output SHA-256: `db4ded657f8acbbd2b18b1811f118e5c6a40710a6a5dfdaee74d0ad2347c4815`.

Each module exports the existing component's accepted/refused nontrivial witness (recorded versus lifted squeeze, or the fresh-tail replay and its missing-chain control). This checkpoint introduces no probability bound or constant change.

No Lean source was edited between the full gate and the proof/root import commits. Source hashes:

- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosRecordJ.lean`: `b91b5365daaa295b7b1e739765098d2d38463892e3a78c9e699f1506c8adbc5e`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTailJ.lean`: `4ad51413eddb6b96d0b3bf52a24ac03b4ae490d3e254e1bb18197c727c350d14`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosListS.lean`: `a1f5337b138e7c8cad6c5bb02059142fd0302ec0864a686cc2725a844b70b9d8`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTermJ.lean`: `ec46743424a81452dfcfaed66c1a8a3f252d1da655d9357357b37f0c3ead336c`
- `formal/ZK60Formal.lean`: `b3781bd2caa4664b7956c48d9df2d27da297bc074264b88075c55d0e37e18d18`

## Remaining assigned work

1. Assemble `SWPosF.BlkP` at guarded `SWFnA.AqAPg`, using the actual S tail result, `SWBkS.capsBlkS`, the terminal position lemma and the accepted bind/plan query containments; then discharge `hposN` / `hFn` with `SWFnB.posFn_SD2` for every adversary.
2. Prove `hS`, `hSi`, `hBT` at the reduction's `RedGs.gSF / gBF`, and use only the explicitly authorized named `hB / hBi` until the J7 truncated-window delivery arrives.
3. Retain responsibility for closing the independent SV completeness opening parameter on `sol/seal-coll` when its final gated opening models arrive.

Off-tree drafts are mirrored under this record's `drafts/ssp/`, untracked and never staged.

## Guarded query coverage and generic recording block

Three new modules close the component assembly below the actual-path instantiation.

- `SolPosAqJ.termT_aqAPg_lst`: all nonempty canonical anchor/plan listings have every chain query in the actual projected recording terminal log. Successful cap/decode/bind branches use `RungChJ.jcBindBlockOC_chains`, `jcContextOC_chain` and `RungLogJ.jcTermOCHT_sub`. Every refusal branch has empty listings and meets the guarded contract without requesting a query. No unguarded query obligation is introduced.
- `SolPosPrefixJ.tower_prefixes`: the listed tower operations imply the concatenated bind/draw prefix and the separate bind and draw prefixes, at the correct counter and offsets. The result uses operation-prefix algebra and `GBlkS.tower_split`, without evaluating distinct recursions.
- `SolPosBlockJ.blkT_trp_lst`: combines the two components with the previously gated `termT_posOK_lst` through `SWBkT.blk_trpT`, yielding both the replay invariant and guarded `AqAPg` for the recording block. The remaining generic component inputs are code cap facts, listed-root membership, decoder key separation and tail position only under the actual cap guard. These must still be instantiated at S; this is not yet final `hBlkS` or `hFn`.

The combined focused check `ssp-c14` PASS (guard `33b9316bf3d3`, child 0, 3 seconds, 4.20 GiB). The query component passed `ssp-c9`; prefix component passed `ssp-c13`. Initial failed checks were missing namespace imports or lambda beta-normalization, corrected before installation. No recovery placeholders remain.

Full `ssp-g2` PASS: 1,391 typed owned witnesses; 2,124 main axiom modules / 63,972 declarations, only `propext`, `Classical.choice`, `Quot.sound`. Separate corpus declaration audits passed (64 / 140 declarations). Two absent archived raw corpus inputs explicitly skipped; advisory opt-out retained. Gate output SHA-256 `ae5f873e08b0bd151f97f6c2246b5ee82a5f86b19e8fc2a035a31bef3eb10765`.

All eight owned Lean/root source hashes unchanged between the gate and both commits. Each module exports the existing nontrivial component witness and failure control; no probability constants changed. Proof/record and root imports committed separately.

Remaining: instantiate the generic block triple at the actual S path and final tower/anchor/plan listing, discharge `hBlkS`, then apply `posFn_SD2` for every adversary. The configuration already proves `cfg.hkeys.key =` the equality pinning the run key to the deployed stage transcript, so no new key-satisfiability premise is needed. The window-field work remains as previously assigned. Independent completeness closure is now gated on `sol/seal-coll` (`64e8af72b`, root `589362960`), awaiting coordinator review/downstream integration.

Source hashes:

- `formal/ZK60Formal.lean`: `fb62496d64cab97cabf0788f28d33b8366e56e52425c44dfc5836a78583b28cb`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosAqJ.lean`: `54ec019ce0e0dee5bdacd9142ff829c8acc6d86283b5c78232b8132103630e10`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTailJ.lean`: `4ad51413eddb6b96d0b3bf52a24ac03b4ae490d3e254e1bb18197c727c350d14`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosListS.lean`: `a1f5337b138e7c8cad6c5bb02059142fd0302ec0864a686cc2725a844b70b9d8`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosPrefixJ.lean`: `210325db85a9de0b573c1cdeeb6e8743c5063d13082f3606ce48f4adb3c29199`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTermJ.lean`: `ec46743424a81452dfcfaed66c1a8a3f252d1da655d9357357b37f0c3ead336c`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosBlockJ.lean`: `0c58c3d7fb2d3e9ad08e98f77f250735fe53936c9ed91c277d2108a32419d85b`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosRecordJ.lean`: `b91b5365daaa295b7b1e739765098d2d38463892e3a78c9e699f1506c8adbc5e`

## Actual S block contract and final position/query assembly

The first two assigned soundness items are now closed. Three new modules instantiate the gated component proof at the actual S objects and final listing:

- `SolPosPathS.first_dec_outside` proves the actual salted first-rung decoder asks outside both forest keys, from the deployed tag/run/opening-key pins. `anchor_path` and `plan_path` identify the actual `ancF` / `plnF` entry with the reached frame's canonical listing, without a future-success assumption.
- `SolPosAtS.blocksS` constructs `SWPosF.BlkP` at guarded `SWFnA.AqAPg`, for an arbitrary adversary OC and every oracle. It uses `SWBkS.capsBlkS` at the returned frame, the exact block value, canonical anchor/plan membership and `SolPosListS.tailPosT_S_on_path`. The run-prefix entry and final tower/anchor/plan listings are those used by the existing pass induction. The existing `cfg.hkeys.key` supplies the concrete run key; no new key premise is introduced. `hlist`, caps, decoder separation, root membership and tail position are all discharged by code/path facts.
- `SolPosFinalS.posFn_closed` supplies the final position and guarded query facts through `SWFnB.posFn_SD2`, with no `hBlkS`, `hposN`, `hFn`, `hlist` or other conclusion premise. Its result is `PosN 56` of the final `vOCSE2` pass at its `hRSE2` / `hTSE2` / `ancF` / `plnF` listing, and guarded `FnS2` at the adversary log followed by the recording pass log. The prover is `ApSE2`, `Adv := aProj s0 A`, for every adversary A. The leaf/authenticator, `jpS`, `jCfgV2` and first rung are S's actual rule objects.

Remaining inputs of `posFn_closed` are public query-size/header/domain facts and the code's fixed fallback claim lengths: `2^20 <= Lq < 2^64`, `64 <= Lq`, `JHdrPinS cfg.hw`, non-link start message fitting `Lq`, and A/H fallback lengths 111/45. `positionPremises_atS` constructs every one at `DeployedV2Inst.jDeployedConfigS R`, `Lq := 2^20`, and `SBHs2.d0F` for every R. The final module witness specializes to the concrete admitted run, accepted token 0, refused out-of-vocabulary token and a fallback size of 110 as failure control. There is no acceptance or loose-invariant hypothesis to satisfy.

Focused `ssp-c22` PASS (guard `9ffa54b2424f`, child 0, 3 seconds, 4.30 GiB), with independent printed axiom probes of `posFn_closed`, `positionPremises_atS` and `nonVacuity`: only `propext`, `Classical.choice`, `Quot.sound`. Earlier actual-path proof check `ssp-c19` passed. Missing names and two small closed length facts were corrected before final installation; no recovery placeholders remain.

Full `ssp-g3` PASS: 1,394 typed owned witnesses; 2,127 axiom modules / 63,987 declarations, standard three only. Separate corpus declaration audits passed (64 / 140 declarations). Two absent archived raw corpus inputs explicitly skipped; standard advisory opt-out applied. Gate output SHA-256 `5dc299318ea153f22e4c28d512b831407fd3ffc3a36b67907c94ae9c8c83f0c9`.

All 11 owned Lean/root source hashes unchanged through the gate and both commits. No Lean edit after the gate; proof/record and root imports committed separately. No probability constant changed, no push or downstream branch mutation.

## Remaining assignment after the final position assembly

Only item 3 remains in this lane: `hS`, `hSi`, `hBT` at `RedGs.gSF / gBF`, taking `hB / hBi` as the explicitly authorized named inputs until J7's truncated-bind-window packet arrives. Next work should merge the assigned gated reduction branch into the owned worktree, then add new `SolPos*.lean` only. Downstream reduction review/integration remains with its owner.

Integration note: the observed reduction branch at `777305035` still names `SWPosD.posFn_SD` in `RedD8`. The accepted guarded-route ruling requires its owner to use `SWFnB.posFn_SD2` / the new `posFn_closed` (or pass the constructed `blocksS`) with the guarded `FnS2` consumers. This delivery does not claim the older unguarded interface. The independent SV completeness closure remains gated on `sol/seal-coll` (`64e8af72b`, root `589362960`) for coordinator review/downstream integration.

Final source hashes:

- `formal/ZK60Formal.lean`: `89486fbf7847dc4ba4e6b6f53c2178107def8a2ba217e9f91753d23465691213`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosAqJ.lean`: `54ec019ce0e0dee5bdacd9142ff829c8acc6d86283b5c78232b8132103630e10`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosAtS.lean`: `676e54be6070a51679370a2c33fdb3c768f2a01bc378f2dba7c830f2721f0813`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTailJ.lean`: `4ad51413eddb6b96d0b3bf52a24ac03b4ae490d3e254e1bb18197c727c350d14`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosPathS.lean`: `c3d79cbbc2dad708a3e5a23a17c46c7e0d3fdceb566e6866f27a7ae79c712170`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosListS.lean`: `a1f5337b138e7c8cad6c5bb02059142fd0302ec0864a686cc2725a844b70b9d8`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosFinalS.lean`: `841b73ae53ef3c61c256ecb6c3f305f78ce580c279230947d415c6d1731c18e9`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosPrefixJ.lean`: `210325db85a9de0b573c1cdeeb6e8743c5063d13082f3606ce48f4adb3c29199`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTermJ.lean`: `ec46743424a81452dfcfaed66c1a8a3f252d1da655d9357357b37f0c3ead336c`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosBlockJ.lean`: `0c58c3d7fb2d3e9ad08e98f77f250735fe53936c9ed91c277d2108a32419d85b`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosRecordJ.lean`: `b91b5365daaa295b7b1e739765098d2d38463892e3a78c9e699f1506c8adbc5e`

## Stage-window prefix and item-cap fields at the final family

`claude/seal-red` at `777305035` is already an ancestor of the owned branch; no merge was required. NEW `SolPosWinJ`, `SolPosStageS`, `SolPosTowerS` add the remaining stage facts and the tower-prefix bridge.

`SolPosWinJ.inHeads_prefix` and `outHeads_prefix` hold for every output: IN uses the guarded single-step reader with its squeeze cap; OUT uses its checked parse when accepted and the empty prefix on refusal. Their item counts are bounded by the code guards. No acceptance, geometry, caller-prefix or fit assumption is introduced.

`SolPosStageS.gSF_heads` identifies only the heads field of `RedGs.gSF` with the five actual readers. `hS` / `hSi` prove the required prefix and size field for every output. `hS_final` / `hSi_final` specialize to the EXACT final pass `vOCSE2`, `Adv := aProj s0 A`, all replay caps `NRS` and the three installed domains, matching `SWFnA.othS2g`'s stage fields. The two IN windows use at most `MS = 612` items, the two OUT windows use at most `NOS = 41850`, and census heads are empty; both counts are proved below `NRS = 1354437`. Thus `hS` and `hSi` are CLOSED for every adversary, with no new caller premise.

All stage inputs are public. The non-vacuity witness uses the actual deployed configuration, its proved domain pin, both guard caps, an admitted verdict-0 token, and refused out-of-vocabulary/nonempty-prefix controls. The existing concrete field construction `Hiding.adjoinRoot_finrank` plus `Hiding.fp2_bijective` supplies `U` and the bijection for `GF[u]/(u^2-7)` (also exercised by `Exec.Fp2.toK_bijective`); finiteness follows from the bijection with `GF x GF`. The generic head normalization does not impose any further property on the field model.

Tower component status: `SolPosTowerS.rungG_below_cut` combines `HpfxTJ.rungHdG_pfx` and the guarded item cap through `ChsJ.pfx_trI`. `rungS_listed` places the canonical S rung reader below its ACTUAL final `hTSE2` listing, for every adversary/oracle and every shape whose item cap is at most `NRS`. `gBF_tower` proves the installed block family preserves `gT` exactly on `.first` / `.later`, independent of all other window data. These are constructive components, NOT a completed `hBT` for an arbitrary `gT`.

The remaining `hBT` step must instantiate the actual J7 tower family and its head code/caps. The observed J7 tip `8a78db9ae` (proof `81a27a5d5`, `BatTk`) supplies the corrected cut bind reader/guard/header facts, not yet the final tower-family packet. No assumed head-prefix premise has been added, and the expressly authorized `hB / hBi` inputs remain named until that delivery. The first/later head code and public cap pins, rather than a conclusion-carrying prefix, are the needed integration interface.

Focused combined `ssp-c27` PASS (guard `f7fbeb1025d9`, child 0, 9 seconds, 4.30 GiB); five printed final/core/non-vacuity declarations use only the standard three axioms. The initial check only missed the explicit public-run argument to the existing key-separation lemma; fixed before installation.

Full `ssp-g4` PASS: 1,397 typed owned witnesses; 2,130 axiom modules / 64,015 declarations, only `propext`, `Classical.choice`, `Quot.sound`. Separate corpus declaration audits passed (64 / 140 declarations). Two absent archived raw corpus inputs explicitly skipped; standard advisory opt-out retained. Gate output SHA-256 `38f6d245625383793c9d6c6a5ddb74829a3e3168768fcbe7102fc03dd32246f3`.

All 14 owned Lean/root source hashes unchanged through the gate and both commits. No source edit after the gate, separate root-import commit, no push/other-branch edit, and no constant increase. `hBT` and the J7 bind-window inputs remain OPEN; all other assigned position/stage fields and the independent completeness closure are delivered for coordinator review/integration.

Source hashes:

- `formal/ZK60Formal.lean`: `9133354e21661a489cc9efdc79487b6b2a04e3ab56d24a73cadf940865a9f884`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosAqJ.lean`: `54ec019ce0e0dee5bdacd9142ff829c8acc6d86283b5c78232b8132103630e10`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTowerS.lean`: `e1aecaca5ae593f197c8b46cc8ed00de2e142b33011f382b43743afdb0373f90`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosStageS.lean`: `420e77c7fb619c2aa3354506d13b0087cfd1c0210dfeb4a39368357df2b79ef6`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosAtS.lean`: `676e54be6070a51679370a2c33fdb3c768f2a01bc378f2dba7c830f2721f0813`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTailJ.lean`: `4ad51413eddb6b96d0b3bf52a24ac03b4ae490d3e254e1bb18197c727c350d14`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosPathS.lean`: `c3d79cbbc2dad708a3e5a23a17c46c7e0d3fdceb566e6866f27a7ae79c712170`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosListS.lean`: `a1f5337b138e7c8cad6c5bb02059142fd0302ec0864a686cc2725a844b70b9d8`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosFinalS.lean`: `841b73ae53ef3c61c256ecb6c3f305f78ce580c279230947d415c6d1731c18e9`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosPrefixJ.lean`: `210325db85a9de0b573c1cdeeb6e8743c5063d13082f3606ce48f4adb3c29199`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosTermJ.lean`: `ec46743424a81452dfcfaed66c1a8a3f252d1da655d9357357b37f0c3ead336c`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosBlockJ.lean`: `0c58c3d7fb2d3e9ad08e98f77f250735fe53936c9ed91c277d2108a32419d85b`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosRecordJ.lean`: `b91b5365daaa295b7b1e739765098d2d38463892e3a78c9e699f1506c8adbc5e`
- `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SolPosWinJ.lean`: `4f4f6c00f5a47d37ed715b9405d46be6fecf8067a7949649eb803146df5815b9`

## Actual run windows and truncated bind custody

Following the coordinator's 21:48 UTC instruction, merged the gated J7 truncated-reader/message packet through root `08e5fc9c1` (merge `2cb9cae5c`). No producer source was changed.

Three new modules advance the remaining window fields:

- `SolPosOpsJ` proves that every per-block operation record is a prefix of the run operations, including failed or missing decoder branches. `final_block_cut_prefix` transports any cut of any recorded block list into the actual final `vOCSE2` run. `vOCS_recOK` and `final_recOK` establish the pre-terminal record invariant directly at the rule-lr S pass, using only the existing public fallback dimensions 111/45.
- `SolPosRunS.hB_nonbind_final` closes `hB` for `.m`, `.lk`, `.sc`, `.rel`, and `.io` at the native `RedGs.gBF`, canonical `RedHk.ZhS/sHS/eIS`, final `vOCSE2`, and every adversary/oracle. `hBi_nonbind` closes their item cap on every output. Only the existing public `hd0` and empty fallback header are used; no acceptance or caller-prefix premise is introduced. `gBF_run_heads` normalizes only each heads projection, preserving the native schedules and computations.
- `SolPosBindS.bindHeads_count` closes the item cap of J7's posted truncated `.bind` reader for every output. `bind_cut_eq` computes its public cut as `2163 + 1553*k`, at most 40988 across all 26 blocks, below `NRS = 1354437`. `bind_ops_prefix` places its exact cut operations in the actual final run, without acceptance or fallback premises.

Scope: the complete `.bind` head-prefix field still requires a well-stepped parse bridge for the recorded cut. Operation custody alone does not imply this because `CBHdr.parseR` falls back to single steps if no well-stepped parse exists. No full `.bind` `hB`, arbitrary-family `hBT`, or final soundness closure is claimed by this checkpoint. The existing tower components remain available for the forthcoming concrete first/later family.

Focused combined `ssp-c38` PASS, guard `dff27b766e85`: child 0, 14 seconds, 4.30 GiB. All ten printed core/final/non-vacuity declarations use only the standard axioms; the new prefix rejection control uses `propext` only. Earlier scratch errors were corrected before installation; no recovered proof hole remains in this passing probe.

Installed modules and root build `ssp-b7` PASS, guard `2d9c85fb4a73`, child 0, 20 seconds, 8.00 GiB. An earlier build invocation used an invalid target name and exited before compilation; corrected without source changes.

Full `ssp-g5` PASS: 2220 source modules, 1403 typed owned witnesses, 2136 axiom modules / 64084 standard-only declarations. J4/J5 corpus declaration audits 64/140 PASS. The same two archived raw corpus inputs are absent and explicitly skipped; standard advisory opt-out retained. Gate output SHA-256 `3b6ed5a71900cfae87775591dc4b1cc3364e52c32ac2fa7d5a0d8b41b3304fe2`. All 17 owned Lean/root source hashes frozen before the gate and unchanged afterward. No probability constant change or new caller-prefix premise. Separate root import commit; no push or other-owner mutation.

## Unconditional bind parse and all run-window fields

`SolPosBindParseJ` closes the remaining bind parse bridge without changing J7's posted `hdBFt` reader or adding an acceptance premise. The loop invariant `TraceShape` tracks the blocks actually emitted, which may be fewer than the decoder index. Every emitted block has J's grouped shape, 1553 operations, and two closing absorbs. The initial prefix has 612 operations. At decoder index `k`, the public cut `2163 + 1553*k` therefore either keeps a shorter whole record or removes exactly the final two absorbs from the full `(k+1)`-block record. Both cases retain a whole-step prefix under the actual run rule, including block 26 at the rule's boundary.

`vOCS_bindRecords` constructs this invariant directly from the rule-lr decoder, actual source expansion, and public fallback sizes 111/45. `vOCS_cut_ok` and `final_cut_ok` prove the cut parse is well stepped for every S input/oracle, without the head guard or accepted-block premise. `bindHeads_prefix` combines that fact with the gated operation-custody theorem to place the posted bind heads in the actual final run listing. No reader, probability bound or protocol statement changed.

`hB_final` / `hBi` assemble all six non-tower windows at native `RedGs.gBF` and the canonical `RedHk` header data. `hB_E` / `hBi_E` match the current reduction's exact `vOCSE` pass; the final `vOCSE2` specialization is also available. Their sole producer-specific identity is `(gT k .bind).heads () = SolPosBindS.bindHeads Lq cfg sJ k`, discharged definitionally when J7's `gTSF` uses the posted `hdBFt`. This is a head-code construction pin, not a caller head-prefix/size premise. The public `hd0` and empty fallback header remain the same existing public pins.

Non-vacuity now exercises the new grouped-cut proof: a concrete 1553-operation block with 822 single squeezes, the grouped mask draws, 156 bind draws and two closing absorbs; the 612-operation prefix produces a well-stepped 2163-operation cut. Retaining both closing absorbs gives 2165 operations and explicitly exceeds that cap.

Focused `ssp-c45` PASS, guard `6ced511475db`: child 0, 17 seconds, 4.34 GiB. All nine printed final/core/non-vacuity declarations use only standard axioms; the over-cap rejection control uses `propext` and `Quot.sound`. Installed module/root build `ssp-b8` PASS, guard `03a540444c62`, child 0, 13 seconds, 4.59 GiB.

Full `ssp-g6` PASS: 2221 source modules, 1404 typed owned witnesses, 2137 axiom modules / 64129 declarations, standard axioms only. Main axiom guard `78dd8adde90f`, non-vacuity guard `3d02735953ca`; J4/J5 corpus declaration audits 64/140 PASS. The same two missing archived raw corpus inputs are explicitly skipped; standard advisory opt-out retained. Gate output SHA-256 `38dc341c3c5a3af2fdc0eeb7edf78bdf6e627a6efe89ac4eb4e8a8a1ce607ec6`. All 18 owned Lean/root source hashes frozen before the gate and unchanged afterward; new module SHA-256 `0c14dbdf11b940c1b7e1a1e0e7270e3cd827b48f6e6e555506bce424410e37b3`. No source edit after gate, probability constant change, reader change, or other-owner mutation. Separate root import commit.

`hBT` still requires the actual first/later window reader identities and their public caps; requested those concrete producer pins from the coordinator, with no arbitrary-family prefix assumption or closure claim. The exact bind-reader construction pin in `hB_E` / `hBi_E` remains for the J7 family constructor to discharge definitionally; it is not assumed as a new final protocol premise.

## The posted first tower reader

The window lane's 22:40 UTC handoff fixes `.first` to `BatHdS.hdwF` at the actual S profile and public `nHS/mHS`, with `sHd = sEnt = 1`; the `.later` reader is still pending from its provider. The handoff also confirms the bind-reader identity required by `hB_E/hBi_E` is definitional at the intended constructor.

New `SolPosFirstS` follows that exact first-reader code. `first_item_cap` and `first_head_count` derive `nHS = 1199` and `mHS = 581` from the actual first geometry's seven fold rounds, `m2 = 69`, and `wB = 551`. `first_cap_le_NRS` discharges the public replay cap. `firstHeads_prefix` instantiates the already gated `rungS_listed` at the posted reader, canonical `loGS/hiGS`, actual `jpS/nBS`, and final `vOCSE2`, for every adversary/input/oracle. No acceptance, fallback, caller-prefix or caller-cap premise is introduced.

`hBT_first` assembles the `.first` case at native `RedGs.gBF` and the canonical `RedHk` data; `hBT_first_E` matches the current reduction's exact `vOCSE` pass. They require only the producer's first-head code identity, discharged at the posted `wK2` constructor. The schedule's log-prefix repair and placeholder prover do not change that head projection. This is the first case of `hBT`, not a full arbitrary-family `hBT` or completion of the still-missing `.later` case. No probability constant changed.

Focused `ssp-c47` PASS, guard `432306fdd9d9`: child 0, 3 seconds, 4.11 GiB. All six printed public/final/non-vacuity declarations use standard axioms only; the reused gated rung-reader guard control uses `propext` only. Initial scratch errors were two public scalar reductions and a missing explicit import, fixed before installation. Installed module/root `ssp-b9` PASS, guard `cf0b2317b606`, child 0, 7 seconds, 4.59 GiB.

Full `ssp-g7` PASS: 2222 source modules, 1405 typed owned witnesses, 2138 axiom modules / 64140 declarations, standard axioms only. Main axiom guard `45f2a2110f78`; J4/J5 corpus declaration audits 64/140 PASS. The same two archived raw corpus inputs are absent and explicitly skipped; standard advisory opt-out retained. Gate output SHA-256 `606fc1e1d8e65a00f64397ec24fb6252a12282792a0bd09f928363cb626b8bb6`. All 19 owned Lean/root source hashes frozen before the gate and unchanged afterward; new module SHA-256 `69b4835b4684738bfccd10760bb4239500d1886b8c57b64a7a7f980e759eabbb`. No post-gate source edit, constant change, or other-owner mutation. Separate root import commit.

Remaining: the `.later` case of `hBT`, once its provider supplies the actual head reader, start counts and public caps. The new first-reader handoff enabled and completed this separate mathematical case; the complete final window family and its construction identities remain owned by the window/provider lanes.

## Block later-provider assignment and complete tower listing field

The coordinator's 22:57/23:00 UTC assignment transfers the block later-facts provider and the five block cover fields to this lane. The census provider and `co` remain with the census lane. Work continues on the owned position branch with new `SolLat*.lean` modules. Merged gated census generic helpers `b03a3f297` and first-chain prefix helpers `f1430fc08` / root `46e110330`; own merge commits are `fcffdbc13` and `df715d060`. The merged dependencies built in `ssp-b10`, guard `0c5e1a80a1c8`, child 0, 21 seconds, 18.66 GiB.

`SolLatCoverG.hcLater_prefixG` replaces the old generic block cover's impossible computation equality with the actual block-prover log-prefix premise. Its suffix includes every intervening final-pass replay query and every forest query. Both the provider's log and the cover's fixed-log schedule retain that entire suffix. This is the generic cover interface; it does not yet construct the actual S provider or discharge its `hF` input.

`SolLatHeadsS.laterHeads` fixes the concrete block `.later` reader: `rungHdG` under the block key and actual S tower rule (7 fold rounds, position width 69, BAT width 551, `rsLat laterV2`), using canonical `jpS/nBS/loGS/hiGS/o0`. The exact entry is `sHd = 584`, `sEnt = 1202`, `a2 = 1203`; `entry_heads` and `entry_items` derive these from the first rung's 581 heads / 1199 items plus the next three root absorbs. Item and head caps are both the existing full tower-record bound `RDTw.nTS = 2866`, below `NRS`. A tight cap is unnecessary for custody: guarded head prefixes already lie below that public cap at every input and oracle.

`laterHeads_shape` constructs the entry-shape guard for every output. `laterHeads_prefix`, `hBT_later` and `hBT_later_E` place the concrete later reader in the actual final tower listing, without an acceptance, caller-prefix or caller-cap premise. `hBT_E` combines the first and later cases and matches the complete current reduction field at the extended verifier pass. Its only family-specific inputs are the `.first` and `.later` head-code identities, which the window constructor must discharge from the two concrete readers. They do not assert custody or a size conclusion, and introduce no new final protocol premise.

Focused checks: `ssp-c49` PASS `1e880aabe4dd` (generic prefix cover and non-vacuity, child 0, 13 seconds, 4.10 GiB); `ssp-c50` PASS `f0a845e1c89e` (later reader, shape and later field, child 0, 14 seconds, 4.28 GiB); `ssp-c51` PASS `9d74fb69ee05` (complete tower field and entry equations, child 0, 3 seconds, 4.10 GiB). All printed declarations use only the permitted standard axioms. An earlier `ssp-c48` invocation failed because the scratch generator had stopped before producing its input file; it did not check a Lean source and is not counted as a proof result.

Remaining assignment: construct the actual block `LaterFactsESG` at base `vOCS` and extended `vOCSE2`, using the prefix helpers; close `hcLaterF/hcMF/hcScF/hcRelF/hcLkF` at `ApSE2/gBJS` and the exact `RedG9.ksSUV9` / `FinSl9.sealSUV9` form for every adversary and query bound. The log-read claim terms need a labelled bind-state cut under `b6b-outer-state` in the `b6b-source-bat-outer-anchor` chain, reached through the plan and anchor traceback; the outer freezing wrapper uses the existing `b6b-native-rung-parent` label at header zero. That composed reader and its freshness/naming inclusion are still to be proved. The census's 54-draw parser is not used as a block parser. No later-provider or final soundness PASS is claimed here, and no constant has changed.

The user's pacing direction is retained: finish this bounded listing/prefix-cover checkpoint, record the next provider step, and avoid duplicate builds or quota polling. No account allowance or reset figures are available.

Installed module/root build `ssp-b11` PASS, guard `210d59952d98`, child 0, 66 seconds, 29.78 GiB. The new modules emitted no warnings; the root build replayed existing dependency warnings. Owned source manifest covers all 21 position/later/root files and is retained with the untracked checkpoint receipts.

Full `ssp-g8` PASS: 1453 typed owned non-vacuity witnesses, 2186 axiom modules / 64741 declarations, standard axioms only. Main axiom guard `0705453d5630`; non-vacuity guard `f014a4f4fb2a`; J4/J5 declaration audits 64/140 PASS. The same two archived raw corpus inputs remain explicitly skipped; standard advisory opt-out retained. Gate output SHA-256 `8690d441504cb2f02ff9fcffa7359432fdc5325efc658112bcd7d063696eefa2`. All 21 owned Lean/root hashes frozen before the gate and unchanged afterward. New source hashes: `SolLatCoverG` `4d31fecdbf7d1c6192a55857edfdd93154bb3e548b11b3adfe33c44d5ad36d0c`; `SolLatHeadsS` `39ce19b6bc7418a4ccb72aa0e203d3c31b1135b78913f2cd23b718725345ef45`. No post-gate Lean edit, probability constant change, other-owner source mutation or push. Separate root import commit.
