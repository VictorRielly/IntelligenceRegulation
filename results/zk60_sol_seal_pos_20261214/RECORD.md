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
