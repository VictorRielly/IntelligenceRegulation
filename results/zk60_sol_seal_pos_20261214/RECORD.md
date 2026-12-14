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
