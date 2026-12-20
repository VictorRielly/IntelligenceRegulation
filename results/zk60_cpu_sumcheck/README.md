# Serial sumcheck verification

`SlotVerify.sumcheck_refines` checks a proposed serial Rust sumcheck verifier against `ZK60.Exec.scVerify`. The theorem gives the same verdict and transcript state, counter and key on acceptance or refusal. Acceptance returns the same final claim and ordered challenges. Refusal identifies a wrong round count, a wrong round width with its index, or a failed round sum with its index. A refused round contributes neither an absorb nor a squeeze. [Pinned native verifier](https://github.com/VictorRielly/IntelligenceRegulation/blob/b2d596e35ba44de440a29a98c5d1215ea863b8bb/ops/zkp-mvp/gpu-metal/zkp-core/src/sumcheck.rs#L140) · [Lean word verifier](../../formal/ZK60Formal/ExecSumcheck.lean#L135)

The theorem takes a positive scheduled degree. Its bounds require representable round encodings, interpolation indices smaller than the base field modulus, and room in the incoming transcript counter for the expected challenges. `HashAgrees` requires the hash backend to return the Lean digest for the exact optional key and bytes. The proof checks the native field operations, interpolation, byte framing, challenge reduction, and counter advancement. The loop proof uses induction on the remaining rounds and keeps the transcript of the first refusal. The slot caller supplies the initial claimed sum and owns the terminal check.

The fixtures replay an accepted keyed development-rung slot from the existing L11 corpus, including the final claim, ordered challenges, and transcript. Three refusal cases check the transcript at the stopping point. One fixture puts a wrong-width round before a later wrong sum and checks that the earlier refusal wins. [Recorded fixture](../zk60_lean_l11_20261107/corpus.txt)

## Replay

Use the pinned D102 extractor bundle, the matching built `formal` directory and an offline Cargo cache.

```sh
bash results/zk60_cpu_sumcheck/replay.sh \
  /path/to/d102-tool-directory /path/to/built-formal /path/to/offline-cargo-home
```

The replay runs the Rust fixtures, extracts again, compares the frozen Lean extraction byte for byte, and checks the theorem and its axiom report.

Clean replay `4b1ae3461dd6` passed the four sumcheck fixtures, six inherited field tests and ten axiom reports. The extraction reproduced byte for byte. `sumcheck_refines` uses only `propext`, `Classical.choice`, and `Quot.sound`.
