# J v2 BASE salted-column authentication

This result checks a proposed serial Rust implementation of the salted-column Merkle authenticator against the existing Lean verifier. In the [pinned native verifier](https://github.com/VictorRielly/IntelligenceRegulation/blob/a156784412119eb19ebdbed4b1b42abf9bb28bc7/ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs#L882-L919), `authenticate` checks the position, lane count, path depth, and canonical field representation before hashing. [`verify_base`](https://github.com/VictorRielly/IntelligenceRegulation/blob/a156784412119eb19ebdbed4b1b42abf9bb28bc7/ops/zkp-mvp/gpu-metal/wide/row_fold/native/tower.rs#L474-L483) calls it for the data and mask columns at each opened position. The J v2 export classifier supplies the `SaltedColumn` leaf rule for both calls.

`proposed_authenticate` computes the leaf digest from the 32-byte salt followed by each canonical field word encoded in eight little-endian bytes. It consumes the sibling list in order, uses the current low bit to place each sibling, and shifts the position once per level. It buffers each input and calls the provided hash once per leaf or node. `HashAgrees` connects those calls to the Lean hash function with the exact optional key and byte string. This is the explicit hash implementation boundary.

The extracted Rust function agrees with the Lean result for success, malformed geometry or words, a missing leaf key, and a root mismatch (`proposed_authenticate_result`). With the matching position domain, lane count, depth, and role keys supplied by the caller, `proposed_authenticate_refines` identifies success exactly with `ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted.authenticateSalted`. The theorem assumes the leaf buffer length fits a native `usize`. The applicable call is the J v2 BASE authenticator for either role. The surrounding native BASE caller’s geometry and key derivation, ordinal checks, and subsequent linear check have separate proof obligations. The proposed Rust code is a proof artifact.

## Replay

Use the pinned D102 extractor bundle and a built copy of the matching repository’s `formal` directory.

```sh
bash results/zk60_cpu_merkle_authenticate/replay.sh \
  /path/to/d102-aeneas-spike /path/to/matching-checkout/formal
```

The isolated replay runs Rust tests, extracts again with Charon and Aeneas, checks the frozen extraction byte-for-byte, and checks both Lean theorems and their axiom reports. The fixtures check the keyed leaf payload and the two sibling orders, root mismatch, and rejection before hashing for invalid position, depth, canonical words, or a missing leaf key. The negative control changes the odd-position branch to send `current, sibling` to the parent hash. It tests the ordering obligation in both the Rust fixture and the Lean path-loop proof.

The guarded replay `72e6fca22197` passed both Rust tests and both Lean theorem checks. The theorem reports contain `propext`, `Classical.choice`, and `Quot.sound`. In the guarded mutation `899640a0006d`, the Rust byte-order fixture failed, re-extraction succeeded, and Lean rejected the path loop step at `CpuMerkleAuthenticateBridge.lean:73`.
