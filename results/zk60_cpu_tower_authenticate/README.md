# Authentication for the tower leaf-rule model

`TowerAuthentication.authenticateR_refines` connects the unchanged, extracted `cpu_merkle_authenticate.proposed_authenticate` to the tower model's exact `authenticateR lrV2`. The returned native success is equivalent to model acceptance for every received position, word list, salt, and path, including malformed inputs.

`authenticate_result` removes the earlier unconditional bound on the received word buffer. If its length differs from the expected lanes, the native function refuses before constructing a payload. Otherwise its existing length check derives the payload bound from `32 + 8 * lanes.val ≤ Usize.max`. This condition concerns the expected geometry. The installed shape arithmetic, role and key selection remain separate configuration obligations; this record does not claim to close them or the complete BASE verifier.

The other conditions are the existing `HashAgrees` interface and the expected domain, lane count, depth, and role-key pins. The intended native application uses a keyed salted-column profile. The code's legacy two-step hashing branch is outside this serial artifact. `authenticateR_v2` proves the connection to the previously verified salted-column model by definitional equality.

This record changes no Rust implementation. Replay with `bash replay.sh D102_TOOLS BUILT_FORMAL`. It obtains the exact published native sources from their pinned commit, reruns the two existing native fixtures, extracts the source afresh, checks extraction hashes, compiles the full five-module proof graph, and checks all reported axioms. The native byte-order control is documented in the prerequisite `zk60_cpu_merkle_authenticate` record; no new mutation result is claimed here.

Clean replay `a698e4fed6d7` passed: five freshly compiled modules, five standard-axiom reports including all three new theorems, and both unchanged native fixtures. The committed proof source matches the replay byte-for-byte. `EVIDENCE.json` records the receipt and source/log digests.
