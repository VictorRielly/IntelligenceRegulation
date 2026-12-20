# J v2 block frame reader

The proposed Rust slice reads a complete interior J v2 block. It checks the
verifier's extent and run header, reads the A, H, and M roots and ordered slot
proofs, restores and reads M, and reads the length and bytes of the compact A/H
tower. It then checks that the restored M reader has no bytes left, reads all
32 bytes of the expected end marker, refuses trailing frame bytes, and validates
the decoded shape. The header uses the verifier's run binding, block index and
starting position tag. [Proposed Rust envelope](rust/envelope.rs) · [Proposed Rust body](rust/body.rs)

`native_decodes_frame` gives the same success or refusal as `jDecode` on
every modeled input at the verifier-owned geometry. On success the theorem
relates the entire `JFrame` and every byte of its expected end marker.
`native_installed_frame` relates the resulting verifier core, tower bytes
and marker to `jDecFrame` at block `k < 26`, with index `k + 1`, total 28,
the installed revision selector and the rule-`lrV2` expansion. The source
retains its own refusal order and diagnostic strings. At the model interface
all refusals are compared as `none`, since the model groups some source
diagnostics differently. [Frame theorem](lean/FrameDecode.lean) · [Installed interface](lean/FrameInstalled.lean)

The theorem uses the installed layout correspondence `FrameLayoutModels` and
the verifier's matching slot and term schedules. The `MaskExpansionModels`
interface is closed by relating the retained-column expander in
`multiproof/src/retained.rs` to `expandR lrV2` for the verifier's selected tag
and geometry. Its correspondence covers exact restored bytes or the error at
the decoded M root and compact input, plus the restored extent bound.
This record covers the subsequent mask and tower byte reads. The block verifier
compares the expected marker with the marker it computes from the final
transcript. [Expansion interface](lean/FrameRestore.lean) · [Block position marker](../zk60_cpu_j_position/README.md)

## Source correspondence

The Rust slice follows `BlockFrame::limit`, `header`, `BlockFrame::decode`
and `validates` from `wire/joint.rs`, `read_mask_and_tower` from
`wire/compact.rs`, and the reads in `wire.rs`. The extraction uses the
earlier proved serial vector and column readers, explicit slot and validation
loops, and helper functions that expose an updating cursor. The retained
opening reads follow `Opening::decode` up to its expansion call and for the
copy into the restored buffer. This is a source correspondence for the
extracted Rust slice. [Pinned production files](PINS.json) · [Earlier field readers](../zk60_wire_field_reader/README.md)

## Replay

On an Apple-silicon Mac, use the pinned D102 tool directory and the built formal
tree with Lean 4.34.1. The replay uses those compiled dependencies and keeps
new artifacts in a temporary directory. It checks the native, formal and
translator pins, runs the five Rust fixtures, checks both regenerated
extraction hashes, and compiles and audits the positive Lean theorems.
[Toolchain preparation](../zk60_agy_d102c_spike_20261203/README.md) · [Replay script](replay.sh)

```sh
bash results/zk60_cpu_j_block_frame/replay.sh /path/to/d102-aeneas-spike /path/to/built/formal
```

The three new Rust fixtures cover frame contents, representative refusal
order, noncanonical field words, restored-byte consumption, and the trailer.
Two independently re-extracted variants deliberately change the Rust. One
returns H in place of M and the other passes H to the retained expander.
Those checks must fail in their named theorems. Their diagnostic logs are
stored separately from the positive axiom reports. The functional proofs
use the pinned Charon/Aeneas translation and concrete Rust library models.
[Native fixtures](rust/frame_tests.rs) · [Negative controls](negative.py) · [Rust library models](lean/FrameFunsExternal.lean)

Replay `224bac2961dd` checked both extraction files, five Rust fixtures and
42 positive axiom reports. The positive reports contain only `propext`,
`Classical.choice` and `Quot.sound`. Both negative controls were rejected
in their named theorems.
