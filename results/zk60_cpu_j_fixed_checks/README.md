# J block entry, functional count and exit checks

This proposed serial Rust slice checks the fixed conditions around a J block's
interior. It changes no deployed verifier. The reference is native revision
`a156784412119eb19ebdbed4b1b42abf9bb28bc7`; the relevant source files are unchanged
at this record's base, `ac05f16b3`.

`native_block_entry_installed` proves an equivalence with the installed
`jBlockVerifyR lrV2`, using `blockTailR lrV2` and its `towerStepR lrV2`.
`native_block_entryR` gives the same equivalence for any leaf rule. Both reuse
the exact original entry checks and representation conditions. The older
`native_block_entry` theorem for `jBlockVerify` is retained.

In each case,
the block accepts exactly when the extracted entry check accepts, compact bytes
are present, and the unchanged interior accepts those bytes. Entry checks cover
revision 2, the supplied parameter-validation result, compact-opening presence,
all three empty fields of both legacy openings, every mask path's length, and
the supplied tower-construction result. `paths_run` also preserves the index of
the first rejected column, including empty lists and refusals at the final column.

`count_after_installed_loop` consumes the **same native output and model equality**
returned by `installed_table_stage_run`. It retains that output's accumulator,
records and transcript, and proves that the native count accepts exactly when
`(acc.fs ++ acc.hostFs).length = P.nFunctionals`. The serial comparison uses
subtraction after checking the first length, so no addition can wrap. The shipped
`argument_with_inner` performs this check after appending hosted functionals and
before returning to mask verification.

`finish_for_block` proves that both sequential IO claim lists are empty and all
32 bytes of the computed transcript-position tag equal the receipt's trailer.
The claim check is inside `jBlockVerify`; the tag comparison is the immediately
following guard in `J.Run.blockStep`. This proves equality of the position tags,
not equality of the full transcript states.

The native results preserve the first rejected check and the mask-column index.
They use a small error enumeration. Rendering the original diagnostic strings,
including the particular parameter-validation failure, is outside this slice.

## Interfaces still supplied by the caller

| Interface | What closes it |
|---|---|
| Profile flag | Connect the trusted shape's `revision2` to `J.revision2`, including that revision 2 enables compact openings. |
| Parameter validation | Connect the shape/layout/public-block checks to `P.preChecks`, preserving their own refusal order. |
| Decoded opening projections | Supply the actual three list lengths for A/H, compact presence, and the ordered mask-path lengths; `OpeningRep` and `pathsRep` state this representation. Frame decoding is separate work. |
| Mask depth | Connect the trusted `MASK_PATH_LEN` to `P.maskPath`; no receipt selects this value. |
| Tower construction | Connect the configuration constructor's result to `J.towerOk`. The tower's verification remains inside the unchanged interior. |
| Position tag | Compute the supplied actual digest from the verifier's resulting transcript, and decode the expected digest from the same frame. `DigestRep` states byte representation only. |
| Ordered slot loop | Supply its existing `modelRun = jSlotsLoop` theorem and the actual successful native result. The count theorem derives the accumulator lengths internally. |

These adapters are not assumptions that a check passed. Every supplied false
result and every represented malformed length has a modeled refusal. The slot,
mask, tower, hashing, complete frame and whole-run correspondences remain separate.

## Replay

Use the pinned D102 tools, a built Lean 4.34.1 formal tree, and successful scratch
directories from the published routed-step, instances, ordered-loop, table and
installed-builder-loop replays:

```sh
bash results/zk60_cpu_j_fixed_checks/replay.sh \
  D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES INSTALLED_LOOP
```

The replay checks native/model/tool pins, regenerates both extracted Lean modules,
compares their hashes, checks the five proof modules and their axiom reports, and
runs four Rust tests. Two additional extractions deliberately reverse the path
comparison and stop the digest comparison at byte 31. Each must fail its intended
Lean loop proof; an extraction, resource or hash mismatch alone is not counted.
A third proof control replaces the rule-specific tail's tower step by the older
one; the exact installed block cut must reject that substitution. Failed
diagnostics stay separate from accepted proof reports. All inputs to the Rust
tests are synthetic public values.

Clean replay `2a3ce4d6400e` passed both extraction hashes, all 20 reports with only
the three standard Lean axioms, four Rust tests and both negative proof controls.
The guarded macOS arm64 run took 29 seconds and peaked at 3.93 GiB sampled RSS.

The installed-rule extension passed clean replay `1d38d19d8501` on 2026-12-20:
both unchanged extraction hashes, 24 standard-axiom reports, four Rust tests
and all three proof controls, including the wrong tower-step substitution.
The plain-PATH replay took 36 seconds and sampled 4.04 GiB peak RSS. No native
source or original theorem changed in this extension.
