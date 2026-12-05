# KeySep deployed-constant check, profile J (`w16b6j-dev-v1`)

Date: 2026-12-05. Read-only check; nothing in the prover or the Lean tree was changed.
Re-run: `python3 -I keysep_check.py` (pure Python, no dependencies; output saved in
`keysep_check_output.txt`).

## What was checked

KeySep (coordinator ruling 2026-12-05T08:05:30Z): every Merkle hash key the verifier's decoders use
(the mask tag's `col`/`leaf`/`node`, the stage tags, the tower's tags) lies outside the set Ks of
transcript keys (the run transcript key, `kOpen`, `kJoint`, any hand-off key). The Lean-side form
is `HonestShieldZKVis.lean:495 KeySep tag key`. Distinctness is NOT provable in Lean (the keys are
`blake3::derive_key` outputs), so the computed check below is the evidence.

Paths are relative to `ops/zkp-mvp/gpu-metal/` unless stated.

## Step 1: every key, its context, its profile input

Key rule: `zkp-core/src/hashtag.rs:95-98`, `HashTag::for_profile(p)` gives four keys
`blake3::derive_key(CTX_x, p.as_bytes())` for x in transcript, column, leaf, node. Contexts
(`hashtag.rs:47-53`), pinned by a test at `hashtag.rs:227-230`:

| role | context string |
|---|---|
| transcript | `hashline-zk-mr1 2026-09-20 fiat-shamir transcript` |
| column | `hashline-zk-mr1 2026-09-20 pcs column digest` |
| leaf | `hashline-zk-mr1 2026-09-20 pcs salted merkle leaf` |
| node | `hashline-zk-mr1 2026-09-20 pcs merkle inner node` |

Profile bytes at J. The classifier joint run (`RUN_PROFILE_CLASSIFY_W16B6J_SHIELD_T128_DEV`,
`hashline/src/private_block/run.rs:191`) is paired with the block shape `W16B6B_SHIELD_T128_H24_V2`
(`hashline/src/private_block/token_io/classify.rs:382`), profile string
`hashline-zk-mr1/private-block-shieldstral-3b-t128-lh24-w16b6b/2` (`hashline/src/private_block/shape.rs:306`).
The 8B J run (`run.rs:343`, block chosen at `run.rs:392`) uses block
`hashline-zk-mr1/private-block-llama-3-8b-t128-lh24-w16b6b-dev/2` (`shape.rs:312`); it is checked too.

Ks (transcript keys):

1. **Run key** = transcript key of the BLOCK shape's tag. `protocol.rs:98-103` (`tagged_transcript`:
   `sh.hash_tag().transcript_key()`, the run profile string is only the transcript DOMAIN, not a key
   input); `shape.rs:2412-2427` (`hash_tag` = `HashTag::for_profile(self.profile)`); measured by the
   test at `hashline/src/private_block/s24_tests.rs` step (4). Profile input: the block profile above.
2. **kOpen** = transcript key of `for_profile(OPENING_PROFILE)`, `OPENING_PROFILE =
   hashline-zk-mr1/b6b-wide-opening-dev-only/1` (`wide/row_fold/native.rs:32`); used at `native.rs:577-579`,
   `wide/row_fold/native/source.rs:282-286` (outer anchor), `wide/row_fold/native/tower.rs:597-599` (tower plan).
3. **kJoint** = transcript key of `for_profile(JOINT_OPENING)`, `JOINT_OPENING =
   hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1` (`wide/row_fold/native/tower/joint.rs:13`);
   used at `joint.rs:120-122`.
4. **Hand-off keys**: none beyond 1-3. The outer-anchor / joint hand-offs absorb the run key as DATA
   (`source.rs:274,287` `b"b6b-outer-profile-key"`; `joint.rs:122` `b"joint-classifier-outer-key"`) and then
   rekey into kOpen / kJoint. No other `Transcript::new_tagged` with a derived key occurs in the non-test
   verifier path (the remaining hits are fixed-key test or fixture constructors: `joint_boundary.rs:927`,
   `j5_wire_drift.rs:92`, `slot_ir_accuracy.rs:1247`, `j5_block_fixture.rs:90`, `j5_tower_export.rs:361`).

Merkle / stage / tower tag keys (column, leaf, node; 30 keys):

- **Block / mask / stage tag** (`V.maskTag`, endpoint, IN/OUT, boundary stages): `sh.hash_tag()` of the block
  shape, columns/leaf/node keys (`hashline/src/private_block/wire/compact.rs:49-89`,
  `token_io/classify_joint_run.rs:32`, `token_io/compact_wire/joint.rs:54,88`, `zk.rs:842-844,1268-1269`).
  Profile = the block profile (same string as the run key's input, different context).
- **Wide-opening role tags** (the tower's `V.tags r`, source/switch/joint openings):
  `Role::tag` = `for_profile("<OPENING_PROFILE>/<role>")` (`wide/row_fold/native.rs:346-358`), roles
  `source-a, source-h, source-joint-classifier-boundary, switch-w2, switch-w3, switch-w4, switch-base-mask`
  (7 roles x 3 = 21 keys); used at `native.rs:694-710, 747-751, 809-818`. The same `source-h` string is used at
  `hashline/src/gpu/metal_wide_commit.rs:1328`.
- Also included conservatively: column/leaf/node keys of the bare `OPENING_PROFILE` and `JOINT_OPENING` profiles
  (6 keys; not found used as Merkle tags, included so the check cannot miss them).
- Extras (never used as keys, checked for forward safety): the 7 role transcript keys and the four keys each J run
  profile string would derive (`s24_tests.rs` forward guard).

I found no key or context I could not locate. One reading note: the Lean `V.tags r` and the executable's
role tags are matched by the roles above; I did not re-derive the Lean-to-Rust correspondence of each `r`
beyond the source citations.

## Step 2: validation of the Python BLAKE3

All PASS (see `keysep_check_output.txt`):

- official empty-input vectors: `hash`, `keyed_hash` (key `whats the Elvish word for friend`) and `derive_key`
  (context `BLAKE3 2019-12-27 16:29:52 test vectors context`) all match the published values
  (`af1349b9...3262`, `92b2b756...0d26`, `2cc39783...0d7d`). Source of these values: the official BLAKE3
  `test_vectors.json`, not found offline in the repo, written from the published vector; they matched
  independently of the repo pins below.
- the repo's eight pinned keys, `zkp-core/src/hashtag.rs:188-196` (profiles `private-block-rung-g-t24-dev/1` and
  `private-block-m125/1`, all four roles each): all eight match byte for byte.
- limit: only single-chunk inputs (< 1024 B) are exercised, which is all that every context and profile string
  here needs; multi-chunk trees are implemented but not validated.

## Step 3: results (Shieldstral J instance; the 8B J instance gave the same verdicts)

Shieldstral instance: 44 keys derived (Ks 3, Merkle/tower/stage tags 30, unused extras 11): pairwise
distinct: yes; any Merkle/tower/stage tag key equal to a Ks key: none. The 8B instance: same, 44 keys, distinct,
no overlap; also no key of one instance's Ks equals the other's tag keys.

Ks keys (public constants, derived from public strings):

| key | Shieldstral instance | 8B instance |
|---|---|---|
| run (block transcript) | `47a25092777ee7a70d693d0ed6992f0a992cec1d00a00173713bd63c7187fff0` | `e09d39b0b8b9da10c14f539d90d6e4f161c47c31502f53fffd5f88ffb1033f3c` |
| kOpen | `089d0793a57efbf9337a7f573c524a705b3a9f622da9adb55ea16b42e8adb236` | same |
| kJoint | `c541b56bbd99baac81f36e23d5873a2de9263649c35c42737f6292bef76fc083` | same |

Block tag keys, Shieldstral: column `bf5bf79c...637f`, leaf `c2064efe...4286`, node `018377da...f924`
(full values and all 30 tag keys in `keysep_check_output.txt`). All of these are public: functions of the public
context strings and public profile strings in the source; no secret or owner-private value is involved.

Structural vs computed: the four contexts are pairwise different strings, so distinctness of the same profile's
four keys is structural up to a BLAKE3 `derive_key` collision (negligible; the repo pins this at
`hashtag.rs:227-232`). Across different profiles (run vs opening vs joint vs roles) distinctness is not structural
at all (different profile INPUTS under the same contexts) and is only evidenced by the computed comparison.
It is not provable in Lean, as the coordinator ruling states.

## Verdict

KeySep HOLDS at J's deployed constants: 3 Ks keys, 30 Merkle/tower/stage tag keys, all pairwise distinct, no tag
key in Ks, for both J instances. Scope: the keys located in the non-test source at the cited lines; a verifier path
I did not find would not be covered.

## Files

- `keysep_check.py`: the check
- `keysep_check_output.txt`: its output
- `README.md`: this file
