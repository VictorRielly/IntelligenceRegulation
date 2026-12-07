# D109 implementation brief: the salted-leaf profile J v2 (for Gemini 4 Neon)

- **Decision:** D109, ruled by Victor on 2026-12-07 (`ZK60_DECISIONS.md`).
- **Implementer:** Gemini 4 Neon (Antigravity). Victor's words: "Have gemini 4 neon do all the implementation."
- **Reviewer:** Claude, the coordinator. Nothing merges or pushes before Claude's review.
- **Channel:** the coordination file `ops/zkp-mvp/RECOVERY_COORDINATION.md`. It is local and git-ignored.
  - Head each entry `Antigravity (Neon) <ISO time>:`.
  - Keep the active file under 200 lines.

## 0. The change in one paragraph

Today each committed column's Merkle leaf takes two hash queries:

```
d    = H_column(column bytes)        -- no salt
leaf = H_leaf(d || salt)
```

For a NEW profile version of J only, make it one query, with the salt first:

```
leaf = H_leaf(salt || column bytes)
```

Nothing else in the protocol changes. Every existing profile, including today's J (v1), must stay byte-identical.

## 1. Why

The privacy proof models each hash query as an oracle call whose inputs must come from a set fixed in advance (`FSModel.sep`). That set is capped at pts/2 (`JCausalFSSpec`). The unsalted column query breaks this for tower columns, because they are folded with Fiat–Shamir challenges. The set would need about 2^128 inputs per column.

With the salt inside the one leaf query, the model fits as written. It also saves one hash per column.

Evidence:
- `results/zk60_claude_seal_priv_20261207/RECORD.md`, obstruction 1, on branch `claude/seal-priv`.
- An independent review confirmed it on 2026-12-07.

This is not a known leak: the unsalted digest is never published. It is a gap in the proof, and D63 needs the proof.

## 2. Exact specification

1. **New leaf.** `leaf = blake3_keyed(K_leaf, salt[32] || col_bytes)`.
   - `col_bytes` is exactly the byte string today's column digest hashes: each Fp word as 8 little-endian bytes, canonical (< p), in the same order as `zkp-core/src/pcs.rs` `hash_columns_keyed` (`:200`) and `hash_column_keyed`.
   - The salt comes first.
2. **Key.** `K_leaf` is the leaf key of `HashTag::for_profile(<new profile string>)` (`zkp-core/src/hashtag.rs`).
   - The new leaf does not use the column key.
   - Node hashing, the transcript key and every other hash are unchanged.
3. **No legacy form.** The new leaf rule is refused under the legacy (unkeyed) rule, at construction. Keys keep it apart from nodes and the transcript.
4. **Selection.** Add an explicit leaf rule to the profile: `LeafRule::TwoStep`, the default and today's behaviour, and `LeafRule::SaltedColumn`.
   - Only the new J profile strings select `SaltedColumn`.
   - The commit path and the verifier's opening check must take the rule from the same profile object, the way they take the `HashTag` today, so neither side can forget it.
5. **Randomness.** Pads and salts are drawn in exactly today's order: in `commit_zk_owned_with`, pads then salts, before the backend offer. On the native tower path, keep the draw-stream note at `wide/row_fold/native.rs:700`. Only the hashing changes.
6. **Receipt.** Same fields, same sizes. An opened column still carries its words, its salt and its path.
7. **New profile strings.**
   - Bump the last version component of each J run-profile string, and of the block profile each one names (the CS-7 map).
   - Today's J run strings:
     - `hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1`
     - `hashline-zk-mr1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/2`
     - `hashline-zk-mr1/d55-commit-fork-join-run/dev-opt-in-d90-j31-01/v1/private-run-llama-3-8b-t128-lh24-w16b6j-dev01/2`
     
     All are in `hashline/src/private_block/run.rs` (about `:191`, `:343`, `:345`).
   - Add a command-line switch for v2 next to `--dev-w16b6j-public-content-only` (`token_io/classify_w16r2.rs:39`), following that switch's pattern.
   - List every new string and switch in your record. Claude confirms them before merge.

## 3. Code sites: every one must take the profile's leaf rule

Paths are under `ops/zkp-mvp/gpu-metal/`.

**Commit side:**
- `zkp-core/src/pcs.rs:821`: `commit_zk_owned_with`, where salted leaves are made from leaves × salts.
- `hashline/src/zk.rs:843`, `:873`.
- `wide/row_fold/native.rs:266`, `:707`: the native tower commit.
- GPU: `hashline/src/gpu/metal_kernels.metal:1268` `k_hash_cols` and its host caller.
  - Add a variant, for example `k_hash_cols_salted`, that reads each column's 32-byte salt and hashes `salt || column` under the leaf key.
  - CPU and GPU must give identical leaves.

**Verify side:**
- `zkp-core/src/pcs.rs:1332`.
- `hashline/src/zk.rs:1268`.
- `hashline/src/private_block/token_io.rs:1697`.
- `wide/row_fold/native.rs:817`.
- `multiproof/src/lib.rs:91-105` (`leaf(column_and_salt, tag)`).

**Account for every hit.** Run this from the repo root:

```
grep -rn 'salt_leaf\|hash_columns_keyed\|hash_column_keyed\|k_hash_cols' ops/zkp-mvp/gpu-metal --include='*.rs' --include='*.metal'
```

Record each hit in your record as one of: changed, test-only, or out of scope (with the reason).
- Say whether `hashline/src/pcs.rs` and `hashline/src/stable_weight_material.rs` lie on J's receipt path. Change them only if they do.
- `cubecl-spike` is out of scope.

## 4. Acceptance tests

1. **Byte identity for everything that exists.**
   - Every existing test and golden vector passes with ZERO edits to existing expected values.
   - Report the counts: passed, failed, ignored.
   - If any existing expected value would change, STOP and report.
2. **New unit tests,** in zkp-core and hashline:
   - The v2 leaf differs from the v1 leaf on the same column and salt.
   - The v2 leaf differs from a node hash on the same bytes.
   - `hashline/src/private_block/hash_domain_tests.rs`: extend its input-length table with the v2 leaf input (32 + 8·rows bytes, leaf key).
   - The legacy rule with `SaltedColumn` is refused.
   - Round trip under v2: commit, open, verify accepts.
   - Changing one salt byte, one column word, or one path node is refused.
   - A v1 receipt checked as v2 is refused, and a v2 receipt checked as v1 is refused.
3. **CPU/GPU parity on the Mac (Metal).** Under v2, at the same seed, commitments and receipts must be byte-identical.
   - This needs the GPU, which is shared with the frugal-lm agent.
   - Ask through Victor or the coordination file, and run it when the GPU is free.
4. **One end-to-end classify run at v2** (Shieldstral, T128), with verification.
   - Record the receipt size and SHA-256 next to a v1 run's.
   - Keep no receipt over about 100 MB: record its size and hash, then delete it.
5. **Timing (not required for merge).** One v1/v2 A/B, only on a quiet box. The Mac also runs frugal-lm training, so timings taken during it are noisy.

## 5. Lean (new files only; never edit an existing Lean file)

Do this part FIRST. Claude's privacy lane is waiting on it.

1. **`formal/ZK60Formal/ExecMerkleSalted.lean`.**
   - Define `saltedColLeaf (s : Dig) (col : List Fp) : Dig := H ⟨tag.leaf, s.toList ++ colBytes col⟩`, next to `ExecMerkle.lean`'s `colDigest` (`:55`) and `saltLeaf` (`:58`).
   - Add the executable opening-check twin and its equality-to-model theorems.
2. **`formal/ZK60Formal/Lib/SegmentRun/JHonest/ProverCommitSalted.lean`.**
   - `commitRowsWithS` is `commitRowsWith` (`JHonest/ProverCommit.lean:93-106`) with `saltLeaf H tag (colDigest H tag col) (salts i)` replaced by the single query `H ⟨tag.leaf, (salts i).toList ++ colBytes col⟩`.
   - Add `commitRowsS` and `openingS` as needed.
3. **A one-query `RootProg` twin**, `saltedColLeafP`, beside `colDigestP` / `saltLeafP` (`HonestShieldProgBase.lean:132-139`).
4. **Rust-to-Lean corpus.**
   - Extend `zkp-core/tests/lean_l5_export.rs` with v2 leaves and openings, including negative items.
   - A Lean check must accept every positive item byte for byte and refuse every negative one.
5. **Binding for the new leaf.** If H has no collisions, two equal v2 leaves have equal salts and equal column bytes.
   - This is a twin of the existing leaf-binding lemma; grep for the `saltLeaf` injectivity and binding lemmas.

**Lean rules** (the same for every lane):
- No `sorry`, `admit` or new `axiom`. Only `propext`, `Classical.choice` and `Quot.sound`. No `native_decide`.
- Never close an equation with `rfl` or `decide` across two different fold or recursion functions. That once cost 19.7 GiB and caused kernel deep recursion.
- Every new module exports `nonVacuitySpec` / `nonVacuity`.
- Scan each new name against the tree before committing.
- Gate with the Claude lanes' whole-tree gate script, run on your worktree with labels starting `agysalt`. Its local path is in the coordination file's D109 entry.

**Out of scope for this brief:**
- The privacy proof (Claude's privacy lane).
- Restating soundness and completeness for v2 (Claude's lanes, after v2 lands).
- Anything from J100 (D106).
- Any other protocol parameter.

## 6. Where and how to work

- **Branch and worktree.** Use branch `agy/salted-leaf-j2` in a new worktree `.agy-worktrees/salted-leaf-j2`, from `origin/perf/zk-batch-optimizations`.
- **Resource guard.** Every build, test and GPU run goes through it: `python3 scripts/zk60_resource_guard.py run --class {build,cpu,gpu} ... -- <cmd>`.
  - Use cargo with `--offline --locked` and two build jobs.
  - Never SIGKILL the guard.
  - Read `status` before any timing.
- **Disk.**
  - About 41 GiB is free. Heavy jobs wait under 40 GiB.
  - Reuse an existing Rust build directory rather than creating a fresh one.
  - Create no large files.
  - Victor said on 2026-12-07 not to delete old repository copies to free space. If space runs short, ask him.
- **Commits.**
  - Stage named paths only; never `git add -A` or `git add .`.
  - Author: `Victor Rielly <VictorRielly@users.noreply.github.com>`.
- **Public repository.**
  - No credentials, personal data or business wording.
  - No `/Users/` paths in committed files.
  - No agent names or timestamps in Lean file headers.
- **Do not push.** Claude merges and pushes after review and a CLEAN pre-push scan.
- **Do not touch** `codex-audit-*`, `scripts/logup_*_spike.py` or `src/manifest.rs`.

## 7. Order, and when to post

1. Lean model twins and the corpus format (section 5). Post "ready for Claude's review" as soon as they gate.
2. The Rust CPU path, commit and verify (sections 2–3), plus unit tests and byte identity (section 4, items 1–2). Post.
3. The Metal kernel and the parity check (section 4, item 3). Post.
4. The end-to-end classify run at v2 (section 4, item 4). Post.
5. Do not switch the installed app or the media service to v2 without Victor's go-ahead and Claude's review. D63's production rule applies to v2 too.

**Record:** `results/zk60_agy_salted_leaf_20261207/RECORD.md`. Include:
- commits;
- the grep account;
- test counts;
- gate-log SHA-256 and PASS lines;
- receipt sizes and hashes;
- the new profile strings.

**Stop and report, without working around it, if:**
- an existing golden vector would change;
- the receipt layout would have to change;
- any other protocol change seems necessary.
