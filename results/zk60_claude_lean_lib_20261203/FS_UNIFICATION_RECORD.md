# D102 step 3: FS unification (record)

Lane: Claude Lean lane s3, branch `claude/lean-lib-s3`. Plan: `docs/zkmatrix-poc/ZK60_D102_LEAN_COMPONENTS.md` §1.4,
§3.2, §4 row 3. Every claim below is about the committed source and the gate records named here.

## The finding that shaped the step

The seven chain theorems of §1.4 contain only **four independent hash-chain (fresh-hit) proofs**: `chain_sound`
(`FSChain.lean`), `chain_sound_wide` (`FSWide.lean`), `chain_sound_wide_seq_step` (`FSPathWide.lean`; `_seq` was
already its corollary) and `tree_sound_wide` (`FSTree.lean`). Every protocol-level theorem (round-by-round, zones,
schedules, the code chain, the codec chain, the tree) is a lift onto one of the four. The unification is therefore one
item-level theorem that is both path-wise and multi-chain.

## Sub-steps

| Sub-step | Module | Main declarations | Error term (D103) |
|---|---|---|---|
| 3.1 | `Lib/FSChainHit.lean` | `wideHitP_prob_le_pos` (widths read off the log, a charge per position) | `B`, any bound on `Σ_{t<T} gpos f (log) t`; `T·ε` at a constant charge (`gposSum_const_le`) |
| 3.2 | `Lib/FSChain.lean` | **`chain_sound_sched`**; `chain_sound_one`, `chain_sound_tree` | `q·εmax + B + collBound (q + v) D + collBound (q + v + 1) D` |
| 3.3 | `Lib/FSChainCompat.lean`; `FSTree.lean`, `FSTreeRbr.lean` | the corollaries below; `tree_sound_wide` retired in place | the originals' |
| 3.4 | `Lib/FSChainTree.lean` | **`tree_codec_sound_pos`**, **`fork_sound_pos`** | `forkErrPos D ℓT q εmax Bt = q·εmax + Bt + collBound (q + ℓT) D + collBound (q + ℓT + 1) D`, `Bt = Σ_k Σ_i err_{fk k} i + Σ_i err_{jn} i` |

`chain_sound_sched`: a prover with at most `q` queries, then any verifier `V` with at most `v`, hashing a family of
chains (forks and joins; the family may read the oracle); branch steps read off the traced path; per-step errors
`e τ it ≤ εmax`; the verifier's own positions charged through a reader `rd` of its log (`hrd`: the chain it names is
logged before the query and ends at its digest; `hB`: the reader's charges sum to at most `B`).

## Coverage (old statement → corollary, exact statement, namespace `ZK60.Lib.FSCompat` unless noted)

| Old theorem (module) | Route |
|---|---|
| `wideHit_prob_le` (FSWide), `wideHit_prob_le_pos` (FSPathWide), `wideHitP_prob_le` (FSTree) | `wideHitP_prob_le_pos` |
| `chain_sound` (FSChain) | `chain_sound_one`, single-item steps (`oneSteps`), error `k/|D|` (`escapes_oneSteps_le`) |
| `chain_sound_wide` (FSWide) | `chain_sound_one`, constant error, `B = ℓ·ε` |
| `chain_sound_wide_seq`, `chain_sound_wide_seq_step` (FSPathWide) | `chain_sound_one` (the latter is it) |
| `tree_sound_wide` (FSTree) | `chain_sound_tree`; **retired in place**: `ZK60.Sound.tree_sound_wide` now lives in `FSTreeRbr.lean` as this one line |
| `fs_chain_sound_of_rbrWideT` (FSPathRbr) | `FSCodec.lean`'s `fs_codec_sound_of_rbrWideT` (the real chain) through the identity codec |
| `fs_chain_sound_of_rbr_wide` (FSWideRbr) | the corollary above at a constant error, `B = n·ε ≤ (ℓW + 1)·ε` |
| `fs_code_chain_ever`, `fs_code_chain_sound_sched` (ExecComposeFS) | their proofs with `chain_sound_wide` replaced by the corollary |
| `Tree.fs_tree_sound` (FSTreeRbr) | its own proof, which now runs through `chain_sound_sched` (via the retired `tree_sound_wide`) |

Round-by-round notions as `RbrWideT`: `rbrWide_iff_rbrWideT`, `rbrSound_rbrWideT`, `composed_rbrWideT`,
`zcomposed_rbrWideT`, `codeRbr_hround` (`CodeRbr` is the one theorem's step hypothesis on code-item chains),
`iop_rbrWideT`. Schedules: `sched_rbrWideT` (`SubProt`), `schedP_rbrWideT` (`SubProtP`), `csub_hround` (`CSub`),
the tree as the chain family of `chain_sound_sched`.

The legacy `ChainEnc (PItem ..)` / `ChainEnc (TItem ..)` forms (vacuous, D103) are kept only as corollaries with their
statements verbatim, derived from the real chain; no new statement takes such a premise (the identity-codec step is a
local `have`; `tree_vSum_le` is stated on the free chain `freeEnc`, which is deterministic and carries no probability).

## Declarations that changed module

- `ZK60.Sound.tree_sound_wide`: from `FSTree.lean` to `FSTreeRbr.lean` (same name, same statement). `FSTreeRbr.lean`
  now imports `ZK60Formal.Lib.FSChain`. The only users are `FSTreeRbr.lean` (`Tree.fs_tree_sound`) and
  `FSTreeCodec.lean` (`Tree.fs_tree_codec_sound`), which already imports `FSTreeRbr`; the only other importer of
  `FSTree` is `Lib/FSChainHit.lean`, which does not use it. **A client that imports only `FSTree` now gets
  `tree_sound_wide` from `FSTreeRbr` (or from the root `ZK60Formal`).** No other declaration moved.
- The `FSCompat` aliases keep the legacy binder order, implicit binders included (Astra's review, 2026-12-04): checked
  by `#check @` of each alias against its original (`tree_sound_wide`: `{It Q D B}` before the instances;
  `fs_chain_sound_of_rbr_wide`: `{n w hasMsg m₀}` before the instances; `fs_tree_sound`: `(T)` before `{Q}`).

## Caveat (3.4)

The query-free term of `tree_codec_sound_pos` / `fork_sound_pos` sums the round errors along every verifier chain (all
forks and the join); it is not the tighter hand-off-path sum (the doomed fork and the join only), which would need a
cross-chain zone state. It replaces the coarse `ℓT·ε`.

## Gates

- 3.1 + 3.2 (one gate, same tree; commits `e9fc4d069`, `d80d51d97`): zk lean PASSED, checker records
  `lean-1796376106-78102`: build `49f384b6dc42`, nonvacuity `aca28215ec86` (19 witnesses), axioms `c907bdbad08f`
  (586 modules, 24,335 declarations, only `propext` / `Classical.choice` / `Quot.sound`).
- 3.3 + 3.4 (one gate, same tree, after the binder-order fix): zk lean PASSED, checker records
  `lean-1796380700-31527`: build `624cbb254d3d`, nonvacuity `6ba2beb074a7` (21 witnesses, including
  `FSChainCompat` and `FSChainTree`), axioms `7414ca04be21` (588 modules, 24,428 declarations, only `propext` /
  `Classical.choice` / `Quot.sound`), J4 corpus axioms `4b8d56a063ca`, J5 `723c2e68c02f`. Name scan: 0 duplicates.
  `#check @` of all 15 alias/original pairs identical (binder order and instance names included).

## Remaining plan

- Retire the other duplicated proofs once their consumers may import the master: `chain_sound_wide_seq_step` and
  `_seq` (consumers `FSCodec`, `CountW16Chain`, `CountW16ChainStep`, `ZoneCodeWide`, `B6bFirstPath`, outside this
  lane), `chain_sound_wide` and `chain_sound` (consumers upstream of the master: `FSWideRbr`, `FSChainRbr`,
  `ExecComposeFS`, `ExtractW16Chain`; their lift theorems would move downstream first), and the three hit lemmas.
  Coordinator's ruling 2026-12-04: not in this step.
- A hand-off-path tree bound (zones across chains), if a profile needs it.
- An `FSChannel` (`Lib/Transcript.lean`) form of `tree_codec_sound_pos`, taking the codec and the chain as one channel.
