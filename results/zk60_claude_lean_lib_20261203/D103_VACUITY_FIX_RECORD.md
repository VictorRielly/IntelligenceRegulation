# D103 vacuity fix: lane record (Lean lane, 2026-12-03)

## The finding

`ChainEnc It Q D` asks for a link `D → It → Q` with a left inverse (`ldec_link`), so the link is injective. The
model chain's items `PItem X M` (and `TItem X J M = PItem (X ⊕ J) M`) are infinite: the squeeze counter is a natural
number. Every probability statement (`prH`) needs `[Fintype Q]`. So no `ChainEnc (PItem ..) Q D` or
`ChainEnc (TItem ..) Q D` exists, and every theorem taking one as a hypothesis cannot be applied. Sol writes the
impossibility lemma; this lane does not.

## The trace (kernel level)

A Lean meta program (`#pchain_trace`, private lane directory) walks every constant reachable from a top through its
type and its proof (theorem bodies included: `ConstantInfo.value? (allowOpaque := true)`), over every constant declared
in a `ZK60Formal.*` module.

- No project constant has type `ChainEnc (PItem/TItem ..) ..`.
- The production tops reach none: R13 `shdP_honest_productionReadyL_compHooks` (24,877 constants reached),
  W16R2 `shdU1_honest_productionReadyL_compHooks_split` (24,989), `classify_productionReady_target` (1,107), J's
  `jrun_knowledge_inst` (3,593). The R13 and W16R2 tops reach `chainEncB` and `fs_code_chain_first_log`; J reaches
  `chainEncB`; `classify_productionReady_target` reaches no chain.
- The census: 74 project constants carry a `ChainEnc (PItem/TItem ..)` in their type, in 18 modules (FSOpening 19,
  FSTreeRbr 16, FSPath 4, FSPathRbr 4, FSChainRbr 4, FSWideRbr 4, FSCompose 4, FSPathBlock 3, FSComposeBlock 3,
  B6bFirstNest 3, B6bFirstPath 2, FSTreeD55 2, and one each in FSComposeZeroCheck, FSLogUp, FSPathSched,
  B6bFirstRound, Lib.IOPComponent, Lib.Fork).

## The fix

1. **Header notes.** Each of the 16 non-library modules above starts with a deprecation note: the reason, that no
   production top uses its chain theorems, and the replacement. No proof changed.
2. **`FSCodec.lean`** (new). A codec `PCodec X M It K` hashes protocol items into any chain item type, faithful on
   statements, messages and squeeze counters below `K`. A run of `n` rounds uses counters below `ctr w n`, so
   `ctr w n ≤ K` is all the bounds need; the code's `ItB L` with `UInt64` counters gives `K = 2^64`. The free chain
   `freeEnc` (oracle domain `Option (D × PItem X M)`, infinite, no probability taken on it) carries the existing
   deterministic lemmas (`vSumFrom_pHeadsW_le`, `chainAcceptsW_length`) to the codec's chain through `chain_view` and
   `vSumFrom_enc`, so they are reused, not restated.
   - `fs_codec_sound_of_rbrWideT`: the bound of `fs_chain_sound_of_rbrWideT` on any `C : ChainEnc It Q D`, through
     `chain_sound_wide_seq_step` (item-generic).
   - `fs_codec_sound_of_zcomposed`, `fs_codec_sound_of_zpath`: the path-wise forms on `ZComposed` and
     `trSum_zone_le` (both chain-free, unchanged).
3. **`FSTreeCodec.lean`** (new). The tree of chains (`Tree`) on a codec's chains: `AcceptsC`, `verOCC`, the join's
   head computed from the forks' code chains read back; `fs_tree_codec_sound`, the bound of `fs_tree_sound`, through
   `tree_sound_wide`. The existing deterministic tree lemmas apply to the read-back chains unchanged.
4. **Library.** `Lib.IOPComponent.fs_sound` and `Lib.fork_sound` are restated on the codec's chain (same names,
   same bounds). Their witnesses instantiate the code's chain: `bitChain` is `ZK60.Exec.chainEncB` on `QB 64`
   (unkeyed, empty domain string). `IOPComponent.nonVacuity`: the one-round component `bitIOP` with `bitCodec`
   (statement bit, message and squeeze as the code's absorbs and squeeze); its honest run (statement, message, one
   squeeze) is accepted. `Fork.nonVacuity`: the one-fork tree `bitTree` with `treeCodec`; the fork and the join, the
   join's head computed by the verifier, are accepted. The library holds no `ChainEnc (PItem/TItem ..)` theorem.

## Gates

- Whole tree (`cargo zk lean`, branch `claude/d103-vacuity-fix` on `c4dcc367d`): PASS. Build guard run
  `29a3455c31b3`; axioms `1b73c8adfdc8` (571 modules, 23,751 declarations, only `propext`, `Classical.choice`,
  `Quot.sound`; `FSCodec` and `FSTreeCodec` are in the scope through the `Lib/` imports), J5 `77bbd382b0d9`, J4
  `9bd78537524d`.
- No `sorry`. Name scan: 0 duplicate qualified names; one shared base name (`PCodec.steps` and `Tree.steps`,
  different namespaces).
- No `rfl` closes an equality between two different fold functions (the witnesses' `rfl`s evaluate one fold on a
  concrete list).
- Kernel re-trace (types and proofs): the only constant of type `ChainEnc (PItem/TItem ..)` is `freeEnc`, on the
  infinite domain `Option (D × PItem X M)`, used only by deterministic lemmas, never under `prH`. `Lib.IOPComponent.fs_sound`,
  `Lib.fork_sound`, `fs_codec_sound_of_rbrWideT`, `fs_codec_sound_of_zcomposed`, `fs_codec_sound_of_zpath` and
  `Tree.fs_tree_codec_sound` take no `ChainEnc (PItem/TItem ..)` hypothesis.
- The witnesses compile as part of the build. The D103 v4 witness check runs at integration (the branch carries the
  older checker).

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- The fix removes the impossible hypothesis: items are hashed through a codec `PCodec X M It K` into any
  `ChainEnc It Q D`, and the codec only has to read squeeze counters back below `K`. With `It := ItB L` (finite) and
  `chainEncB`, the chain has an instance; the library witnesses build one (`bitCodec`, `bitChain`).
- **Limit to keep in view:** `PCodec` still requires `enc` to be injective on all statements `X` and messages `M`
  (`view_stmt`, `view_msg`). Into a finite `ItB L` that is possible only when `X` and `M` are bounded types. The
  witnesses use `X := Bool`, `M := Unit`; they show the theorems can be applied, not yet that they apply at the code's
  real statement and message types. Next step before relying on the path-wise theorem for J's budget: a codec instance
  at the real types (bounded byte strings of the code's statement and message sizes into `ItB L` with `L` large
  enough), as a witness.
- Integration: this branch is based on `c4dcc367d`; it is gated with the merged D103 v4 checker on an integration commit
  before merging.

## Review items (branch `claude/d103-witness-apps` on `e21f6f2c0`)

1. **The main theorems applied on the fixtures** (Sol, 13:44:21Z). `IOPComponent.fs_sound_fixture`: `fs_sound` on
   `bitIOP`, `bitCodec`, `bitChain`, the zero-query prover `bitProver` (`.ret`, so `A.Bounded 0`), `εmax = 0`.
   `Fork.fork_sound_fixture`: `fork_sound` on `bitTree`, `bitTreeComp`, `treeCodec`, `bitChain`, `Lg x := x = true`,
   the zero-query prover `bitTreeProver`; `hstart` is `⟨0, _, hx⟩` (a false trunk dooms fork `0`) and `hhand` passes
   the fork's doom to the join (both states read the trunk bit).
2. **A codec at the code's statement and message types** (coordinator). `FSCodecBytes.lean` (new): `bytesCodec Ls Lm L`
   hashes statements of at most `Ls` bytes and messages of at most `Lm` bytes as the code's absorbs (labels `"s"`,
   `"m"`) into `ItB L`, squeeze counters as the code's squeezes, faithful on all of them below `2^64` (side conditions
   `49 + Ls ≤ L`, `49 + Lm ≤ L`, `47 ≤ L`, `Ls, Lm < 2^64`). `jBytesCodec` is the instance at the production frame size
   `L = 2^20` (`JRunInst.lean`: `2^20 ≤ Lq`), statements and messages of at most `2^20 - 49` bytes; `jBytesChain` is
   `chainEncB` on `QB (2^20)`. `IOPComponent.fs_sound_bytes_fixture` applies `fs_sound` at those types (a 32-byte
   statement, a 1024-byte message, zero queries).

Gates: `cargo zk lean` (D103 v4 checker) PASS: source 817 modules, no placeholders; build `d8afa729647b`; NONVACUITY OK
`c9a6bc8b598a`; AXIOMS OK `203ac7bc7bb5` (572 modules, 23,774 declarations, only the three allowed), J4 `f4c971d6886d`,
J5 `07ea0cfdd8c5`. Name scan: 0 duplicates, 0 base-name hits for the new names.

## J's first-rung accounting on the code chain (branch `claude/d103-j-first-codec` on `479688312`)

`FSPathCodec.lean` (new):
- `fs_codec_sound_schedP_path`: `FSPathSched.lean`'s schedule theorem on `fs_codec_sound_of_zpath` (a schedule of
  `SubProtP` sub-protocols hashed through a codec on any chain).
- `card_Dig` (the code's digests have `2^256` elements), `collBound_card_eq`, and `path_first_le_target`:
  `q·2^-100 + (εZone8B + εb + εj) + collisions ≤ εsTarget q` for `T ≤ 2^76`, from `zone_block_first_le`
  (`412/2^110 ≈ 2^-101.31`).
- `fs_codec_path_run_first_target`: a run with every round error at most `2^-100`, zone charges along every
  transcript at most `εZone8B + εb + εj` (`εb ≤ 23/2^108`, `εj ≤ 9/2^108`), digests of `2^256` elements,
  `ℓW + 1 ≤ 2^75`: probability at most `εsTarget q` for every `q ≤ 2^75`, on a real chain.
- `fs_codec_path_run_first_target_J`: the same at the code's types (`jBytesCodec`, `jBytesChain` = `chainEncB` on
  `QB (2^20)`, `ZK60.Exec.Dig`).
- `fs_codec_path_run_first_target_J_witness`: the J theorem applied with every premise proved (the one-round schedule
  `[emptyClaimP]`, one zone, zero first-rung terms, the zero-query prover).

Scope (Sol, 14:24Z): this is the code-chain theorem at code-sized types; the deployed J schedule `cs`, the transcript
bridge to the codec, and the zone premises (`hpath`, hand-off, frame) and round bounds on the deployed J transcript
remain premises, as in `FSPathBlock.lean`.

Gates: `cargo zk lean` (v4) PASS: source 818 modules; build `174e3dc67a4e`; NONVACUITY OK `3279075bdbc7`; AXIOMS OK
`98d2650eeb1f` (573 modules, 23,789 declarations, only the three allowed); J4 `9a91a84f7fd2`, J5 `3da22027b584`. Name
scan: 0 duplicates, 0 base-name hits.
