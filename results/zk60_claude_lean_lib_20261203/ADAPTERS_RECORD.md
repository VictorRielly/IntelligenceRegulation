# D102 step 2, foundation adapters: lane record (Lean lane, 2026-12-03)

Rule (`ZK60_D102_LEAN_COMPONENTS.md` §4): an existing lemma becomes a component instance with its proof unchanged; the
old theorem keeps its name and statement as a one-line corollary of the instance. Each component has its error term as
a function of its parameters (D103) and a witness that applies its main theorem (Sol's rule).

## Sub-step 1: the plain sumcheck (branch `claude/lib-adapters-sumcheck` from `41d1c2709`)

- `Lib/Sumcheck.lean` (new). Moved here unchanged from `FSComposeBlock.lean` (same names, namespace `ZK60.Sound`):
  `chalTr`, `rbrWide_of_rbrSound`, `scStW`, and the proof of `sumcheck_rbrWide_code` (as
  `sumcheck_rbrWide_code_proof`).
- **`sumcheckIOP`**: `n` rounds of one `challenge_fp2` squeeze, the round polynomial as the message; the claim (`f`
  outside the degree promise, or `C = Σ f`); the state `scStW`; the verifier `scAccept` (the code's
  `zkp_core::sumcheck::verify` with its terminal check) read through `chalTr`; per-round error
  **`sumcheckErr |F| d p = d/|F|·(1 + p/2^128)²`** (D103); `sumcheckIOP_budget_total`: `n·sumcheckErr`.
- `FSComposeBlock.lean`'s **`sumcheck_rbrWide_code`** keeps its name and statement: `⟨(sumcheckIOP hd ι stmt d₀).rbr.round⟩`.
- Witness: `GF4 = GaloisField 2 2`, degree 1, one variable, `f = 0`, claim `0`. `gfSumcheck_accepts`: the honest
  one-round transcript is accepted at every challenge digest (`Sumcheck.nonVacuity`). `sumcheck_fs_sound_fixture`
  applies `IOPComponent.fs_sound` through `finCodec` (new in `FSCodecBytes.lean`: small finite types as one-byte
  absorbs) on `bitChainDg` (the code's chain `chainEncB` on `QB 64`, read with `Dg` digests through
  `ChainEnc.mapD`, new in `FSCodecBytes.lean`).
- Also: `card_Dig` moved unchanged from `FSPathCodec.lean` to `FSCodecBytes.lean`; two deprecated `dif_pos` uses in
  `FSCodecBytes.lean` replaced.
- Gates: `cargo zk lean` (D103 v4) PASS: source 820 modules; build `270362ce941e`; NONVACUITY OK `5a3a91d82a05` (8
  owned, typed witnesses); AXIOMS OK `17b2cac18ef9` (575 modules, 23,898 declarations, only the three allowed); J4
  `ab1b077c140f`, J5 `ef915a892212`. Name scan: 0 duplicates, 0 base-name hits.
