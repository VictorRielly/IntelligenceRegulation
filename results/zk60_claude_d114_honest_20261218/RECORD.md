# D114 limit 5: an accepted honest receipt exists at the production-shaped run, 2026-12-18

Written by a Claude lane (the coordinator), at Victor's go-ahead. Base: `7967f6bdf`. Branch: `claude/d114-honest`.

New file: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdHonestS.lean`, plus its root import. No other Lean file changed.

## What is proved

- `prod_honest_receipt`: for EVERY admissible input of `prodRunS` there are an oracle and prover coins at which the
  verifier accepts the honest prover's receipt, the statement carries the model's public output, and both commitments open
  to the input and the hidden output. It is the sealed completeness (`ProdSealS.sealSUV15_atProd`) with its error `2^-40`
  below `1`.
- `prod_honest_receipt_two`: in particular for the two different inputs `prodTokA` and `prodTokB`.

GPT Astra had checked the same argument for `prodTokA` (acceptance only) in a scratch file while reviewing the limits; this
file states it for every admissible input and keeps the output and opening facts.

## What is not

- Which oracle or coins: the theorem says they exist. No receipt is computed in Lean.
- Anything about the running code's hash or randomness: the theorem is in the model with a random-oracle hash and ideal
  prover coins, not about BLAKE3 or the seed expander.
- An input the model refuses: the theorem is for admissible inputs only.
- Anything at the production weights: `prodRunS` has synthetic weights. The evidence there is the external certificate and
  one honest production receipt made and accepted by the Rust (testing, not proof).

## Checks

| Check | Result |
|---|---|
| Single-file check `honest-c1` | exit 0, no error or warning |
| Full Lean gate `honest-g1` (log sha256 `2356e45c44117d1efd723bb5d9e2c15a595188c7b87b60a3b80ee00a1de14d46`) | PASSED: 2524 modules, 75764 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| `ProdHonestS.lean` | sha256 `2cfd55fced5124475de1a024ca75fc295698f586de8dd19e91937a2b9baa8c32` |

Independent review (D107): GPT Sol, PASS at `7c5b46899`, no finding (review sha256
`f5432330ce4e701d89452f32f9aa948ada376bf1d202708e5b920253301ef574`). Sol read the existing gate log; it ran no new gate.
