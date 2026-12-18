# D114 limit 6: the model's prover marks the first softmax maximum, 2026-12-18

Written by a Claude lane (the coordinator), at Victor's go-ahead. Base: `2e26a7dd8`. Branch: `claude/tie-first`.

## The gap

The softmax constraints ask for a selector that marks one column attaining the row maximum. On a tie more than one column
qualifies; when every live score is `-127`, a masked column does too. The code marks the first live maximum
(`witness_accuracy.rs:786`, `:873`). The model's honest prover took any solution, so on a tie the two could carry different
hidden values. GPT Sol and GPT Astra each confirmed this independently.

## The change

| File | Change |
|---|---|
| `formal/ZK60Formal/CircuitBlockFirst.lean` | new: `softmaxRow_first`, `SelFirst`, `blockSat_first`, `SelFirst.later_tie_zero` |
| `formal/ZK60Formal/HonestShieldU1BlockWitness.lean` | `blkU1Witness_of_spec` chooses a solution with `SelFirst`; same name, same type. New `BlkU1First`, `blkU1Witness_of_spec_first` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdSelFirstS.lean` | new: `runBlock_first`, `sampleBlock_first` (every block of the sealed prover's sample), non-vacuity at the production-shaped run |
| `formal/ZK60Formal.lean` | two root imports |

`Statements.lean`, the targets, the protocol and the Rust are unchanged. The text of the sealed theorem is unchanged; its honest
prover is now pinned on ties.

## What is not shown

That the model's prover and the running code agree on every value. This closes the one known place where they could differ.
That the other chosen values are determined by the constraints rests on reading (GPT Sol and GPT Astra agree), not on a
uniqueness theorem.

## Checks

| Check | Result |
|---|---|
| Rebuild of every dependent module (`tie-b2`) | 1,505 modules, exit 0, 1,787 s; no downstream proof was edited |
| Full Lean gate `tie-g1` (log sha256 `43a85bda997a5c5290876e4089538fdc388f96cac163c45ade35a13feb1ea5dc`) | PASSED: 2526 modules, 75774 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| `CircuitBlockFirst.lean` | sha256 `62a44cb940fe3a948de70001cd2f3fb7d81b1769ae10d9873a1ca876932d038d` |
| `HonestShieldU1BlockWitness.lean` | sha256 `e4b1dcf776e1bb7f3549badbb071e2279eba7dbddcb653e375c46a71f4199578` |
| `ProdSelFirstS.lean` | sha256 `1a8fffd4c19e99725b885f9003b05b755c41290ccb5e804ccda08e3d55b4747a` |

Independent reviews (D107), both at `831ff3524`, neither author having read the other's: GPT Sol, PASS on all four questions (review
sha256 `7896fc6dd9d1d18eb144c7a030d53260137f12b8e6454c491a44a29b9e45eef9`); GPT Astra, PASS on all four (review sha256
`c0764af22ee35bf7c970afdec2ecd7f1cef6c8f4e5f3d08022b2dd2d652bf43a`). Both read the existing gate log and ran no new gate.
