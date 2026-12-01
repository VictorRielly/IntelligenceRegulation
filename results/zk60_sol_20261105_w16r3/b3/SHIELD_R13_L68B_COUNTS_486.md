# Shieldstral T128 R13 query-count review

The R13 schedule independently confirms L68b-4. The older budget's 57,344 chain operations and 3,784,704 leaves are below the modeled schedule. The proposed Merkle counts reproduce exactly. The proposed transcript count traces to the state-advancing schedule. The concrete prover also needs to account for position tags and repeated opening audits in its oracle program. A conservative increase in the counting parameters fits the approved numerical target through `R ≤ 2^86`. This is a source review at `56d60b5e` of the R13 proof model and the candidate shell with SHA-256 `3e736d8c1d9707a033107470e57fa588b7bb528146d05024eb8d8e4d335a1365`.

## Merkle counts

| Commitment | Trees | Leaves per tree | Leaves |
| --- | ---: | ---: | ---: |
| Decoder blocks, A and H | 52 | 65,536 | 3,407,872 |
| Boundaries, B₀ through B₂₆ | 27 | 65,536 | 1,769,472 |
| IN-C and OUT-C, A and H | 4 | 16,384 | 65,536 |
| Masks, one per segment | 28 | 4,096 | 114,688 |
| Input token endpoint | 1 | 2,048 | 2,048 |
| **Total** | **112** | | **5,359,616** |

There are 5,359,504 internal nodes, since each tree contributes one fewer internal node than leaves. The first two families alone exceed the old leaf budget. They give 79 absorptions with label `log-cols` and value 14. That occurrence count identifies a repeated absorb payload. A multiplicity proof for any query input could also depend on the 32-byte previous state, which is part of that input. Sources are `classify_run.rs` at `prove_classify_run_with`, IN-C and OUT-C `prove`, `protocol.rs` at `absorb_root`, and Lean `blkDim`, `shdP_stgDim` and `shdP_epDim`.

## Transcript counts

`RtPart.len` counts the state-advancing transcript schedule. `RunShieldInstP.lean` gives 605 for IN-C, 10,862 per block and 797 for OUT-C. The header has eight absorptions after transcript initialization. The sum is 283,822, with 270,492 squeezes. These formulas account for the root, slot and opening schedules on the intended accepting path.

The transcript call inventory when constructing a successful receipt also has:

| Operation | Additional calls |
| --- | ---: |
| `Tr.newKeyed` | 1 |
| Start and end position tags, two squeezes each across 28 segments | 112 |
| Opening audits that draw the group-member coefficients and proximity weights from cloned transcripts | 239,706 |
| **Transcript calls across the counted schedule** | **523,641** |

Each of the 27 adjacent segment pairs shares its end and start position. Caching the tag digest at each of the 29 positions retains 58 squeeze calls on the framing branches. Each accepting opening audit reads precisely the coefficient prefix of its subsequent PCS opening. Reading those draws once and retaining them allows the result-equivalent oracle program to share the queries. `PProg.QLE` and `WB` count calls along the actual oracle program. `FSModel` charges a programmed input collision when the indexed query inputs coincide. The program must avoid counting deterministic repeats as fresh programmed points. See `ProtocolClassify.proveSegs`, `ExecBlockVerify.posTag`, `ZKHonestProg.PProg.QLE`, `ZKCount.WB` and `protocol.rs` at `check_opening_challenges`.

The 283,822 source figure covers eight header absorptions but omits initialization. In the proposed example where `Tr.newKeyed` and `run-shape` are `.dep` and `expected-IO` is `.pt`, exactly one of those two `.dep` calls lies inside 283,822. The ledger figure 283,820 therefore needs a direct oracle-program tally before use as the exact `.pt` count. The 523,641 inventory covers the modeled transcript for already supplied public header words and the described opening routines. It is separate from the calls that build Merkle commitments, derive public parameters, perform verification or implement the native randomness generator.

## Numerical reserve

Use `T = 2^20` in both transcript counting parameters of the candidate `shdRunErr` arithmetic. With the reconstructed leaf and internal-node counts `L` and `N`, use `T + L + N = 11,767,696` when squaring the point count. These choices still satisfy the integer bounds used in the existing numerical proof:

- `T + L + 1 ≤ 2^23` for the before-request query rate.
- `T² + L² + 1 ≤ 2^45` for the before-request prover-query rate.
- `(T + L + N)² ≤ 2^47` for the collision rate.

I also evaluated the sufficient coefficient inequalities of `wBudget_le` using exact fractions. At `R = 2^86`, the two upper bounds as fractions of their targets are at most `0.000013616868` for the `q` term and `0.260992921889` for the `R` term, rounded upward. Both inequalities are monotone in the cap. [Reproduction script](check_shield_r13_zk_counts486.py)

This reserve addresses the arithmetic inputs. The concrete `PProg` correspondence, visibility, refusal-padding points and weighted counts still require proof. The check uses the R13 counts and makes no inference about W16R2 or the held-out W16R3 proof.
