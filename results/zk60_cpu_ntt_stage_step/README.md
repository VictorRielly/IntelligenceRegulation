# One serial forward NTT stage in Lean

`StageInvariant source s d groups` says that a row with log `s + d`
has `2^d` ordered groups. Group `b` is the natural-order executable
radix transform of the coefficients at
`reverseIndex d b + 2^d * j` for `0 ≤ j < 2^s`.

`stage_step` takes two adjacent groups at width `2^s` and combines
them with the checked `passSpec`, using the full-width stride and
offset zero. The even and odd coefficient selections become the two
recursive calls of `TowerNtt.evalRadix_succ`. The result satisfies
the invariant at width `2^(s+1)`, with one fewer remaining row bit.
The comparison is an equality of executable field-word lists.

`stage_step_with_extracted_twiddles` uses the table contents already
proved for the extracted forward-table projection. Both the whole
row and the stage width can be smaller than the maximum table width.
The geometry lemma bounds the table addresses. The root-power lemma
shows that striding into the maximum-width table gives the powers of
the stage root. The checked examples at row logs two and three test
every group before and after the width-two stage and give a concrete
nonzero output for each row.

The next proof must iterate the stage invariant from the scattered
coefficients through the final width and connect that result to
`evalRadix_spec`. A Rust driver still needs correspondence to that
iteration. Matching the released in-place Rayon implementation also
requires proving that disjoint writes, fused tile-local stages and
ordered cross-tile stages yield the serial group results.

## Replay

```sh
bash results/zk60_cpu_ntt_stage_step/replay.sh /path/to/d102-aeneas-spike /path/to/built/formal
```

The second argument is a Lean 4.34.1 formal build directory containing
the repository's compiled `ZK60Formal.Lib.SegmentRun.JHonest.TowerNtt`.
Replay compiles the checked-in Lean translations and bridges under the
shared guard and checks the stage theorems and both concrete examples.

For a negative control, replace `groups (2 * group + 1)` by
`groups (2 * group)` in [nextGroups](CpuNttStageStep.lean#L32).
The odd-group step and the concrete checks should fail.
