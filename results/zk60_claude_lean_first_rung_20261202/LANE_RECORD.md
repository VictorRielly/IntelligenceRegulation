# D98 Lean lane: J2's first rung (2026-12-02)

Branch `claude/lean-first-rung`, base `716910bf1`. Files: `formal/ZK60Formal/B6bFirstSound.lean` (J2, first rung),
`formal/ZK60Formal/JBlockFirst.lean` (the J6/J7 numeric link), two import lines in `formal/ZK60Formal.lean`.
Rust read at the base (paths under `ops/zkp-mvp/gpu-metal/`); every citation is in the two file headers.

## What is proved

- `bind_round`: the bind's independent per-claim draws make a far table or a false source claim pass the first rung's
  statement with probability at most 1/|E|.
- `firstRung_ok`, `firstRung_ok_rs`, `firstCode_facts`: once the draws are fixed, the first rung is J2's binary later
  rung on the batched table, so `eps_round`, `fold_round`, `col_round`, `bat_round` apply unchanged. At the installed
  code form (`encLin` with `coefForm`, that is `m(z) + (z^n - 1)p(z)`) every hypothesis holds with B = N and
  d = N - K + 1. No encoder hypothesis is left.
- `firstRung_dec_base`: base-field rows decode to base-field messages, so the extracted A/H/J source is base-field.
- Numbers (exact rationals; log2 DERIVED in python):

| Tower | first rung proved | whole tower proved | allowance (Rust) |
|---|---:|---:|---:|
| /2 block (A/H) | 2^-104.1911 | 2^-104.0179 | 2^-104.0138 (`block_compact.rs:402-403`) |
| J boundary | 2^-105.6738 | 2^-104.9439 | 2^-104.7522 (`classify_joint.rs:92`) |

  The theorems are `blockTowerV2_provedFull_le_allowance` and `jointTower_provedFull_le_allowance`. 2^-104.75 is the
  allowance of J's boundary tower. The per-block figure is 2^-104.01. The brief's "per block within 2^-104.75" mixes
  the two.

## hFirst

None of the `hFirst` (J6: `JBlockSound`, `JBlockFS`, `JBlockRel`, `JBlockM`, `JBlockDec`; J7: `JRunSound`,
`JRunBridge`, `JRunHdr`, `JRunInst`, `JRunProf`, `JRunWide`) or `hFirstJ` (J7) hypotheses is discharged. They bound
a probability over the random oracle of an event on the executable verifier's acceptance (`JAccW`/`evFirst`) with the
extracted semantics `csX`. The new theorems are interactive, round by round, at fixed challenges. Three things are
missing:
1. J5's executable first rung (`TowerExec.FirstBlock`/`FirstJoint`, abstract) is not shown to compute these rounds.
2. There is no Fiat–Shamir lift (`RbrWide`) of the rounds.
3. There is no Merkle extraction tied to `csX`.

J2's later rungs (`hLater`/`hLaterJ`) are open for the same three reasons. What is discharged is the numeric side:
- `blockTowerV2_eps_le_proved` replaces the hypothesis "εF within the accounting's first-rung share" by "εF within the
  first rung's proved sum".
- `jointTower_eps_le_proved` gives J7's `εJf + εJl` its numeric statement, which had none before.

## Rust against the plan

- No constant disagrees.
- `joint_boundary.rs` moved: `installed_tower` is now at `:552-568`, through `installed_tower_for(SHIELD_3B)`, with an
  8B (J31) config beside it. `JGeom.lean` still cites `:242-254`.
- `block_compact.rs` also moved. The plan's `:51-64` is now `:61-70`; `:75-87` is `:92-106`; `:307-313` is
  `:393-400`. The allowance test cited at `:316-317` is now at `:402-403`.

## Not done

J3's first rung. The source rows and their RS pads are base-field coins (`Coins::base`), while U and the challenges
are extension values. The existing `laterView_shift` is over one field. The first rung needs a two-field coin shift:
pads in Fp absorbing Fp column values, and U in Fp2. That is a new lemma, not an instance.

## Gates

- **Whole-tree build:** `cargo zk lean` passed. The build is guard run `0a3e2ba6e641` (4132 jobs) and the axioms check
  is guard run `3a7e55f55b3c` (30 modules, 2309 declarations). An earlier attempt, `94f9a93a41b9`, failed: a
  `set_option … in` stood after a doc comment.
- **Axioms:** `#print axioms` on all 18 new theorems shows only `propext`, `Classical.choice` and `Quot.sound` (guard
  run `a9243aa024f6`). There is no `sorry`.
- **Name scan:** 25 new names were scanned against `formal/`, with 0 hits. A control scan on existing names does find
  them.
- **No `rfl` between different fold functions.** The fold is `binFold` throughout, reused from `B6bTowerSound`.
