# Padded ACT lookup premise

Lean checks that the padded `Dom::F` tuple `(2048, TAG_ACT, 0, 0)` belongs to the supported ACT table if and only if `act 0 2048 = 0`, under the existing group-count and signed-word bounds. It also checks that this equality makes the formal dummy ACT entry equal to the native zero-supported filler. This isolates the premise in L68c-1. The standalone check uses the ordinary project field and table definitions. [Lean check](ActPadding505.lean) [Axiom audit](ActPadding505.log)

The native table builder already enforces the premise. It requires the centre of every scaled group table to be zero and fills unused table positions with `2048 + tag` at zero support. The loader validates supplied tables against generated SiLU members and derives the scaled words by multiplication, which preserves zero. Padding outside the real F positions picks group zero. The formal specification of `BlockPublic.Valid` supplies the signed-word bound. The proof checker still needs the imported table premise for its abstract public block. [Native ACT table](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/accuracy_act.rs#L19) [Generated table check](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/accuracy_public.rs#L157) [Scaling](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/accuracy_aligned.rs#L38) [Formal public block](../../../formal/ZK60Formal/CircuitBlock.lean#L191)

I authenticated the profile, each layer manifest, and the ACT data and group arrays in the pinned R13 and W16R2 Shieldstral exports and the held-out W16R3 Llama export. I regenerated all 1,216,512 ACT words and checked the scale and the centre of each group. All 297 centres across 84 layers were zero before and after scaling. The R13 shield layers each have 917,504 logical padded F positions at T128. The W16R3 result checks the exported table premise for the trained refit, whose physical packed lookup schedule uses its own geometry. [Machine-readable certificates](ACT_PADDING_AUDIT_505.json) [Reproduction](audit_act_padding505.py)

Run both checks from the repository root.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_act_padding505.py
(cd formal && lake env lean ../results/zk60_sol_20261105_w16r3/b3/ActPadding505.lean)
```
