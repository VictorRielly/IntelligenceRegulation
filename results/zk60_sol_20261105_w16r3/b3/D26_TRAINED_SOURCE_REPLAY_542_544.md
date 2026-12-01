# D26 trained transcript and admission checks

The independent replay rebuilt the T128 digest binding from counter zero using the calibrated export, the pinned trained identity, the independently rebuilt token profile and both endpoint specifications. It derived the changed IN and OUT schedules and reused the independently derived geometry and block digests for all 32 trained layers. It matched every frame start and end tag, the sampled column indices and the final position of the deferred input opening. Each opening count also matched its independently authenticated Merkle disclosure. The replay reproduced. [Replay checker](replay_d26_trained_transcript542.py) [Certificate](D26_TRAINED_TRANSCRIPT_542.json) [Merkle authentication](D26_TRAINED_MERKLE_540.json)

This audit uses the accepted model identity as a pin and reads the public proof frames directly. It checks the serialized transcript operations and the endpoint sumcheck recurrences. Whole-run privacy requires source-level terminal and field-tape correspondence for arbitrary admitted witnesses, in addition to the arithmetic checks on these retained proof bytes. [T32 and T512 opening equations](D26_JOINT_VIEW_536_537.md) [Adaptive replay conditions](D78_ACCEPTED_REPLAY_508.md)

The public LogUp audit reconstructed each stage's lookup challenges at its replayed transcript position. It rebuilt the IN embedding folds and every block and OUT public pole set from the calibrated tables and source geometry. All 34 stages passed at the issued challenges, and substituting a pole from each family gave the expected refusal in the independent check. Both runs reproduced. [Public pole checker](audit_d26_public_poles544.py) [Pole certificate](D26_PUBLIC_POLES_544.json)

## Which final-norm checks depend on the selected row

For a selected int16 row, let $D=\lfloor\sqrt{C_\epsilon+\sum_i x_i^2}\rfloor$ and $v=D\,2^{t_n}$. The profile bounds $D$ and $2D$ below the three-limb limit, and $2v-1$ below the remainder window. The two isqrt remainders and the division remainder therefore fit for every int16 row at this calibration. The quotient still depends on the selected row. It fits exactly when

$$
-255v \le 2g_0 C_n x_i < 255v
$$

for each live coordinate. Public sparse int16 controls violate this inequality in either sign while passing the denominator check. The zero row passes. These controls address the arithmetic domain. Their reachability through the trained blocks remains unestablished. [Native arithmetic](source-d26-sealed-cli533/hashline/src/private_block/token_io/stage_out.rs#L221) [Profile bounds](source-d26-sealed-cli533/hashline/src/private_block/token_io.rs#L499) [Norm checker](audit_d26_selected_norm543.py)

All 128 residual rows in the already built held-out bucket passed under the exact same calibrated rule. The audit reproduced using only the pinned private residual and retained aggregate counts. Evidence for F6 requires testing the admitted right-padded input class with its chosen pad ID through the blocks and final norm. The residual check covers one pinned stack. [Norm certificate](D26_SELECTED_NORM_543.json) [F6 scope](../../zk60_token_io_design_20261017/DESIGN.md#L876)
