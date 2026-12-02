/-
D63 for profile J (`w16b6j-dev-v1`), lanes J2/J6: the first rung's PROVED terms (`B6bFirstSound.lean`) in the numeric
statements of J6 and J7, at the shape frozen by ruling D98.

J6's `blockTowerV2_eps_le` (`JBlockSound.lean`) asks the first-rung term `εF` to be within the accounting's first-rung
share (`firstShare`: two column terms and one line per fold round). Here that share is replaced by the first rung's
PROVED round-by-round sum (`Rung.firstErr`: the bind, `ε`, the fold lines, the W2 batching and ONE column term), and the
same holds for J's boundary tower (J7's `hFirstJ`/`hLaterJ` pair, `JRunSound.lean`), whose numeric side had no
statement yet.

What this does NOT do: discharge the probabilistic hypotheses `hFirst` (J6, J7) or `hFirstJ` (J7). Those bound the
probability, over the random oracle, of an event on the EXECUTABLE verifier's acceptance (`JAccW`, `evFirst`), with
the extracted claim semantics `csX`. Closing them still needs (1) J5's executable first rung (`TowerExec.FirstBlock`,
`FirstJoint`, abstract today) shown to compute the rounds of `B6bFirstSound.lean`, (2) the Fiat–Shamir lift of those
rounds (`RbrWide`) on the code's transcript, with the bind's draws on the outer transcript and the rest on the child,
and (3) Merkle extraction of the committed table from the roots, tied to `csX`. `hLater`/`hLaterJ` (J2's later rungs)
are open for the same three reasons.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockSound
import ZK60Formal.B6bFirstSound

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Circuit (gP)
open ZK60.B6b (TowerGeom Rung blockTowerV2)
open scoped ENNReal

/-- The /2 block tower's first rung: the proved terms are within the accounting's first-rung share. -/
theorem blockTowerV2_firstErr_le_share :
    blockTowerV2.first.firstErr ((gP : ℚ) ^ 2) ≤ firstShare blockTowerV2 ((gP : ℚ) ^ 2) :=
  blockTowerV2.first.firstErr_le ZK60.B6b.blockTowerV2_first_three_le

/-- J's source rung: the proved terms are within the accounting's first-rung share. -/
theorem jointTower_firstErr_le_share :
    ZK60.J.tower.first.firstErr ((gP : ℚ) ^ 2) ≤ firstShare ZK60.J.tower ((gP : ℚ) ^ 2) :=
  ZK60.J.tower.first.firstErr_le ZK60.B6b.jointTower_first_three_le

/-- **The /2 block tower, J6's numeric statement on the proved first rung**: a first-rung term within the first
rung's proved sum and a later-rung term within J2's proved sum give the per-block allowance (`2^-104.0138`). -/
theorem blockTowerV2_eps_le_proved (εF εL : ℝ≥0∞)
    (hεF : εF ≤ ENNReal.ofReal (blockTowerV2.first.firstErr ((gP : ℚ) ^ 2) : ℝ))
    (hεL : εL ≤ ENNReal.ofReal (blockTowerV2.provedLater ((gP : ℚ) ^ 2) : ℝ)) :
    εF + εL ≤ ENNReal.ofReal (blockTowerV2.allowance ((gP : ℚ) ^ 2) : ℝ) := by
  refine blockTowerV2_eps_le εF εL (hεF.trans (ENNReal.ofReal_le_ofReal ?_)) hεL
  exact_mod_cast blockTowerV2_firstErr_le_share

/-- **J's boundary tower, J7's numeric statement** (`hFirstJ`, `hLaterJ` of `jopen_bound`): a first-rung term within
the source rung's proved sum and a later-rung term within J2's proved sum give J's allowance (`2^-104.7522`). -/
theorem jointTower_eps_le_proved (εJf εJl : ℝ≥0∞)
    (hεF : εJf ≤ ENNReal.ofReal (ZK60.J.tower.first.firstErr ((gP : ℚ) ^ 2) : ℝ))
    (hεL : εJl ≤ ENNReal.ofReal (ZK60.J.tower.provedLater ((gP : ℚ) ^ 2) : ℝ)) :
    εJf + εJl ≤ ENNReal.ofReal (ZK60.J.tower.allowance ((gP : ℚ) ^ 2) : ℝ) := by
  have hf : (0 : ℚ) < (gP : ℚ) ^ 2 := by positivity
  have hmids : ∀ r ∈ ZK60.J.tower.mids, r.radius + 1 ≤ 2 ^ r.codeLog := by
    intro r hr
    simp only [ZK60.J.tower, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  refine tower_eps_le ZK60.J.tower hf ?_ (firstShare_nonneg _ hf (by decide))
    (provedLater_nonneg _ hf hmids (by decide)) εJf εJl
    (hεF.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast jointTower_firstErr_le_share))) hεL
  intro r hr
  simp only [ZK60.J.tower, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ZK60.J.w2.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)
  · exact ZK60.J.w3.two_div_le_columnMiss _ (by norm_num) (by decide) (by decide)

end ZK60.J.Blk
