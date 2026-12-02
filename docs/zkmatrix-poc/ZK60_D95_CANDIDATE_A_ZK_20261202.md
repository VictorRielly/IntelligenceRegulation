# D95 candidate A — joint zero-knowledge argument, draft

2026-12-02 · Sol · Source-only design note. This is an algebraic argument for the joint view of an ideal interactive protocol, with the remaining obligations below. It is not a Fiat–Shamir simulation, a Lean result, a proof for the existing CPU prototype, or approval to change the production protocol. Candidate A must preserve the P1 boundary and D76 leakage. The Rust helper-deletion census is a separate gate.

Inputs to this draft are the [LogUp–GKR design sketch](../../research/zkp-efficiency/experiments/logup-gkr-20261101/ZK_DESIGN_NOTE.md), the [candidate A paper step](ZK60_NEXT_PROTOCOL_A_PAPER_STEP_20261116.md), and the [D76/D95 decisions](ZK60_DECISIONS.md). The [existing CPU prototype](../../research/zkp-efficiency/experiments/logup-gkr-20261101/src/main.rs) has unmasked cubic layer rounds. It does not implement the variant below.

## 1. Root and an exact degree bound

The lookup leaves are query fractions with numerator 1, table fractions with numerator `−m`, inert public pads, and two distinguished blind leaves. Compress tags with public `α, γ` as in the design sketch. Fix the multiplicities and bind the blind leaves before `α`. Do not publish raw query denominators, multiplicities, or fractions. For a valid witness the ordinary left and right subtree fractions satisfy `P_L/Q_L + P_R/Q_R = 0`. Placing one blind leaf on each side with fractions `(s r_L)/r_L` and `(−s r_R)/r_R`, respectively, gives the disclosed root children

```
a = Q_L r_L,    b = Q_R r_R,    f = P_L/Q_L + s,
(p_L, p_R, q_L, q_R) = (f a, −f b, a, b).
```

On the nondegenerate path `Q_L,Q_R ≠ 0`, independent `r_L,r_R` uniform nonzero and `s` uniform on the field give `(a,b,f)` uniform on the same set for both witnesses. For a second witness, choose `r′_L = a/Q′_L`, `r′_R = b/Q′_R` and `s′ = f − P′_L/Q′_L`. This is an invertible shift of the three original coins. It leaves the checked root numerator zero, the root denominator `ab ≠ 0`, and the complete disclosed tuple unchanged. Root correctness also needs a binding check of `p_bl,L q_bl,R + p_bl,R q_bl,L = 0` on the **same** four blind leaf values used below. Honest cancellation is not a soundness check. Use a separate masked relation if this check cannot be folded into a domain relation without opening a new value. The hiding and binding implementation for their pre-`α` commitment is still open.

In a non-root layer, write `x` for the `m` parent coordinates and `b` for its child bit. For `u ∈ {p,q}` use

```
ũ(x,b) = u(x,b) + Z(x) R_u(b),    Z(x) = ∏ᵢ xᵢ(1−xᵢ),
R_u(b) = (1−b) R_{u,0} + b R_{u,1}.
```

The four `R_{u,b}` are independent field scalars, fresh in each layer. Masking vanishes at every Boolean parent. At a common non-Boolean parent `r`, all four endpoint shifts are independently invertible via `Z(r)`. One mask shared by both children would not suffice. Treat the zero-dimensional root separately as above.

The sumcheck relation at a parent is `eq(ρ,x)` times `p̃₀q̃₁ + p̃₁q̃₀ + λ q̃₀q̃₁`. The `eq` factor has degree at most one in each parent coordinate. If a parent-only `R` has degree at most `d` in a coordinate, a masked child has degree at most `d+2`, and the binary product times `eq` can reach `2d+5`. For `d = 2,1,0` the bounds are **9, 7, 5**, respectively. The high term need not cancel. For the one-coordinate product `(3x−1)[x(1−x)x^d]^2`, the leading coefficient is 3 over `F₁₀₁`. A degree-2 parent mask is not compatible with a degree-5 verifier.

With the constant-per-child mask, any round with a remaining Boolean suffix has `Z=0` on every summand, so the honest degree bound is 3 until the final round, whose bound is 5. For 24 non-root layers with `m=1,…,24`, this is 948 nonconstant coefficient coordinates if verifier and wire support per-round degree schedules. A wire that always reserves quintic slots uses 1,500. Treat both as GKR-round counts only, excluding initial totals, CFS constants, endpoints, corrections, leaf-domain rounds, openings, and PCS costs. No row or speed gate follows from them.

## 2. Bind a whole layer before counting its view

At layer entry the verifier has a masked pair from the preceding step. After it is fixed, fresh `λ` mixes the two coordinates to the incoming scalar `S_in = H + κ_in`, where `H` is the true mixed value. For the first masked layer the root children are exact evaluations of the blinded (prebound) tree, so relative to that tree the carry is zero. In subsequent layers `κ_in` is a known public linear functional of the preceding four `R` scalars. It is **not** opened. With `F(x)` the masked-child relation from §1, `Σ_{x∈{0,1}^m} F(x)=H` since the masks vanish on the cube.

Prebind the mask rows in `M` before the challenges used to check them. Sample fresh separable CFS (sumcheck) coefficients for each invocation,

```
g(x) = a₀ + ∑ᵢ ∑ⱼ₌₁^{dᵢ} aᵢⱼ xᵢʲ,    G = ∑_{Boolean x} g(x),
h(x) = F(x) + κ_in/2^m + c g(x).
```

Use odd characteristic and fresh nonzero `c` after binding. The verifier starts at `S_in+cG`. Check `G` against the committed `g`, even if only `cG` is serialized. All rounds serialize the coefficients of `h`, including constants if the wire requires them. At `r` disclose four **masked** endpoints. Evaluate the recurrence on them and authenticate the single terminal correction `V = κ_in/2^m + c g(r)` to the same `M`. Neither summand is separately opened. A fresh child interpolation coin `μ`, after endpoints are fixed, determines the next masked pair and `ρ_next=(r,μ)`. The next carry is `Z(r)` times the linear interpolation of the two masks for each of `p,q`, combined only when the next mix is drawn. Use the same committed mask slots in the terminal and carry functionals throughout. These are binding requirements, not invitations to supply an arbitrary `V` or a new copy of the carry.

For an ideal algebraic coupling, fix a common challenge tape and an honest transcript for one witness. For the second witness use the root coupling, then proceed from the root down. At a layer, the incoming masked claim matches, hence `ΔH+Δκ_in=0`. Pick the four new mask scalars so the endpoints at the recorded `r` match. The difference of `F+κ_in/2^m` now has zero cube sum. Choose the nonconstant coefficients of the new `g`, in round order, to cancel every round difference. The pivot for coordinate `i` (zero-based) is `c·2^{m−i−1}`, which is nonzero. Earlier choices affect only constants in later rounds. Choose the global constant of `g` so `G` is unchanged. Starting from the same `S_in+cG`, the endpoint-sum recurrence then fixes every round constant, since the nonconstant coefficients match and 2 is invertible. At the terminal point both the evaluated round claim and the masked relation agree, so `V` agrees too. The next masked pair agrees at the same `μ`, and its carry difference follows from that equality. Starting with the second witness and reversing the shifts recovers the original coins. The construction may refer to the final point from the original transcript because all preceding round messages are ultimately held equal. It is a bijection of these ideal challenge-conditioned views, not an online simulator that predicts the future tape.

## 3. Leaf shares share the final carry

Mix the last masked leaf pair only after it is fixed. Split its true value into public part `L_pub` and private contributions `ℓ_d` over the precise registered domains, including L/D/Q/Kv/S/F and table multiplicities. The coefficients of those affine evaluations are public functions of the leaf point, mix, and LogUp compression challenges. Fix the handling of irregular EXP/ACT spans, padding, and the two distinguished blind leaves before counting anything. In the formulas below, a private blind-leaf contribution belongs to a padded slot or explicit domain, not `L_pub`.

```
Y = L_pub + ∑_d ℓ_d + κ_leaf,
σ_d = ℓ_d + s_d,        B = Y − L_pub − ∑_d σ_d = κ_leaf − ∑_d s_d.
```

Use an independent prebound pad `s_d` per private contribution. Publish the masked shares `σ_d`, then authenticate only `B` as one `M` functional. Open neither `κ_leaf` nor any `s_d`. An aggregate equation alone does not bind each share to the witness. For a domain with `n_d` variables, one possible combined check proves the sum of

```
L_d(x) + β_d C_d(x;τ_d) + s_d/2^{n_d} + c_d g_d(x)
```

starting at `σ_d+c_d G_d`. Here `Σ L_d=ℓ_d` is the affine leaf functional of the committed data, and `Σ C_d=0` is the existing domain relation checked at an appropriate public challenge point `τ_d`. Choose the fresh relation mix `β_d` after the share is fixed. Use fresh CFS coins `c_d,g_d` and authenticate `G_d=Σg_d`. The existing constraint evaluation and the new leaf linear functional may use different equality polynomials. Do not assume that reusing the leaf point as `τ_d`, or folding several A queries into one, preserves soundness. A small blind-leaf-only domain, if needed, must bind its contribution and its cancellation relation without exposing the blind leaves.

The same joint shift extends through the leaves. Hold `σ_d` fixed by shifting `s_d` by `−Δℓ_d`. The previous masked leaf equality gives `Δκ_leaf=−Σ_d Δℓ_d`, so the **same** `B` is forced without spending another coin. For each domain the shifted unmasked polynomial plus the share pad has the same Boolean sum (the true constraint sum is zero for both witnesses). The triangular CFS shift preserves `G_d` and the round polynomials.

At the terminal let `A_d = L_d(r_d)+β_d C_d(r_d;τ_d)` and `V_d = s_d/2^{n_d}+c_d g_d(r_d)`. The preserved round claim forces `ΔV_d=−ΔA_d`; it does not force `ΔV_d=0`. An ideal masked terminal would disclose `A_d+t_d` and the combined M functional `V_d−t_d`, using one new independent prebound pad `t_d`. Shift `t_d` by `−ΔA_d` and both disclosures match, including the correction. Neither `A_d`, `V_d` nor `t_d` should be sent raw. **Concrete binding is open:** for every domain, show how the actual A-opening protocol authenticates the masked relation `A_d+t_d` from committed input, including nonlinear constraint terms and incidental opening claims. It is not enough to mask an arbitrary asserted relation value. Allocate this pad and any auxiliary A masks in one joint A/M schedule. The demonstrated coupling covers the shares, aggregate link, domain totals and round polynomials, and this ideal terminal interface if realized. Never multiply independent-looking marginal counts to account for `B` or the domain terminals.

## 4. View inventory and obligations before a security claim

| Verifier-visible value | Coin or equality accounting for it |
| --- | --- |
| Public statement and receipt header/shape, tags, table and domain schedule, pads, public output and sizes | Fixed by the same public statement and D76 leakage. On the classifier this means `T,d,L`, the public verdict, and served status, in addition to fixed public parameters. Do not assume the private request, its branches, or extra counts are public. |
| A/M roots and any pre-`α` blind commitment, transcript hashes, commitment/opening order | Ideal opaque handles only in the argument above. Actual commitment salts, roots, sampled columns and paths, and the corresponding programmable transcript require the joint PCS/FS proof. |
| Disclosed blinded root children and the derived root zero/nonzero checks | `s,r_L,r_R` via the root coupling. A direct opening of any of these coins is excluded. |
| Incoming mixed claim and next masked pair | Inherited from the same masked endpoints and independent mixing/interpolation challenges. No additional opening of the carry. |
| GKR `G` or `cG`, round polynomials, and terminal sumcheck evaluation | Fresh CFS coefficients. The constant keeps the total fixed, triangular nonconstant pivots match the rounds. The terminal evaluation is derived. |
| GKR four masked terminal evaluations and `V` | Four fresh `R` scalars. The terminal equation fixes `V` jointly with those evaluations and the round chain. |
| Masked leaf shares and aggregate correction `B` | One `s_d` per private share. `B` matches because the shift sum equals the carry shift, not because `B` is an independent mask. |
| Domain `G_d` or `c_d G_d`, domain rounds and evaluated claims | Separate fresh domain CFS coins and the already shifted share pad. |
| Domain terminal correction and A evaluation claims, any dedicated blind-cancellation proof | `t_d` shifts with the terminal relation and also enters the combined M functional. Concrete A authentication, auxiliary endpoint masks and joint opening schedule are not established here. |
| All checked M evaluations/batched responses, PCS samples, salts, check values and authentication paths | Include in one A/M opening view. Check conditional hiding rank for the actual row/column selectors, including repeated queries and values implied by other messages. Do not treat a Merkle root as perfectly hiding. |
| `α,γ`, layer/leaf/domain mixes, CFS mixes, round and opening challenges | Same public coins in the ideal game, drawn after the messages they check. For FS, prove common-prefix programming, domain separation and the corresponding losses. |
| Refusal/abort outcome and any exposed operational metadata | Must agree from public inputs or be charged with an explicit bound. Same successful-view law does not cover aborts, private-dependent lengths or timing. |

The existing [joint sumcheck](../../formal/ZK60Formal/HidingSumcheckJoint.lean) and [M-opening](../../formal/ZK60Formal/HidingMOpening.lean) results suggest proof components. In particular, `mOpenView_joint_law_eq` is conditional on an opening model and a suitable shift. It does not prove that the new functionals leave a large enough pad space. Before using marginal counts, enumerate the exact ordered A/M selectors and linear functionals, including dependent totals, carry/link slots and both coordinates of extension-field claims. Exhibit a common shift in the joint constrained space so the domain terminals and every actual opening are handled in the same argument. Recount rows, claims, opening queries, and verifier work on that schedule. Passing a helper-row census cannot settle this requirement.

For nondegeneracy over challenge field `K`, uniform layer points give a union bound `∑ 2m/|K|` for a vanishing `Z(r)` (600/`|K|` for the 24-layer example). This is an abort concern, not a bound for all protocol error. Account separately for every challenged nonzero mix, denominator collision, reuse and any domain-terminal mask pivots. For valid ordinary lookups, the [existing refusal lemma](../../formal/ZK60Formal/HidingRefusal.lean) gives a route to public-only denominator refusal when all compressed query tags belong to the fixed public table. Re-prove that condition for this schedule and root split. Specify the common refusal behavior, including degenerate challenges, before using fresh per-request randomness to compose views under D70/D76/D77. Do not discard witness-dependent aborts by conditioning on success.

**Disposition.** The four endpoint masks, layer CFS and carried correction have a joint algebraic coupling. The leaf-share link extends that coupling through the domain round messages. Concrete, mutually compatible domain terminal masks and pre-`α` bindings, one joint opening-rank proof, refusal and FS composition, a soundness bound for every mixing/reduction step, and the costed Lean revision remain. Keep this separate from the ≤2,700 rows/block helper-deletion gate and the [full 8B comparison and adoption criteria](ZK60_NEXT_PROTOCOL_CANDIDATES.md).
