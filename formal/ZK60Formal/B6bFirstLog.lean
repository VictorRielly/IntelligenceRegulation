/-
D63 for profile J (`w16b6j-dev-v1`), ruling D98, the first rung MILESTONE 5, item (d) of Audit J (finding 1): **the
next rung's W2 message read by LOG-READING extraction at the W2 root**, not by a fixed decoder of round `k + 1`'s
message.

The code (paths under `ops/zkp-mvp/gpu-metal/`): round `k + 1` of the first rung absorbs only the 32-byte root
`w2_root`, chosen by the prover after `ε` and the fold points, then squeezes the positions (`native.rs:588-591`;
J: `tower/joint.rs:141-144`). The W2 message itself is never sent. `B6bFirstFS.lean`'s `RungRd.y` read it as
`gY (round k + 1's message)`, a fixed function of the absorbed bytes, which cannot recover a message from a root.
Here `gY` becomes a function of the prover's LOG: the message extracted from the W2 commitment's queries in the
prover's log cut at the root's first absorption (`ExtractW16Chain.lean`'s `cutAt`, the method of `M`'s opening and
L16).

**What is proved.**
* `RungRd.withY`, `gYlog`: a reading whose W2 message is `xW2 (cutAt absOf r P) r` for the root `r` that round
  `k + 1`'s message names (`rootOf`), and `0` when it names none. `xW2` is any extractor from a log and a root (for
  the code: the W2 columns extracted under `tags .w2` and decoded).
* **`rung_rbrWide_log`**: for EVERY log `P`, the rung's rounds with that reading are `RbrWide` with `rungErr`:
  `rung_rbrWide` holds for any `gY`, so the round-by-round bound does not depend on the extraction.
* **`gYlog_stable`**: once the log contains the root's absorption, every longer log gives the same reading on the
  prover's part of the log (`cutAt_proverLog_stable`). In the code the absorption of `w2_root` is a query of round
  `k + 1` made BEFORE the positions are squeezed, so the extracted message is fixed before the challenge it meets.
* **`rungSt_log_stable`**: the rung's state on a transcript is the same under both logs when they give the same W2
  message (`rungSt_withY_congr`); together, the state is frozen once the root is absorbed: the `hstab` premise of
  the log-reading chain theorems (`fs_code_chain_sound_sched_log_pos`), at the digest level.
* `rungCSubLog`, `rungCSubLog_rbr`, `rungCSubLog_sk`: the code-chain sub-protocol (`rungCSub`) with the log reading:
  round-by-round sound for every log, its skeleton (window, rounds, error) the same for every log: the `hR` and
  `hsk` premises of `fs_code_chain_sound_sched_log_pos`.

**Not here.** The code-chain form of the stability (`hstab` on `allSt` of the code's chain: reading the root out of
round `k + 1`'s absorbed bytes inside the scheduled reader), the code's W2 extractor `xW2` (columns at the root under
`tags .w2`, decoded), and the full schedule (bind, child, later rungs) assembled for
`fs_code_chain_sound_sched_log_pos`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.B6bFirstChain
import ZK60Formal.CountW16Chain

set_option autoImplicit false

namespace ZK60.B6b

open scoped ENNReal
open ZK60.Sound
open ZK60.Exec (cutAt cutAt_proverLog_stable)

/-! ## A reading with the W2 message from the log -/

section Log

variable {E ι ν Msg M D : Type} [Field E]

/-- The reading `Rd` with the next rung's message read by `g`. -/
def RungRd.withY (Rd : RungRd E ι ν Msg M D) (g : M → ν → E) : RungRd E ι ν Msg M D := { Rd with gY := g }

variable {Q Dg β : Type} [DecidableEq β]

/-- **The W2 message from the log**: for the root `r` that round `k + 1`'s message names, the message extracted from
the log cut at `r`'s first absorption; `0` if the message names no root. -/
def gYlog (absOf : Q → Option β) (rootOf : M → Option β) (xW2 : List (Q × Dg) → β → ν → E)
    (P : List (Q × Dg)) (m : M) : ν → E :=
  match rootOf m with
  | some r => xW2 (cutAt absOf r P) r
  | none => 0

/-- **The reading is frozen at the root's absorption**: on the prover's part of the log, a longer log gives the same
W2 message once the shorter one contains the root's absorption. -/
theorem gYlog_stable {γ : Type} (A : OC Q Dg γ) (absOf : Q → Option β) (rootOf : M → Option β)
    (xW2 : List (Q × Dg) → β → ν → E) (P P' : List (Q × Dg)) (hpre : P <+: P') (m : M)
    (h : ∀ r, rootOf m = some r → ∃ e ∈ P, absOf e.1 = some r) :
    gYlog absOf rootOf xW2 (proverLog A P') m = gYlog absOf rootOf xW2 (proverLog A P) m := by
  unfold gYlog
  rcases hr : rootOf m with _ | r
  · rfl
  · simp only
    rw [cutAt_proverLog_stable A absOf r P P' hpre (h r hr)]

variable {μ R : Type} [Fintype ι] [Fintype R]

/-- The rung's state depends on the reading's `gY` only through the W2 message it reads. -/
theorem rungSt_withY_congr (Rd : RungRd E ι ν Msg M D) (g g' : M → ν → E) {Sx : Type}
    (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R) (x : Sx) (τ : List (M × List D))
    (hy : (Rd.withY g).y τ = (Rd.withY g').y τ) :
    rungSt (Rd.withY g) G dat x τ ↔ rungSt (Rd.withY g') G dat x τ := by
  unfold rungSt
  rw [hy]
  exact Iff.rfl

/-- **The rung's state is frozen at the root's absorption**: under the prover's part of two nested logs, the state on
a transcript is the same, when the shorter log contains the absorption of the root round `k + 1` names. -/
theorem rungSt_log_stable {γ : Type} (A : OC Q Dg γ) (absOf : Q → Option β) (rootOf : M → Option β)
    (xW2 : List (Q × Dg) → β → ν → E) (P P' : List (Q × Dg)) (hpre : P <+: P') (Rd : RungRd E ι ν Msg M D)
    {Sx : Type} (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R) (x : Sx) (τ : List (M × List D))
    (h : ∀ e ∈ τ[Rd.k + 1]?, ∀ r, rootOf e.1 = some r → ∃ e' ∈ P, absOf e'.1 = some r) :
    rungSt (Rd.withY (gYlog absOf rootOf xW2 (proverLog A P'))) G dat x τ
      ↔ rungSt (Rd.withY (gYlog absOf rootOf xW2 (proverLog A P))) G dat x τ := by
  refine rungSt_withY_congr Rd _ _ G dat x τ ?_
  show ((τ[Rd.k + 1]?).map (fun e => gYlog absOf rootOf xW2 (proverLog A P') e.1)).getD 0
    = ((τ[Rd.k + 1]?).map (fun e => gYlog absOf rootOf xW2 (proverLog A P) e.1)).getD 0
  rcases he : τ[Rd.k + 1]? with _ | e
  · rfl
  · simp only [Option.map_some, Option.getD_some]
    exact gYlog_stable A absOf rootOf xW2 P P' hpre e.1 (h e (by simp [he]))

/-- **The rung's rounds are round-by-round sound for every log** (`rung_rbrWide` with the log reading). -/
theorem rung_rbrWide_log [Fintype E] [DecidableEq E] [DecidableEq ι] [Nonempty ι] [Nonempty R] [Fintype D]
    [Nonempty D] (Rd : RungRd E ι ν Msg M D) (absOf : Q → Option β) (rootOf : M → Option β)
    (xW2 : List (Q × Dg) → β → ν → E) {Sx : Type} (G : Sx → LaterRung E ι μ ν R Msg) (dat : Sx → RungData E ι R)
    {d B dg e : ℕ} (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = Rd.k) (hdeg : ∀ x, (G x).deg ≤ dg)
    (he : ∀ x, (G x).e = e) (βE βR βJ βB : ℝ≥0∞)
    (hE : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wE → D)).toOuterMeasure {b | Ev (Rd.chE b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βE)
    (hR : ∀ Ev : E → Prop, (PMF.uniformOfFintype (Fin Rd.wR → D)).toOuterMeasure {b | Ev (Rd.chR b)}
      ≤ (PMF.uniformOfFintype E).toOuterMeasure {y | Ev y} * βR)
    (hJ : ∀ Ev : (Fin Rd.t → ι) → Prop, (PMF.uniformOfFintype (Fin Rd.wJ → D)).toOuterMeasure {b | Ev (Rd.chJ b)}
      ≤ (PMF.uniformOfFintype (Fin Rd.t → ι)).toOuterMeasure {y | Ev y} * βJ)
    (hB : ∀ Ev : (Option (Fin Rd.t × Bool) → E) → Prop,
      (PMF.uniformOfFintype (Fin Rd.wB → D)).toOuterMeasure {b | Ev (Rd.chB b)}
        ≤ (PMF.uniformOfFintype (Option (Fin Rd.t × Bool) → E)).toOuterMeasure {y | Ev y} * βB)
    (P : List (Q × Dg)) :
    RbrWide (Rd.k + 3) Rd.w (rungSt (Rd.withY (gYlog absOf rootOf xW2 P)) G dat)
      (rungErr E ι B dg e Rd.t βE βR βJ βB) :=
  rung_rbrWide (Rd.withY (gYlog absOf rootOf xW2 P)) G dat hOk hk hdeg he βE βR βJ βB hE hR hJ hB

end Log

/-! ## On the code's chain -/

section Code

open ZK60.Exec

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The rung as a code-chain sub-protocol with the log reading** (`rungCSub` with `gY := gYlog … P`). -/
noncomputable def rungCSubLog {μ ν R Msg M Sx Q β : Type} [DecidableEq β] [Fintype R] (p : ℕ)
    (eF : ZMod p × ZMod p ≃ F) (h k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg)
    (absOf : Q → Option β) (rootOf : M → Option β) (xW2 : List (Q × Dig) → β → ν → F)
    (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R) (B dg e : ℕ) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) (P : List (Q × Dig)) : CSub Dig :=
  rungCSub p eF h k t m2 hnQ gM gR (gYlog absOf rootOf xW2 P) G dat B dg e a hasMsg lab xOf dec rel

/-- **Round-by-round sound on the code's chain for every log**: the `hR` premise of the log-reading chain theorem. -/
theorem rungCSubLog_rbr {μ ν R Msg M Sx Q β : Type} [DecidableEq β] [Fintype R] [Nonempty R] (p : ℕ) [NeZero p]
    (eF : ZMod p × ZMod p ≃ F) {h : ℕ} (hh : h ≤ 64) (k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg)
    (absOf : Q → Option β) (rootOf : M → Option β) (xW2 : List (Q × Dig) → β → ν → F)
    (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R) {d B dg e : ℕ}
    (hOk : ∀ x, (G x).Ok d B) (hk : ∀ x, (G x).k = k) (hdeg : ∀ x, (G x).deg ≤ dg) (he : ∀ x, (G x).e = e)
    (a : ℕ) (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) (P : List (Q × Dig)) :
    RbrWide (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P).R.n
      (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P).R.w
      (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P).St
      (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P).ε :=
  rungCSub_rbr p eF hh k t m2 hnQ gM gR _ G dat hOk hk hdeg he a hasMsg lab xOf dec rel

/-- **The skeleton does not depend on the log**: the `hsk` premise of the log-reading chain theorem. -/
theorem rungCSubLog_sk {μ ν R Msg M Sx Q β : Type} [DecidableEq β] [Fintype R] (p : ℕ)
    (eF : ZMod p × ZMod p ≃ F) (h k t m2 : ℕ) (hnQ : t ≤ m2 * 4) (gM : M → F) (gR : M → Msg)
    (absOf : Q → Option β) (rootOf : M → Option β) (xW2 : List (Q × Dig) → β → ν → F)
    (G : Sx → LaterRung F (Fin (2 ^ h)) μ ν R Msg) (dat : Sx → RungData F (Fin (2 ^ h)) R) (B dg e : ℕ) (a : ℕ)
    (hasMsg : ℕ → Bool) (lab : ℕ → List UInt8) (xOf : List (TItem × Dig) → Sx) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) (P P' : List (Q × Dig)) :
    (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P).sk
      = (rungCSubLog p eF h k t m2 hnQ gM gR absOf rootOf xW2 G dat B dg e a hasMsg lab xOf dec rel P').sk :=
  rfl

end Code

end ZK60.B6b
