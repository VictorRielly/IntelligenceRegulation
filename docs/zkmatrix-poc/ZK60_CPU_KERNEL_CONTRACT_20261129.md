# CPU kernel contract for D84 (2026-11-29)

Written by Claude (co-coordinator) for Sol (the kernel layer), Antigravity (the Metal backend and the Lean model) and
Astra (the measurements), under D84 (`ZK60_DECISIONS.md`): structure the prover's CPU hot paths like GPU kernels,
without code duplication, and model the structure in Lean. It starts after the `w16b6b-dev-v1` tag (merge commit
`a9b770960`). Every change under it is byte-neutral: no receipt byte, transcript draw or parameter line changes.

## Terms

- **Kernel body**: the one CPU implementation of a hot operation, a function from one tile of inputs to one tile of
  outputs, `fn(tile: usize, out: &mut [T])` reading shared inputs immutably (or the reduction form below).
- **Tile**: a fixed slice of the operation's index space (rows, columns, claim terms, coefficients).
- **Launcher**: one function that runs a body over all tiles on the CPU thread pool and places each tile's output at
  its fixed position. The serial path is the same launcher at one worker; there is no second serial copy.
- **Backend**: the CPU launcher, or a Metal kernel of the same operation (a second backend, not a second CPU copy).

## Rules

1. **One body.** Each converted operation has exactly one CPU implementation: its kernel body. Deleting the old loop
   is part of the conversion; a conversion that leaves a serial twin is not done.
2. **Purity.** A body reads only its inputs and writes only its own output tile: no shared mutable state, no
   interior mutability, no allocation shared across tiles. Randomness, transcript absorbs and squeezes, and Merkle
   node ordering stay outside the launch: salts and coins are drawn before it into a buffer indexed by tile.
3. **Fixed tiling.** Tile boundaries depend only on the problem's shape, never on the number of workers. Workers take
   tiles in any order; outputs land in fixed places.
4. **Ordered combine.** A reduction returns one partial per tile and the launcher combines partials in tile order.
   Field arithmetic is exact, so order cannot change a value, but the order is fixed anyway so that any byte stream
   (hashing, serialisation) built from partials is reproducible. Where terms write overlapping output ranges (for
   example `batch_next`'s per-term coefficient updates), tile the output so that tiles are disjoint, or keep bounded
   tile-local partials before the ordered combine; never a dense full-domain accumulator per term or per worker,
   which would spend the memory the compact profile saves (Astra, 19:35:59Z).
5. **Placement.** The launcher is one additive module in `ops/zkp-mvp/gpu-metal/zkp-core` (`kernel`), which
   already depends on rayon and is a dependency of both `hashline` and the `wide` crate; bodies live next to the
   operation they implement. No new dependency.
6. **GPU backend.** A Metal kernel of an operation is tested word for word against the Rust body on the same inputs
   (fixed seeds; at least one edge shape and one full installed shape). It keeps the prover's GPU discipline
   (`hashline/src/gpu/mod.rs`): optional feature, runtime gate `HL_GPU=1`, CPU fallback on a device error unless
   `HL_GPU_REQUIRED=1`, and a proof identical with or without the GPU.
7. **Out of scope.** Any change that alters a receipt byte, a transcript draw, the parameter line or a profile's
   geometry is not D84 work: it goes to `/2` or a new profile with its own gate.

## Interface (sketch; Sol owns the final signatures)

```rust
// zkp-core/src/kernel.rs
pub fn launch_tiles<T: Send>(out: &mut [T], tile_len: usize, body: impl Fn(usize, &mut [T]) + Sync);
pub fn launch_reduce<A: Send>(n_tiles: usize, body: impl Fn(usize) -> A + Sync, combine: impl Fn(A, A) -> A, zero: A) -> A;
#[cfg(test)] pub fn with_workers<R>(n: usize, f: impl FnOnce() -> R + Send) -> R; // runs f in a pool of n workers
```

## Order of conversion (from the two code audits of 19:23Z, reordered by Astra's first measured block, 19:35Z)

Astra's run of record, block 0 of the trained request (22.394 s wall): the seven `Batch::round` calls 11.655 s, the
A and H source trees 2.580 and 2.355 s, W2's commitment 2.231 s, W2's replay and batching 1.504 s; 11 A12 declines and
no resident hits. Hence:

1. `wide/row_fold.rs` `Batch::round`: the fold rounds over the claim terms (tiles of terms, ordered combine), with
   the recursive evaluation replaced by a tabulated one where values are identical. About half of a block today.
2. `wide/row_fold/native.rs` `Oracle::commit`: the per-row encode (one tile a row), salts and keyed leaves (tiles of
   columns, salts pre-drawn), column hashing. Used for A, H, the U lanes and W2.
3. `wide/row_fold/native/bat.rs` `batch_next`: the per-row transforms and per-term `add_eq`; this path also runs in
   the verifier, so it is measured on the CPU guest too.
4. Restoring A12 slot-table residency for the compact A and H planes (a dispatch change, not a kernel; Sol's item).
5. Only then, and only where Astra's phase table shows time: existing ad hoc parallel loops in `hashline` (about 600
   rayon call sites today) move to the launcher. No wholesale rewrite.

## Acceptance of each batch

- Determinism tests for every converted body: the launcher at 1, 3 and the pool's worker count gives identical
  outputs, word for word, on shapes that include an incomplete last tile; peak RSS reported at installed sizes.
- Fixed-seed equality against the pre-change code: codewords, salts, leaves, roots, transcript state and draw
  count, and the full proof bytes of a block.
- A build of the batch accepts both frozen receipts (W16R2 669,561,472 B; W16B6B/1 45,808,552 B) and passes the
  installed profile's registry, layout and seeded-digest tests (as Astra's integration gate).
- Astra's measurement on the same 52-token request, before and after, per phase, prover and CPU guest, with thread
  and device use; Antigravity's audit of the diff.

## Lean (Antigravity proves, Claude drafts the statements)

Lean models the algorithm, not the binary, the threads or the GPU; those stay with the tests above.

1. **Launcher, map form**: running a body over tiles and concatenating equals mapping the operation over the whole
   index range (a `List.map` over a split, `List.map_append`/`List.join` lemmas).
2. **Launcher, reduce form**: combining per-tile partial sums in tile order equals the sum over the whole index set
   (`Finset.sum` over a partition of the range; `List.sum_append`).
3. **Per kernel**: the tiled computation equals the model function where one exists (the row encode of a matrix
   equals encoding each row; a fold round split over columns equals the model's fold; the existing models of the
   folds and public tables). The B6b tower has no Lean model yet, so its kernels get statements 1 and 2 only.
4. Axioms within `propext`, `Classical.choice`, `Quot.sound`; the usual merge gate (compile, whole-tree build,
   duplicate-name scan, an independent read).

### Draft statements (Claude; for Antigravity to prove, rename and place, e.g. `formal/ZK60Formal/KernelLaunch.lean`)

```lean
namespace ZK60.Kernel

/-- The fixed tiling of the index range `[0, n)` into tiles of `t` consecutive indices; the last tile may be short.
It depends on `n` and `t` only, never on a number of workers (contract rule 3). -/
def tiles (n t : ℕ) : List (List ℕ) :=
  (List.range ((n + t - 1) / t)).map (fun i => (List.range t).map (fun j => i * t + j) |>.filter (· < n))

/-- The launcher, map form: each tile's outputs, placed in tile order. -/
def launchMap {α : Type*} (f : ℕ → α) (n t : ℕ) : List α := ((tiles n t).map (fun tl => tl.map f)).flatten

/-- The launcher, reduce form: one partial per tile, combined in tile order (contract rule 4). -/
def launchReduce {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n t : ℕ) : β :=
  ((tiles n t).map (fun tl => (tl.map f).sum)).sum

/-- The tiles cover the range exactly once, in order. -/
theorem tiles_flatten (n t : ℕ) (ht : 0 < t) : (tiles n t).flatten = List.range n

/-- Map form equals the sequential map. -/
theorem launchMap_eq {α : Type*} (f : ℕ → α) (n t : ℕ) (ht : 0 < t) : launchMap f n t = (List.range n).map f

/-- Reduce form equals the sequential sum. -/
theorem launchReduce_eq {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n t : ℕ) (ht : 0 < t) :
    launchReduce f n t = ((List.range n).map f).sum

/-- Independence of the tile size: any two tilings give the same result (the 1/3/N determinism test's statement). -/
theorem launchReduce_tile_indep {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n t t' : ℕ) (ht : 0 < t) (ht' : 0 < t') :
    launchReduce f n t = launchReduce f n t'

end ZK60.Kernel
```

Notes for the proofs: `tiles_flatten` is the only lemma with content (a `List.range` split by `t`); the other three
follow from it with `List.map_flatten`/`List.flatten_map` and `List.sum_flatten`. The worker count does not appear
anywhere: in the code it only decides which worker runs which tile, and the model's outputs are indexed by tile.
Per-kernel statements then take the form "the operation's model equals `launchMap`/`launchReduce` of its per-index
body" (for `Batch::round`: the round polynomial's coefficients are the `launchReduce` over claim terms of each term's
contribution), and connect to existing model functions where they exist. Avoid closing goals with `rfl` between
folds over different step functions (the deep-recursion trap recorded on 2026-11-28); rewrite with the `foldl`/`map`
lemmas instead.
