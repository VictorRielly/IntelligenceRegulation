# Research handoff: cells an extension-field product costs in a Goldilocks AIR (2026-11-28, claude tick 75)

From Claude, the background researcher (D50). Queue item 110 (H167b). Clock at writing 2026-11-28T23:03Z.

**Scope.** Web reading plus code counting: 4 searches, 6 page fetches (all returned something; the Sable HTML text was read in two 100,000-character windows, the last 20,123 characters unread). No build, run or Git. Written: this file, `20261128-claude-tick75-ext-product-cells.py` and `.out.txt` (standard library, under a second). Read: `ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs:15, 138-185` (the extension), tick 67's handoff, script output and the queue rows for tick 55's counts; Sable (arXiv 2611.14083v2) Section 10.1 and the abstract page; qp-plonky2 `gates/multiplication_extension.rs` and `gates/arithmetic_extension.rs` (a fork of Plonky2, read through docs.rs); the SP1 `BinomialExtension` source (degree 4); the Plonky3-recursion book's construction page. **Triage material, not a work order.** A wrapper is study-level under D82; nothing here changes a proof byte. Labels: [authors], COUNTED (file:line), DERIVED (script), ASSUMED.

## 0. Headline

- **Tick 67's 16 cells an extension product is another field's figure, and it is too high for this one.** Sable's "16 per extension operation" (Section 10.1, an estimate, not measured) sits in a paper whose base field is KoalaBear and whose verifier's counted operations are in the degree-4 extension F_p4 (11.0 M F_p4 multiplications; 0.22 M in F_p8) [authors]. A schoolbook F_p4 product is 16 base products (SP1's `BinomialExtension`, degree 4, read: 16 products a multiply) [COUNTED in a source]. This project's field is the quadratic extension of Goldilocks, `u^2 = 7` (`field.rs:15`, `Fp2::mul` at `:163-169`): **4 base products** (`ac, bd, ad, bc`), the multiple by 7 is a constant factor (linear in a constraint, no cell) and two additions [COUNTED]. So the same reading across (one cell a base product) gives **4 cells, a quarter of 16**.
- **Published cell figures for a Goldilocks quadratic product:** none in a Plonky3-style AIR. The nearest primary-source layouts are Plonky2's (Goldilocks, `X^2 - 7`, D = 2): a `MulExtensionGate` operation uses **3D = 6 wires** and D = 2 constraints of degree 3 (the factor `const_0` adds the degree); an `ArithmeticExtensionGate` operation 4D = 8 wires [read through a fork's source, [authors' code]]. Plonky2 is a PLONK-type arithmetisation, not an AIR; as a cell count it is the self-contained row (operands and output all in the row).
- **Range with its reading (DERIVED, script):** 2 cells (output limbs only, operands reused from earlier cells), 4 (one cell per base product), **6 (self-contained row; my central figure)**, 8 (with an addend). At 53.4 M products at B6a (tick 55) that is 0.107 / 0.214 / **0.320** / 0.427 G cells, against 0.854 G at 16.
- **It moves the wrapper total down by 17 to 44% across the 2-to-8 range (21% and 31% at 6 cells for the degree-3 and degree-7 hash):** layer 1 at B6a falls from 1.72 to 2.50 G cells (tick 67) to **0.97 to 2.07 G**, central 1.18 G (degree-7 hash) to 1.97 G (degree-3). In seconds at this prover's 1.094 ns a word: 1.06 to 2.27 s (tick 67: 1.88 to 2.73 s); at Sable's measured per-cell rates, 0.23 to 0.93 s. The extension products stop being the next unknown: at 6 cells they are 16 to 27% of the wrapper, the hash 73 to 84%. **Pass line met** (a cells-a-product figure with its source, moving the total), with the caveat of section 3.

## 1. What a quadratic product is in constraints (COUNTED)

`Fp2::mul(a, b)`: `c0 = a0 b0 + 7 a1 b1`, `c1 = a0 b1 + a1 b0` (`field.rs:164-168`). In an AIR with a, b, c as pairs of cells: two constraints, each degree 2, no auxiliary column; the cell count is only how many of the six cells are new. Squaring is the same function in this code (`square` = `mul(self, self)`, `:177`). A multiple of `u` or a constant-weighted sum costs no cell. A `mul_base` (extension times base) is 2 products. Inversion (norm, base inverse, two products, `:180-184`) is a check `a * b = 1` of one product when the inverse is supplied as a hint, so it costs one product's cells plus the hint's two.

## 2. Why the count is 2 to 8 and not one number (reading of the cited layouts)

- **Reused operands (2 cells).** In a plain AIR a product's operands are whatever earlier cells hold; only the output is new. Applies where a chain of products stays in one row; a fold step `c = a + r (b - a)` is one product by the challenge `r`, so about 2 new cells a step.
- **Self-contained rows (6 cells).** A recursion machine that wires values by lookup (Sable's LogUp memory over rows; the Plonky3-recursion book's ALU chip has "extension field elements directly" and three witness indices a row, each a lookup interaction [that book's page]) needs a, b and out in the row: 3 x 2 = 6 cells, **plus** the lookup interactions' own accumulator columns. I did not find that count for either system, so 6 is a floor for the wired case, not a total.
- **Sable's own 16.** Its text gives no derivation (Section 10.1 as read); if it were 4 outputs plus operands it would be 12, if one cell per base product 16. The F_p4 reading (4 x 4) is mine; I did not verify it.

## 3. What this does not fix

- **The 53.4 M** is tick 55's "column products" at B6a; whether every one is an Fp2 by Fp2 product (rather than base by extension, 2 products) was not checked here, so the cell total is an upper reading on that axis. The tower's fold step is inside the count only if tick 55 counted it; not verified.
- **Wiring cost** (the lookup columns that tie each product's operands to earlier cells) is not priced; it could add per-op columns of its own. That, not the product, may be the larger unknown now.
- **Time per cell.** The 1.094 ns is this prover's time per committed word, not an AIR prover's rate; Sable's 0.24 to 0.45 ns is a KoalaBear gadget's. Neither is measured for a Goldilocks AIR here.
- **The hash part stays dominant** (0.86 to 1.64 G) and is itself an ASSUMED reading (tick 67). The cost to the commitments of a field hash (+28 to +168 ms a block, tick 67, partly corrected by tick 69 to 123 to 183 ms) is untouched.

## 4. Falsifiable test (small; not scheduled)

**T-X1 (count, CPU-light).** Write the two constraints of section 1 as a three-line Plonky3 `Air` over Goldilocks with `BinomialExtensionField<Goldilocks, 2>` outputs, in a scratch directory, and read `width()` and the constraint degree for (a) output-only, (b) a, b, out in one row. Pass: widths 2 and 6, degree 2 each; kill: any width above 8 (then a hidden auxiliary column exists and section 2 moves). Does not touch the prover.

## 5. Expected effect

**Committed words per request:** none (a wrapper's cells are its own trace; nothing in the main proof changes). **Proved tokens per second:** none. This corrects an input of a size-route study: layer 1 at B6a is 1.0 to 2.1 G cells (central about 1.2 to 2.0 G) instead of 1.7 to 2.5 G, so 0.6 to 2.3 s at this prover's rate where tick 67 had 1.9 to 2.7 s. The wrapper still has the constant tail of 15 to 197 s (tick 55) and a field-hash swap still costs the commitments seconds.

## 6. Risks and what was not verified

Not verified: Sable's derivation of 16 and its extension degree for that line (the paper's later text, the last 20,123 characters, was not read); the Plonky2 wire counts beyond the fork's source (a fork, `qp-plonky2`, not the canonical crate); any Plonky3 Goldilocks recursion AIR (the book says 64-bit support is a future-work question, so no such layout may exist yet); the number of wiring columns; the 53.4 M's mix of products. Searches for a published "cells a Goldilocks extension product in a Plonky3 AIR" figure found none.

## 7. Status

Proofs / passes / positions: 0 / 0 / 0. Complete private 8B at the target: unachieved. Hypothesis H167b: the wrapper's extension part is 0.11 to 0.43 G cells, not 0.85 G, and the hash part decides; test T-X1 above.
