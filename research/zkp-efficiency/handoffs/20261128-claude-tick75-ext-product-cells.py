"""Tick 75 (queue item 110): cells an extension-field product costs in a Goldilocks AIR, and what it does to
tick 67's wrapper total. Standard library only, no file read, well under a second."""
EXT_PRODUCTS_B6A = 53.4e6          # tick 55 table, 'column products per request' at B6a (unit ASSUMED: Fp2 products)
HASH_CELLS = {"degree-3 Poseidon2 (248 cells/perm)": 6.63e6 * 248,
              "degree-7 Poseidon2 (130 cells/perm)": 6.63e6 * 130}   # tick 67 section 1-2
RATES_NS = {"this prover 1.094 ns/word (tick 67)": 1.094, "Sable 0.24 ns/cell": 0.24, "Sable 0.45 ns/cell": 0.45}

# Goldilocks Fp2 = Fp[u]/(u^2 - 7). zkp-core field.rs:163-169 mul = 4 base products (ac, bd, ad, bc), one multiple by the
# constant 7 (linear in the constraint, no cell), two additions.
BASE_PRODUCTS_FP2 = 4
# KoalaBear Fp4 schoolbook (SP1's BinomialExtension, DEGREE 4): 16 base products. Sable's '16 per extension operation'.
BASE_PRODUCTS_FP4 = 16

CASES = [
    ("A. output only, operands reused from earlier cells (2 limbs)", 2),
    ("B. one cell per base product, Sable's 16 = 4x4 read across (4)", 4),
    ("C. self-contained row a,b,out, Plonky2 MulExtensionGate 3D wires (6)", 6),
    ("D. Plonky2 ArithmeticExtensionGate 4D wires, with addend (8)", 8),
    ("E. tick 67's figure, Sable's 16 taken for Goldilocks Fp2 (16)", 16),
]

print("== cells a product -> ext-op cells a request at B6a (53.4 M products) ==")
for name, c in CASES:
    print(f"  {name}: {EXT_PRODUCTS_B6A * c / 1e9:.3f} G cells")

print("\n== wrapper layer 1 total (hash cells + ext-op cells), G cells and seconds ==")
for hname, h in HASH_CELLS.items():
    print(f"  hash: {hname}: {h/1e9:.3f} G cells")
    for name, c in CASES:
        ext = EXT_PRODUCTS_B6A * c
        tot = h + ext
        secs = {k: tot * v * 1e-9 for k, v in RATES_NS.items()}
        share = ext / tot
        print(f"    {name[:2]} total {tot/1e9:.3f} G, ext share {share*100:4.1f}% ; " +
              "; ".join(f"{k}: {s:.2f} s" for k, s in secs.items()))

print("\n== ratio Fp4 -> Fp2 schoolbook base products ==", BASE_PRODUCTS_FP4 / BASE_PRODUCTS_FP2)
print("tick 67 total at 16 cells: ", (HASH_CELLS['degree-3 Poseidon2 (248 cells/perm)'] + 53.4e6*16)/1e9,
      (HASH_CELLS['degree-7 Poseidon2 (130 cells/perm)'] + 53.4e6*16)/1e9, "G")
# a few Plonky2-style sanity numbers
print("Plonky2 MulExtensionGate D=2: wires per op 3D =", 3*2, "; constraints per op D =", 2, "; degree 3 (const_0 factor)")
print("Plonky2 ArithmeticExtensionGate D=2: wires per op 4D =", 4*2)
