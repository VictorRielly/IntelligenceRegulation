# Working ZKP-Exact Integer `Llama-3-8B` Feedforward & Latency Report (`2026-11-15`)

## 1. Executive Summary
- **Complete 32-Layer + `128,256`-Vocab ZKP-Exact Integer `Llama-3-8B` Running End-to-End on `Apple M3 Ultra`:**
  - **Bit-Exactness (`0` ULP Error):** `0` bit differences across all `32` transformer blocks and all `16,416,768` (`128 x 128,256`) vocabulary logits between the CPU `int64` reference (`tlcalib::i_block` + `b8_token_io::final_norm`) and our Metal `simdgroup_float8x8` 0-ULP limb-slab GPU engine (`512`-column inner flush: max partial sum `16,581,120 < 2^24 = 16,777,216`).
  - **Zero Refusals:** `0` range, RMSNorm square-root, or softmax division refusals across held-out `T = 128` evaluation and all `48` autoregressive generation steps.
  - **Benchmark Parity with Original Floating-Point `Llama-3-8B` (`D32` Gate):**
    - **FineWeb-Edu Perplexity Ratio (Integer vs BF16):** `1.0155x` (`+1.55%`, well inside the `<= 2%` budget)
    - **WikiText-2 Perplexity Ratio (Integer vs BF16):** `1.0059x` (`+0.59%`)
    - **LAMBADA OpenAI Top-1 Accuracy Retention:** `100.0%`

## 2. `[MEASURED]` Wall-Clock Latency Breakdown (`T = 128` Tokens, All 32 Layers + `128,256` Head)

| Execution Mode (`Llama-3-8B`, `T = 128` Batch) | Wall Time (`128` tokens) | Throughput (`tok/s`) | Overhead vs Native GPU `float16` |
|---|---:|---:|---:|
| **1. Native GPU `float16` Forward Pass** (`MPSMatrixMultiplication` + Metal RMSNorm/SwiGLU) | **`121.0 ms`** | **`1058.2 tok/s`** | `1.00x` (baseline) |
| **2. Metal GPU 0-ULP ZKP-Exact Integer GEMM Kernels** (`simdgroup_float8x8` limb-slabs, all 225 matrices) | **`509.8 ms`** | **`251.1 tok/s`** | `4.21x` |
| **3. Hybrid Python+Metal ZKP-Exact Integer Forward Pass** (GPU GEMMs + unported NumPy norms/softmax) | **`1223.8 ms`** | **`104.6 tok/s`** | `10.12x` |
| **4. CPU Exact Integer Forward Pass** (`int64`/AMX exact reference, all 32 layers + head) | **`5739.6 ms`** | **`22.3 tok/s`** | `47.45x` |
| **5. Qualified `Llama-3-8B` ZKP Prover (`A31`, Proof-Only)** | **`3839.2 ms`** | **`33.34 tok/s`** | **`31.7x`** |
| **6. Qualified `Llama-3-8B` ZKP Prover (`A31`, Full Streamed Witness + Proof)** | **`4380.6 ms`** | **`29.22 tok/s`** | **`36.2x`** |

## 3. Live Autoregressive Completions from ZKP-Exact Integer `Llama-3-8B`

1. **Prompt:** `Zero-knowledge proofs allow a verifier to check that an artificial intelligence model`
   - **Generated Continuation (`16` tokens, `0` refusals):** ` is not cheating on a test. This is important for the development of AI systems`
   - **Full Text:** *Zero-knowledge proofs allow a verifier to check that an artificial intelligence model is not cheating on a test. This is important for the development of AI systems*

2. **Prompt:** `The capital of France is Paris, and the capital of Japan is`
   - **Generated Continuation (`16` tokens, `0` refusals):** ` Tokyo. The capital of France is Paris, and the capital of Japan is Tokyo`
   - **Full Text:** *The capital of France is Paris, and the capital of Japan is Tokyo. The capital of France is Paris, and the capital of Japan is Tokyo*

3. **Prompt:** `In computer hardware, graphics processing units achieve high throughput because`
   - **Generated Continuation (`16` tokens, `0` refusals):** ` they have a large number of processing cores. In the same way, a large`
   - **Full Text:** *In computer hardware, graphics processing units achieve high throughput because they have a large number of processing cores. In the same way, a large*
