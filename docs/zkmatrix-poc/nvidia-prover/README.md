# The classifier prover on Linux with an NVIDIA card

The prover in `ops/zkp-mvp/gpu-metal` can use an NVIDIA card (CUDA) for part of its work. This is a first working version. **It is tested for correctness, not tuned for speed.**

## What runs on the card
Commitments (transforms and hashing), the large matrix products of the witness, the first fold of the shared opening, and the sumcheck tables and rounds. Reading the model, checking the tables and the rest of the proof run on the processor.

The receipts have the same format as before, and the checker needs no card. A fault on the card can make a proof fail. It cannot make the checker accept a wrong receipt: the checker does not use this code.

## Build
You need 64-bit Linux, Rust 1.96.0, `gcc`, `g++`, `cmake`, and the CUDA 12.4 packages `cuda-nvrtc-dev-12-4`, `cuda-driver-dev-12-4` and `cuda-cudart-dev-12-4` from NVIDIA's own package source.

    C=/usr/local/cuda-12.4; T=$C/targets/x86_64-linux/lib
    export CUDA_ROOT=$C CUDA_PATH=$C
    export RUSTFLAGS="-L native=$C/lib64 -L native=$T -L native=$C/lib64/stubs -L native=$T/stubs"
    cargo build --release --locked --features gpu-cuda --example zk60_classify \
        --manifest-path ops/zkp-mvp/gpu-metal/hashline/Cargo.toml

We built it on Ubuntu 22.04. To run it, the machine needs NVIDIA's driver, and the program must find `libnvrtc.so.12`, for example with `LD_LIBRARY_PATH=/usr/local/cuda-12.4/lib64`.

## Switches
| Setting | Meaning |
|---|---|
| `HL_GPU=1` | use the card; if a step does not work there, the processor does it |
| `HL_GPU=1 HL_GPU_REQUIRED=1` | stop with an error if a step meant for the card fails there |
| `HL_GPU=0` | processor only |

A few steps always stay on the processor, because they are too small or their numbers do not fit the card's program. The list is in `hashline/src/gpu/mod.rs`.

## What was tested (2026-12-25)
- On a Tesla T4 (16 GB, a Google Colab machine with 2 processor threads and 12 GB of memory): the tests of all stages compare the card with the processor and find equal results; faults put in on purpose are handled.
- 16 deliberately broken versions of the code: the tests on the card failed for every one of them.
- One whole proof for Shieldstral-1.0-3B (128 tokens) with `HL_GPU_REQUIRED=1`. No step was declined. The published checker accepted the receipt on two machines and refused copies with one changed bit.
- The tests and the whole proof were then repeated on a T4 with exactly the version in this repository, with the same results. Only the broken versions were tried with a program that also held some changes to the processor part that are not in this repository yet.
- On an RTX 4090 (24 GB, 12 processor threads): three whole proofs with the version in this repository. No step was declined; the published checker accepted all three receipts and refused a copy of each with one changed bit.

## What is not claimed
- **No speed.** The whole proof took 8 to 9 minutes on the T4 machine. The card was busy 5 to 6 % of the time there and 10 to 12 % on the RTX 4090: most of the work still waits for the processor.
- The runs on the RTX 4090 were not made on an otherwise idle machine and differ a lot from each other, so we give no times for it.
- The build with `gpu-cuda` is another program than the released checker. To rebuild the released checker, see [rebuild-linux-verifier](../rebuild-linux-verifier/README.md).
