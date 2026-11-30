# 3B Installed W16R2 Measured Metal GPU Phase Split (Resident 1-Request Trace)
Caller: `fast` | Blocks: `26` | Excluded startup buffers: `0` | Untagged buffers: `0`
Full request wall: `8.017 s` | GPU busy union: `2.593 s` (32.3%) | Host-only idle: `5.424 s` | Buffers: `797` | Mean depth while busy: `1.05`
Prove-run window wall: `6.062 s` | Prover GPU busy union: `2.304 s` (38.0%) | Host-only idle: `3.757 s` | Buffers: `564`

## 1. Measured Per-Phase GPU Time of This Request (Full Request: Prover + Witness, MEASURED)
| group | buffers | sum spans (ms) | equal-split (s) | equal-split (ms) | ms/pos | % of request GPU U |
|---|---:|---:|---:|---:|---:|---:|
| domain_slots_14_18 | 130 | 1253.27 | 1.2533 | 1253.27 | 9.791 | 48.33% |
| commit_h | 26 | 316.62 | 0.3166 | 316.62 | 2.474 | 12.21% |
| commit_a | 26 | 301.54 | 0.3015 | 301.54 | 2.356 | 11.63% |
| witness_wprod | 232 | 425.25 | 0.2890 | 288.98 | 2.258 | 11.14% |
| other_prover_slots | 157 | 165.68 | 0.1657 | 165.68 | 1.294 | 6.39% |
| gathers_and_open_folds | 104 | 160.80 | 0.1608 | 160.80 | 1.256 | 6.20% |
| slot_19_tab | 26 | 96.25 | 0.0963 | 96.25 | 0.752 | 3.71% |
| endpoints_and_boundaries | 96 | 10.04 | 0.0100 | 10.04 | 0.078 | 0.39% |

## 2. Detailed Per-Slot & Per-Phase Buckets (Prove-Run Window, MEASURED)
| bucket | buffers | sum spans (ms) | equal-split (ms) | median (ms) | p95 (ms) | % of prover U |
|---|---:|---:|---:|---:|---:|---:|
| slot_18_14_f_zero_check_hosts_13g_13u | 26 | 511.09 | 511.09 | 19.479 | 19.740 | 22.18% |
| slot_14_03_d_zero_check_hosts_12_13d | 26 | 375.17 | 375.17 | 14.218 | 14.553 | 16.28% |
| commit_h | 26 | 316.62 | 316.62 | 11.856 | 12.338 | 13.74% |
| commit_a | 26 | 301.54 | 301.54 | 11.409 | 11.887 | 13.09% |
| slot_17_06_softmax_zero_check_hosts_07_10 | 26 | 178.36 | 178.36 | 6.887 | 6.988 | 7.74% |
| slot_15_04_q_zero_check_hosts_09q_11 | 26 | 124.31 | 124.31 | 4.779 | 4.900 | 5.39% |
| open_a_spfold | 26 | 108.66 | 108.66 | 4.161 | 4.273 | 4.72% |
| slot_19_tab_table_helper_zero_check | 26 | 96.25 | 96.25 | 3.605 | 4.004 | 4.18% |
| slot_16_05_kv_zero_check_hosts_09k_09v | 26 | 64.34 | 64.34 | 2.493 | 2.558 | 2.79% |
| open_h_spfold | 26 | 48.00 | 48.00 | 1.841 | 1.861 | 2.08% |
| slot_00_01_ss_row_sums_norm_a_private | 26 | 33.36 | 33.36 | 1.255 | 1.402 | 1.45% |
| slot_04_07_masked_row_sums_selector_private | 26 | 32.87 | 32.87 | 1.240 | 1.361 | 1.43% |
| slot_01_01m_ss_row_sums_norm_m_private | 26 | 31.95 | 31.95 | 1.184 | 1.359 | 1.39% |
| slot_03_08_limb_zero_check | 26 | 23.19 | 23.19 | 0.874 | 0.979 | 1.01% |
| slot_21_io_in_endpoint_equality | 26 | 22.41 | 22.41 | 0.833 | 0.976 | 0.97% |
| slot_22_io_out_endpoint_equality | 26 | 21.58 | 21.58 | 0.825 | 0.923 | 0.94% |
| endpoint_boundary_commit_commit | 26 | 6.44 | 6.44 | 0.239 | 0.272 | 0.28% |
| open_a_gather | 26 | 2.16 | 2.16 | 0.085 | 0.090 | 0.09% |
| open_h_gather | 26 | 1.98 | 1.98 | 0.075 | 0.083 | 0.09% |
| endpoint_boundary_open_spfold | 26 | 1.57 | 1.57 | 0.059 | 0.068 | 0.07% |
| endpoint_in_c.commit_h_commit | 1 | 0.34 | 0.34 | 0.335 | 0.335 | 0.01% |
| slot_11_13g_gate_matmul_private | 1 | 0.31 | 0.31 | 0.310 | 0.310 | 0.01% |
| endpoint_in_c.boundary_b0_commit | 1 | 0.27 | 0.27 | 0.275 | 0.275 | 0.01% |
| endpoint_out_c.commit_a_commit | 1 | 0.26 | 0.26 | 0.263 | 0.263 | 0.01% |
| endpoint_in_c.commit_a_commit | 1 | 0.22 | 0.22 | 0.219 | 0.219 | 0.01% |
| endpoint_boundary_open_gather | 26 | 0.20 | 0.20 | 0.008 | 0.008 | 0.01% |
| endpoint_in_c.open_h_spfold | 1 | 0.14 | 0.14 | 0.141 | 0.141 | 0.01% |
| endpoint_out_c.commit_h_commit | 1 | 0.14 | 0.14 | 0.141 | 0.141 | 0.01% |
| endpoint_out_c.open_a_spfold | 1 | 0.09 | 0.09 | 0.094 | 0.094 | 0.00% |
| endpoint_in_c.open_a_spfold | 1 | 0.07 | 0.07 | 0.069 | 0.069 | 0.00% |
| endpoint_out_c.open_h_spfold | 1 | 0.05 | 0.05 | 0.054 | 0.054 | 0.00% |
| endpoint_out_c.open_boundary_spfold | 1 | 0.05 | 0.05 | 0.050 | 0.050 | 0.00% |
| endpoint_in_c.open_ep_spfold | 1 | 0.02 | 0.02 | 0.017 | 0.017 | 0.00% |
| endpoint_out_c.open_a_gather | 1 | 0.02 | 0.02 | 0.015 | 0.015 | 0.00% |
| endpoint_in_c.open_h_gather | 1 | 0.02 | 0.02 | 0.015 | 0.015 | 0.00% |
| endpoint_in_c.open_a_gather | 1 | 0.01 | 0.01 | 0.013 | 0.013 | 0.00% |
| endpoint_in_c.open_ep_gather | 1 | 0.01 | 0.01 | 0.010 | 0.010 | 0.00% |
| endpoint_out_c.open_boundary_gather | 1 | 0.01 | 0.01 | 0.008 | 0.008 | 0.00% |
| endpoint_out_c.open_h_gather | 1 | 0.01 | 0.01 | 0.007 | 0.007 | 0.00% |

## 3. Separate Labelled Scaling Step: ASSUMED Share-Transfer to D65 2.267 s/request vs Borrowed 8B Proxy
| phase | 3B 1-req MEASURED (s) | 3B 1-req share (%) | 8B proxy ASSUMED (%) | delta (pp) | ASSUMED share-transfer @ D65 2.267s (s/req) | ASSUMED share-transfer (ms/pos) |
|---|---:|---:|---:|---:|---:|---:|
| commit_a | 0.3015 | 11.63% | 18.14% | -6.51 | 0.264 | 2.06 |
| commit_h | 0.3166 | 12.21% | 13.99% | -1.78 | 0.277 | 2.16 |
| domain_slots_14_18 | 1.2533 | 48.33% | 46.51% | +1.82 | 1.096 | 8.56 |
| slot_19_tab | 0.0963 | 3.71% | 3.49% | +0.23 | 0.084 | 0.66 |
| other_prover_plus_endpoints_gathers | 0.3365 | 12.98% | 11.83% | +1.15 | 0.294 | 2.30 |
| witness_wprod | 0.2890 | 11.14% | 6.05% | +5.10 | 0.253 | 1.97 |

Cold block 0 GPU union: `113.41 ms` (wall `1173.08 ms`) vs Warm blocks 1..25 median GPU union: `87.55 ms` (mean `87.56 ms`, ×26 = `2.276 s`).
