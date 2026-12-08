# CS7 — Exact Boolean Head Complexity of Pure Multihead Attention (Lean 4.35.0 Palomar Bundle)

- **Completed UTC:** `2026-12-08T11:49:39Z`
- **Toolchain:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` (Zero-Mathlib, module system, zero unpermitted axioms, zero warnings in Solution.lean)
- **Hardware:** `8` CPU cores, `51.0 GB` RAM, `225.7 GB` free disk (0 GPU)
- **Dual-Path Exact Verifiers (`C++17 -Werror` + `Python Fraction`):** `drift == 0` on all 7 witness circuits
- **C++ Built-in Audit:** `AUDIT PASS drift=0 uha_th52_err=0 aha_maj5_err=0 tamper_err=10`
- **Lean 4 Build Time:** `7.23s` | **Challenge/Solution Kernel Expr Equality:** `PASS`

## Verified Theorems (`comparator.json`)
- `MHAHeadComplexity.uha_xor_head_lower_bound` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `MHAHeadComplexity.uha_threshold_head_lower_bound` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `MHAHeadComplexity.uha_threshold_two_exact_upper_bound` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `MHAHeadComplexity.aha_threshold_one_head_upper_bound` — axioms: `['propext', 'Quot.sound']`
- `MHAHeadComplexity.aha_xor_one_head_impossible` — axioms: `['propext', 'Quot.sound']`
- `MHAHeadComplexity.nope_aha_xor_unbounded_heads_impossible` — axioms: `['propext', 'Classical.choice', 'Quot.sound']`
- `MHAHeadComplexity.uha_xor_exact_small_tightness` — axioms: `['propext', 'Quot.sound']`

## External Checker Telemetry (Reported Honestly)
- `lean_trust0_replay`: `PASS`
- `leanchecker`: `PASS`
- `leanchecker_paranoid`: `PASS`
- `con_leche`: `NOT_INSTALLED_ON_COLAB`
- `nanoda_bin`: `NOT_INSTALLED_ON_COLAB`

## Next Steps (GitHub + Palomar Registry)
1. Run Cell 2 to push directly to `https://github.com/axiom-archivist/mha-head-complexity-lean4` (`main`, Public).
2. Paste the printed 40-character commit SHA into `https://submit.palomar-registry.org`.
3. Keep all Google Drive backups strictly private.
