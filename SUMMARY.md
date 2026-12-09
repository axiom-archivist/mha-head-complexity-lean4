# Exact Boolean Head Complexity of Pure Multihead Attention (Lean 4.35.0)

- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, module system, zero `sorry` in `Solution.lean`, zero `native_decide`)
- **Dual exact verifiers (C++17 `-Wall -Wextra -Werror` + Python `fractions.Fraction`):** `drift == 0` on the exported finite witness files in `data/`; the C++ `--audit` mode also includes a tamper control that must be rejected
- **Verification:** `lake build`, `lake env comparator comparator.json`, `lake env lean --trust=0`, and `lake env leanchecker --paranoid` all exit `0` (see `README.md` §4 for exact commands)

## Compared theorems (`comparator.json`) and axioms (`#print axioms`)

- `MHAHeadComplexity.uha_xor_head_lower_bound` — axioms: `[propext, Classical.choice, Quot.sound]`
- `MHAHeadComplexity.uha_threshold_head_lower_bound` — axioms: `[propext, Classical.choice, Quot.sound]`
- `MHAHeadComplexity.uha_threshold_two_exact_upper_bound` — axioms: `[propext, Classical.choice, Quot.sound]`
- `MHAHeadComplexity.aha_threshold_one_head_upper_bound` — axioms: `[propext, Quot.sound]`
- `MHAHeadComplexity.aha_xor_one_head_impossible` — axioms: `[propext, Quot.sound]`
- `MHAHeadComplexity.nope_aha_xor_unbounded_heads_impossible` — axioms: `[propext, Classical.choice, Quot.sound]`
- `MHAHeadComplexity.uha_xor_exact_small_tightness` — axioms: `[propext, Quot.sound]`

Exact statements, quantifier ranges, and explicit non-claims are given in `README.md` §1–§3 and in `formalization.yaml` (`project.description`, `status.scope`, `alignment`).

## Submission

Submit the 40-character commit SHA of the pushed `main` commit to the Palomar Registry. The SHA is printed by `git rev-parse HEAD` after pushing; it is not recorded inside this file (a commit cannot contain its own SHA).
