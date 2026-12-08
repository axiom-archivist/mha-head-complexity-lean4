# Exact Boolean Head Complexity of Pure Single-Layer Multihead Attention (Lean 4.35.0)

Zero-Mathlib, module-system Lean `v4.35.0` formalization of seven universal and small-$N$ Boolean head-complexity theorems for pure single-layer Multihead Attention with fixed `[CLS]` query and linear readout (**explicitly without an MLP/FFN layer**) under Unique-Hard Attention (UHA, leftmost argmax) and Average-Hard Attention (AHA, exact uniform rational average over all argmax positions).

## 1. Research Context & Architectural Scope

Circuit-complexity studies of hard-attention transformers (Hahn, TACL 2020; Hao, Angluin, and Frank, TACL 2022; Barceló et al., ICLR 2024) established qualitative expressivity separations between Unique-Hard Attention (UHA), Average-Hard Attention (AHA), and positional encodings. This repository formalizes exact **head-count** lower bounds, upper bounds, and separations in a single-layer **pure attention** model (fixed `[CLS]` query, linear readout, **no post-attention MLP/FFN**), parameterized by arbitrary unbounded integer per-position-bit scores `score : Fin N → Bool → Int` and scalar readout values `val : Fin N → Bool → Int`.

## 2. Exact Compared Formal Statements (`MHAHeadComplexity/Challenge.lean`)

The seven declarations compared by `comparator.json` are:

1. **`MHAHeadComplexity.uha_xor_head_lower_bound`** — For all $N > 0$, any $H$-head UHA circuit (`MHACircuit N H`) computing `xorFn` satisfies $N \le H$.
2. **`MHAHeadComplexity.uha_threshold_head_lower_bound`** — For all $N > 0$ and $1 \le k \le N$, any $H$-head UHA circuit computing `threshFn k` satisfies $\min(k, N - k + 1) \le H$.
3. **`MHAHeadComplexity.uha_threshold_two_exact_upper_bound`** — For all $N \ge 3$, there exists a 2-head UHA circuit computing `threshFn 2`.
4. **`MHAHeadComplexity.aha_threshold_one_head_upper_bound`** — For all $N > 0$ and $1 \le k \le N$, there exists a 1-head AHA circuit computing `threshFn k`.
5. **`MHAHeadComplexity.aha_xor_one_head_impossible`** — For all $N \ge 2$, no 1-head AHA circuit computes `xorFn`.
6. **`MHAHeadComplexity.nope_aha_xor_unbounded_heads_impossible`** — For all $N \ge 4$ and every head count $H$, no position-invariant (`isPositionInvariant`) $H$-head AHA circuit computes `xorFn`.
7. **`MHAHeadComplexity.uha_xor_exact_small_tightness`** — There exist a 2-head UHA circuit computing `xorFn` for $N = 2$ and a 3-head UHA circuit computing `xorFn` for $N = 3$.

## 3. Separate Informal Mathematical Consequences & Scope Boundaries

*(These remarks explain consequences of the compared Lean theorems and explicitly state what lies outside the compared formal types.)*

- **Integer vs. Rational Weights:** The compared Lean declarations quantify over arbitrary unbounded `Int` scores and scalar readout contributions. Because strict argmax comparisons and strict sign separation (`> 0` vs. `< 0`) are invariant under multiplication by a positive common denominator, any finite rational-weight single-layer pure `[CLS]`-attention circuit (of arbitrary embedding dimension $d$ and arbitrary positional encodings) reduces to an integer `MHACircuit N H`; this reduction is an informal remark rather than a formalized Lean theorem over `Rat`.
- **Unbounded UHA vs. AHA Majority Separation:** Instantiating Theorem 2 at $k = \lfloor N/2 \rfloor + 1$ gives $\lceil N/2 \rceil \le H$ for UHA Majority, whereas Theorem 4 gives $H = 1$ for AHA Majority across all $N \ge 1$.
- **Exact Small-$N$ Equalities:** Theorems 1 and 7 yield $H_{\mathrm{UHA}}(\mathrm{XOR}_2) = 2$ and $H_{\mathrm{UHA}}(\mathrm{XOR}_3) = 3$; Theorems 2 and 3 yield $H_{\mathrm{UHA}}(\mathrm{THRESH}_{N,2}) = 2$ for all $N \ge 3$. Separately, because the 2-head witness `xor2UHA` has no score ties across positions, its UHA and AHA outputs coincide, yielding an AHA realization matching Theorem 5's $H \ge 2$ lower bound (though Theorem 7 itself formally states UHA computability).
- **No-MLP Boundary:** Adding a post-attention nonlinear MLP/FFN invalidates the pure-attention parity lower bounds (a single uniform AHA head already computes exact Hamming weight, from which an MLP can compute parity).

## 4. Informal Proof Account (`MHAHeadComplexity/Solution.lean`)

- **Subcube-Freezing Engine (Theorems 1 & 2):** By induction on $H$, any $H$ UHA heads can be frozen simultaneously to constants by fixing at most $H$ coordinates (`uha_freeze_all_heads`). For `xorFn`, $H < N$ leaves a free bit whose flip alters parity without changing the logit; for `threshFn k`, comparing the all-false and all-true completions forces $\min(k, N - k + 1) \le H$.
- **Constructive Witnesses (Theorems 3, 4, 7):** `thresh2UHA` subtracts leftmost-`1` and rightmost-`1` indices ($2(i_{\max} - i_{\min}) - 1$); `threshAHA` uses a single uniform zero-score head with value $2N$ on bit `1` and bias $-(2k-1)$; `xor2UHA` and `xor3UHA` are explicit integer decision-list heads verified by kernel `decide`.
- **AHA Impossibility Proofs (Theorems 5 & 6):** Theorem 5 partitions coordinates into `NONE`, `BOTH`, and `ONE` relative to the global maximum score $M$ and constructs an exact integer sign contradiction on 2, 3, or 4 vertices. Theorem 6 proves every position-invariant AHA head satisfies $\mathrm{out}(x_1) + \mathrm{out}(x_3) = 2\,\mathrm{out}(x_2)$ in `RatQ.eqv` on prefix inputs of weights 1, 2, 3, contradicting alternating parity signs.

## 5. Verification & Reproducibility

- Independent C++17 (`verifiers/verify_mha.cpp`, `-Wall -Wextra -Werror`) and Python `fractions.Fraction` (`verifiers/verify_mha_py.py`) verifiers confirm `drift == 0` on all 7 exported witness circuits in `data/`.
- Built on `leanprover/lean4:v4.35.0` using Lean's `module` system, zero Mathlib dependencies, zero `sorry` in `Solution.lean`, zero `native_decide`, exact `Challenge`/`Solution` kernel `Expr` equality, `#print axioms` strictly within `{propext, Quot.sound, Classical.choice}`, `lean --trust=0`, `leanchecker`, and `leanchecker --paranoid`.
- Licensed under the MIT License (`LICENSE`).
