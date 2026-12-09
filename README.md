# Exact Boolean Head Complexity of Pure Single-Layer Multihead Attention (Lean 4.35.0)

Zero-Mathlib, module-system Lean `v4.35.0` formalization of seven universal and small-$N$ Boolean head-complexity theorems for pure single-layer Multihead Attention with fixed `[CLS]` query and linear readout (**explicitly without an MLP/FFN layer**) under Unique-Hard Attention (UHA, leftmost argmax) and Average-Hard Attention (AHA, exact uniform rational average over all argmax positions).

This file is self-contained for offline review: the exact model definitions and the exact scope of every compared theorem are stated below, and no cited source needs to be looked up to check those statements.

## 1. Model, Source Provenance, and Scope

### 1.1 Exact formal model (as defined in `MHAHeadComplexity/Challenge.lean`)

- Input: $x : \mathrm{Fin}\,N \to \mathrm{Bool}$, i.e. a Boolean vector in $\{0,1\}^N$.
- Hamming weight: `hammingWeight x` is the number of true coordinates.
- Parity target: `xorFn x` is true iff `hammingWeight x % 2 = 1`.
- Threshold target: `threshFn k x` is true iff `k ≤ hammingWeight x`.
- One head `AttnHead N` consists of exactly two integer tables
  `score : Fin N → Bool → Int` and `val : Fin N → Bool → Int`.
  No matrix type over `Rat` or `Real` is formalized.
- A circuit `MHACircuit N H` consists of `heads : Fin H → AttnHead N` and an integer `bias`.
- UHA: each head outputs `val w (x w)` where `w` is the leftmost index maximizing `score i (x i)`; `uhaComputes` requires logit $>0$ exactly on inputs where the target is true and logit $<0$ exactly where it is false.
- AHA: each head outputs the exact rational average, represented by `RatQ ⟨num, den⟩`, of `val i (x i)` over all indices `i` attaining the maximum score (`num` is the sum of winner values and `den` is the winner count); `ahaComputes` requires the resulting `RatQ` numerator to be $>0$ exactly on true inputs and $<0$ exactly on false inputs (`RatQ.isPos` / `RatQ.isNeg` as defined in `Challenge.lean`).
- `isPositionInvariant circ` (NoPE) means every head's `score` and `val` are independent of the position index, for every position pair, head, and bit.
- There is no post-attention MLP/FFN, no softmax, and no second layer in any compared type.

### 1.2 Source provenance (offline reading)

- The seven compared theorems in §2 are presented as original results of this formalization (`sources` entry of type `original-proof` with relationship `other` in `formalization.yaml`). No theorem from an external source is formalized here.
- Three background papers are listed in `formalization.yaml` for context only (Hahn, arXiv:1906.06755; Hao, Angluin, and Frank, arXiv:2204.06618; Barceló, Kozachinskiy, Lin, and Podolskii, arXiv:2310.09064). Their qualitative circuit-complexity context for hard attention is background; none of their statements is a compared theorem in this repository, and none is needed to check the definitions or theorem types in §2.
- Consequently there is no external-source quantifier range to import: the only quantifiers that matter for verification are those written in §2, matching `Challenge.lean` literally.

## 2. Exact Compared Formal Statements (`MHAHeadComplexity/Challenge.lean`)

The seven declarations compared by `comparator.json` are, with all quantifiers as in `Challenge.lean`:

1. **`MHAHeadComplexity.uha_xor_head_lower_bound`** — For all $N,H$ with $0<N$, any $H$-head UHA circuit (`MHACircuit N H`) with `uhaComputes hN circ xorFn` satisfies $N \le H$.
2. **`MHAHeadComplexity.uha_threshold_head_lower_bound`** — For all $N,H,k$ with $0<N$, $1\le k\le N$, any $H$-head UHA circuit computing `threshFn k` satisfies $\min(k, N-k+1) \le H$.
3. **`MHAHeadComplexity.uha_threshold_two_exact_upper_bound`** — For all $N\ge 3$, there exists `circ : MHACircuit N 2` with `uhaComputes _ circ (threshFn 2)`.
4. **`MHAHeadComplexity.aha_threshold_one_head_upper_bound`** — For all $N,k$ with $0<N$ and $1\le k\le N$, there exists `circ : MHACircuit N 1` with `ahaComputes hN circ (threshFn k)`.
5. **`MHAHeadComplexity.aha_xor_one_head_impossible`** — For all $N\ge 2$ and every `circ : MHACircuit N 1`, it is not the case that `ahaComputes _ circ xorFn`.
6. **`MHAHeadComplexity.nope_aha_xor_unbounded_heads_impossible`** — For all $N,H$ with $N\ge 4$ and every `circ : MHACircuit N H` satisfying `isPositionInvariant circ`, it is not the case that `ahaComputes _ circ xorFn`.
7. **`MHAHeadComplexity.uha_xor_exact_small_tightness`** — There exists `c2 : MHACircuit 2 2` with `uhaComputes _ c2 xorFn`, and there exists `c3 : MHACircuit 3 3` with `uhaComputes _ c3 xorFn`. This statement is only about UHA at $(N,H)=(2,2)$ and $(3,3)$.

## 3. Derived Consequences, Informal Remarks, and What Is Not Claimed

The following are arithmetic/logical combinations of the compared types in §2, or explicitly informal remarks. None is an additional compared Lean theorem.

- **Majority lower bound (derived):** setting $k=\lfloor N/2\rfloor+1$ in statement 2 gives $\lceil N/2\rceil\le H$ for a UHA circuit computing that threshold; statement 4 with the same $k$ gives a 1-head AHA circuit. This $\lceil N/2\rceil$ vs $1$ comparison is a derived consequence of statements 2 and 4, not a separate compared type.
- **Exact small-$N$ and threshold-$2$ equalities (derived):** statements 1 and 7 give $H=2$ for UHA `xorFn` at $N=2$ and $H=3$ at $N=3$; statements 2 and 3 give $H=2$ for UHA `threshFn 2` for $N\ge 3$. These equalities combine a lower-bound type and an existence type; they are not separate compared declarations.
- **Integer tables vs. rational weights (informal remark only):** §2 quantifies over arbitrary unbounded `Int` score/value tables. The informal remark that a finite rational-weight pure `[CLS]` circuit can be rescaled by a common positive denominator to integer tables is **not** formalized as a Lean theorem over `Rat`/`Real`, and no such reduction theorem is claimed here.
- **No-MLP boundary (scope exclusion):** the compared types contain no post-attention MLP/FFN. No claim is made in §2 about MLP-augmented, multi-layer, or softmax-attention circuits.

Explicitly **not** claimed by the compared types:

- No statement at $N=0$; no general upper bound for UHA `xorFn` at arbitrary $N$; no AHA claim in statement 7.
- No general AHA parity upper bound for $H\ge 2$ and arbitrary $N$ (statement 5 concerns only $H=1$, $N\ge 2$; statement 6 concerns only position-invariant AHA circuits, $N\ge 4$).
- No claim for non-position-invariant AHA circuits with arbitrary $H$ beyond statement 5, and no analogous unbounded-head UHA impossibility.
- No formalization of any theorem from the three background papers listed in §1.2.

## 4. Verification & Reproducibility

All commands below are run from the repository root on `leanprover/lean4:v4.35.0`, zero Mathlib dependencies:

```bash
python3 -c 'import yaml; yaml.safe_load(open("formalization.yaml")); print("YAML OK")'
lake build MHAHeadComplexity.Challenge MHAHeadComplexity.Solution
COMPARATOR_LANDRUN="$HOME/.local/bin/landrun" COMPARATOR_LEAN4EXPORT="$HOME/.local/bin/lean4export" lake env comparator comparator.json
lake env lean --trust=0 MHAHeadComplexity/Solution.lean
lake env leanchecker --paranoid MHAHeadComplexity.Solution
g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror verifiers/verify_mha.cpp -o /tmp/verify_mha && /tmp/verify_mha --audit
python3 verifiers/verify_mha_py.py data/uha_xor2_h2.txt data/uha_xor3_h3.txt data/uha_thresh32_maj3_h2.txt data/uha_thresh82_h2.txt data/uha_thresh122_h2.txt data/aha_maj5_h1.txt data/aha_maj11_h1.txt
```

- Comparator verifies exact `Challenge`/`Solution` kernel expression equality for the seven names in `comparator.json`, with permitted axioms exactly `{propext, Quot.sound, Classical.choice}` (i.e. subset of that list). `Solution.lean` contains zero `sorry` and zero `native_decide`; `Challenge.lean`'s seven `sorry` placeholders are the compared statements themselves.
- The C++17 verifier (`verifiers/verify_mha.cpp`) and the independent Python verifier (`verifiers/verify_mha_py.py`, `fractions.Fraction`) are finite sanity checks on the exported witness files in `data/` only (`drift == 0`, plus a tamper/mutation control in the C++ `--audit` mode). They do not prove the universal statements in §2; the Lean comparator check above is the proof verification.
- Licensed under the MIT License (`LICENSE`).
