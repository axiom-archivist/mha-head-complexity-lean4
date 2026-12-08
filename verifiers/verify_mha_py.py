#!/usr/bin/env python3
"""Independent zero-shared-code exact rational verifier for pure single-layer UHA/AHA circuits."""
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path


def load_circuit_py(path: Path):
    toks = Path(path).read_text().split()
    it = iter(toks)
    mode = next(it)
    target = next(it)
    N, H, k_param, bias = int(next(it)), int(next(it)), int(next(it)), int(next(it))
    heads = []
    for _ in range(H):
        s0 = [int(next(it)) for _ in range(N)]
        s1 = [int(next(it)) for _ in range(N)]
        v0 = [int(next(it)) for _ in range(N)]
        v1 = [int(next(it)) for _ in range(N)]
        heads.append((s0, s1, v0, v1))
    return mode, target, N, H, k_param, bias, heads


def verify_circuit_py(path: Path):
    mode, target, N, H, k_param, bias, heads = load_circuit_py(path)
    errors = 0
    zero_margins = 0
    total = 0
    for bits in itertools.product((0, 1), repeat=N):
        total += 1
        logit = Fraction(bias, 1)
        for s0, s1, v0, v1 in heads:
            scores = [s1[i] if bits[i] else s0[i] for i in range(N)]
            mx = max(scores)
            if mode == "UHA":
                w = scores.index(mx)
                logit += Fraction(v1[w] if bits[w] else v0[w], 1)
            else:
                winners = [i for i in range(N) if scores[i] == mx]
                logit += Fraction(sum(v1[i] if bits[i] else v0[i] for i in winners), len(winners))
        hw = sum(bits)
        want = (hw % 2 == 1) if target == "XOR" else (hw >= k_param)
        if logit == 0:
            zero_margins += 1
            errors += 1
        elif (logit > 0) != want:
            errors += 1
    return {
        "mode": mode, "target": target, "N": N, "H": H, "k": k_param,
        "total_inputs": total, "errors": errors, "zero_margins": zero_margins,
        "pass": errors == 0,
    }


if __name__ == "__main__":
    for fp in sys.argv[1:]:
        print(json.dumps(verify_circuit_py(Path(fp))))
