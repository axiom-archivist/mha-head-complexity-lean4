/-
  MHAHeadComplexity/Challenge.lean
  Zero-Mathlib formal specification of exact Boolean head-complexity theorems
  for single-layer pure Multihead Attention (CLS linear readout, no MLP/FFN)
  under both Unique-Hard Attention (UHA, leftmost argmax) and Average-Hard
  Attention (AHA, exact uniform rational average over all argmax positions).
-/

module

@[expose] public section

namespace MHAHeadComplexity

-- ============================================================================
-- Part A: Core Primitives (Finite Sums, Counts, Parity, Threshold, Exact RatQ)
-- ============================================================================

def finSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

def finCount : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => finCount k (fun i => p i.castSucc) + (if p ⟨k, Nat.lt_succ_self k⟩ then 1 else 0)

def hammingWeight {N : Nat} (x : Fin N → Bool) : Nat :=
  finCount N x

def xorFn {N : Nat} (x : Fin N → Bool) : Bool :=
  hammingWeight x % 2 == 1

def threshFn {N : Nat} (k : Nat) (x : Fin N → Bool) : Bool :=
  decide (k ≤ hammingWeight x)

structure RatQ where
  num : Int
  den : Nat

def RatQ.ofInt (z : Int) : RatQ := ⟨z, 1⟩

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def RatQ.isPos (q : RatQ) : Prop := 0 < q.num
def RatQ.isNeg (q : RatQ) : Prop := q.num < 0

def finRatSum : (k : Nat) → (Fin k → RatQ) → RatQ
  | 0, _ => RatQ.ofInt 0
  | k + 1, f => RatQ.add (finRatSum k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

-- ============================================================================
-- Part B: Pure Single-Layer Multihead Attention (UHA & AHA Semantics)
-- ============================================================================

/-- A single CLS-query attention head over `N` Boolean token positions.
    Allowing arbitrary per-position-bit scores `score i b` and scalar readout
    contributions `val i b` subsumes arbitrary embedding dimension `d`,
    arbitrary `Q, K, V, W_O` rational matrices (after clearing common positive
    denominators), and arbitrary positional encodings. -/
structure AttnHead (N : Nat) where
  score : Fin N → Bool → Int
  val : Fin N → Bool → Int

structure MHACircuit (N H : Nat) where
  heads : Fin H → AttnHead N
  bias : Int

/-- Scans indices `0 .. k` keeping the leftmost index maximizing `f`. -/
def argmaxScan {N : Nat} (f : Fin N → Int) : (k : Nat) → (hk : k < N) → Fin N
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let prev := argmaxScan f k (Nat.lt_of_succ_lt hk)
    let curr : Fin N := ⟨k + 1, hk⟩
    if f curr > f prev then curr else prev

/-- Unique-Hard Attention (leftmost argmax) winning position on input `x`. -/
def uhaWinner {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Fin N :=
  argmaxScan (fun i => hd.score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)

def uhaHeadOut {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  let w := uhaWinner hN hd x
  hd.val w (x w)

def uhaLogit {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (x : Fin N → Bool) : Int :=
  circ.bias + finSum H (fun h => uhaHeadOut hN (circ.heads h) x)

/-- Strict sign separation: `f x = true -> logit > 0`, `f x = false -> logit < 0`. -/
def uhaComputes {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x : Fin N → Bool, if f x then 0 < uhaLogit hN circ x else uhaLogit hN circ x < 0

/-- Maximum score attained by head `hd` on input `x`. -/
def headMaxScore {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  let w := uhaWinner hN hd x
  hd.score w (x w)

def ahaWinPred {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) (i : Fin N) : Bool :=
  decide (hd.score i (x i) = headMaxScore hN hd x)

def ahaWinCount {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Nat :=
  finCount N (ahaWinPred hN hd x)

def ahaWinSum {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  finSum N (fun i => if ahaWinPred hN hd x i then hd.val i (x i) else 0)

/-- Average-Hard Attention: exact uniform rational average over all argmax indices. -/
def ahaHeadOut {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : RatQ :=
  ⟨ahaWinSum hN hd x, ahaWinCount hN hd x⟩

def ahaLogit {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (x : Fin N → Bool) : RatQ :=
  RatQ.add (RatQ.ofInt circ.bias) (finRatSum H (fun h => ahaHeadOut hN (circ.heads h) x))

def ahaComputes {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x : Fin N → Bool, if f x then (ahaLogit hN circ x).isPos else (ahaLogit hN circ x).isNeg

/-- Position-invariant (NoPE: No Positional Encoding) attention circuit. -/
def isPositionInvariant {N H : Nat} (circ : MHACircuit N H) : Prop :=
  ∀ (h : Fin H) (i j : Fin N) (b : Bool),
    (circ.heads h).score i b = (circ.heads h).score j b ∧
    (circ.heads h).val i b = (circ.heads h).val j b

-- ============================================================================
-- Part C: Seven Exact Universal & Tight Head-Complexity Theorems
-- ============================================================================

/-- Theorem 1 (Universal UHA Parity Lower Bound):
    For every `N >= 1`, any pure single-layer UHA circuit computing `XOR_N`
    requires at least `N` attention heads. -/
theorem uha_xor_head_lower_bound {N H : Nat} (hN : 0 < N)
    (circ : MHACircuit N H) (hcomp : uhaComputes hN circ xorFn) :
    N ≤ H := by
  sorry

/-- Theorem 2 (Universal UHA Threshold / Majority Lower Bound):
    For every `N >= 1` and `1 <= k <= N`, any pure single-layer UHA circuit
    computing `THRESH_{N, k}` requires at least `min k (N - k + 1)` heads.
    In particular, Majority (`k = N/2 + 1`) requires at least `ceil(N/2)` heads. -/
theorem uha_threshold_head_lower_bound {N H k : Nat} (hN : 0 < N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (circ : MHACircuit N H) (hcomp : uhaComputes hN circ (threshFn k)) :
    min k (N - k + 1) ≤ H := by
  sorry

/-- Theorem 3 (Universal UHA THRESH_{N, 2} Exact 2-Head Upper Bound):
    For every `N >= 3`, there exists a 2-head pure UHA circuit computing
    `THRESH_{N, 2}` (matching Theorem 2 to yield exact equality `H_UHA = 2`). -/
theorem uha_threshold_two_exact_upper_bound {N : Nat} (hN3 : 3 ≤ N) :
    ∃ circ : MHACircuit N 2, uhaComputes (Nat.lt_of_lt_of_le (by decide) hN3) circ (threshFn 2) := by
  sorry

/-- Theorem 4 (Universal AHA Threshold / Majority 1-Head Upper Bound):
    For every `N >= 1` and `1 <= k <= N`, there exists a 1-head pure AHA circuit
    computing `THRESH_{N, k}` (yielding an unbounded `1` vs `ceil(N/2)`
    separation between AHA and UHA on Majority across all `N >= 1`). -/
theorem aha_threshold_one_head_upper_bound {N k : Nat} (hN : 0 < N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ circ : MHACircuit N 1, ahaComputes hN circ (threshFn k) := by
  sorry

/-- Theorem 5 (Universal AHA Parity 1-Head Impossibility):
    For every `N >= 2`, no 1-head pure AHA circuit (even with arbitrary
    position-dependent scores and values) can compute `XOR_N`. -/
theorem aha_xor_one_head_impossible {N : Nat} (hN2 : 2 ≤ N)
    (circ : MHACircuit N 1) :
    ¬ ahaComputes (Nat.lt_of_lt_of_le (by decide) hN2) circ xorFn := by
  sorry

/-- Theorem 6 (Universal NoPE AHA Unbounded-Head Parity Impossibility):
    For every `N >= 4` and every head count `H` (arbitrarily large), no
    position-invariant (NoPE) pure AHA circuit can compute `XOR_N`. -/
theorem nope_aha_xor_unbounded_heads_impossible {N H : Nat} (hN4 : 4 ≤ N)
    (circ : MHACircuit N H) (hnope : isPositionInvariant circ) :
    ¬ ahaComputes (Nat.lt_of_lt_of_le (by decide) hN4) circ xorFn := by
  sorry

/-- Theorem 7 (Exact Small-N Parity Tightness Witnesses):
    There exist explicit 2-head and 3-head pure UHA circuits computing `XOR_2`
    and `XOR_3`, matching Theorems 1 and 5 to establish exact equalities
    `H_UHA(XOR_2) = H_AHA(XOR_2) = 2` and `H_UHA(XOR_3) = 3`. -/
theorem uha_xor_exact_small_tightness :
    (∃ c2 : MHACircuit 2 2, uhaComputes (by decide) c2 xorFn) ∧
    (∃ c3 : MHACircuit 3 3, uhaComputes (by decide) c3 xorFn) := by
  sorry

end MHAHeadComplexity
