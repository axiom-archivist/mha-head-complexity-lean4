/-
  MHAHeadComplexity/Solution.lean
  Zero-Mathlib constructive kernel proofs for all definitions and theorems
  declared in MHAHeadComplexity/Challenge.lean.
-/

module

@[expose] public section

namespace MHAHeadComplexity

-- ============================================================================
-- Part A: Core Primitives (Identical Definitions to Challenge.lean)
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

structure AttnHead (N : Nat) where
  score : Fin N → Bool → Int
  val : Fin N → Bool → Int

structure MHACircuit (N H : Nat) where
  heads : Fin H → AttnHead N
  bias : Int

def argmaxScan {N : Nat} (f : Fin N → Int) : (k : Nat) → (hk : k < N) → Fin N
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let prev := argmaxScan f k (Nat.lt_of_succ_lt hk)
    let curr : Fin N := ⟨k + 1, hk⟩
    if f curr > f prev then curr else prev

def uhaWinner {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Fin N :=
  argmaxScan (fun i => hd.score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)

def uhaHeadOut {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  let w := uhaWinner hN hd x
  hd.val w (x w)

def uhaLogit {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (x : Fin N → Bool) : Int :=
  circ.bias + finSum H (fun h => uhaHeadOut hN (circ.heads h) x)

def uhaComputes {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x : Fin N → Bool, if f x then 0 < uhaLogit hN circ x else uhaLogit hN circ x < 0

def headMaxScore {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  let w := uhaWinner hN hd x
  hd.score w (x w)

def ahaWinPred {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) (i : Fin N) : Bool :=
  decide (hd.score i (x i) = headMaxScore hN hd x)

def ahaWinCount {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Nat :=
  finCount N (ahaWinPred hN hd x)

def ahaWinSum {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : Int :=
  finSum N (fun i => if ahaWinPred hN hd x i then hd.val i (x i) else 0)

-- ============================================================================
-- Helper Lemmas: finCount, finSum, argmaxScan, RatQ
-- ============================================================================

def ahaHeadOut {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) : RatQ :=
  ⟨ahaWinSum hN hd x, ahaWinCount hN hd x⟩

private theorem finCount_pos_of_true : (k : Nat) → (p : Fin k → Bool) →
    (∃ i : Fin k, p i = true) → 0 < finCount k p
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, p, ⟨i, hi⟩ => by
    by_cases hlast : i.val = k
    · have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hi'] at hi
      simp [finCount, hi]
    · have hlt : i.val < k := by omega
      let j : Fin k := ⟨i.val, hlt⟩
      have hj : p j.castSucc = true := by
        have heq : j.castSucc = i := Fin.ext rfl
        rw [heq]; exact hi
      have hpos := finCount_pos_of_true k (fun t => p t.castSucc) ⟨j, hj⟩
      simp only [finCount]
      omega

private theorem ahaWinCount_pos {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) :
    0 < ahaWinCount hN hd x := by
  apply finCount_pos_of_true
  refine ⟨uhaWinner hN hd x, ?_⟩
  simp [ahaWinPred, headMaxScore]

def ahaLogit {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (x : Fin N → Bool) : RatQ :=
  RatQ.add (RatQ.ofInt circ.bias) (finRatSum H (fun h => ahaHeadOut hN (circ.heads h) x))

def ahaComputes {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x : Fin N → Bool, if f x then (ahaLogit hN circ x).isPos else (ahaLogit hN circ x).isNeg

def isPositionInvariant {N H : Nat} (circ : MHACircuit N H) : Prop :=
  ∀ (h : Fin H) (i j : Fin N) (b : Bool),
    (circ.heads h).score i b = (circ.heads h).score j b ∧
    (circ.heads h).val i b = (circ.heads h).val j b

private theorem finCount_congr : (k : Nat) → (p q : Fin k → Bool) →
    (∀ i, p i = q i) → finCount k p = finCount k q
  | 0, _, _, _ => rfl
  | k + 1, p, q, h => by
    simp only [finCount]
    rw [finCount_congr k (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => h i.castSucc),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_congr : (k : Nat) → (f g : Fin k → Int) →
    (∀ i, f i = g i) → finSum k f = finSum k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr k (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem finCount_all_true : (k : Nat) → finCount k (fun _ => true) = k
  | 0 => rfl
  | k + 1 => by simp [finCount, finCount_all_true k]

private theorem finCount_all_false : (k : Nat) → finCount k (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by simp [finCount, finCount_all_false k]

private theorem finCount_le : (k : Nat) → (p : Fin k → Bool) → finCount k p ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, p => by
    have ih := finCount_le k (fun i => p i.castSucc)
    simp only [finCount]
    cases p ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega

private theorem finCount_le_of_imp : (k : Nat) → (p q : Fin k → Bool) →
    (∀ i, p i = true → q i = true) → finCount k p ≤ finCount k q
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, p, q, h => by
    have ih := finCount_le_of_imp k (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => h i.castSucc)
    have hlast := h ⟨k, Nat.lt_succ_self k⟩
    simp only [finCount]
    cases hp : p ⟨k, Nat.lt_succ_self k⟩
    · cases q ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega
    · rw [hlast hp]; simp; omega

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem finCount_not : (k : Nat) → (p : Fin k → Bool) →
    finCount k p + finCount k (fun i => !(p i)) = k
  | 0, _ => rfl
  | k + 1, p => by
    have ih := finCount_not k (fun i => p i.castSucc)
    simp only [finCount]
    rcases bool_cases (p ⟨k, Nat.lt_succ_self k⟩) with hp | hp <;> simp [hp] <;> omega

private theorem exists_false_of_finCount_lt : (k : Nat) → (p : Fin k → Bool) →
    finCount k p < k → ∃ i : Fin k, p i = false
  | 0, _, h => by omega
  | k + 1, p, h => by
    simp only [finCount] at h
    cases hlast : p ⟨k, Nat.lt_succ_self k⟩ with
    | false => exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    | true =>
      rw [hlast] at h
      simp at h
      have ⟨j, hj⟩ := exists_false_of_finCount_lt k (fun i => p i.castSucc) (by omega)
      exact ⟨j.castSucc, hj⟩

private theorem finCount_update_at_most_one : (k : Nat) → (p q : Fin k → Bool) → (i0 : Fin k) →
    (∀ i, i ≠ i0 → p i = q i) → finCount k q ≤ finCount k p + 1
  | 0, _, _, i0, _ => Fin.elim0 i0
  | k + 1, p, q, i0, h => by
    simp only [finCount]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      have hcast : ∀ i : Fin k, p i.castSucc = q i.castSucc := by
        intro i
        apply h i.castSucc
        intro heq
        have hv := congrArg (@Fin.val (k + 1)) heq
        rw [hi0] at hv
        dsimp at hv
        omega
      rw [finCount_congr k (fun i => p i.castSucc) (fun i => q i.castSucc) hcast]
      cases p ⟨k, Nat.lt_succ_self k⟩ <;> cases q ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega
    · have hlt : i0.val < k := by omega
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq
        have hv := congrArg (@Fin.val (k + 1)) heq
        dsimp at hv
        omega
      have hcast : ∀ i : Fin k, i ≠ j0 → p i.castSucc = q i.castSucc := by
        intro i hne
        apply h i.castSucc
        intro heq
        apply hne
        exact Fin.ext (by simpa [j0] using congrArg (@Fin.val (k + 1)) heq)
      have ih := finCount_update_at_most_one k (fun i => p i.castSucc) (fun i => q i.castSucc) j0 hcast
      rw [h ⟨k, Nat.lt_succ_self k⟩ hne_last]
      omega

private theorem finCount_flip_one : (k : Nat) → (x y : Fin k → Bool) → (i0 : Fin k) →
    (∀ i, i ≠ i0 → x i = y i) → x i0 = false → y i0 = true →
    finCount k y = finCount k x + 1
  | 0, _, _, i0, _, _, _ => Fin.elim0 i0
  | k + 1, x, y, i0, h, hx0, hy0 => by
    simp only [finCount]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hi0] at hx0 hy0
      have hcast : ∀ i : Fin k, x i.castSucc = y i.castSucc := by
        intro i
        apply h i.castSucc
        intro heq
        have hv := congrArg (@Fin.val (k + 1)) heq
        rw [hi0] at hv
        dsimp at hv
        omega
      rw [finCount_congr k (fun i => x i.castSucc) (fun i => y i.castSucc) hcast, hx0, hy0]
      simp
    · have hlt : i0.val < k := by omega
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq
        have hv := congrArg (@Fin.val (k + 1)) heq
        dsimp at hv
        omega
      have hcast : ∀ i : Fin k, i ≠ j0 → x i.castSucc = y i.castSucc := by
        intro i hne
        apply h i.castSucc
        intro heq
        apply hne
        exact Fin.ext (by simpa [j0] using congrArg (@Fin.val (k + 1)) heq)
      have hj_eq : j0.castSucc = i0 := Fin.ext rfl
      have ih := finCount_flip_one k (fun i => x i.castSucc) (fun i => y i.castSucc) j0 hcast
        (by rw [hj_eq]; exact hx0) (by rw [hj_eq]; exact hy0)
      rw [ih, h ⟨k, Nat.lt_succ_self k⟩ hne_last]
      omega

private theorem finCount_lt_prefix : (N m : Nat) → m ≤ N →
    finCount N (fun i => decide (i.val < m)) = m
  | 0, 0, _ => rfl
  | 0, m + 1, h => by omega
  | N + 1, m, h => by
    simp only [finCount]
    by_cases hm : m = N + 1
    · subst hm
      have h1 : ∀ i : Fin N, decide (i.castSucc.val < N + 1) = decide (i.val < N) := by
        intro i; simp [Fin.castSucc, i.isLt, Nat.lt_trans i.isLt (Nat.lt_succ_self N)]
      rw [finCount_congr N _ _ h1, finCount_lt_prefix N N (Nat.le_refl N)]
      simp
    · have hle : m ≤ N := by omega
      have h1 : ∀ i : Fin N, decide (i.castSucc.val < m) = decide (i.val < m) := by
        intro i; rfl
      have hnot : ¬ (N < m) := by omega
      rw [finCount_congr N _ _ h1, finCount_lt_prefix N m hle]
      simp [hnot]

private theorem finSum_const_if : (k : Nat) → (p : Fin k → Bool) → (c : Int) →
    finSum k (fun i => if p i then c else 0) = c * (finCount k p : Int)
  | 0, _, _ => by simp [finSum, finCount]
  | k + 1, p, c => by
    simp only [finSum, finCount]
    rw [finSum_const_if k (fun i => p i.castSucc) c]
    cases p ⟨k, Nat.lt_succ_self k⟩
    · simp
    · simp [Int.mul_add]

private theorem finSum_add_bias_if : (k : Nat) → (p : Fin k → Bool) → (v : Fin k → Int) → (b : Int) →
    finSum k (fun i => if p i then v i + b else 0) =
    finSum k (fun i => if p i then v i else 0) + b * (finCount k p : Int)
  | 0, _, _, _ => by simp [finSum, finCount]
  | k + 1, p, v, b => by
    simp only [finSum, finCount]
    rw [finSum_add_bias_if k (fun i => p i.castSucc) (fun i => v i.castSucc) b]
    cases p ⟨k, Nat.lt_succ_self k⟩
    · simp
    · simp [Int.mul_add]; omega

private theorem finSum_if_eq_single : (k : Nat) → (i0 : Fin k) → (f : Fin k → Int) →
    finSum k (fun i => if i = i0 then f i else 0) = f i0
  | 0, i0, _ => Fin.elim0 i0
  | k + 1, i0, f => by
    simp only [finSum]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      have hzero : finSum k (fun i : Fin k => if i.castSucc = i0 then f i.castSucc else 0) = 0 := by
        have h0 : ∀ i : Fin k, (if i.castSucc = i0 then f i.castSucc else 0) = (if false then (0 : Int) else 0) := by
          intro i
          have hne : i.castSucc ≠ i0 := by
            intro heq; have hv := congrArg (@Fin.val (k + 1)) heq; rw [hi0] at hv; dsimp at hv; omega
          simp [hne]
        rw [finSum_congr k _ _ h0, finSum_const_if k (fun _ => false) 0, finCount_all_false]; simp
      rw [hzero, hi0]; simp
    · have hlt : i0.val < k := by omega
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq; have hv := congrArg (@Fin.val (k + 1)) heq; dsimp at hv; omega
      have hcast : ∀ i : Fin k, (if i.castSucc = i0 then f i.castSucc else 0) = (if i = j0 then f i.castSucc else 0) := by
        intro i
        by_cases h : i = j0
        · subst h
          have heq : j0.castSucc = i0 := Fin.ext rfl
          simp [heq]
        · have hne : i.castSucc ≠ i0 := by
            intro heq; apply h; exact Fin.ext (by simpa [j0] using congrArg (@Fin.val (k + 1)) heq)
          simp [h, hne]
      rw [finSum_congr k _ _ hcast, finSum_if_eq_single k j0 (fun i => f i.castSucc)]
      have hj_eq : j0.castSucc = i0 := Fin.ext rfl
      simp [hne_last, hj_eq]

private theorem finSum_if_two : (k : Nat) → (i0 j0 : Fin k) → i0 ≠ j0 → (f : Fin k → Int) →
    finSum k (fun i => if (i = i0 ∨ i = j0) then f i else 0) = f i0 + f j0
  | 0, i0, _, _, _ => Fin.elim0 i0
  | k + 1, i0, j0, hne, f => by
    have hsplit : ∀ i : Fin (k + 1),
        (if (i = i0 ∨ i = j0) then f i else 0) =
        (if i = i0 then f i else 0) + (if i = j0 then f i else 0) := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp [hne]
      · by_cases hj : i = j0
        · subst hj; simp [hi]
        · simp [hi, hj]
    have hadd : ∀ (m : Nat) (a b : Fin m → Int), finSum m (fun i => a i + b i) = finSum m a + finSum m b := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih => intro a b; simp only [finSum]; rw [ih]; omega
    rw [finSum_congr (k + 1) _ _ hsplit, hadd, finSum_if_eq_single, finSum_if_eq_single]

private theorem finSum_diff_two : (k : Nat) → (f g : Fin k → Int) → (i0 j0 : Fin k) → i0 ≠ j0 →
    (∀ i, i ≠ i0 → i ≠ j0 → f i = g i) →
    finSum k f - finSum k g = (f i0 - g i0) + (f j0 - g j0) := by
  intro k f g i0 j0 hne hall
  have hsub : ∀ (m : Nat) (a b : Fin m → Int), finSum m (fun i => a i - b i) = finSum m a - finSum m b := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro a b; simp only [finSum]; rw [ih]; omega
  rw [← hsub]
  have hfg : ∀ i : Fin k, f i - g i = if (i = i0 ∨ i = j0) then (f i - g i) else 0 := by
    intro i
    by_cases h : i = i0 ∨ i = j0
    · simp [h]
    · have h1 : i ≠ i0 := fun e => h (Or.inl e)
      have h2 : i ≠ j0 := fun e => h (Or.inr e)
      simp [h, hall i h1 h2]
  rw [finSum_congr k _ _ hfg, finSum_if_two k i0 j0 hne]

private theorem finSum_diff_one : (k : Nat) → (f g : Fin k → Int) → (i0 : Fin k) →
    (∀ i, i ≠ i0 → f i = g i) →
    finSum k f - finSum k g = f i0 - g i0 := by
  intro k f g i0 hall
  have hsub : ∀ (m : Nat) (a b : Fin m → Int), finSum m (fun i => a i - b i) = finSum m a - finSum m b := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro a b; simp only [finSum]; rw [ih]; omega
  rw [← hsub]
  have hfg : ∀ i : Fin k, f i - g i = if i = i0 then (f i - g i) else 0 := by
    intro i
    by_cases h : i = i0
    · simp [h]
    · simp [h, hall i h]
  rw [finSum_congr k _ _ hfg, finSum_if_eq_single k i0]

-- ============================================================================
-- Helper Lemmas: argmaxScan Exact Leftmost Characterization
-- ============================================================================

private theorem argmaxScan_val_le {N : Nat} (f : Fin N → Int) :
    (k : Nat) → (hk : k < N) → (argmaxScan f k hk).val ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [argmaxScan]
    split
    · exact Nat.le_refl (k + 1)
    · exact Nat.le_succ_of_le (argmaxScan_val_le f k (Nat.lt_of_succ_lt hk))

private theorem argmaxScan_le {N : Nat} (f : Fin N → Int) :
    (k : Nat) → (hk : k < N) → ∀ j : Fin N, j.val ≤ k → f j ≤ f (argmaxScan f k hk)
  | 0, hk, j, hj => by
    have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]; exact Int.le_refl _
  | k + 1, hk, j, hj => by
    simp only [argmaxScan]
    have hprev := argmaxScan_le f k (Nat.lt_of_succ_lt hk)
    by_cases hjk : j.val = k + 1
    · have hj' : j = ⟨k + 1, hk⟩ := Fin.ext hjk
      rw [hj']
      split
      · exact Int.le_refl _
      · rename_i hnot; omega
    · have hle : j.val ≤ k := by omega
      have h1 := hprev j hle
      split
      · rename_i hgt; omega
      · exact h1

private theorem argmaxScan_strict_left {N : Nat} (f : Fin N → Int) :
    (k : Nat) → (hk : k < N) → ∀ j : Fin N, j.val < (argmaxScan f k hk).val → f j < f (argmaxScan f k hk)
  | 0, _, j, hj => by dsimp [argmaxScan] at hj; omega
  | k + 1, hk, j, hj => by
    simp only [argmaxScan] at hj ⊢
    split at hj
    · rename_i hgt
      simp only [hgt, ↓reduceIte]
      have hle : j.val ≤ k := by dsimp at hj; omega
      have h1 := argmaxScan_le f k (Nat.lt_of_succ_lt hk) j hle
      omega
    · rename_i hnot
      simp only [hnot, ↓reduceIte]
      exact argmaxScan_strict_left f k (Nat.lt_of_succ_lt hk) j hj

private theorem argmaxScan_eq_of_char {N : Nat} (hN : 0 < N) (f : Fin N → Int) (iStar : Fin N)
    (hleft : ∀ j : Fin N, j.val < iStar.val → f j < f iStar)
    (hright : ∀ j : Fin N, iStar.val ≤ j.val → f j ≤ f iStar) :
    argmaxScan f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) = iStar := by
  let w := argmaxScan f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)
  have hge : f iStar ≤ f w := argmaxScan_le f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) iStar (by omega)
  by_cases hlt : w.val < iStar.val
  · have := hleft w hlt; omega
  · by_cases hgt : iStar.val < w.val
    · have h1 := argmaxScan_strict_left f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) iStar hgt
      have h2 := hright w (by omega)
      dsimp only [w] at h2
      omega
    · exact Fin.ext (by omega)

-- ============================================================================
-- Part C: Unified Subcube-Freezing Engine -> Theorems 1 & 2
-- ============================================================================

private def matchesSubcube {N : Nat} (assign : Fin N → Option Bool) (x : Fin N → Bool) : Prop :=
  ∀ (i : Fin N) (b : Bool), assign i = some b → x i = b

private def availBestBit {N : Nat} (hd : AttnHead N) (assign : Fin N → Option Bool) (i : Fin N) : Bool :=
  match assign i with
  | some b => b
  | none => if hd.score i true > hd.score i false then true else false

private def availBestScore {N : Nat} (hd : AttnHead N) (assign : Fin N → Option Bool) (i : Fin N) : Int :=
  hd.score i (availBestBit hd assign i)

private theorem score_le_availBestScore {N : Nat} (hd : AttnHead N)
    (assign : Fin N → Option Bool) (x : Fin N → Bool) (hm : matchesSubcube assign x) (i : Fin N) :
    hd.score i (x i) ≤ availBestScore hd assign i := by
  unfold availBestScore availBestBit
  cases ha : assign i with
  | some b =>
    have hx := hm i b ha
    rw [hx]; exact Int.le_refl _
  | none =>
    cases hx : x i
    · by_cases hgt : hd.score i true > hd.score i false <;> simp [hgt] <;> omega
    · by_cases hgt : hd.score i true > hd.score i false <;> simp [hgt] <;> omega

private theorem freeze_one_head {N : Nat} (hN : 0 < N) (hd : AttnHead N)
    (assign : Fin N → Option Bool) :
    ∃ (assign' : Fin N → Option Bool) (c : Int),
      (∀ x, matchesSubcube assign' x → matchesSubcube assign x) ∧
      (∀ x, matchesSubcube assign' x → uhaHeadOut hN hd x = c) ∧
      finCount N (fun i => (assign' i).isSome) ≤ finCount N (fun i => (assign i).isSome) + 1 := by
  let f : Fin N → Int := availBestScore hd assign
  let iStar : Fin N := argmaxScan f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)
  let bStar : Bool := availBestBit hd assign iStar
  let assign' : Fin N → Option Bool := fun i => if i = iStar then some bStar else assign i
  refine ⟨assign', hd.val iStar bStar, ?_, ?_, ?_⟩
  · intro x hm i b ha
    by_cases hi : i = iStar
    · subst hi
      have hb : bStar = b := by simp [bStar, availBestBit, ha]
      exact hm iStar b (by simp [assign', hb])
    · exact hm i b (by simp [assign', hi, ha])
  · intro x hm
    have hm_old : matchesSubcube assign x := by
      intro i b ha
      by_cases hi : i = iStar
      · subst hi
        have hb : bStar = b := by simp [bStar, availBestBit, ha]
        exact hm iStar b (by simp [assign', hb])
      · exact hm i b (by simp [assign', hi, ha])
    have hxStar : x iStar = bStar := hm iStar bStar (by simp [assign'])
    have hw : uhaWinner hN hd x = iStar := by
      unfold uhaWinner
      apply argmaxScan_eq_of_char hN (fun i => hd.score i (x i)) iStar
      · intro j hlt
        have h1 := score_le_availBestScore hd assign x hm_old j
        have h2 := argmaxScan_strict_left f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) j hlt
        dsimp only [iStar, bStar, f, availBestScore] at h1 h2 ⊢
        rw [hxStar]
        dsimp only [iStar, bStar, f]
        omega
      · intro j _
        have h1 := score_le_availBestScore hd assign x hm_old j
        have h2 := argmaxScan_le f (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) j (by omega)
        dsimp only [iStar, bStar, f, availBestScore] at h1 h2 ⊢
        rw [hxStar]
        dsimp only [iStar, bStar, f]
        omega
    simp only [uhaHeadOut, hw, hxStar]
  · apply finCount_update_at_most_one N (fun i => (assign i).isSome) (fun i => (assign' i).isSome) iStar
    intro i hne
    simp [assign', hne]

private theorem uha_freeze_all_heads {N : Nat} (hN : 0 < N) :
    (H : Nat) → (heads : Fin H → AttnHead N) →
    ∃ (assign : Fin N → Option Bool) (C : Int),
      finCount N (fun i => (assign i).isSome) ≤ H ∧
      ∀ x : Fin N → Bool, matchesSubcube assign x → finSum H (fun h => uhaHeadOut hN (heads h) x) = C
  | 0, _ => ⟨fun _ => none, 0, by simp [finCount_all_false], fun _ _ => rfl⟩
  | H + 1, heads => by
    rcases uha_freeze_all_heads hN H (fun h => heads h.castSucc) with ⟨assign, C, hcnt, hsum⟩
    rcases freeze_one_head hN (heads ⟨H, Nat.lt_succ_self H⟩) assign with ⟨assign', c, hext, hhd, hcnt'⟩
    refine ⟨assign', C + c, by omega, ?_⟩
    intro x hm
    simp only [finSum]
    rw [hsum x (hext x hm), hhd x hm]

theorem uha_xor_head_lower_bound {N H : Nat} (hN : 0 < N)
    (circ : MHACircuit N H) (hcomp : uhaComputes hN circ xorFn) :
    N ≤ H := by
  by_cases hle : N ≤ H
  · exact hle
  · exfalso
    rcases uha_freeze_all_heads hN H circ.heads with ⟨assign, C, hcnt, hsum⟩
    have hlt : finCount N (fun i => (assign i).isSome) < N := by omega
    rcases exists_false_of_finCount_lt N (fun i => (assign i).isSome) hlt with ⟨iFree, hfree⟩
    have hnone : assign iFree = none := by
      cases h : assign iFree with
      | none => rfl
      | some _ => simp [h] at hfree
    let x0 : Fin N → Bool := fun i => (assign i).getD false
    let x1 : Fin N → Bool := fun i => if i = iFree then true else (assign i).getD false
    have hm0 : matchesSubcube assign x0 := by intro i b ha; simp [x0, ha]
    have hm1 : matchesSubcube assign x1 := by
      intro i b ha
      by_cases hi : i = iFree
      · subst hi; rw [hnone] at ha; cases ha
      · simp [x1, hi, ha]
    have hl0 : uhaLogit hN circ x0 = circ.bias + C := by simp [uhaLogit, hsum x0 hm0]
    have hl1 : uhaLogit hN circ x1 = circ.bias + C := by simp [uhaLogit, hsum x1 hm1]
    have hhw : hammingWeight x1 = hammingWeight x0 + 1 := by
      unfold hammingWeight
      apply finCount_flip_one N x0 x1 iFree
      · intro i hne; simp [x0, x1, hne]
      · simp [x0, hnone]
      · simp [x1]
    have hc0 := hcomp x0
    have hc1 := hcomp x1
    rw [hl0] at hc0
    rw [hl1] at hc1
    unfold xorFn at hc0 hc1
    rw [hhw] at hc1
    by_cases hp : hammingWeight x0 % 2 = 1
    · have hp1 : (hammingWeight x0 + 1) % 2 = 0 := by omega
      simp [hp] at hc0
      simp [hp1] at hc1
      omega
    · have hp0 : hammingWeight x0 % 2 = 0 := by omega
      have hp1 : (hammingWeight x0 + 1) % 2 = 1 := by omega
      simp [hp0] at hc0
      simp [hp1] at hc1
      omega

theorem uha_threshold_head_lower_bound {N H k : Nat} (hN : 0 < N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (circ : MHACircuit N H) (hcomp : uhaComputes hN circ (threshFn k)) :
    min k (N - k + 1) ≤ H := by
  have _ := hk1
  rcases uha_freeze_all_heads hN H circ.heads with ⟨assign, C, hcnt, hsum⟩
  let xLo : Fin N → Bool := fun i => (assign i).getD false
  let xHi : Fin N → Bool := fun i => (assign i).getD true
  have hmLo : matchesSubcube assign xLo := by intro i b ha; simp [xLo, ha]
  have hmHi : matchesSubcube assign xHi := by intro i b ha; simp [xHi, ha]
  have hLo_le : hammingWeight xLo ≤ H := by
    have h1 : finCount N xLo ≤ finCount N (fun i => (assign i).isSome) := by
      apply finCount_le_of_imp
      intro i hx
      cases ha : assign i with
      | none => simp [xLo, ha] at hx
      | some _ => simp
    unfold hammingWeight; omega
  have hHi_ge : N - H ≤ hammingWeight xHi := by
    have h1 : finCount N (fun i => !(xHi i)) ≤ finCount N (fun i => (assign i).isSome) := by
      apply finCount_le_of_imp
      intro i hx
      cases ha : assign i with
      | none => simp [xHi, ha] at hx
      | some _ => simp
    have hcomp_not := finCount_not N xHi
    unfold hammingWeight; omega
  have hcLo := hcomp xLo
  have hcHi := hcomp xHi
  have hlLo : uhaLogit hN circ xLo = circ.bias + C := by simp [uhaLogit, hsum xLo hmLo]
  have hlHi : uhaLogit hN circ xHi = circ.bias + C := by simp [uhaLogit, hsum xHi hmHi]
  rw [hlLo] at hcLo
  rw [hlHi] at hcHi
  by_cases h1 : k ≤ hammingWeight xLo
  · omega
  · by_cases h2 : k ≤ hammingWeight xHi
    · exfalso
      simp [threshFn, h1] at hcLo
      simp [threshFn, h2] at hcHi
      omega
    · omega

-- ============================================================================
-- Part D: Theorem 3 (Exact 2-Head UHA Circuit for THRESH_{N, 2}, ALL N >= 3)
-- ============================================================================

private def thresh2UHA (N : Nat) : MHACircuit N 2 where
  bias := -1
  heads := fun h =>
    if h.val = 0 then
      { score := fun i b => if b then (2 * N : Int) - (i.val : Int) else 0
        val   := fun i b => if b then -2 * (i.val : Int) else 0 }
    else
      { score := fun i b => if b then (N : Int) + (i.val : Int) else 0
        val   := fun i b => if b then 2 * (i.val : Int) else 0 }

private theorem exists_true_of_hw_pos : (k : Nat) → (x : Fin k → Bool) →
    0 < finCount k x → ∃ i : Fin k, x i = true
  | 0, _, h => by simp [finCount] at h
  | k + 1, x, h => by
    simp only [finCount] at h
    cases hl : x ⟨k, Nat.lt_succ_self k⟩ with
    | true => exact ⟨⟨k, Nat.lt_succ_self k⟩, hl⟩
    | false =>
      rw [hl] at h; simp at h
      rcases exists_true_of_hw_pos k (fun i => x i.castSucc) h with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private theorem exists_two_true_of_hw_ge2 : (k : Nat) → (x : Fin k → Bool) →
    2 ≤ finCount k x → ∃ i j : Fin k, i.val < j.val ∧ x i = true ∧ x j = true
  | 0, _, h => by simp [finCount] at h
  | k + 1, x, h => by
    simp only [finCount] at h
    cases hl : x ⟨k, Nat.lt_succ_self k⟩ with
    | true =>
      rw [hl] at h; simp at h
      rcases exists_true_of_hw_pos k (fun i => x i.castSucc) (by omega) with ⟨i, hi⟩
      exact ⟨i.castSucc, ⟨k, Nat.lt_succ_self k⟩, i.isLt, hi, hl⟩
    | false =>
      rw [hl] at h; simp at h
      rcases exists_two_true_of_hw_ge2 k (fun i => x i.castSucc) h with ⟨i, j, hij, hi, hj⟩
      exact ⟨i.castSucc, j.castSucc, hij, hi, hj⟩

private theorem all_false_of_hw_zero : (k : Nat) → (x : Fin k → Bool) →
    finCount k x = 0 → ∀ i : Fin k, x i = false
  | 0, _, _, i => Fin.elim0 i
  | k + 1, x, h, i => by
    simp only [finCount] at h
    by_cases hlast : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hi]
      cases hl : x ⟨k, Nat.lt_succ_self k⟩
      · rfl
      · rw [hl] at h; simp at h
    · have hlt : i.val < k := by omega
      have h0 : finCount k (fun t => x t.castSucc) = 0 := by
        cases hl : x ⟨k, Nat.lt_succ_self k⟩ <;> rw [hl] at h <;> simp at h <;> omega
      have := all_false_of_hw_zero k (fun t => x t.castSucc) h0 ⟨i.val, hlt⟩
      have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      simpa [heq] using this

private theorem unique_true_of_hw_eq1 : (k : Nat) → (x : Fin k → Bool) →
    finCount k x = 1 → ∀ i j : Fin k, x i = true → x j = true → i = j
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | k + 1, x, h, i, j, hi, hj => by
    simp only [finCount] at h
    cases hl : x ⟨k, Nat.lt_succ_self k⟩ with
    | true =>
      rw [hl] at h; simp at h
      have h0 := all_false_of_hw_zero k (fun t => x t.castSucc) h
      have hi_k : i.val = k := by
        by_cases hne : i.val = k
        · exact hne
        · exfalso
          have hlt : i.val < k := by omega
          have := h0 ⟨i.val, hlt⟩
          have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
          rw [heq] at this; rw [this] at hi; cases hi
      have hj_k : j.val = k := by
        by_cases hne : j.val = k
        · exact hne
        · exfalso
          have hlt : j.val < k := by omega
          have := h0 ⟨j.val, hlt⟩
          have heq : (⟨j.val, hlt⟩ : Fin k).castSucc = j := Fin.ext rfl
          rw [heq] at this; rw [this] at hj; cases hj
      exact Fin.ext (by omega)
    | false =>
      rw [hl] at h; simp at h
      have hi_lt : i.val < k := by
        by_cases hlt : i.val < k
        · exact hlt
        · exfalso
          have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hl] at hi; cases hi
      have hj_lt : j.val < k := by
        by_cases hlt : j.val < k
        · exact hlt
        · exfalso
          have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hl] at hj; cases hj
      have heq := unique_true_of_hw_eq1 k (fun t => x t.castSucc) h ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩
        (by simpa [Fin.castSucc] using hi) (by simpa [Fin.castSucc] using hj)
      exact Fin.ext (congrArg (@Fin.val k) heq)

theorem uha_threshold_two_exact_upper_bound {N : Nat} (hN3 : 3 ≤ N) :
    ∃ circ : MHACircuit N 2, uhaComputes (Nat.lt_of_lt_of_le (by decide) hN3) circ (threshFn 2) := by
  have hN : 0 < N := Nat.lt_of_lt_of_le (by decide) hN3
  refine ⟨thresh2UHA N, fun x => ?_⟩
  let c := thresh2UHA N
  have hlogit : uhaLogit hN c x = -1 + uhaHeadOut hN (c.heads 0) x + uhaHeadOut hN (c.heads 1) x := by
    change -1 + ((0 + uhaHeadOut hN (c.heads 0) x) + uhaHeadOut hN (c.heads 1) x) = _
    omega
  rw [hlogit]
  let w0 := uhaWinner hN (c.heads 0) x
  let w1 := uhaWinner hN (c.heads 1) x
  by_cases h2 : 2 ≤ hammingWeight x
  · simp only [threshFn, decide_eq_true_eq, h2, ↓reduceIte]
    rcases exists_two_true_of_hw_ge2 N x h2 with ⟨i0, j0, hij, hi0, hj0⟩
    have hw0_ge : (c.heads 0).score i0 true ≤ (c.heads 0).score w0 (x w0) := by
      have := argmaxScan_le (fun i => (c.heads 0).score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) i0 (by omega)
      simpa [w0, uhaWinner, hi0] using this
    have hw0_true : x w0 = true := by
      cases hx : x w0
      · simp [c, thresh2UHA, hx] at hw0_ge; omega
      · rfl
    have hw0_le_i0 : w0.val ≤ i0.val := by
      simp [c, thresh2UHA, hw0_true] at hw0_ge; omega
    have hw1_ge : (c.heads 1).score j0 true ≤ (c.heads 1).score w1 (x w1) := by
      have := argmaxScan_le (fun i => (c.heads 1).score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) j0 (by omega)
      simpa [w1, uhaWinner, hj0] using this
    have hw1_true : x w1 = true := by
      cases hx : x w1
      · simp [c, thresh2UHA, hx] at hw1_ge; omega
      · rfl
    have hw1_ge_j0 : j0.val ≤ w1.val := by
      simp [c, thresh2UHA, hw1_true] at hw1_ge; omega
    have hout0 : uhaHeadOut hN (c.heads 0) x = -2 * (w0.val : Int) := by
      change (c.heads 0).val w0 (x w0) = -2 * (w0.val : Int)
      rw [hw0_true]; simp [c, thresh2UHA]
    have hout1 : uhaHeadOut hN (c.heads 1) x = 2 * (w1.val : Int) := by
      change (c.heads 1).val w1 (x w1) = 2 * (w1.val : Int)
      rw [hw1_true]; simp [c, thresh2UHA]
    rw [hout0, hout1]
    omega
  · have h2f : threshFn 2 x = false := by simp [threshFn, h2]
    rw [h2f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hhw : hammingWeight x = 0 ∨ hammingWeight x = 1 := by omega
    rcases hhw with h0 | h1
    · have hall := all_false_of_hw_zero N x h0
      have hout0 : uhaHeadOut hN (c.heads 0) x = 0 := by simp [uhaHeadOut, c, thresh2UHA, hall]
      have hout1 : uhaHeadOut hN (c.heads 1) x = 0 := by simp [uhaHeadOut, c, thresh2UHA, hall]
      rw [hout0, hout1]; omega
    · rcases exists_true_of_hw_pos N x (by unfold hammingWeight at h1; omega) with ⟨i0, hi0⟩
      have hw0_ge : (c.heads 0).score i0 true ≤ (c.heads 0).score w0 (x w0) := by
        have := argmaxScan_le (fun i => (c.heads 0).score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) i0 (by omega)
        simpa [w0, uhaWinner, hi0] using this
      have hw0_true : x w0 = true := by
        cases hx : x w0
        · simp [c, thresh2UHA, hx] at hw0_ge; omega
        · rfl
      have hw1_ge : (c.heads 1).score i0 true ≤ (c.heads 1).score w1 (x w1) := by
        have := argmaxScan_le (fun i => (c.heads 1).score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) i0 (by omega)
        simpa [w1, uhaWinner, hi0] using this
      have hw1_true : x w1 = true := by
        cases hx : x w1
        · simp [c, thresh2UHA, hx] at hw1_ge; omega
        · rfl
      have heq : w0 = w1 := unique_true_of_hw_eq1 N x h1 w0 w1 hw0_true hw1_true
      have hout0 : uhaHeadOut hN (c.heads 0) x = -2 * (w0.val : Int) := by
        change (c.heads 0).val w0 (x w0) = -2 * (w0.val : Int)
        rw [hw0_true]; simp [c, thresh2UHA]
      have hout1 : uhaHeadOut hN (c.heads 1) x = 2 * (w1.val : Int) := by
        change (c.heads 1).val w1 (x w1) = 2 * (w1.val : Int)
        rw [hw1_true]; simp [c, thresh2UHA]
      rw [hout0, hout1, heq]
      omega

-- ============================================================================
-- Part E: Theorem 4 (Universal 1-Head AHA Upper Bound for THRESH_{N, k})
-- ============================================================================

private def threshAHA (N k : Nat) : MHACircuit N 1 where
  bias := -(2 * (k : Int) - 1)
  heads := fun _ =>
    { score := fun _ _ => 0
      val   := fun _ b => if b then (2 * (N : Int)) else 0 }

theorem aha_threshold_one_head_upper_bound {N k : Nat} (hN : 0 < N)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ circ : MHACircuit N 1, ahaComputes hN circ (threshFn k) := by
  have _ := hk1
  have _ := hkN
  refine ⟨threshAHA N k, fun x => ?_⟩
  let hd := (threshAHA N k).heads 0
  have hpred : ∀ i : Fin N, ahaWinPred hN hd x i = true := by
    intro i; simp [ahaWinPred, headMaxScore, hd, threshAHA]
  have hcnt : ahaWinCount hN hd x = N := by
    unfold ahaWinCount
    rw [finCount_congr N (ahaWinPred hN hd x) (fun _ => true) hpred, finCount_all_true]
  have hsum : ahaWinSum hN hd x = (2 * (N : Int)) * (hammingWeight x : Int) := by
    unfold ahaWinSum hammingWeight
    have hf : ∀ i : Fin N, (if ahaWinPred hN hd x i then hd.val i (x i) else 0) =
                           (if x i then (2 * (N : Int)) else 0) := by
      intro i; rw [hpred i]; simp [hd, threshAHA]
    rw [finSum_congr N _ _ hf, finSum_const_if]
  have hnum : (ahaLogit hN (threshAHA N k) x).num =
      (N : Int) * (2 * (hammingWeight x : Int) - (2 * (k : Int) - 1)) := by
    change (-(2 * (k : Int) - 1)) * (1 * ahaWinCount hN hd x : Nat) +
           (0 * (ahaWinCount hN hd x : Int) + ahaWinSum hN hd x * 1) * 1 = _
    rw [hcnt, hsum]
    have hNcast : ((1 * N : Nat) : Int) = (N : Int) := by simp
    rw [hNcast]
    have hmul : (2 * (N : Int)) * (hammingWeight x : Int) = (N : Int) * (2 * (hammingWeight x : Int)) := by
      rw [Int.mul_comm 2 (N : Int), Int.mul_assoc]
    rw [hmul, Int.mul_sub]
    have hneg : (-(2 * (k : Int) - 1)) * (N : Int) = -((N : Int) * (2 * (k : Int) - 1)) := by
      rw [Int.neg_mul, Int.mul_comm]
    rw [hneg]
    omega
  by_cases hge : k ≤ hammingWeight x
  · simp only [threshFn, decide_eq_true_eq, hge, ↓reduceIte, RatQ.isPos, hnum]
    have hpos1 : (0 : Int) < (N : Int) := by omega
    have hpos2 : (0 : Int) < 2 * (hammingWeight x : Int) - (2 * (k : Int) - 1) := by omega
    exact Int.mul_pos hpos1 hpos2
  · have hgef : threshFn k x = false := by simp [threshFn, hge]
    rw [hgef]
    simp only [Bool.false_eq_true, ↓reduceIte, RatQ.isNeg, hnum]
    have hpos1 : (0 : Int) < (N : Int) := by omega
    have hneg2 : 2 * (hammingWeight x : Int) - (2 * (k : Int) - 1) < 0 := by omega
    have hpos_neg : (0 : Int) < (N : Int) * (-(2 * (hammingWeight x : Int) - (2 * (k : Int) - 1))) :=
      Int.mul_pos hpos1 (by omega)
    rw [Int.mul_neg] at hpos_neg
    omega

-- ============================================================================
-- Part F: Theorem 5 (Universal 1-Head AHA Parity Impossibility, ALL N >= 2)
-- ============================================================================

private theorem aha_one_head_num {N : Nat} (hN : 0 < N) (circ : MHACircuit N 1) (x : Fin N → Bool) :
    (ahaLogit hN circ x).num =
    finSum N (fun i => if ahaWinPred hN (circ.heads 0) x i then (circ.heads 0).val i (x i) + circ.bias else 0) := by
  let hd := circ.heads 0
  have h1 : (ahaLogit hN circ x).num =
      circ.bias * (ahaWinCount hN hd x : Int) + ahaWinSum hN hd x := by
    change circ.bias * ((1 * ahaWinCount hN hd x : Nat) : Int) +
           (0 * (ahaWinCount hN hd x : Int) + ahaWinSum hN hd x * 1) * 1 = _
    simp
  unfold ahaWinCount at h1
  dsimp only [hd] at h1
  rw [h1, ahaWinSum, finSum_add_bias_if]
  omega

private theorem headMaxScore_eq_of_hit {N : Nat} (hN : 0 < N) (hd : AttnHead N)
    (M : Int) (hM_ge : ∀ i b, hd.score i b ≤ M) (x : Fin N → Bool)
    (i0 : Fin N) (hhit : hd.score i0 (x i0) = M) :
    headMaxScore hN hd x = M := by
  have hle : headMaxScore hN hd x ≤ M := hM_ge (uhaWinner hN hd x) (x (uhaWinner hN hd x))
  have hge : M ≤ headMaxScore hN hd x := by
    have := argmaxScan_le (fun i => hd.score i (x i)) (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) i0 (by omega)
    simpa [headMaxScore, uhaWinner, hhit] using this
  omega

theorem aha_xor_one_head_impossible {N : Nat} (hN2 : 2 ≤ N)
    (circ : MHACircuit N 1) :
    ¬ ahaComputes (Nat.lt_of_lt_of_le (by decide) hN2) circ xorFn := by
  have hN : 0 < N := Nat.lt_of_lt_of_le (by decide) hN2
  intro hcomp
  let hd := circ.heads 0
  let v' : Fin N → Bool → Int := fun i b => hd.val i b + circ.bias
  let S : (Fin N → Bool) → Int := fun x =>
    finSum N (fun i => if ahaWinPred hN hd x i then v' i (x i) else 0)
  have hS : ∀ x, if xorFn x then 0 < S x else S x < 0 := by
    intro x
    have hx := hcomp x
    simpa [RatQ.isPos, RatQ.isNeg, aha_one_head_num, S, v', hd] using hx
  -- Global maximum score M across all (i, b)
  let topBit : Fin N → Bool := fun i => if hd.score i true > hd.score i false then true else false
  let topSc : Fin N → Int := fun i => hd.score i (topBit i)
  let iM : Fin N := argmaxScan topSc (N - 1) (Nat.sub_lt hN Nat.zero_lt_one)
  let bM : Bool := topBit iM
  let M : Int := hd.score iM bM
  have hM_ge : ∀ i b, hd.score i b ≤ M := by
    intro i b
    have h1 : hd.score i b ≤ topSc i := by
      unfold topSc topBit; cases b <;> split <;> omega
    have h2 : topSc i ≤ topSc iM := argmaxScan_le topSc (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) i (by omega)
    exact Int.le_trans h1 h2
  -- Case 1: some coordinate j never achieves M
  by_cases hnone : ∃ j : Fin N, hd.score j false ≠ M ∧ hd.score j true ≠ M
  · rcases hnone with ⟨j, hjf, hjt⟩
    have hj_ne : j ≠ iM := by
      intro heq
      rw [heq] at hjf hjt
      rcases bool_cases bM with hb | hb
      · exact hjf (by simp [M, hb])
      · exact hjt (by simp [M, hb])
    let x0 : Fin N → Bool := fun k => if k = iM then bM else false
    let x1 : Fin N → Bool := fun k => if k = j then true else x0 k
    have hm0 : headMaxScore hN hd x0 = M := headMaxScore_eq_of_hit hN hd M hM_ge x0 iM (by simp [x0, M])
    have hm1 : headMaxScore hN hd x1 = M := headMaxScore_eq_of_hit hN hd M hM_ge x1 iM (by simp [x1, x0, hj_ne.symm, M])
    have hS_eq : S x0 = S x1 := by
      apply finSum_congr
      intro k
      by_cases hkj : k = j
      · subst hkj
        have h0f : ahaWinPred hN hd x0 k = false := by
          simp only [ahaWinPred, hm0]; simp [x0, hj_ne, hjf]
        have h1f : ahaWinPred hN hd x1 k = false := by
          simp only [ahaWinPred, hm1]; simp [x1, hjt]
        simp [h0f, h1f]
      · have hx : x1 k = x0 k := by simp [x1, hkj]
        simp only [ahaWinPred, hm0, hm1, hx]
    have hhw : hammingWeight x1 = hammingWeight x0 + 1 := by
      unfold hammingWeight
      apply finCount_flip_one N x0 x1 j (fun k hk => by simp [x1, hk]) (by simp [x0, hj_ne]) (by simp [x1])
    have h0 := hS x0; have h1 := hS x1
    rw [hS_eq] at h0
    unfold xorFn at h0 h1
    rw [hhw] at h1
    by_cases hp : hammingWeight x0 % 2 = 1
    · have hp1 : (hammingWeight x0 + 1) % 2 = 0 := by omega
      simp [hp] at h0; simp [hp1] at h1; omega
    · have hp0 : hammingWeight x0 % 2 = 0 := by omega
      have hp1 : (hammingWeight x0 + 1) % 2 = 1 := by omega
      simp [hp0] at h0; simp [hp1] at h1; omega
  · have hall_hit : ∀ k : Fin N, hd.score k false = M ∨ hd.score k true = M := by
      intro k
      by_cases hf : hd.score k false = M
      · exact Or.inl hf
      · by_cases ht : hd.score k true = M
        · exact Or.inr ht
        · exact absurd ⟨k, hf, ht⟩ hnone
    -- Subcase 2a: two distinct coordinates both have BOTH bits achieving M
    by_cases hboth2 : ∃ i j : Fin N, i ≠ j ∧
        hd.score i false = M ∧ hd.score i true = M ∧ hd.score j false = M ∧ hd.score j true = M
    · rcases hboth2 with ⟨i, j, hij, hif, hit, hjf, hjt⟩
      let x00 : Fin N → Bool := fun _ => false
      let x10 : Fin N → Bool := fun k => if k = i then true else false
      let x01 : Fin N → Bool := fun k => if k = j then true else false
      let x11 : Fin N → Bool := fun k => if k = i ∨ k = j then true else false
      have hm00 : headMaxScore hN hd x00 = M := headMaxScore_eq_of_hit hN hd M hM_ge x00 i (by simp [x00, hif])
      have hm10 : headMaxScore hN hd x10 = M := headMaxScore_eq_of_hit hN hd M hM_ge x10 i (by simp [x10, hit])
      have hm01 : headMaxScore hN hd x01 = M := headMaxScore_eq_of_hit hN hd M hM_ge x01 i (by simp [x01, hij, hif])
      have hm11 : headMaxScore hN hd x11 = M := headMaxScore_eq_of_hit hN hd M hM_ge x11 i (by simp [x11, hit])
      have hd1 : S x10 - S x00 = v' i true - v' i false := by
        unfold S
        rw [finSum_diff_one N _ _ i]
        · simp only [ahaWinPred, hm10, hm00]; simp [x10, x00, hit, hif]
        · intro k hk
          have hx : x10 k = x00 k := by simp [x10, x00, hk]
          simp only [ahaWinPred, hm10, hm00, hx]
      have hd2 : S x11 - S x01 = v' i true - v' i false := by
        unfold S
        rw [finSum_diff_one N _ _ i]
        · simp only [ahaWinPred, hm11, hm01]; simp [x11, x01, hit, hif, hij]
        · intro k hk
          have hx : x11 k = x01 k := by simp [x11, x01, hk]
          simp only [ahaWinPred, hm11, hm01, hx]
      -- Now x00 has hw=0 (even), x10 & x01 have hw=1 (odd), x11 has hw=2 (even)!
      have hw00 : hammingWeight x00 = 0 := finCount_all_false N
      have hw10 : hammingWeight x10 = 1 := by
        have := finCount_flip_one N x00 x10 i (fun k hk => by simp [x00, x10, hk]) rfl (by simp [x10])
        unfold hammingWeight at hw00 ⊢; omega
      have hw01 : hammingWeight x01 = 1 := by
        have := finCount_flip_one N x00 x01 j (fun k hk => by simp [x00, x01, hk]) rfl (by simp [x01])
        unfold hammingWeight at hw00 ⊢; omega
      have hw11 : hammingWeight x11 = 2 := by
        have := finCount_flip_one N x10 x11 j (fun k hk => by simp [x10, x11, hk]) (by simp [x10, hij.symm]) (by simp [x11])
        unfold hammingWeight at hw10 ⊢; omega
      have c00 := hS x00; have c10 := hS x10; have c01 := hS x01; have c11 := hS x11
      simp [xorFn, hw00] at c00
      simp [xorFn, hw10] at c10
      simp [xorFn, hw01] at c01
      simp [xorFn, hw11] at c11
      omega
    · -- Subcase 2b: exactly one coordinate i has BOTH bits achieving M
      by_cases hboth1 : ∃ i : Fin N, hd.score i false = M ∧ hd.score i true = M
      · rcases hboth1 with ⟨i, hif, hit⟩
        -- Pick any j != i (exists since N >= 2)
        have hex_j : ∃ j : Fin N, j ≠ i := by
          by_cases hi0 : i.val = 0
          · refine ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
          · refine ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
        rcases hex_j with ⟨j, hji⟩
        have hj_not_both : ¬ (hd.score j false = M ∧ hd.score j true = M) := fun hb =>
          hboth2 ⟨i, j, hji.symm, hif, hit, hb.1, hb.2⟩
        -- Choose j's winning bit bj and non-winning bit !bj
        let bj : Bool := decide (hd.score j true = M)
        have hjb : hd.score j bj = M := by
          rcases hall_hit j with hf | ht
          · by_cases ht2 : hd.score j true = M
            · exact absurd ⟨hf, ht2⟩ hj_not_both
            · simp [bj, ht2, hf]
          · simp [bj, ht]
        have hjnb : hd.score j (!bj) ≠ M := by
          rcases hall_hit j with hf | ht
          · by_cases ht2 : hd.score j true = M
            · exact absurd ⟨hf, ht2⟩ hj_not_both
            · simp [bj, ht2]
          · have hf2 : hd.score j false ≠ M := fun hf => hj_not_both ⟨hf, ht⟩
            simp [bj, ht, hf2]
        let base : Fin N → Bool := fun k => if k = j then !bj else false
        let x0nb : Fin N → Bool := fun k => if k = i then false else base k
        let x1nb : Fin N → Bool := fun k => if k = i then true else base k
        let x0b  : Fin N → Bool := fun k => if k = j then bj else x0nb k
        let x1b  : Fin N → Bool := fun k => if k = j then bj else x1nb k
        have hm0nb : headMaxScore hN hd x0nb = M := headMaxScore_eq_of_hit hN hd M hM_ge x0nb i (by simp [x0nb, hif])
        have hm1nb : headMaxScore hN hd x1nb = M := headMaxScore_eq_of_hit hN hd M hM_ge x1nb i (by simp [x1nb, hit])
        have hm0b  : headMaxScore hN hd x0b  = M := headMaxScore_eq_of_hit hN hd M hM_ge x0b  i (by simp [x0b, x0nb, hji.symm, hif])
        have hm1b  : headMaxScore hN hd x1b  = M := headMaxScore_eq_of_hit hN hd M hM_ge x1b  i (by simp [x1b, x1nb, hji.symm, hit])
        have hd0 : S x0b - S x0nb = v' j bj := by
          unfold S
          rw [finSum_diff_one N _ _ j]
          · simp only [ahaWinPred, hm0b, hm0nb]; simp [x0b, x0nb, base, hji, hjb, hjnb]
          · intro k hk
            have hx : x0b k = x0nb k := by simp [x0b, x0nb, hk]
            simp only [ahaWinPred, hm0b, hm0nb, hx]
        have hd1 : S x1b - S x1nb = v' j bj := by
          unfold S
          rw [finSum_diff_one N _ _ j]
          · simp only [ahaWinPred, hm1b, hm1nb]; simp [x1b, x1nb, base, hji, hjb, hjnb]
          · intro k hk
            have hx : x1b k = x1nb k := by simp [x1b, x1nb, hk]
            simp only [ahaWinPred, hm1b, hm1nb, hx]
        have hpar_i : hammingWeight x1nb = hammingWeight x0nb + 1 := by
          unfold hammingWeight
          apply finCount_flip_one N x0nb x1nb i (fun k hk => by simp [x0nb, x1nb, hk]) (by simp [x0nb]) (by simp [x1nb])
        have hpar_j0 : hammingWeight x0b % 2 ≠ hammingWeight x0nb % 2 := by
          rcases bool_cases bj with hbj | hbj
          · have hfl := finCount_flip_one N x0b x0nb j (fun k hk => by simp [x0b, x0nb, hk])
              (by simp [x0b, hbj]) (by simp [x0nb, base, hji, hbj])
            unfold hammingWeight; omega
          · have hfl := finCount_flip_one N x0nb x0b j (fun k hk => by simp [x0b, x0nb, hk])
              (by simp [x0nb, base, hbj]) (by simp [x0b, hbj])
            unfold hammingWeight; omega
        have hpar_j1 : hammingWeight x1b % 2 ≠ hammingWeight x1nb % 2 := by
          rcases bool_cases bj with hbj | hbj
          · have hfl := finCount_flip_one N x1b x1nb j (fun k hk => by simp [x1b, x1nb, hk])
              (by simp [x1b, hbj]) (by simp [x1nb, base, hji, hbj])
            unfold hammingWeight; omega
          · have hfl := finCount_flip_one N x1nb x1b j (fun k hk => by simp [x1b, x1nb, hk])
              (by simp [x1nb, base, hji, hbj]) (by simp [x1b, hbj])
            unfold hammingWeight; omega
        have c0nb := hS x0nb; have c1nb := hS x1nb; have c0b := hS x0b; have c1b := hS x1b
        unfold xorFn at c0nb c1nb c0b c1b
        by_cases hp : hammingWeight x0nb % 2 = 1
        · have hp1nb : hammingWeight x1nb % 2 = 0 := by omega
          have hp0b  : hammingWeight x0b  % 2 = 0 := by omega
          have hp1b  : hammingWeight x1b  % 2 = 1 := by omega
          simp [hp] at c0nb; simp [hp1nb] at c1nb; simp [hp0b] at c0b; simp [hp1b] at c1b
          omega
        · have hp0nb : hammingWeight x0nb % 2 = 0 := by omega
          have hp1nb : hammingWeight x1nb % 2 = 1 := by omega
          have hp0b  : hammingWeight x0b  % 2 = 1 := by omega
          have hp1b  : hammingWeight x1b  % 2 = 0 := by omega
          simp [hp0nb] at c0nb; simp [hp1nb] at c1nb; simp [hp0b] at c0b; simp [hp1b] at c1b
          omega
      · -- Subcase 2c: NO coordinate has both bits achieving M -> every k has unique winning bit bk
        let bk : Fin N → Bool := fun k => decide (hd.score k true = M)
        have hkb : ∀ k, hd.score k (bk k) = M := by
          intro k
          rcases hall_hit k with hf | ht
          · by_cases ht2 : hd.score k true = M
            · exact absurd ⟨k, hf, ht2⟩ hboth1
            · simp [bk, ht2, hf]
          · simp [bk, ht]
        have hknb : ∀ k, hd.score k (!(bk k)) ≠ M := by
          intro k
          rcases hall_hit k with hf | ht
          · by_cases ht2 : hd.score k true = M
            · exact absurd ⟨k, hf, ht2⟩ hboth1
            · simp [bk, ht2]
          · have hf2 : hd.score k false ≠ M := fun hf => hboth1 ⟨k, hf, ht⟩
            simp [bk, ht, hf2]
        let i0 : Fin N := ⟨0, by omega⟩
        let j0 : Fin N := ⟨1, by omega⟩
        have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
        let xA  : Fin N → Bool := fun k => if k = i0 then bk i0 else !(bk k)
        let xB  : Fin N → Bool := fun k => if k = j0 then bk j0 else !(bk k)
        let xAB : Fin N → Bool := fun k => if k = i0 ∨ k = j0 then bk k else !(bk k)
        have hmA  : headMaxScore hN hd xA  = M := headMaxScore_eq_of_hit hN hd M hM_ge xA  i0 (by simp [xA, hkb])
        have hmB  : headMaxScore hN hd xB  = M := headMaxScore_eq_of_hit hN hd M hM_ge xB  j0 (by simp [xB, hkb])
        have hmAB : headMaxScore hN hd xAB = M := headMaxScore_eq_of_hit hN hd M hM_ge xAB i0 (by simp [xAB, hkb])
        have hSA : S xA = v' i0 (bk i0) := by
          unfold S
          have hf : ∀ k, (if ahaWinPred hN hd xA k then v' k (xA k) else 0) = (if k = i0 then v' k (bk k) else 0) := by
            intro k
            simp only [ahaWinPred, hmA]
            by_cases hk : k = i0
            · subst hk; simp [xA, hkb]
            · simp [xA, hk, hknb]
          rw [finSum_congr N _ _ hf, finSum_if_eq_single N i0]
        have hSB : S xB = v' j0 (bk j0) := by
          unfold S
          have hf : ∀ k, (if ahaWinPred hN hd xB k then v' k (xB k) else 0) = (if k = j0 then v' k (bk k) else 0) := by
            intro k
            simp only [ahaWinPred, hmB]
            by_cases hk : k = j0
            · subst hk; simp [xB, hkb]
            · simp [xB, hk, hknb]
          rw [finSum_congr N _ _ hf, finSum_if_eq_single N j0]
        have hSAB : S xAB = v' i0 (bk i0) + v' j0 (bk j0) := by
          unfold S
          have hf : ∀ k, (if ahaWinPred hN hd xAB k then v' k (xAB k) else 0) =
                         (if (k = i0 ∨ k = j0) then v' k (bk k) else 0) := by
            intro k
            simp only [ahaWinPred, hmAB]
            by_cases hk : k = i0 ∨ k = j0
            · simp [xAB, hk, hkb]
            · simp [xAB, hk, hknb]
          rw [finSum_congr N _ _ hf, finSum_if_two N i0 j0 hij]
        -- Parity relations: xAB differs from xA at j0 (1 flip), and from xB at i0 (1 flip)
        have hpA : hammingWeight xAB % 2 ≠ hammingWeight xA % 2 := by
          rcases bool_cases (bk j0) with hbj | hbj
          · have hfl := finCount_flip_one N xAB xA j0 (fun k hk => by by_cases hki : k = i0 <;> simp [xAB, xA, hk, hki])
              (by simp [xAB, hbj]) (by simp [xA, hij.symm, hbj])
            unfold hammingWeight; omega
          · have hfl := finCount_flip_one N xA xAB j0 (fun k hk => by by_cases hki : k = i0 <;> simp [xAB, xA, hk, hki])
              (by simp [xA, hij.symm, hbj]) (by simp [xAB, hbj])
            unfold hammingWeight; omega
        have hpB : hammingWeight xAB % 2 ≠ hammingWeight xB % 2 := by
          rcases bool_cases (bk i0) with hbi | hbi
          · have hfl := finCount_flip_one N xAB xB i0 (fun k hk => by by_cases hkj : k = j0 <;> simp [xAB, xB, hk, hkj])
              (by simp [xAB, hbi]) (by simp [xB, hij, hbi])
            unfold hammingWeight; omega
          · have hfl := finCount_flip_one N xB xAB i0 (fun k hk => by by_cases hkj : k = j0 <;> simp [xAB, xB, hk, hkj])
              (by simp [xB, hij, hbi]) (by simp [xAB, hbi])
            unfold hammingWeight; omega
        have cA := hS xA; have cB := hS xB; have cAB := hS xAB
        rw [hSA] at cA; rw [hSB] at cB; rw [hSAB] at cAB
        unfold xorFn at cA cB cAB
        by_cases hp : hammingWeight xAB % 2 = 1
        · have ha0 : hammingWeight xA % 2 = 0 := by omega
          have hb0 : hammingWeight xB % 2 = 0 := by omega
          simp [hp] at cAB; simp [ha0] at cA; simp [hb0] at cB
          omega
        · have hab0 : hammingWeight xAB % 2 = 0 := by omega
          have ha1 : hammingWeight xA % 2 = 1 := by omega
          have hb1 : hammingWeight xB % 2 = 1 := by omega
          simp [hab0] at cAB; simp [ha1] at cA; simp [hb1] at cB
          omega

-- ============================================================================
-- Part G: Theorem 6 (Universal NoPE AHA Unbounded-Head Parity Impossibility)
-- ============================================================================

private def RatQ.valid (q : RatQ) : Prop := 0 < q.den

private theorem RatQ.ofInt_valid (z : Int) : (RatQ.ofInt z).valid := Nat.zero_lt_one

private theorem RatQ.add_valid {a b : RatQ} (ha : a.valid) (hb : b.valid) : (RatQ.add a b).valid :=
  Nat.mul_pos ha hb

private theorem ahaHeadOut_valid {N : Nat} (hN : 0 < N) (hd : AttnHead N) (x : Fin N → Bool) :
    (ahaHeadOut hN hd x).valid :=
  ahaWinCount_pos hN hd x

private theorem finRatSum_valid : (k : Nat) → (f : Fin k → RatQ) →
    (∀ i, (f i).valid) → (finRatSum k f).valid
  | 0, _, _ => RatQ.ofInt_valid 0
  | k + 1, f, hf =>
    RatQ.add_valid (finRatSum_valid k (fun i => f i.castSucc) (fun i => hf i.castSucc))
                   (hf ⟨k, Nat.lt_succ_self k⟩)

private theorem ahaLogit_valid {N H : Nat} (hN : 0 < N) (circ : MHACircuit N H) (x : Fin N → Bool) :
    (ahaLogit hN circ x).valid :=
  RatQ.add_valid (RatQ.ofInt_valid _) (finRatSum_valid H _ (fun h => ahaHeadOut_valid hN (circ.heads h) x))

private def RatQ.eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem RatQ.eqv_refl (a : RatQ) : RatQ.eqv a a := rfl

private theorem RatQ.eqv_trans {a b c : RatQ} (hb_pos : b.valid) (h1 : RatQ.eqv a b) (h2 : RatQ.eqv b c) : RatQ.eqv a c := by
  unfold RatQ.eqv RatQ.valid at *
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private theorem RatQ.eqv_add {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2) :
    RatQ.eqv (RatQ.add a1 b1) (RatQ.add a2 b2) := by
  unfold RatQ.eqv RatQ.add at *
  have hcast1 : ((a1.den * b1.den : Nat) : Int) = (a1.den : Int) * (b1.den : Int) := Int.natCast_mul _ _
  have hcast2 : ((a2.den * b2.den : Nat) : Int) = (a2.den : Int) * (b2.den : Int) := Int.natCast_mul _ _
  rw [hcast1, hcast2, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
              Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
              Int.mul_left_comm (b1.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [t1, t2]

private theorem RatQ.add_mid_eqv (a1 b1 a2 b2 : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a1 b1) (RatQ.add a2 b2))
             (RatQ.add (RatQ.add a1 a2) (RatQ.add b1 b2)) := by
  unfold RatQ.eqv RatQ.add
  have h1 : ((a1.den * b1.den * (a2.den * b2.den) : Nat) : Int) =
            ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h2 : ((a1.den * a2.den * (b1.den * b2.den) : Nat) : Int) =
            ((a1.den : Int) * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have hden_eq : ((a1.den * b1.den * (a2.den * b2.den) : Nat) : Int) =
                 ((a1.den * a2.den * (b1.den * b2.den) : Nat) : Int) := by
    rw [h1, h2]
    calc ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.den : Int) * ((b1.den : Int) * ((a2.den : Int) * (b2.den : Int))) := by rw [Int.mul_assoc]
      _ = (a1.den : Int) * ((a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by rw [Int.mul_left_comm (b1.den : Int)]
      _ = ((a1.den : Int) * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [← Int.mul_assoc]
  rw [hden_eq]
  congr 1
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  repeat rw [Int.add_mul]
  have s1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
  have s2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int), Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have s3 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (b2.den : Int), Int.mul_comm (b2.den : Int) (b1.den : Int), ← Int.mul_assoc]
  have s4 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (b1.den : Int), Int.mul_left_comm (a2.den : Int),
        Int.mul_comm (a2.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [s1, s2, s3, s4]
  dsimp only
  omega

private theorem RatQ.add_pos {a b : RatQ} (hva : a.valid) (hvb : b.valid)
    (ha : a.isPos) (hb : b.isPos) : (RatQ.add a b).isPos := by
  unfold RatQ.isPos RatQ.add RatQ.valid at *
  dsimp only
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha (by omega)
  have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb (by omega)
  omega

private theorem RatQ.add_neg {a b : RatQ} (hva : a.valid) (hvb : b.valid)
    (ha : a.isNeg) (hb : b.isNeg) : (RatQ.add a b).isNeg := by
  unfold RatQ.isNeg RatQ.add RatQ.valid at *
  dsimp only
  have h1 : 0 < (-a.num) * (b.den : Int) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < (-b.num) * (a.den : Int) := Int.mul_pos (by omega) (by omega)
  rw [Int.neg_mul] at h1 h2
  omega

private theorem RatQ.not_pos_and_neg_of_eqv {a b : RatQ} (hva : a.valid) (hvb : b.valid)
    (he : RatQ.eqv a b) (ha : a.isPos) (hb : b.isNeg) : False := by
  unfold RatQ.eqv RatQ.isPos RatQ.isNeg RatQ.valid at *
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha (by omega)
  have h2 : 0 < (-b.num) * (a.den : Int) := Int.mul_pos (by omega) (by omega)
  rw [Int.neg_mul] at h2
  omega

private theorem nope_single_head_affine {N : Nat} (hN4 : 4 ≤ N) (hd : AttnHead N)
    (hnope : ∀ i j b, hd.score i b = hd.score j b ∧ hd.val i b = hd.val j b) :
    let hN : 0 < N := Nat.lt_of_lt_of_le (by decide) hN4
    let x1 : Fin N → Bool := fun i => decide (i.val < 1)
    let x2 : Fin N → Bool := fun i => decide (i.val < 2)
    let x3 : Fin N → Bool := fun i => decide (i.val < 3)
    RatQ.eqv (RatQ.add (ahaHeadOut hN hd x1) (ahaHeadOut hN hd x3))
             (RatQ.add (ahaHeadOut hN hd x2) (ahaHeadOut hN hd x2)) := by
  intro hN x1 x2 x3
  let i0 : Fin N := ⟨0, hN⟩
  let s0 := hd.score i0 false
  let s1 := hd.score i0 true
  let v0 := hd.val i0 false
  let v1 := hd.val i0 true
  have hs : ∀ i b, hd.score i b = if b then s1 else s0 := by
    intro i b; cases b <;> exact (hnope i i0 _).1
  have hv : ∀ i b, hd.val i b = if b then v1 else v0 := by
    intro i b; cases b <;> exact (hnope i i0 _).2
  have hw1 : finCount N x1 = 1 := finCount_lt_prefix N 1 (by omega)
  have hw2 : finCount N x2 = 2 := finCount_lt_prefix N 2 (by omega)
  have hw3 : finCount N x3 = 3 := finCount_lt_prefix N 3 (by omega)
  -- Case split on s1 vs s0
  by_cases hgt : s1 > s0
  · -- s1 > s0: on any x with >= 1 true, ahaHeadOut eqv RatQ.ofInt v1
    have hconst : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmN : m ≤ N),
        RatQ.eqv (ahaHeadOut hN hd (fun i => decide (i.val < m))) (RatQ.ofInt v1) := by
      intro m hm1 hmN
      let xm : Fin N → Bool := fun i => decide (i.val < m)
      have hmax : headMaxScore hN hd xm = s1 := by
        apply headMaxScore_eq_of_hit hN hd s1 (fun i b => by rw [hs]; cases b <;> simp <;> omega) xm i0
        have : xm i0 = true := by simp [xm, i0]; omega
        rw [this, hs]; rfl
      have hpred : ∀ i, ahaWinPred hN hd xm i = xm i := by
        intro i; simp only [ahaWinPred, hmax, hs]
        cases xm i
        · simp [show s0 ≠ s1 by omega]
        · simp
      have hcnt : ahaWinCount hN hd xm = m := by
        unfold ahaWinCount; rw [finCount_congr N _ _ hpred, finCount_lt_prefix N m hmN]
      have hsum : ahaWinSum hN hd xm = v1 * (m : Int) := by
        unfold ahaWinSum
        have hf : ∀ i, (if ahaWinPred hN hd xm i then hd.val i (xm i) else 0) = (if xm i then v1 else 0) := by
          intro i; rw [hpred i, hv]; cases xm i <;> simp
        rw [finSum_congr N _ _ hf, finSum_const_if, finCount_lt_prefix N m hmN]
      unfold RatQ.eqv ahaHeadOut RatQ.ofInt
      dsimp only
      rw [hcnt, hsum]; simp
    have e1 := hconst 1 (by omega) (by omega)
    have e2 := hconst 2 (by omega) (by omega)
    have e3 := hconst 3 (by omega) (by omega)
    exact RatQ.eqv_trans (RatQ.add_valid (RatQ.ofInt_valid v1) (RatQ.ofInt_valid v1)) (RatQ.eqv_add e1 e3) (by
      unfold RatQ.eqv at *
      have he22 := RatQ.eqv_add e2 e2
      unfold RatQ.eqv at he22
      exact he22.symm)
  · by_cases hlt : s0 > s1
    · -- s0 > s1: on any x with m < N trues, ahaHeadOut eqv RatQ.ofInt v0
      have hconst : ∀ (m : Nat) (hmN : m < N),
          RatQ.eqv (ahaHeadOut hN hd (fun i => decide (i.val < m))) (RatQ.ofInt v0) := by
        intro m hmN
        let xm : Fin N → Bool := fun i => decide (i.val < m)
        let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
        have hmax : headMaxScore hN hd xm = s0 := by
          apply headMaxScore_eq_of_hit hN hd s0 (fun i b => by rw [hs]; cases b <;> simp <;> omega) xm iLast
          have : xm iLast = false := by simp [xm, iLast]; omega
          rw [this, hs]; rfl
        have hpred : ∀ i, ahaWinPred hN hd xm i = !(xm i) := by
          intro i; simp only [ahaWinPred, hmax, hs]
          cases xm i
          · simp
          · simp [show s1 ≠ s0 by omega]
        have hcnt : ahaWinCount hN hd xm = N - m := by
          unfold ahaWinCount
          rw [finCount_congr N _ _ hpred]
          have hnot := finCount_not N xm
          have hm : finCount N xm = m := finCount_lt_prefix N m (by omega)
          omega
        have hsum : ahaWinSum hN hd xm = v0 * ((N - m : Nat) : Int) := by
          unfold ahaWinSum
          have hf : ∀ i, (if ahaWinPred hN hd xm i then hd.val i (xm i) else 0) = (if !(xm i) then v0 else 0) := by
            intro i; rw [hpred i, hv]; cases xm i <;> simp
          rw [finSum_congr N _ _ hf, finSum_const_if]
          have hnot := finCount_not N xm
          have hm : finCount N xm = m := finCount_lt_prefix N m (by omega)
          have hnm : finCount N (fun i => !(xm i)) = N - m := by omega
          rw [hnm]
        unfold RatQ.eqv ahaHeadOut RatQ.ofInt
        dsimp only
        rw [hcnt, hsum]; simp
      have e1 := hconst 1 (by omega)
      have e2 := hconst 2 (by omega)
      have e3 := hconst 3 (by omega)
      exact RatQ.eqv_trans (RatQ.add_valid (RatQ.ofInt_valid v0) (RatQ.ofInt_valid v0)) (RatQ.eqv_add e1 e3) (by
        have he22 := RatQ.eqv_add e2 e2
        unfold RatQ.eqv at he22 ⊢
        exact he22.symm)
    · -- s0 = s1: uniform attention! All N indices win; sum = v1 * m + v0 * (N - m)
      have heq_s : s0 = s1 := by omega
      have hunif : ∀ (m : Nat) (hmN : m ≤ N),
          ahaWinCount hN hd (fun i => decide (i.val < m)) = N ∧
          ahaWinSum hN hd (fun i => decide (i.val < m)) = v1 * (m : Int) + v0 * ((N - m : Nat) : Int) := by
        intro m hmN
        let xm : Fin N → Bool := fun i => decide (i.val < m)
        have hpred : ∀ i, ahaWinPred hN hd xm i = true := by
          intro i; simp [ahaWinPred, headMaxScore, hs, heq_s]
        constructor
        · unfold ahaWinCount; rw [finCount_congr N _ _ hpred, finCount_all_true]
        · unfold ahaWinSum
          have hf : ∀ i, (if ahaWinPred hN hd xm i then hd.val i (xm i) else 0) =
                         (if xm i then v1 else 0) + (if !(xm i) then v0 else 0) := by
            intro i; rw [hpred i, hv]; cases xm i <;> simp
          have hadd : ∀ (k : Nat) (a b : Fin k → Int), finSum k (fun i => a i + b i) = finSum k a + finSum k b := by
            intro k; induction k with
            | zero => intro _ _; rfl
            | succ k ih => intro a b; simp only [finSum]; rw [ih]; omega
          rw [finSum_congr N _ _ hf, hadd, finSum_const_if, finSum_const_if, finCount_lt_prefix N m hmN]
          have hnot := finCount_not N xm
          have hm : finCount N xm = m := finCount_lt_prefix N m hmN
          have hnm : finCount N (fun i => !(xm i)) = N - m := by omega
          rw [hnm]
      rcases hunif 1 (by omega) with ⟨c1, s_1⟩
      rcases hunif 2 (by omega) with ⟨c2, s_2⟩
      rcases hunif 3 (by omega) with ⟨c3, s_3⟩
      unfold RatQ.eqv RatQ.add ahaHeadOut
      dsimp only
      rw [c1, c2, c3, s_1, s_2, s_3]
      have hcast : ((N * N : Nat) : Int) = (N : Int) * (N : Int) := Int.natCast_mul N N
      rw [hcast]
      congr 1
      rw [← Int.add_mul, ← Int.add_mul]
      congr 1
      have hn1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
      have hn2 : ((N - 2 : Nat) : Int) = (N : Int) - 2 := by omega
      have hn3 : ((N - 3 : Nat) : Int) = (N : Int) - 3 := by omega
      rw [hn1, hn2, hn3]
      have hv1 : v1 * (1 : Int) + v1 * (3 : Int) = v1 * (2 : Int) + v1 * (2 : Int) := by
        rw [← Int.mul_add, ← Int.mul_add]; congr 1
      have hv0 : v0 * ((N : Int) - 1) + v0 * ((N : Int) - 3) = v0 * ((N : Int) - 2) + v0 * ((N : Int) - 2) := by
        rw [← Int.mul_add, ← Int.mul_add]; congr 1; omega
      omega

private theorem finRatSum_affine_eqv {N : Nat} (hN4 : 4 ≤ N) :
    (H : Nat) → (heads : Fin H → AttnHead N) →
    (∀ h i j b, (heads h).score i b = (heads h).score j b ∧ (heads h).val i b = (heads h).val j b) →
    let hN : 0 < N := Nat.lt_of_lt_of_le (by decide) hN4
    let x1 : Fin N → Bool := fun i => decide (i.val < 1)
    let x2 : Fin N → Bool := fun i => decide (i.val < 2)
    let x3 : Fin N → Bool := fun i => decide (i.val < 3)
    RatQ.eqv (RatQ.add (finRatSum H (fun h => ahaHeadOut hN (heads h) x1))
                       (finRatSum H (fun h => ahaHeadOut hN (heads h) x3)))
             (RatQ.add (finRatSum H (fun h => ahaHeadOut hN (heads h) x2))
                       (finRatSum H (fun h => ahaHeadOut hN (heads h) x2)))
  | 0, _, _ => by unfold RatQ.eqv RatQ.add finRatSum RatQ.ofInt; rfl
  | H + 1, heads, hnope => by
    intro hN x1 x2 x3
    have ih := finRatSum_affine_eqv hN4 H (fun h => heads h.castSucc) (fun h => hnope h.castSucc)
    have hlast := nope_single_head_affine hN4 (heads ⟨H, Nat.lt_succ_self H⟩) (hnope ⟨H, Nat.lt_succ_self H⟩)
    simp only [finRatSum]
    have hv_sum : ∀ x, (finRatSum H (fun h => ahaHeadOut hN (heads h.castSucc) x)).valid :=
      fun x => finRatSum_valid H _ (fun h => ahaHeadOut_valid hN (heads h.castSucc) x)
    have hv_last : ∀ x, (ahaHeadOut hN (heads ⟨H, Nat.lt_succ_self H⟩) x).valid :=
      fun x => ahaHeadOut_valid hN (heads ⟨H, Nat.lt_succ_self H⟩) x
    exact RatQ.eqv_trans
      (RatQ.add_valid (RatQ.add_valid (hv_sum x1) (hv_sum x3)) (RatQ.add_valid (hv_last x1) (hv_last x3)))
      (RatQ.add_mid_eqv _ _ _ _)
      (RatQ.eqv_trans
        (RatQ.add_valid (RatQ.add_valid (hv_sum x2) (hv_sum x2)) (RatQ.add_valid (hv_last x2) (hv_last x2)))
        (RatQ.eqv_add ih hlast) (by
          have hm := RatQ.add_mid_eqv
            (finRatSum H (fun h => ahaHeadOut hN (heads h.castSucc) x2))
            (ahaHeadOut hN (heads ⟨H, Nat.lt_succ_self H⟩) x2)
            (finRatSum H (fun h => ahaHeadOut hN (heads h.castSucc) x2))
            (ahaHeadOut hN (heads ⟨H, Nat.lt_succ_self H⟩) x2)
          unfold RatQ.eqv at hm ⊢
          exact hm.symm))

theorem nope_aha_xor_unbounded_heads_impossible {N H : Nat} (hN4 : 4 ≤ N)
    (circ : MHACircuit N H) (hnope : isPositionInvariant circ) :
    ¬ ahaComputes (Nat.lt_of_lt_of_le (by decide) hN4) circ xorFn := by
  have hN : 0 < N := Nat.lt_of_lt_of_le (by decide) hN4
  intro hcomp
  let x1 : Fin N → Bool := fun i => decide (i.val < 1)
  let x2 : Fin N → Bool := fun i => decide (i.val < 2)
  let x3 : Fin N → Bool := fun i => decide (i.val < 3)
  have hsum_eqv := finRatSum_affine_eqv hN4 H circ.heads hnope
  have hlog_eqv : RatQ.eqv (RatQ.add (ahaLogit hN circ x1) (ahaLogit hN circ x3))
                           (RatQ.add (ahaLogit hN circ x2) (ahaLogit hN circ x2)) := by
    unfold ahaLogit
    have hv_bias : (RatQ.ofInt circ.bias).valid := RatQ.ofInt_valid circ.bias
    have hv_sum : ∀ x, (finRatSum H (fun h => ahaHeadOut hN (circ.heads h) x)).valid :=
      fun x => finRatSum_valid H _ (fun h => ahaHeadOut_valid hN (circ.heads h) x)
    exact RatQ.eqv_trans
      (RatQ.add_valid (RatQ.add_valid hv_bias hv_bias) (RatQ.add_valid (hv_sum x1) (hv_sum x3)))
      (RatQ.add_mid_eqv _ _ _ _)
      (RatQ.eqv_trans
        (RatQ.add_valid (RatQ.add_valid hv_bias hv_bias) (RatQ.add_valid (hv_sum x2) (hv_sum x2)))
        (RatQ.eqv_add (RatQ.eqv_refl _) hsum_eqv) (by
          have hm := RatQ.add_mid_eqv (RatQ.ofInt circ.bias)
            (finRatSum H (fun h => ahaHeadOut hN (circ.heads h) x2))
            (RatQ.ofInt circ.bias)
            (finRatSum H (fun h => ahaHeadOut hN (circ.heads h) x2))
          unfold RatQ.eqv at hm ⊢
          exact hm.symm))
  have hw1 : hammingWeight x1 = 1 := finCount_lt_prefix N 1 (by omega)
  have hw2 : hammingWeight x2 = 2 := finCount_lt_prefix N 2 (by omega)
  have hw3 : hammingWeight x3 = 3 := finCount_lt_prefix N 3 (by omega)
  have c1 := hcomp x1; have c2 := hcomp x2; have c3 := hcomp x3
  simp [xorFn, hw1] at c1
  simp [xorFn, hw2] at c2
  simp [xorFn, hw3] at c3
  have hv_log : ∀ x, (ahaLogit hN circ x).valid := fun x => ahaLogit_valid hN circ x
  exact RatQ.not_pos_and_neg_of_eqv
    (RatQ.add_valid (hv_log x1) (hv_log x3))
    (RatQ.add_valid (hv_log x2) (hv_log x2))
    hlog_eqv
    (RatQ.add_pos (hv_log x1) (hv_log x3) c1 c3)
    (RatQ.add_neg (hv_log x2) (hv_log x2) c2 c2)

-- ============================================================================
-- Part H: Theorem 7 (Exact Small-N Parity Tightness Witnesses: XOR_2 & XOR_3)
-- ============================================================================

private def xor2UHA : MHACircuit 2 2 where
  bias := -1
  heads := fun h =>
    if h.val = 0 then
      { score := fun i b => if i.val = 0 ∧ b then 2 else if i.val = 1 then 1 else 0
        val   := fun i b => if i.val = 1 ∧ b then 2 else 0 }
    else
      { score := fun i b => if i.val = 0 ∧ !b then 2 else if i.val = 1 then 1 else 0
        val   := fun i b => if i.val = 1 ∧ !b then 2 else 0 }

private def mkDLHead3 (i1 : Nat) (b1 : Bool) (w1 : Int) (i2 : Nat) (b2 : Bool) (w2 : Int)
    (ifl : Nat) (wf0 wf1 : Int) : AttnHead 3 where
  score := fun i b =>
    if i.val = i1 ∧ b = b1 then 3
    else if i.val = i2 ∧ b = b2 then 2
    else if i.val = ifl then 1
    else 0
  val := fun i b =>
    if i.val = i1 ∧ b = b1 then w1
    else if i.val = i2 ∧ b = b2 then w2
    else if i.val = ifl then (if b then wf1 else wf0)
    else 0

private def xor3UHA : MHACircuit 3 3 where
  bias := 0
  heads := fun h =>
    match h.val with
    | 0 => mkDLHead3 0 false (-1) 1 false 1 2 (-1) 1
    | 1 => mkDLHead3 0 true  0    1 false 0 2 2    0
    | _ => mkDLHead3 1 true  0    2 false 0 0 2    (-2)

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem xor2UHA_ok : uhaComputes (by decide) xor2UHA xorFn := by
  intro x
  have hfun : x = (fun i : Fin 2 => if i = 0 then x 0 else x 1) := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  rw [hfun]
  cases x 0 <;> cases x 1 <;> decide

private theorem xor3UHA_ok : uhaComputes (by decide) xor3UHA xorFn := by
  intro x
  have hfun : x = (fun i : Fin 3 => if i = 0 then x 0 else if i = 1 then x 1 else x 2) := by
    funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp
  rw [hfun]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

theorem uha_xor_exact_small_tightness :
    (∃ c2 : MHACircuit 2 2, uhaComputes (by decide) c2 xorFn) ∧
    (∃ c3 : MHACircuit 3 3, uhaComputes (by decide) c3 xorFn) :=
  ⟨⟨xor2UHA, xor2UHA_ok⟩, ⟨xor3UHA, xor3UHA_ok⟩⟩

end MHAHeadComplexity
