import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import Lean.Util.CollectAxioms

/-!
# Elementary Binomial Tail Bounds

Stochastic dominance, Chebyshev lower/upper bounds, and the KL-divergence Chernoff
upper bound for `binProb`, `binTailLe`, `binTailGe`, and `binTailGt`.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

lemma binProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binProb n p j := by
  unfold binProb
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

lemma binTailLe_add_binTailGt_eq_one (n : ℕ) (p : ℝ) (k : ℕ) :
    binTailLe n p k + binTailGt n p k = 1 := by
  rw [binTailLe, binTailGt, ← sum_binProb_eq_one n p]
  by_cases hkn : k ≤ n
  · have hdisj : Disjoint (Finset.Icc 0 k) (Finset.Icc (k + 1) n) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    have hunion : Finset.Icc 0 k ∪ Finset.Icc (k + 1) n = Finset.Icc 0 n := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  · have hempty : Finset.Icc (k + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero]
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega))
    intro j hj hnot
    simp only [Finset.mem_Icc] at hj hnot
    have hjn : n < j := by omega
    simp [binProb, Nat.choose_eq_zero_of_lt hjn]

lemma binTailLe_mono_k (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    binTailLe n p k₁ ≤ binTailLe n p k₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk)
    (fun j _ _ => binProb_nonneg n hp0 hp1 j)

/-- Pascal recurrence for `binTailLe`:
    `binTailLe (n + 1) p (k + 1) = (1 - p) * binTailLe n p (k + 1) + p * binTailLe n p k`. -/
lemma binTailLe_succ_succ (n : ℕ) (p : ℝ) (k : ℕ) :
    binTailLe (n + 1) p (k + 1) =
      (1 - p) * binTailLe n p (k + 1) + p * binTailLe n p k := by
  have hrec : ∀ j : ℕ, binProb (n + 1) p (j + 1) =
      (1 - p) * binProb n p (j + 1) + p * binProb n p j := by
    intro j
    by_cases hjn : j ≤ n
    · by_cases hjn' : j + 1 ≤ n
      · have hsub1 : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        simp only [binProb, Nat.choose_succ_succ, Nat.cast_add, hsub1]
        rw [pow_succ p j]
        conv_lhs => rw [hsub2, pow_succ (1 - p) (n - (j + 1))]
        conv_rhs => rw [hsub2, pow_succ (1 - p) (n - (j + 1))]
        ring
      · have heq : j = n := by omega
        rw [heq]
        simp only [binProb, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.sub_self, pow_zero, Nat.cast_one, Nat.cast_zero, zero_mul,
          mul_one, one_mul, pow_succ]
        ring
    · have h1 : n + 1 < j + 1 := by omega
      have h2 : n < j + 1 := by omega
      have h3 : n < j := by omega
      simp [binProb, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
        Nat.choose_eq_zero_of_lt h3]
  have hsplit : ∀ m : ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.Icc 0 (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 0 m, f (j + 1) := by
    intro m f
    have hIcc : Finset.Icc 0 (m + 1) = Finset.range (m + 2) := by ext j; simp; omega
    have hIcc' : Finset.Icc 0 m = Finset.range (m + 1) := by ext j; simp
    rw [hIcc, hIcc', Finset.sum_range_succ']
    ring
  rw [binTailLe, hsplit k (binProb (n + 1) p)]
  simp_rw [hrec, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [binTailLe, hsplit k (binProb n p), binTailLe]
  have h0 : binProb (n + 1) p 0 = (1 - p) * binProb n p 0 := by
    simp only [binProb, Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one, one_mul,
      pow_succ]
    ring
  rw [h0]
  ring

/-- Stochastic dominance: `binTailLe n p k` is antitone in `p ∈ [0, 1]`. -/
theorem binTailLe_antitone (n k : ℕ) {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    binTailLe n p₂ k ≤ binTailLe n p₁ k := by
  induction n generalizing k with
  | zero =>
    have h0 : ∀ p : ℝ, binTailLe 0 p k = 1 := by
      intro p
      have hsub : binTailLe 0 p k = binProb 0 p 0 := by
        rw [binTailLe]
        have hmem : (0 : ℕ) ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have hzero : ∑ j ∈ (Finset.Icc 0 k).erase 0, binProb 0 p j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hlt : 0 < j := Nat.pos_of_ne_zero hjne
          simp [binProb, Nat.choose_eq_zero_of_lt hlt]
        rw [hzero, add_zero]
      rw [hsub]
      simp [binProb]
    rw [h0 p₂, h0 p₁]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binTailLe, Finset.Icc_self, Finset.sum_singleton, binProb,
        Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one, one_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
    | succ k =>
      rw [binTailLe_succ_succ n p₂ k, binTailLe_succ_succ n p₁ k]
      have hA : binTailLe n p₂ (k + 1) ≤ binTailLe n p₁ (k + 1) := ih (k + 1)
      have hB : binTailLe n p₂ k ≤ binTailLe n p₁ k := ih k
      have hAB : binTailLe n p₁ k ≤ binTailLe n p₁ (k + 1) :=
        binTailLe_mono_k n hp1 (hp12.trans hp2) (Nat.le_succ k)
      have h1p2 : 0 ≤ 1 - p₂ := by linarith
      have hstep1 : (1 - p₂) * binTailLe n p₂ (k + 1) + p₂ * binTailLe n p₂ k ≤
          (1 - p₂) * binTailLe n p₁ (k + 1) + p₂ * binTailLe n p₁ k := by
        nlinarith [mul_le_mul_of_nonneg_left hA h1p2, mul_le_mul_of_nonneg_left hB (hp1.trans hp12)]
      nlinarith [hstep1, hAB, hp12]

/-- Stochastic dominance: `binTailGt n p k` is monotone in `p ∈ [0, 1]`. -/
theorem binTailGt_monotone (n k : ℕ) {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    binTailGt n p₁ k ≤ binTailGt n p₂ k := by
  have h1 := binTailLe_add_binTailGt_eq_one n p₁ k
  have h2 := binTailLe_add_binTailGt_eq_one n p₂ k
  have hanti := binTailLe_antitone n k hp1 hp12 hp2
  linarith

private lemma succ_mul_choose_succ (m j : ℕ) :
    (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      calc (j + 1 + 1) * Nat.choose (m + 1 + 1) (j + 1 + 1)
          = (j + 1 + 1) * (Nat.choose (m + 1) (j + 1) + Nat.choose (m + 1) (j + 1 + 1)) := by
              rw [Nat.choose_succ_succ (m + 1) (j + 1)]
        _ = (j + 1) * Nat.choose (m + 1) (j + 1) + Nat.choose (m + 1) (j + 1) +
            (j + 1 + 1) * Nat.choose (m + 1) (j + 1 + 1) := by ring
        _ = (m + 1) * Nat.choose m j + Nat.choose (m + 1) (j + 1) +
            (m + 1) * Nat.choose m (j + 1) := by rw [h1, h2]
        _ = (m + 1) * (Nat.choose m j + Nat.choose m (j + 1)) + Nat.choose (m + 1) (j + 1) := by ring
        _ = (m + 1) * Nat.choose (m + 1) (j + 1) + Nat.choose (m + 1) (j + 1) := by
            rw [Nat.choose_succ_succ m j]
        _ = (m + 1 + 1) * Nat.choose (m + 1) (j + 1) := by ring

/-- First moment of `Bin(m, p)`: `∑_{j=0}^m j * Pr[Bin(m, p) = j] = m * p`. -/
lemma binProb_mean (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Icc 0 m, (j : ℝ) * binProb m p j = (m : ℝ) * p := by
  cases m with
  | zero => simp [binProb]
  | succ m =>
    have hIcc : Finset.Icc 0 (m + 1) = Finset.range (m + 2) := by ext j; simp; omega
    rw [hIcc, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * binProb (m + 1) p (j + 1) = ((m + 1 : ℕ) : ℝ) * p * binProb m p j := by
      intro j _
      have hch := succ_mul_choose_succ m j
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by exact_mod_cast hch
      simp only [binProb, Nat.succ_sub_succ_eq_sub, pow_succ]
      linear_combination hchR * (p ^ j * p * (1 - p) ^ (m - j))
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 : ∑ j ∈ Finset.range (m + 1), binProb m p j = 1 := by
      have hIcc' : Finset.range (m + 1) = Finset.Icc 0 m := by ext j; simp
      rw [hIcc', sum_binProb_eq_one]
    rw [hsum1, mul_one]

/-- Second falling factorial moment of `Bin(m, p)`:
    `∑_{j=0}^m j * (j - 1) * Pr[Bin(m, p) = j] = m * (m - 1) * p^2`. -/
lemma binProb_falling_sq (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Icc 0 m, (j : ℝ) * ((j : ℝ) - 1) * binProb m p j =
      (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
  cases m with
  | zero => simp [binProb]
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_Icc_succ_top]
    | succ m =>
      have hIcc : Finset.Icc 0 (m + 2) = Finset.range (m + 3) := by ext j; simp; omega
      rw [hIcc, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binProb (m + 2) p (j + 2) =
            ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binProb m p j := by
        intro j _
        have hch1 := succ_mul_choose_succ (m + 1) (j + 1)
        have hch2 := succ_mul_choose_succ m j
        have hch : (j + 2) * (j + 1) * Nat.choose (m + 2) (j + 2) =
            (m + 2) * (m + 1) * Nat.choose m j := by
          calc (j + 2) * (j + 1) * Nat.choose (m + 2) (j + 2)
              = (j + 1) * ((j + 2) * Nat.choose (m + 2) (j + 2)) := by ring
            _ = (j + 1) * ((m + 2) * Nat.choose (m + 1) (j + 1)) := by rw [hch1]
            _ = (m + 2) * ((j + 1) * Nat.choose (m + 1) (j + 1)) := by ring
            _ = (m + 2) * ((m + 1) * Nat.choose m j) := by rw [hch2]
            _ = (m + 2) * (m + 1) * Nat.choose m j := by ring
        have hchR : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 2) (j + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by exact_mod_cast hch
        have hj1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hj1, hm1]
        simp only [binProb, show m + 2 - (j + 2) = m - j by omega, pow_add]
        linear_combination hchR * (p ^ j * p ^ 2 * (1 - p) ^ (m - j))
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum1 : ∑ j ∈ Finset.range (m + 1), binProb m p j = 1 := by
        have hIcc' : Finset.range (m + 1) = Finset.Icc 0 m := by ext j; simp
        rw [hIcc', sum_binProb_eq_one]
      rw [hsum1, mul_one]

/-- Variance of `Bin(m, p)`: `∑_{j=0}^m (j - m*p)^2 * Pr[Bin(m, p) = j] = m * p * (1 - p)`. -/
lemma binProb_variance (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.Icc 0 m, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j =
      (m : ℝ) * p * (1 - p) := by
  have hexp : ∀ j : ℕ, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j =
      (j : ℝ) * ((j : ℝ) - 1) * binProb m p j +
      (1 - 2 * (m : ℝ) * p) * ((j : ℝ) * binProb m p j) +
      ((m : ℝ) * p) ^ 2 * binProb m p j := fun j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [binProb_falling_sq, binProb_mean, sum_binProb_eq_one]
  ring

/-- Chebyshev lower bound on `binTailGe m p L`:
    for `0 ≤ p ≤ 1`, `L ≤ m`, and `L < m * p`,
    `1 - m * p * (1 - p) / (m * p - L)^2 ≤ binTailGe m p L`. -/
theorem binTailGe_chebyshev_lower {m L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hLm : L ≤ m) (hL : (L : ℝ) < (m : ℝ) * p) :
    1 - (m : ℝ) * p * (1 - p) / ((m : ℝ) * p - (L : ℝ)) ^ 2 ≤ binTailGe m p L := by
  have hdiff : 0 < (m : ℝ) * p - (L : ℝ) := sub_pos.mpr hL
  have hcompl : 1 - binTailGe m p L = ∑ j ∈ Finset.range L, binProb m p j := by
    rw [binTailGe, ← sum_binProb_eq_one m p]
    have hdisj : Disjoint (Finset.range L) (Finset.Icc L m) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2
      omega
    have hunion : Finset.range L ∪ Finset.Icc L m = Finset.Icc 0 m := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have hcheb : ((m : ℝ) * p - (L : ℝ)) ^ 2 * ∑ j ∈ Finset.range L, binProb m p j ≤
      (m : ℝ) * p * (1 - p) := by
    rw [← binProb_variance m p, Finset.mul_sum]
    have hsub : Finset.range L ⊆ Finset.Icc 0 m := by
      intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    calc ∑ j ∈ Finset.range L, ((m : ℝ) * p - (L : ℝ)) ^ 2 * binProb m p j
        ≤ ∑ j ∈ Finset.range L, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j := by
          apply Finset.sum_le_sum
          intro j hj
          have hjL : (j : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
          have hsq : ((m : ℝ) * p - (L : ℝ)) ^ 2 ≤ ((j : ℝ) - (m : ℝ) * p) ^ 2 := by
            have : (m : ℝ) * p - (L : ℝ) ≤ (m : ℝ) * p - (j : ℝ) := by linarith
            nlinarith
          exact mul_le_mul_of_nonneg_right hsq (binProb_nonneg m hp0 hp1 j)
      _ ≤ ∑ j ∈ Finset.Icc 0 m, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => mul_nonneg (sq_nonneg _) (binProb_nonneg m hp0 hp1 j))
  have hdiv : ∑ j ∈ Finset.range L, binProb m p j ≤
      (m : ℝ) * p * (1 - p) / ((m : ℝ) * p - (L : ℝ)) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hdiff)).mpr (by linarith)
  linarith [hcompl, hdiv]

/-- Chebyshev upper bound on `binTailGt m p k`:
    for `0 ≤ p ≤ 1` and `m * p < k + 1`,
    `binTailGt m p k ≤ m * p * (1 - p) / (k + 1 - m * p)^2`. -/
theorem binTailGt_chebyshev_upper {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : (m : ℝ) * p < (k : ℝ) + 1) :
    binTailGt m p k ≤ (m : ℝ) * p * (1 - p) / ((k : ℝ) + 1 - (m : ℝ) * p) ^ 2 := by
  have hdiff : 0 < (k : ℝ) + 1 - (m : ℝ) * p := sub_pos.mpr hk
  have hcheb : ((k : ℝ) + 1 - (m : ℝ) * p) ^ 2 * binTailGt m p k ≤ (m : ℝ) * p * (1 - p) := by
    rw [← binProb_variance m p, binTailGt, Finset.mul_sum]
    have hsub : Finset.Icc (k + 1) m ⊆ Finset.Icc 0 m := Finset.Icc_subset_Icc_left (Nat.zero_le _)
    calc ∑ j ∈ Finset.Icc (k + 1) m, ((k : ℝ) + 1 - (m : ℝ) * p) ^ 2 * binProb m p j
        ≤ ∑ j ∈ Finset.Icc (k + 1) m, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j := by
          apply Finset.sum_le_sum
          intro j hj
          have hkj : (k : ℝ) + 1 ≤ (j : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hsq : ((k : ℝ) + 1 - (m : ℝ) * p) ^ 2 ≤ ((j : ℝ) - (m : ℝ) * p) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hsq (binProb_nonneg m hp0 hp1 j)
      _ ≤ ∑ j ∈ Finset.Icc 0 m, ((j : ℝ) - (m : ℝ) * p) ^ 2 * binProb m p j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => mul_nonneg (sq_nonneg _) (binProb_nonneg m hp0 hp1 j))
  exact (le_div_iff₀ (sq_pos_of_pos hdiff)).mpr (by linarith)

/-- Chernoff KL-divergence upper bound on `binTailGe m p L`:
    for `0 < p < (L : ℝ) / m < 1`,
    `binTailGe m p L ≤ 2 ^ (-m * binKL (L / m) p)`. -/
theorem binTailGe_chernoff_kl {m L : ℕ} {p : ℝ} (hp0 : 0 < p) (hpq : p < (L : ℝ) / (m : ℝ))
    (hq1 : (L : ℝ) / (m : ℝ) < 1) :
    binTailGe m p L ≤ (2 : ℝ) ^ (-(m : ℝ) * binKL ((L : ℝ) / (m : ℝ)) p) := by
  set q : ℝ := (L : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra h
    push Not at h
    have hm0 : m = 0 := by
      have : (m : ℝ) ≤ 0 := h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    dsimp only [q] at hpq
    rw [hm0, Nat.cast_zero, div_zero] at hpq
    linarith
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hp1 : p < 1 := lt_trans hpq hq1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hLm : L ≤ m := by
    have : (L : ℝ) < (m : ℝ) := (div_lt_one hm_pos).mp hq1
    exact_mod_cast this.le
  -- Optimal exponential tilt `t = q (1 - p) / (p (1 - q)) > 1`
  set t : ℝ := (q * (1 - p)) / (p * (1 - q))
  have ht_gt1 : 1 < t := by
    rw [one_lt_div (mul_pos hp0 h1q)]
    nlinarith
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
  -- Chernoff bound: `binTailGe m p L ≤ t^(-L) * (1 - p + t * p)^m`
  have hchernoff : binTailGe m p L ≤ (t ^ L)⁻¹ * (1 - p + t * p) ^ m := by
    have hsum_le : t ^ L * binTailGe m p L ≤ (1 - p + t * p) ^ m := by
      rw [binTailGe, Finset.mul_sum]
      calc ∑ j ∈ Finset.Icc L m, t ^ L * binProb m p j
          ≤ ∑ j ∈ Finset.Icc L m, t ^ j * binProb m p j := by
            apply Finset.sum_le_sum
            intro j hj
            have hLj : L ≤ j := (Finset.mem_Icc.mp hj).1
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ ht_gt1.le hLj) (binProb_nonneg m hp0.le hp1.le j)
        _ ≤ ∑ j ∈ Finset.Icc 0 m, t ^ j * binProb m p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le L))
              (fun j _ _ => mul_nonneg (pow_nonneg ht_pos.le j) (binProb_nonneg m hp0.le hp1.le j))
        _ = (1 - p + t * p) ^ m := by
            have hadd := add_pow (t * p) (1 - p) m
            rw [add_comm (t * p) (1 - p)] at hadd
            rw [hadd]
            have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by ext j; simp
            rw [hIcc]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [binProb, mul_pow]
            ring
    exact (le_inv_mul_iff₀ (pow_pos ht_pos L)).mpr hsum_le
  -- Simplify `(t ^ L)⁻¹ * (1 - p + t * p) ^ m = 2 ^ (-m * binKL q p)`
  have h1ptp : 1 - p + t * p = (1 - p) / (1 - q) := by
    simp only [t]
    field_simp [hp0.ne', h1q.ne']
    ring
  have hrhs_eq : (t ^ L)⁻¹ * (1 - p + t * p) ^ m = (2 : ℝ) ^ (-(m : ℝ) * binKL q p) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < (t ^ L)⁻¹ * (1 - p + t * p) ^ m := by
      rw [h1ptp]; positivity
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log hpos]
    congr 1
    rw [h1ptp, Real.log_mul (inv_ne_zero (pow_ne_zero L ht_pos.ne'))
      (pow_ne_zero m (div_pos h1p h1q).ne'),
      Real.log_inv, Real.log_pow, Real.log_pow]
    have hlogt : Real.log t = Real.log (q / p) + Real.log ((1 - p) / (1 - q)) := by
      have ht_eq : t = (q / p) * ((1 - p) / (1 - q)) := by
        simp only [t]; field_simp [hp0.ne', h1q.ne']
      rw [ht_eq, Real.log_mul (div_pos hq0 hp0).ne' (div_pos h1p h1q).ne']
    have hlog_inv_1q : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlogt, binKL, log2, log2, hlog_inv_1q]
    have hL_eq : (L : ℝ) = (m : ℝ) * q := by
      simp only [q]; field_simp [hm_pos.ne']
    rw [hL_eq]
    field_simp [hlog2.ne']
    ring
  rwa [← hrhs_eq]

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``binTailLe_add_binTailGt_eq_one, ``binTailLe_antitone, ``binTailGt_monotone,
      ``binProb_mean, ``binProb_variance,
      ``binTailGe_chebyshev_lower, ``binTailGt_chebyshev_upper,
      ``binTailGe_chernoff_kl] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
