import Mathlib

/-!
# Normalized Binary Krawtchouk Polynomials and Identities

Formalizes the normalized Hamming grid `t_i = 1 - 2i/n`, binomial weights
`ν_i = 2^{-n} C(n, i)`, binary Krawtchouk polynomials `K_j(i)`, normalized
Krawtchouk polynomials `P_j(t_i) = K_j(i) / C(n, j)`, and the three classical
identities from Section II of *Sharp Airy-Zero Second-Order Lower Bound for
Delsarte's Binary Linear Program*:

1. Orthogonality: `∑_{i=0}^n ν_i P_j(t_i) = 1_{j=0}`.
2. Parity reflection: `(-1)^i P_j(t_i) = P_{n-j}(t_i)`.
3. Exponential generating identity:
   `∑_{i=0}^n ν_i P_j(t_i) exp((n - 2i) z) = cosh(z)^{n-j} sinh(z)^j`.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open scoped BigOperators

/-- Normalized Hamming grid point `t_i = 1 - 2i/n`. -/
noncomputable def tGrid (n i : ℕ) : ℝ :=
  1 - 2 * (i : ℝ) / (n : ℝ)

/-- Binomial weight `ν_i = 2^{-n} C(n, i)`. -/
noncomputable def binomWeight (n i : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * (Nat.choose n i : ℝ)

/-- Binary Krawtchouk polynomial `K_j(i) = ∑_{m=0}^j (-1)^m C(i, m) C(n - i, j - m)`. -/
noncomputable def krawtchouk (n j i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ m * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ)

/-- Normalized binary Krawtchouk polynomial `P_j(t_i) = K_j(i) / C(n, j)`. -/
noncomputable def normKrawtchouk (n j i : ℕ) : ℝ :=
  krawtchouk n j i / (Nat.choose n j : ℝ)

lemma binomWeight_nonneg (n i : ℕ) : 0 ≤ binomWeight n i := by
  unfold binomWeight
  positivity

lemma binomWeight_pos {n i : ℕ} (hi : i ≤ n) : 0 < binomWeight n i := by
  unfold binomWeight
  have hc : (0 : ℝ) < (Nat.choose n i : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  positivity

lemma sum_binomWeight (n : ℕ) : ∑ i ∈ Finset.range (n + 1), binomWeight n i = 1 := by
  unfold binomWeight
  rw [← Finset.mul_sum]
  have h : (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h, inv_pow, inv_mul_cancel₀ (by positivity)]

lemma krawtchouk_zero_left (n i : ℕ) : krawtchouk n 0 i = 1 := by
  simp [krawtchouk]

lemma normKrawtchouk_zero_left (n i : ℕ) : normKrawtchouk n 0 i = 1 := by
  simp [normKrawtchouk, krawtchouk_zero_left]

lemma krawtchouk_zero_right (n j : ℕ) : krawtchouk n j 0 = (Nat.choose n j : ℝ) := by
  unfold krawtchouk
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    cases m with
    | zero => contradiction
    | succ k => simp
  · intro h0
    simp at h0

lemma normKrawtchouk_zero_right {n j : ℕ} (hj : j ≤ n) : normKrawtchouk n j 0 = 1 := by
  unfold normKrawtchouk
  rw [krawtchouk_zero_right]
  have hc : (Nat.choose n j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  exact div_self hc

/-- Homogeneous bivariate generating identity for Krawtchouk polynomials over `ℂ`. -/
lemma krawtchouk_homog_gen {n i : ℕ} (hi : i ≤ n) (a b : ℂ) :
    (a + b) ^ (n - i) * (a - b) ^ i =
      ∑ j ∈ Finset.range (n + 1), (krawtchouk n j i : ℂ) * a ^ (n - j) * b ^ j := by
  have h1 : (a + b) ^ (n - i) =
      ∑ r ∈ Finset.range (n - i + 1), (Nat.choose (n - i) r : ℂ) * a ^ (n - i - r) * b ^ r := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have h2 : (a - b) ^ i =
      ∑ m ∈ Finset.range (i + 1), (-1 : ℂ) ^ m * (Nat.choose i m : ℂ) * a ^ (i - m) * b ^ m := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  -- Group pairs `(r, m)` by `j = r + m ∈ {0, ..., n}`
  have hgroup :
      ∑ x ∈ Finset.range (n - i + 1) ×ˢ Finset.range (i + 1),
        (Nat.choose (n - i) x.1 : ℂ) * a ^ (n - i - x.1) * b ^ x.1 *
          ((-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * a ^ (i - x.2) * b ^ x.2) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ x ∈ (Finset.range (n - i + 1) ×ˢ Finset.range (i + 1)).filter (fun x => x.1 + x.2 = j),
          (Nat.choose (n - i) x.1 : ℂ) * a ^ (n - i - x.1) * b ^ x.1 *
            ((-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * a ^ (i - x.2) * b ^ x.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)]
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    omega
  rw [hgroup]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold krawtchouk
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  -- Match `m ∈ Finset.range (j + 1)` with `(j - m, m)` in the fiber
  have hbij :
      ∑ x ∈ (Finset.range (n - i + 1) ×ˢ Finset.range (i + 1)).filter (fun x => x.1 + x.2 = j),
        (Nat.choose (n - i) x.1 : ℂ) * a ^ (n - i - x.1) * b ^ x.1 *
          ((-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * a ^ (i - x.2) * b ^ x.2) =
      ∑ m ∈ (Finset.range (j + 1)).filter (fun m => m ≤ i ∧ j - m ≤ n - i),
        (-1 : ℂ) ^ m * (Nat.choose i m : ℂ) * (Nat.choose (n - i) (j - m) : ℂ) *
          a ^ (n - j) * b ^ j := by
    refine Finset.sum_nbij (fun x => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      ext
      · omega
      · exact heq
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨(j - m, m), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have hx1 : x.1 = j - x.2 := by omega
      have hpow_a : a ^ (n - i - x.1) * a ^ (i - x.2) = a ^ (n - j) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_b : b ^ x.1 * b ^ x.2 = b ^ j := by
        rw [← pow_add, hx.2]
      calc
        (Nat.choose (n - i) x.1 : ℂ) * a ^ (n - i - x.1) * b ^ x.1 *
            ((-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * a ^ (i - x.2) * b ^ x.2)
            = (-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * (Nat.choose (n - i) x.1 : ℂ) *
                (a ^ (n - i - x.1) * a ^ (i - x.2)) * (b ^ x.1 * b ^ x.2) := by ring
        _ = (-1 : ℂ) ^ x.2 * (Nat.choose i x.2 : ℂ) * (Nat.choose (n - i) (j - x.2) : ℂ) *
              a ^ (n - j) * b ^ j := by rw [hpow_a, hpow_b, hx1]
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro m hm hnot
  simp only [Finset.mem_filter, Finset.mem_range] at hm hnot
  push Not at hnot
  by_cases hmi : m ≤ i
  · have hlt : n - i < j - m := hnot (by omega) hmi
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · have hlt : i < m := Nat.lt_of_not_ge hmi
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Krawtchouk symmetry: `C(n, j) K_i(j) = C(n, i) K_j(i)`. -/
lemma krawtchouk_symmetry {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (Nat.choose n j : ℝ) * krawtchouk n i j = (Nat.choose n i : ℝ) * krawtchouk n j i := by
  unfold krawtchouk
  rw [Finset.mul_sum, Finset.mul_sum]
  -- Both sums vanish for `m > min i j`, so restrict both to `Finset.range (min i j + 1)`
  have hL :
      ∑ m ∈ Finset.range (i + 1),
        (Nat.choose n j : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose j m : ℝ) * (Nat.choose (n - j) (i - m) : ℝ)) =
      ∑ m ∈ Finset.range (min i j + 1),
        (Nat.choose n j : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose j m : ℝ) * (Nat.choose (n - j) (i - m) : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left i j))) ?_
    intro m hm hnot
    simp only [Finset.mem_range] at hm hnot
    have hjm : j < m := by omega
    rw [Nat.choose_eq_zero_of_lt hjm]
    simp
  have hR :
      ∑ m ∈ Finset.range (j + 1),
        (Nat.choose n i : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ)) =
      ∑ m ∈ Finset.range (min i j + 1),
        (Nat.choose n i : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right i j))) ?_
    intro m hm hnot
    simp only [Finset.mem_range] at hm hnot
    have him : i < m := by omega
    rw [Nat.choose_eq_zero_of_lt him]
    simp
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ min i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmi : m ≤ i := le_trans hm' (Nat.min_le_left i j)
  have hmj : m ≤ j := le_trans hm' (Nat.min_le_right i j)
  have hnat : Nat.choose n j * Nat.choose j m * Nat.choose (n - j) (i - m) =
      Nat.choose n i * Nat.choose i m * Nat.choose (n - i) (j - m) := by
    by_cases hij : i + j ≤ n + m
    · have h1 : Nat.choose n j * Nat.choose j m = Nat.choose n m * Nat.choose (n - m) (j - m) :=
        Nat.choose_mul hmj
      have h2 : Nat.choose n i * Nat.choose i m = Nat.choose n m * Nat.choose (n - m) (i - m) :=
        Nat.choose_mul hmi
      rw [h1, h2, mul_assoc, mul_assoc]
      congr 1
      have hsym : ∀ a b c : ℕ, b + c ≤ a →
          Nat.choose a b * Nat.choose (a - b) c = Nat.choose a c * Nat.choose (a - c) b := by
        intro a b c hbc
        have hL' := Nat.choose_mul (n := a) (k := b + c) (s := b) (by omega)
        have hR' := Nat.choose_mul (n := a) (k := b + c) (s := c) (by omega)
        have hbc1 : b + c - b = c := by omega
        have hbc2 : b + c - c = b := by omega
        rw [hbc1] at hL'
        rw [hbc2] at hR'
        rw [← hL', ← hR', Nat.choose_symm_add]
      have hsub1 : n - m - (j - m) = n - j := by omega
      have hsub2 : n - m - (i - m) = n - i := by omega
      have h := hsym (n - m) (j - m) (i - m) (by omega)
      rw [hsub1, hsub2] at h
      exact h
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - j < i - m),
        Nat.choose_eq_zero_of_lt (by omega : n - i < j - m)]
      simp
  have hreal : (Nat.choose n j : ℝ) * (Nat.choose j m : ℝ) * (Nat.choose (n - j) (i - m) : ℝ) =
      (Nat.choose n i : ℝ) * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ) := by
    exact_mod_cast hnat
  calc
    (Nat.choose n j : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose j m : ℝ) * (Nat.choose (n - j) (i - m) : ℝ))
        = (-1 : ℝ) ^ m * ((Nat.choose n j : ℝ) * (Nat.choose j m : ℝ) * (Nat.choose (n - j) (i - m) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ m * ((Nat.choose n i : ℝ) * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ)) := by rw [hreal]
    _ = (Nat.choose n i : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose i m : ℝ) * (Nat.choose (n - i) (j - m) : ℝ)) := by ring

/-- **Identity 2 (Parity reflection):** `(-1)^i P_j(t_i) = P_{n-j}(t_i)`. -/
theorem normKrawtchouk_parity {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (-1 : ℝ) ^ i * normKrawtchouk n j i = normKrawtchouk n (n - j) i := by
  have hrev : krawtchouk n (n - j) i = (-1 : ℝ) ^ i * krawtchouk n j i := by
    let P : Polynomial ℂ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (krawtchouk n (n - k) i : ℂ) * Polynomial.X ^ k
    let Q : Polynomial ℂ :=
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((-1 : ℝ) ^ i * krawtchouk n k i : ℝ) : ℂ) * Polynomial.X ^ k
    have heq : P = Q := by
      apply Polynomial.funext
      intro z
      have hP : P.eval z = ∑ k ∈ Finset.range (n + 1), (krawtchouk n (n - k) i : ℂ) * z ^ k := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      have hQ : Q.eval z =
          ∑ k ∈ Finset.range (n + 1), (((-1 : ℝ) ^ i * krawtchouk n k i : ℝ) : ℂ) * z ^ k := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      rw [hP, hQ]
      have h1 := krawtchouk_homog_gen hi z 1
      have h2 := krawtchouk_homog_gen hi 1 z
      simp only [one_pow, mul_one] at h1 h2
      have h1' : (z + 1) ^ (n - i) * (z - 1) ^ i =
          ∑ k ∈ Finset.range (n + 1), (krawtchouk n (n - k) i : ℂ) * z ^ k := by
        rw [h1, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [Nat.sub_sub_self hk']
      have hsign : (z + 1) ^ (n - i) * (z - 1) ^ i =
          (-1 : ℂ) ^ i * ((1 + z) ^ (n - i) * (1 - z) ^ i) := by
        have : z - 1 = (-1) * (1 - z) := by ring
        rw [this, mul_pow, add_comm z 1]
        ring
      rw [← h1', hsign, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hcoeff := congrArg (fun R => R.coeff j) heq
    have hcoeffP : P.coeff j = (krawtchouk n (n - j) i : ℂ) := by
      rw [show P.coeff j = (Polynomial.lcoeff ℂ j) P from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
    have hcoeffQ : Q.coeff j = (((-1 : ℝ) ^ i * krawtchouk n j i : ℝ) : ℂ) := by
      rw [show Q.coeff j = (Polynomial.lcoeff ℂ j) Q from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
    rw [hcoeffP, hcoeffQ] at hcoeff
    exact Complex.ofReal_injective hcoeff
  unfold normKrawtchouk
  rw [hrev, Nat.choose_symm hj, mul_div_assoc]

/-- **Identity 3 (Exponential transform, eq. (2)):**
For every `z ∈ ℂ` and `0 ≤ j ≤ n`,
`∑_{i=0}^n ν_i P_j(t_i) exp((n - 2i) z) = cosh(z)^{n - j} sinh(z)^j`. -/
theorem normKrawtchouk_exp_transform {n j : ℕ} (hj : j ≤ n) (z : ℂ) :
    ∑ i ∈ Finset.range (n + 1),
      (binomWeight n i : ℂ) * (normKrawtchouk n j i : ℂ) *
        Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z) =
    Complex.cosh z ^ (n - j) * Complex.sinh z ^ j := by
  have hc_ne : (Nat.choose n j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  apply mul_left_cancel₀ hc_ne
  rw [Finset.mul_sum]
  have h1 :
      (Nat.choose n j : ℂ) * (Complex.cosh z ^ (n - j) * Complex.sinh z ^ j) =
      (2 : ℂ)⁻¹ ^ n * (Nat.choose n j : ℂ) *
        ((Complex.exp z + Complex.exp (-z)) ^ (n - j) *
          (Complex.exp z - Complex.exp (-z)) ^ j) := by
    rw [Complex.cosh, Complex.sinh]
    have hpow : (2 : ℂ)⁻¹ ^ n = (2 : ℂ)⁻¹ ^ (n - j) * (2 : ℂ)⁻¹ ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_pow, mul_pow, hpow]
    ring
  rw [h1, krawtchouk_homog_gen hj (Complex.exp z) (Complex.exp (-z)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp :
      Complex.exp z ^ (n - i) * Complex.exp (-z) ^ i =
        Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hi']
    ring
  have hsym : (Nat.choose n j : ℂ) * (krawtchouk n i j : ℂ) =
      (Nat.choose n i : ℂ) * (krawtchouk n j i : ℂ) := by
    exact_mod_cast krawtchouk_symmetry hi' hj
  unfold binomWeight normKrawtchouk
  push_cast
  have hmul : (Nat.choose n j : ℂ) * ((krawtchouk n j i : ℂ) / (Nat.choose n j : ℂ)) =
      (krawtchouk n j i : ℂ) := mul_div_cancel₀ _ hc_ne
  calc
    (Nat.choose n j : ℂ) *
        ((2 : ℂ)⁻¹ ^ n * (Nat.choose n i : ℂ) *
          ((krawtchouk n j i : ℂ) / (Nat.choose n j : ℂ)) *
          Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z))
        = (2 : ℂ)⁻¹ ^ n * (Nat.choose n i : ℂ) *
            ((Nat.choose n j : ℂ) * ((krawtchouk n j i : ℂ) / (Nat.choose n j : ℂ))) *
            Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z) := by ring
    _ = (2 : ℂ)⁻¹ ^ n * ((Nat.choose n i : ℂ) * (krawtchouk n j i : ℂ)) *
          Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z) := by rw [hmul]; ring
    _ = (2 : ℂ)⁻¹ ^ n * ((Nat.choose n j : ℂ) * (krawtchouk n i j : ℂ)) *
          Complex.exp (((n : ℂ) - 2 * (i : ℂ)) * z) := by rw [← hsym]
    _ = (2 : ℂ)⁻¹ ^ n * (Nat.choose n j : ℂ) *
          ((krawtchouk n i j : ℂ) * (Complex.exp z ^ (n - i) * Complex.exp (-z) ^ i)) := by
          rw [hexp]; ring
    _ = (2 : ℂ)⁻¹ ^ n * (Nat.choose n j : ℂ) *
          ((krawtchouk n i j : ℂ) * Complex.exp z ^ (n - i) * Complex.exp (-z) ^ i) := by ring

/-- **Identity 1 (Orthogonality):** `∑_{i=0}^n ν_i P_j(t_i) = 1_{j = 0}`. -/
theorem normKrawtchouk_orthogonality {n j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range (n + 1), binomWeight n i * normKrawtchouk n j i =
      if j = 0 then 1 else 0 := by
  have h := normKrawtchouk_exp_transform hj 0
  simp only [mul_zero, Complex.exp_zero, mul_one, Complex.cosh_zero, one_pow,
    Complex.sinh_zero, one_mul] at h
  have hreal :
      ((∑ i ∈ Finset.range (n + 1), binomWeight n i * normKrawtchouk n j i : ℝ) : ℂ) =
      ((if j = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    push_cast
    rw [h]
    cases j with
    | zero => simp
    | succ k => simp
  exact Complex.ofReal_injective hreal

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
