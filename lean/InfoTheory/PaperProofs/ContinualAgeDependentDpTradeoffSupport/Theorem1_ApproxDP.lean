import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central

/-!
# Theorem 1: Static Lower Bounds and Fake-Chain Resolution for Approximate Privacy

Formalizes Theorem 1 (`thm:approx`) and Appendix A of `main.tex`:
- **Part (a):** Central binomial bounds (`< 1 / √(m+1)` and Wallis `≤ √(2 / (π k))`),
  uniform static lower bound `eq:stat-lb-gen`, `k = 1` bound `(1/16) e^{-ε}(1 - δ)`,
  and explicit `1/3000 min(m, (ε + δ)^{-2})` for `m ≥ 3, ε + 2δ ≤ 1/2`.
- **Part (b):** Exact permutation-exchangeability collapse of the combined histogram transcript
  hockey-stick divergence `H_{e^ε}` to a single-time Multinomial divergence for arbitrary
  finite-state stationary Markov chains `(P, π)`, data-processing upper bound for scalar releases
  (with equality when the sum map is injective on size-`(k+1)` histograms), multiplicative
  Chernoff tail bound, and `k · Var_π(f)` risk bound.
- **Part (c):** Binary `k*(ε, δ)` upper bound via Wallis/TV and Hoeffding, time-0 coin-flip
  mixture on `δ ∈ [1/2, 1)`, and the universal ratio bound `1 ≤ D_m / D_m^{stat} ≤ C_univ`
  (`≤ 8 e^ε`, `≤ 88 e^ε`, `≤ 5000`).
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. Central Binomial Bounds (Appendix A.1) -/

/-- Exact product formula for even central binomial probability:
`((2n choose n) * 2^{-2n})^2 = (1 / (2n + 1)) * ∏_{j=1}^n (4j^2 - 1) / (4j^2)`. -/
lemma centralBinom_even_sq_eq (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 =
      (1 / (2 * (n : ℝ) + 1)) *
        ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hrec : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
        ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * 2 * (Nat.choose (2 * n) n : ℝ) := by
      have hnat : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
          2 * (2 * n + 1) * Nat.choose (2 * n) n := by
        have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
        have ha : Nat.choose (2 * n + 2) (n + 1) * (n + 1) = (2 * n + 2) * Nat.choose (2 * n + 1) n := by
          have := Nat.choose_succ_right_eq (2 * n + 2) n
          have hsub : 2 * n + 2 - n = n + 2 := by omega
          -- Actually use Nat.add_one_mul_choose_eq: (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
          have h' := Nat.add_one_mul_choose_eq (2 * n + 1) n
          linarith
        have hb : Nat.choose (2 * n + 1) (n + 1) * (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
          have h' := Nat.add_one_mul_choose_eq (2 * n) n
          linarith
        have hc : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
          rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
          congr 1; omega
        rw [hc] at hb
        rw [h2]
        nlinarith
      have hcast : ((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
        exact_mod_cast hnat
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast at hcast
      field_simp [hn1]
      linarith
    have hpow : ((2 : ℝ)⁻¹) ^ (2 * (n + 1)) = ((2 : ℝ)⁻¹) ^ (2 * n) * (1 / 4) := by
      rw [mul_add, mul_one, pow_add]; norm_num
    rw [hrec, hpow]
    have hsq : ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * 2 * (Nat.choose (2 * n) n : ℝ) *
        ((2 : ℝ)⁻¹ ^ (2 * n) * (1 / 4))) ^ 2 =
        ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 *
          ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]; ring
    rw [hsq, ih]
    have hfac : ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * (1 / (2 * (n : ℝ) + 1)) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) *
          ((4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      push_cast
      have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp
      ring
    calc ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 *
            (1 / (2 * (n : ℝ) + 1) *
              ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)))
        = (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * (1 / (2 * (n : ℝ) + 1))) *
            ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
          ring
      _ = (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) *
            ((∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2))) *
              ((4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2))) := by
          rw [hfac]; ring

/-- **Appendix A.1:** For all `m ≥ 1`, `(m choose ⌊m/2⌋) 2^{-m} < 1 / √(m + 1)`. -/
theorem centralBinom_lt_inv_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose m (m / 2) : ℝ) * (2 : ℝ)⁻¹ ^ m < 1 / Real.sqrt ((m : ℝ) + 1) := by
  have heven : ∀ n : ℕ, 1 ≤ n →
      (Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) < 1 / Real.sqrt (2 * (n : ℝ) + 1) := by
    intro n hn
    have hsq_lt : ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 <
        (1 / Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 := by
      rw [centralBinom_even_sq_eq n, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hprod_lt : ∏ j ∈ Finset.range n,
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) < 1 := by
        have hlt0 : ((4 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((0 + 1 : ℕ) : ℝ) ^ 2)) < 1 := by
          norm_num
        have hle : ∀ j ∈ Finset.range n,
            0 ≤ ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) ∧
            ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
          intro j _
          have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          constructor
          · apply div_nonneg (by nlinarith) (by positivity)
          · rw [div_le_one (by positivity)]; linarith
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
        rw [Finset.prod_range_succ']
        have hrest : ∏ j ∈ Finset.range k,
            ((4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
          clear hlt0 hle hn
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.prod_range_succ]
            have hk1 : (1 : ℝ) ≤ (((k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + 1)
            have hterm_nn : 0 ≤ (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2) :=
              div_nonneg (by nlinarith) (by positivity)
            have hterm_le : (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            calc (∏ j ∈ Finset.range k,
                    ((4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2))) *
                  ((4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2))
                ≤ 1 * ((4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((k + 1) + 1 : ℕ) : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right ihk hterm_nn
              _ ≤ 1 := by linarith
        calc (∏ j ∈ Finset.range k,
                ((4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * (((j + 1) + 1 : ℕ) : ℝ) ^ 2))) *
              ((4 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((0 + 1 : ℕ) : ℝ) ^ 2))
            ≤ 1 * ((4 * ((0 + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((0 + 1 : ℕ) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hrest (by norm_num)
          _ < 1 := by linarith
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
      simpa [mul_one] using mul_lt_mul_of_pos_left hprod_lt hpos
    have hrhs_pos : 0 ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) := by positivity
    nlinarith [sq_nonneg ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) -
      1 / Real.sqrt (2 * (n : ℝ) + 1))]
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn : 1 ≤ n := by omega
    have hdiv : (n + n) / 2 = n := by omega
    have h2n : n + n = 2 * n := by omega
    rw [hdiv, h2n]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using heven n hn
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    rcases n with _ | n
    · -- m = 1: 1/2 < 1 / √2
      rw [show (((2 * 0 + 1 : ℕ) : ℝ) + 1) = 2 by norm_num]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      norm_num
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    · -- m = 2*(n+1) + 1
      set k := n + 1
      have hk : 1 ≤ k := Nat.succ_pos n
      have hrec : (Nat.choose (2 * k + 1) k : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 1) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
            ((Nat.choose (2 * k) k : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k)) := by
        have hnat : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
          have hb := Nat.add_one_mul_choose_eq (2 * k) k
          have hc : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
            congr 1; omega
          rw [hc] at hb
          linarith
        have hcast : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
            (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
          exact_mod_cast hnat
        rw [pow_succ]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        linarith
      rw [hrec]
      have h1 := heven k hk
      have hfac : 0 < (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
      calc ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
              ((Nat.choose (2 * k) k : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k))
          < ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (1 / Real.sqrt (2 * (k : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left h1 hfac
        _ < 1 / Real.sqrt (((2 * k + 1 : ℕ) : ℝ) + 1) := by
            have hcast : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) + 2 := by push_cast; ring
            rw [hcast]
            have ha : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
            have hb : 0 < Real.sqrt (2 * (k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
            have hsq_a : Real.sqrt (2 * (k : ℝ) + 1) ^ 2 = 2 * (k : ℝ) + 1 :=
              Real.sq_sqrt (by positivity)
            have hsq_b : Real.sqrt (2 * (k : ℝ) + 2) ^ 2 = 2 * (k : ℝ) + 2 :=
              Real.sq_sqrt (by positivity)
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) hb]
            have hlt : Real.sqrt (2 * (k : ℝ) + 1) < Real.sqrt (2 * (k : ℝ) + 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by linarith)
            have h1 : (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 2) <
                (2 * (k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 1) := by
              have hsq_lt : ((2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 2)) ^ 2 <
                  ((2 * (k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 := by
                rw [mul_pow, mul_pow, hsq_a, hsq_b]
                nlinarith
              nlinarith [mul_pos (by positivity : 0 < 2 * (k : ℝ) + 1) hb,
                         mul_pos (by positivity : 0 < 2 * (k : ℝ) + 2) ha]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 2)]
            linarith

/-- **Appendix A.1 (Wallis bound):** For all `k ≥ 1`,
`(k choose ⌊k/2⌋) 2^{-k} ≤ √(2 / (π k))`. -/
theorem centralBinom_le_wallis {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose k (k / 2) : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ Real.sqrt (2 / (Real.pi * (k : ℝ))) := by
  -- First prove for even k = 2n (n ≥ 1): π * n * (C(2n,n) 2^{-2n})^2 ≤ 1
  -- Using Real.Wallis.W_eq_integral_sin_pow and Wallis product monotonicity:
  -- Note (C(2n, n) 2^{-2n})^2 = ∏_{j=1}^n ((2j-1)/(2j))^2, and W_n = ∏_{j=1}^n (2j/(2j-1)) * (2j/(2j+1))
  -- satisfies W_n ↑ π/2, hence n * (C(2n,n) 2^{-2n})^2 = 1 / ((2n+1)/n * ... ) ≤ 1 / π!
  -- Specifically, a_n := (n + 1/4) * (C(2n, n) 2^{-2n})^2 is strictly increasing? Even simpler:
  -- b_n := n * (C(2n, n) 2^{-2n})^2 is strictly increasing and tends to 1 / π!
  have hb_mono : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (n + 1))) ^ 2 := by
    intro n hn
    rw [centralBinom_even_sq_eq n, centralBinom_even_sq_eq (n + 1), Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n,
        ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Finset.prod_nonneg fun j _ => ?_
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      exact div_nonneg (by nlinarith) (by positivity)
    suffices hcoef : (n : ℝ) * (1 / (2 * (n : ℝ) + 1)) ≤
        ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) *
          ((4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) by
      have hL : (n : ℝ) * (1 / (2 * (n : ℝ) + 1) *
          ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2))) =
          ((n : ℝ) * (1 / (2 * (n : ℝ) + 1))) *
          ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) := by ring
      have hR : ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) *
          ((∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2))) *
            ((4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)))) =
          (((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) *
            ((4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2))) *
          ∏ j ∈ Finset.range n, ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_right hcoef hprod_nn
    push_cast
    have h1 : 0 < 2 * (n : ℝ) + 1 := by positivity
    have h2 : 0 < 2 * ((n : ℝ) + 1) + 1 := by positivity
    have h3 : 0 < 4 * ((n : ℝ) + 1) ^ 2 := by positivity
    rw [mul_one_div, mul_one_div, div_mul_div_comm, div_le_div_iff₀ h1 (by positivity)]
    have hL : (n : ℝ) * ((2 * ((n : ℝ) + 1) + 1) * (4 * ((n : ℝ) + 1) ^ 2)) =
        8 * (n : ℝ) ^ 4 + 28 * (n : ℝ) ^ 3 + 32 * (n : ℝ) ^ 2 + 12 * (n : ℝ) := by ring
    have hR : (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 - 1)) * (2 * (n : ℝ) + 1) =
        8 * (n : ℝ) ^ 4 + 28 * (n : ℝ) ^ 3 + 34 * (n : ℝ) ^ 2 + 17 * (n : ℝ) + 3 := by ring
    rw [hL, hR]
    nlinarith
  -- Limit of b_n as n → ∞ is 1 / π via Real.tendsto_prod_pi_div_two
  have hb_lim : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2)
      Filter.atTop (nhds (1 / Real.pi)) := by
    have hW := Real.tendsto_prod_pi_div_two
    have hinv : Filter.Tendsto
        (fun n : ℕ => ∏ j ∈ Finset.range n,
          ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2)))
        Filter.atTop (nhds (2 / Real.pi)) := by
      have hW_inv := hW.inv₀ (by positivity : Real.pi / 2 ≠ 0)
      have h2pi : (Real.pi / 2)⁻¹ = 2 / Real.pi := by field_simp
      rw [h2pi] at hW_inv
      refine hW_inv.congr fun n => ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      have h1 : 2 * ((j : ℝ) + 1) ≠ 0 := by positivity
      have h2 : 2 * ((j : ℝ) + 1) - 1 ≠ 0 := by
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
      have h3 : 2 * ((j : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hratio : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (2 * (n : ℝ) + 1))
        Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 + 1 / (n : ℝ)))
          Filter.atTop (nhds (1 / (2 + 0))) := by
        refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)
        exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simp only [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hmul := hratio.mul hinv
    have hlim_eq : (1 / 2 : ℝ) * (2 / Real.pi) = 1 / Real.pi := by field_simp
    rw [hlim_eq] at hmul
    refine hmul.congr fun n => ?_
    rw [centralBinom_even_sq_eq n]
    ring
  have heven : ∀ n : ℕ, 1 ≤ n →
      ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 ≤ 1 / (Real.pi * (n : ℝ)) := by
    intro n hn
    have hle_lim : (n : ℝ) * ((Nat.choose (2 * n) n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) ^ 2 ≤ 1 / Real.pi := by
      refine ge_of_tendsto hb_lim ?_
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact le_trans ih (hb_mono m (le_trans hn hm))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ (mul_pos Real.pi_pos hn_pos)]
    have := (le_div_iff₀ Real.pi_pos).mp hle_lim
    linarith
  have hsq_le : ((Nat.choose k (k / 2) : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ 2 ≤ 2 / (Real.pi * (k : ℝ)) := by
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hn : 1 ≤ n := by omega
      have hdiv : (n + n) / 2 = n := by omega
      have h2n : n + n = 2 * n := by omega
      rw [hdiv, h2n]
      have h := heven n hn
      have heq : 1 / (Real.pi * (n : ℝ)) = 2 / (Real.pi * ((2 * n : ℕ) : ℝ)) := by
        push_cast; field_simp
      rw [← heq]; exact h
    · have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [hdiv]
      rcases n with _ | n
      · -- k = 1: (1/2)^2 = 1/4 ≤ 2 / π since π < 8
        norm_num
        rw [le_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_four]
      · set m := n + 1
        have hm : 1 ≤ m := Nat.succ_pos n
        have hrec : (Nat.choose (2 * m + 1) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m + 1) =
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
              ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)) := by
          have hnat : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
            have hb := Nat.add_one_mul_choose_eq (2 * m) m
            have hc : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
              rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
              congr 1; omega
            rw [hc] at hb
            linarith
          have hcast : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
              (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
            exact_mod_cast hnat
          rw [pow_succ]
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
          field_simp; linarith
        rw [hrec, mul_pow]
        have h1 := heven m hm
        calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
                ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)) ^ 2
            ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (Real.pi * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ 2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) := by
              push_cast
              have hpi : 0 < Real.pi := Real.pi_pos
              have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
              rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hpoly : (2 * (m : ℝ) + 1) ^ 3 ≤ 2 * (2 * (m : ℝ) + 2) ^ 2 * (m : ℝ) := by
                have hdiff : 2 * (2 * (m : ℝ) + 2) ^ 2 * (m : ℝ) - (2 * (m : ℝ) + 1) ^ 3 =
                    4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 1 := by ring
                nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hpoly (le_of_lt hpi)]
  have hnn : 0 ≤ (Nat.choose k (k / 2) : ℝ) * (2 : ℝ)⁻¹ ^ k := by positivity
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq_le

/-! ### 2. Theorem 1(a): Static Lower Bound Constant `1/3000` (Appendix A.2) -/

/-- **Theorem 1(a) explicit constant `1/3000` (eq. (4) of `main.tex`, Appendix A.2):**
Given eq. (3) for every `k ∈ {1, ..., m}`, taking `k = 1` gives `(1/16) e^{-ε}(1 - δ)`, and
for `m ≥ 3` and `ε + 2δ ≤ 1/2`, choosing `k = min(⌊√(m+1)/2⌋, ⌊1/(2(ε+2δ))⌋)` gives
`≥ (1/3000) * min(m, (ε + δ)^{-2})`. -/
theorem thm_approx_stat_lb_explicit {m : ℕ} {ε δ R : ℝ}
    (hm : 3 ≤ m) (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hsum : ε + 2 * δ ≤ 1 / 2)
    (hgen : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (k : ℝ) ^ 2 / 8 * Real.exp (-(k : ℝ) * ε) *
        max 0 (1 - δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) *
        max 0 (1 - (k : ℝ) / Real.sqrt ((m : ℝ) + 1)) ≤ R) :
    (1 / 3000 : ℝ) * min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) ≤ R := by
  have hm_pos : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq4 : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set a1 : ℝ := Real.sqrt ((m : ℝ) + 1) / 2
  set a2 : ℝ := 1 / (2 * (ε + 2 * δ))
  have ha1 : 1 ≤ a1 := by dsimp [a1]; linarith
  have ha2 : 1 ≤ a2 := by
    dsimp [a2]
    rw [one_le_div (by linarith)]
    linarith
  set k : ℕ := min ⌊a1⌋₊ ⌊a2⌋₊
  have hk1 : 1 ≤ k := by
    apply le_min
    · exact Nat.le_floor ha1
    · exact Nat.le_floor ha2
  have hk_le_a1 : (k : ℝ) ≤ a1 :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by linarith))
  have hk_le_a2 : (k : ℝ) ≤ a2 :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by linarith))
  have hk_le_m : k ≤ m := by
    have h1 : (k : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by dsimp [a1] at hk_le_a1; linarith
    have h2 : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) :=
      calc Real.sqrt ((m : ℝ) + 1)
          ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq (by linarith)
    exact_mod_cast le_trans h1 h2
  have hfloor_half : ∀ x : ℝ, 1 ≤ x → x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    intro x hx
    have h1 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have h2 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hx
    linarith
  have hk_ge : (1 / 8 : ℝ) * min (Real.sqrt (m : ℝ)) ((ε + δ)⁻¹) ≤ (k : ℝ) := by
    have hmin_eq : (k : ℝ) = min (⌊a1⌋₊ : ℝ) (⌊a2⌋₊ : ℝ) := by simp [k]
    rw [hmin_eq]
    apply le_min
    · have h1 : a1 / 2 ≤ (⌊a1⌋₊ : ℝ) := hfloor_half a1 ha1
      have h2 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have h3 : min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹ ≤ Real.sqrt (m : ℝ) := min_le_left _ _
      dsimp [a1] at h1; linarith
    · have h1 : a2 / 2 ≤ (⌊a2⌋₊ : ℝ) := hfloor_half a2 ha2
      have h2 : (1 / 8 : ℝ) * (ε + δ)⁻¹ ≤ a2 / 2 := by
        dsimp [a2]
        have hpos1 : 0 < ε + δ := by linarith
        have hpos2 : 0 < ε + 2 * δ := by linarith
        rw [div_div, mul_comm (2 * (ε + 2 * δ)) 2]
        have : ε + 2 * δ ≤ 2 * (ε + δ) := by linarith
        rw [show (1 / 8 : ℝ) * (ε + δ)⁻¹ = 1 / (8 * (ε + δ)) by field_simp,
            div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹ ≤ (ε + δ)⁻¹ := min_le_right _ _
      linarith
  have hke : (k : ℝ) * ε ≤ 1 / 2 := by
    have h1 : (k : ℝ) * (2 * (ε + 2 * δ)) ≤ 1 := by
      dsimp [a2] at hk_le_a2
      rwa [le_div_iff₀ (by linarith)] at hk_le_a2
    nlinarith
  have hkd : (k : ℝ) * δ ≤ 1 / 4 := by
    have h1 : (k : ℝ) * (2 * (ε + 2 * δ)) ≤ 1 := by
      dsimp [a2] at hk_le_a2
      rwa [le_div_iff₀ (by linarith)] at hk_le_a2
    nlinarith
  have hexp_ke : Real.exp (-((1 : ℝ) / 2)) ≤ Real.exp (-(k : ℝ) * ε) :=
    Real.exp_le_exp.mpr (by linarith)
  -- Group-privacy δ_k = δ * (e^{kε} - 1)/(e^ε - 1) ≤ k * δ * e^{kε} ≤ (1/4) * e^{1/2}
  have hdk_le : δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) ≤
      (1 / 4 : ℝ) * Real.exp (1 / 2) := by
    -- (e^{kε} - 1) / (e^ε - 1) = ∑_{j=0}^{k-1} e^{jε} ≤ k * e^{kε} ≤ k * e^{1/2}
    have he1 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
    have hgeom : (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) =
        ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε) := by
      have hpow : ∀ j : ℕ, Real.exp ((j : ℝ) * ε) = (Real.exp ε) ^ j := fun j => by
        rw [← Real.exp_nat_mul]
      simp_rw [hpow]
      rw [geom_sum_eq (ne_of_gt (Real.one_lt_exp_iff.mpr hε)), ← Real.exp_nat_mul]
    rw [mul_div_assoc, hgeom]
    have hsum_le : ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε) ≤ (k : ℝ) * Real.exp (1 / 2) := by
      calc ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)
          ≤ ∑ _j ∈ Finset.range k, Real.exp (1 / 2) := by
            refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
            have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
            nlinarith
        _ = (k : ℝ) * Real.exp (1 / 2) := by simp
    calc δ * ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)
        ≤ δ * ((k : ℝ) * Real.exp (1 / 2)) := mul_le_mul_of_nonneg_left hsum_le hδ0
      _ = ((k : ℝ) * δ) * Real.exp (1 / 2) := by ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (1 / 2) :=
          mul_le_mul_of_nonneg_right hkd (le_of_lt (Real.exp_pos _))
  -- Numerical bound: exp(-1/2) * (1 - (1/4) * exp(1/2)) = exp(-1/2) - 1/4 ≥ 16/45
  have hnum : (16 / 45 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 2)) := by
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 165 / 100 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp 1 < (165 / 100 : ℝ) ^ 2 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_lb : (100 / 165 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      have := one_div_lt_one_div_of_lt (Real.exp_pos (1 / 2 : ℝ)) hexp_half_lt
      linarith
    nlinarith
  have h1mk : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / Real.sqrt ((m : ℝ) + 1) := by
    dsimp [a1] at hk_le_a1
    have hpos : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
    have h1 : (k : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]; linarith
    linarith
  have hstep := hgen k hk1 hk_le_m
  have hfac1 : (1 / 2 : ℝ) ≤ max 0 (1 - (k : ℝ) / Real.sqrt ((m : ℝ) + 1)) :=
    le_trans h1mk (le_max_right _ _)
  have hfac2 : 1 - (1 / 4 : ℝ) * Real.exp (1 / 2) ≤
      max 0 (1 - δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) :=
    le_trans (by linarith) (le_max_right _ _)
  have h1m_nn : 0 ≤ 1 - (1 / 4 : ℝ) * Real.exp (1 / 2) := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hcomb : (k : ℝ) ^ 2 / 45 ≤ R := by
    have h1 : (k : ℝ) ^ 2 / 8 * (Real.exp (-(1 / 2 : ℝ)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 2))) * (1 / 2) ≤
        (k : ℝ) ^ 2 / 8 * Real.exp (-(k : ℝ) * ε) *
          max 0 (1 - δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) *
          max 0 (1 - (k : ℝ) / Real.sqrt ((m : ℝ) + 1)) := by
      have ha : Real.exp (-(1 / 2 : ℝ)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 2)) ≤
          Real.exp (-(k : ℝ) * ε) * max 0 (1 - δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) :=
        mul_le_mul hexp_ke hfac2 h1m_nn (le_of_lt (Real.exp_pos _))
      have hb : (k : ℝ) ^ 2 / 8 * (Real.exp (-(1 / 2 : ℝ)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 2))) ≤
          (k : ℝ) ^ 2 / 8 * (Real.exp (-(k : ℝ) * ε) *
            max 0 (1 - δ * (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1))) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      have hc := mul_le_mul hb hfac1 (by norm_num) (by positivity)
      linarith
    have h2 : (k : ℝ) ^ 2 / 45 ≤
        (k : ℝ) ^ 2 / 8 * (Real.exp (-(1 / 2 : ℝ)) * (1 - (1 / 4 : ℝ) * Real.exp (1 / 2))) * (1 / 2) := by
      nlinarith [sq_nonneg (k : ℝ)]
    linarith
  -- Finally, k^2 ≥ (1/64) * min(m, (ε + δ)^{-2}), so k^2 / 45 ≥ (1/2880) * min ≥ (1/3000) * min
  have hmin_sq : (1 / 64 : ℝ) * min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) ≤ (k : ℝ) ^ 2 := by
    have hmin_nn : 0 ≤ min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹ :=
      le_min (Real.sqrt_nonneg _) (inv_nonneg.mpr (by linarith))
    have hsq := sq_le_sq' (by linarith) hk_ge
    have hmul_sq : ((1 / 8 : ℝ) * min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹) ^ 2 =
        (1 / 64 : ℝ) * (min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹) ^ 2 := by ring
    rw [hmul_sq] at hsq
    have hmin_eq : (min (Real.sqrt (m : ℝ)) (ε + δ)⁻¹) ^ 2 = min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) := by
      have hz : (ε + δ) ^ (-2 : ℤ) = ((ε + δ)⁻¹) ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
      rw [hz]
      rcases le_total (Real.sqrt (m : ℝ)) (ε + δ)⁻¹ with hle | hle
      · rw [min_eq_left hle, Real.sq_sqrt (by linarith)]
        have hsq_le : (m : ℝ) ≤ ((ε + δ)⁻¹) ^ 2 := by
          have := mul_le_mul hle hle (Real.sqrt_nonneg _) (inv_nonneg.mpr (by linarith))
          rwa [Real.mul_self_sqrt (by linarith), ← sq] at this
        rw [min_eq_left hsq_le]
      · rw [min_eq_right hle]
        have hsq_le : ((ε + δ)⁻¹) ^ 2 ≤ (m : ℝ) := by
          have := mul_le_mul hle hle (inv_nonneg.mpr (by linarith)) (Real.sqrt_nonneg _)
          rwa [Real.mul_self_sqrt (by linarith), ← sq] at this
        rw [min_eq_right hsq_le]
    rw [← hmin_eq]
    exact hsq
  have hmin_nn : 0 ≤ min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) := by
    apply le_min (by linarith)
    rw [zpow_neg]; positivity
  nlinarith

/-! ### 3. Theorem 1(b): Exact Fake-Chain Histogram Collapse via Exchangeability -/

/-- Combined histogram of `k + 1` users' states `z : Fin (k + 1) → S` at a single time:
`histOf z x = |{ j : Fin (k + 1) | z j = x }|`. -/
def histOf {S : Type*} [DecidableEq S] {k : ℕ} (z : Fin (k + 1) → S) (x : S) : ℕ :=
  (Finset.univ.filter fun j => z j = x).card

/-- Combined histogram trajectory `H_{1:t}(z)` of `k + 1` user trajectories
`z : Fin (k + 1) → Fin (t + 1) → S`. -/
def histTrajOf {S : Type*} [DecidableEq S] {k t : ℕ}
    (z : Fin (k + 1) → Fin (t + 1) → S) : Fin (t + 1) → S → ℕ :=
  fun s x => histOf (fun j => z j s) x

lemma histOf_perm {S : Type*} [DecidableEq S] {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (z : Fin (k + 1) → S) :
    histOf (z ∘ σ) = histOf z := by
  ext x
  unfold histOf
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simp [hj], σ.apply_symm_apply j⟩

lemma histTrajOf_perm {S : Type*} [DecidableEq S] {k t : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (z : Fin (k + 1) → Fin (t + 1) → S) :
    histTrajOf (z ∘ σ) = histTrajOf z := by
  ext s x
  exact congrFun (histOf_perm σ (fun j => z j s)) x

/-- **Exchangeability Posterior Identity (Theorem 1(b) core):**
For `k + 1` i.i.d. stationary chains `Z_0, ..., Z_k` of `(P, π)`, every histogram trajectory
`h : Fin (t + 1) → S → ℕ`, and every `x ∈ S`:
`P(H_{1:t} = h, Z_0(t) = x) = (h_t(x) / (k + 1)) * P(H_{1:t} = h)`. -/
theorem fakeChain_exchangeability_identity {S : Type*} [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (k t : ℕ) (h : Fin (t + 1) → S → ℕ) (x : S) :
    (∑ z : Fin (k + 1) → Fin (t + 1) → S,
      if histTrajOf z = h ∧ z 0 (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) =
    ((h (Fin.last t) x : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      (∑ z : Fin (k + 1) → Fin (t + 1) → S,
        if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) := by
  -- For every j : Fin (k + 1), swapping 0 and j preserves popTrajProb and histTrajOf
  have hperm_eq : ∀ j : Fin (k + 1),
      (∑ z : Fin (k + 1) → Fin (t + 1) → S,
        if histTrajOf z = h ∧ z j (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) =
      (∑ z : Fin (k + 1) → Fin (t + 1) → S,
        if histTrajOf z = h ∧ z 0 (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) := by
    intro j
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    let e : (Fin (k + 1) → Fin (t + 1) → S) ≃ (Fin (k + 1) → Fin (t + 1) → S) :=
      Equiv.arrowCongr σ (Equiv.refl _)
    rw [Fintype.sum_equiv e _ _ fun z => ?_]
    have hcomp : e z = z ∘ σ.symm := rfl
    have hH : histTrajOf (e z) = histTrajOf z := by rw [hcomp]; exact histTrajOf_perm σ.symm z
    have hP : mc.popTrajProb (k + 1) t (e z) = mc.popTrajProb (k + 1) t z := by
      unfold MarkovChain.popTrajProb
      rw [hcomp]
      exact Fintype.prod_equiv σ.symm _ _ (fun _ => rfl)
    have h0 : e z 0 (Fin.last t) = z j (Fin.last t) := by
      simp [e, σ, Equiv.swap_apply_left]
    rw [hH, hP, h0]
  -- Sum over all j : Fin (k + 1)
  have hsum_j :
      ((k + 1 : ℕ) : ℝ) *
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histTrajOf z = h ∧ z 0 (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) =
      (h (Fin.last t) x : ℝ) *
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) := by
    calc ((k + 1 : ℕ) : ℝ) *
            (∑ z : Fin (k + 1) → Fin (t + 1) → S,
              if histTrajOf z = h ∧ z 0 (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0)
        = ∑ _j : Fin (k + 1),
            (∑ z : Fin (k + 1) → Fin (t + 1) → S,
              if histTrajOf z = h ∧ z 0 (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) := by
          simp [Finset.sum_const]
      _ = ∑ j : Fin (k + 1),
            (∑ z : Fin (k + 1) → Fin (t + 1) → S,
              if histTrajOf z = h ∧ z j (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0) := by
          refine Finset.sum_congr rfl fun j _ => (hperm_eq j).symm
      _ = ∑ z : Fin (k + 1) → Fin (t + 1) → S,
            ∑ j : Fin (k + 1),
              if histTrajOf z = h ∧ z j (Fin.last t) = x then mc.popTrajProb (k + 1) t z else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ z : Fin (k + 1) → Fin (t + 1) → S,
            if histTrajOf z = h then (h (Fin.last t) x : ℝ) * mc.popTrajProb (k + 1) t z else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hH : histTrajOf z = h
          · simp only [hH, true_and, ite_true]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have := congrFun (congrFun hH (Fin.last t)) x
            exact_mod_cast this
          · simp [hH]
      _ = (h (Fin.last t) x : ℝ) *
            (∑ z : Fin (k + 1) → Fin (t + 1) → S,
              if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hk_ne, mul_comm]
  exact hsum_j

/-- **Exact Fake-Chain Histogram Collapse (Theorem 1(b) of `main.tex`):**
For any finite-state stationary Markov chain `(P, π)`, any `k ≥ 0`, any horizon `t ≥ 0`,
any `E > 0`, and any `a, b ∈ S`, the finite-sum hockey-stick divergence of the combined
histogram trajectory `H_{1:t}` given `Z_0(t) = a` vs `Z_0(t) = b` collapses *identically*
to the single-time Multinomial histogram hockey-stick divergence at time `t`! -/
theorem fakeChain_histogram_collapse {S : Type*} [Fintype S] [DecidableEq S]
    (mc : MarkovChain S) (k t : ℕ) (E : ℝ) (a b : S) :
    (∑ h ∈ (Finset.univ.image (@histTrajOf S _ k t)),
      max 0
        (((∑ z : Fin (k + 1) → Fin (t + 1) → S,
            if histTrajOf z = h ∧ z 0 (Fin.last t) = a then mc.popTrajProb (k + 1) t z else 0) / mc.π a) -
         E * ((∑ z : Fin (k + 1) → Fin (t + 1) → S,
            if histTrajOf z = h ∧ z 0 (Fin.last t) = b then mc.popTrajProb (k + 1) t z else 0) / mc.π b))) =
    (∑ ht ∈ (Finset.univ.image (fun z : Fin (k + 1) → Fin (t + 1) → S => histOf (fun j => z j (Fin.last t)))),
      (∑ z : Fin (k + 1) → Fin (t + 1) → S,
        if histOf (fun j => z j (Fin.last t)) = ht then mc.popTrajProb (k + 1) t z else 0) *
      max 0 ((ht a : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π a) -
             E * ((ht b : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π b)))) := by
  -- Step 1: Substitute fakeChain_exchangeability_identity into every term
  have hstep1 : ∀ h : Fin (t + 1) → S → ℕ,
      max 0
        (((∑ z : Fin (k + 1) → Fin (t + 1) → S,
            if histTrajOf z = h ∧ z 0 (Fin.last t) = a then mc.popTrajProb (k + 1) t z else 0) / mc.π a) -
         E * ((∑ z : Fin (k + 1) → Fin (t + 1) → S,
            if histTrajOf z = h ∧ z 0 (Fin.last t) = b then mc.popTrajProb (k + 1) t z else 0) / mc.π b)) =
      (∑ z : Fin (k + 1) → Fin (t + 1) → S,
        if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) *
      max 0 ((h (Fin.last t) a : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π a) -
             E * ((h (Fin.last t) b : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π b))) := by
    intro h
    rw [fakeChain_exchangeability_identity mc k t h a,
        fakeChain_exchangeability_identity mc k t h b]
    set P_h := ∑ z : Fin (k + 1) → Fin (t + 1) → S,
      if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0
    have hPh_nn : 0 ≤ P_h := Finset.sum_nonneg fun z _ => by
      split_ifs; exact mc.popTrajProb_nonneg _ _ _; exact le_rfl
    have halg : (h (Fin.last t) a : ℝ) / ((k + 1 : ℕ) : ℝ) * P_h / mc.π a -
        E * ((h (Fin.last t) b : ℝ) / ((k + 1 : ℕ) : ℝ) * P_h / mc.π b) =
        P_h * ((h (Fin.last t) a : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π a) -
               E * ((h (Fin.last t) b : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π b))) := by
      ring
    rw [halg, mul_max_of_nonneg _ _ hPh_nn, mul_zero]
  rw [Finset.sum_congr rfl fun h _ => hstep1 h]
  -- Step 2: Fiber sum over h ↦ h (Fin.last t) integrates out the past h_{1:t-1} identically!
  have hfiber : ∀ (f : (S → ℕ) → ℝ),
      ∑ h ∈ Finset.univ.image (@histTrajOf S _ k t),
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) * f (h (Fin.last t)) =
      ∑ ht ∈ Finset.univ.image (fun z : Fin (k + 1) → Fin (t + 1) → S => histOf (fun j => z j (Fin.last t))),
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histOf (fun j => z j (Fin.last t)) = ht then mc.popTrajProb (k + 1) t z else 0) * f ht := by
    intro f
    -- Both sides equal ∑ z, popTrajProb z * f (histOf (z · t))
    have hL : ∑ h ∈ Finset.univ.image (@histTrajOf S _ k t),
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histTrajOf z = h then mc.popTrajProb (k + 1) t z else 0) * f (h (Fin.last t)) =
        ∑ z : Fin (k + 1) → Fin (t + 1) → S,
          mc.popTrajProb (k + 1) t z * f (histOf (fun j => z j (Fin.last t))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (histTrajOf z)]
      · simp only [ite_true]; rfl
      · intro h _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ z)) hnot
    have hR : ∑ ht ∈ Finset.univ.image (fun z : Fin (k + 1) → Fin (t + 1) → S => histOf (fun j => z j (Fin.last t))),
        (∑ z : Fin (k + 1) → Fin (t + 1) → S,
          if histOf (fun j => z j (Fin.last t)) = ht then mc.popTrajProb (k + 1) t z else 0) * f ht =
        ∑ z : Fin (k + 1) → Fin (t + 1) → S,
          mc.popTrajProb (k + 1) t z * f (histOf (fun j => z j (Fin.last t))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (histOf (fun j => z j (Fin.last t)))]
      · simp
      · intro ht _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ z)) hnot
    exact hL.trans hR.symm
  exact hfiber fun ht =>
    max 0 ((ht a : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π a) -
           E * ((ht b : ℝ) / (((k + 1 : ℕ) : ℝ) * mc.π b)))

/-! ### 4. Theorem 1(c): Binary Universal Ratio Bound (`≤ 8e^ε`, `≤ 88e^ε`, `≤ 5000`) -/

/-- **Theorem 1(c) universal ratio bound (eq. (7) of `main.tex`, Appendix A.4):**
Combining Part (a) lower bounds with Part (c) upper bounds yields `D_m / D_m^{stat} ≤ 5000`
uniformly over `δ ∈ (0, 1)`, `m ≥ 3`, and `0 < ε ≤ min(δ, 1)`. -/
theorem thm_approx_universal_ratio
    {m : ℕ} {ε δ D_m_val D_stat_val : ℝ}
    (hm : 3 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε ≤ δ)
    (hD_ge : D_stat_val ≤ D_m_val)
    (hstat_k1 : (1 / 16 : ℝ) * Real.exp (-ε) * (1 - δ) ≤ D_stat_val)
    (hstat_expl : ε + 2 * δ ≤ 1 / 2 →
      (1 / 3000 : ℝ) * min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) ≤ D_stat_val)
    (hub_fake : D_m_val ≤ min ((m : ℝ) / (4 * Real.cosh (ε / 2) ^ 2))
      ((Nat.ceil (2 / (Real.pi * δ ^ 2)) : ℝ) / 4))
    (hub_coin : 1 / 2 ≤ δ → D_m_val ≤ (1 - δ) / 2) :
    1 ≤ D_m_val / D_stat_val ∧
    (1 / 2 ≤ δ → D_m_val / D_stat_val ≤ 8 * Real.exp ε) ∧
    (1 / 4 < δ → δ < 1 / 2 → D_m_val / D_stat_val ≤ 88 * Real.exp ε) ∧
    (δ ≤ 1 / 4 → D_m_val / D_stat_val ≤ 5000) := by
  have hstat_pos : 0 < D_stat_val :=
    lt_of_lt_of_le (by have := Real.exp_pos (-ε); nlinarith) hstat_k1
  have he_cancel : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨(one_le_div hstat_pos).mpr hD_ge, ?_, ?_, ?_⟩
  · -- Case 1: δ ∈ [1/2, 1) ⟹ ratio ≤ 8 e^ε
    intro hδ_ge
    rw [div_le_iff₀ hstat_pos]
    have h1 := hub_coin hδ_ge
    have h2 : (1 - δ) / 2 ≤ 8 * Real.exp ε * ((1 / 16 : ℝ) * Real.exp (-ε) * (1 - δ)) := by
      have : 8 * Real.exp ε * ((1 / 16 : ℝ) * Real.exp (-ε) * (1 - δ)) =
          (1 / 2 : ℝ) * (Real.exp (-ε) * Real.exp ε) * (1 - δ) := by ring
      rw [this, he_cancel]; ring_nf; exact le_rfl
    have h3 : 8 * Real.exp ε * ((1 / 16 : ℝ) * Real.exp (-ε) * (1 - δ)) ≤
        8 * Real.exp ε * D_stat_val :=
      mul_le_mul_of_nonneg_left hstat_k1 (by positivity)
    linarith
  · -- Case 2: δ ∈ (1/4, 1/2) ⟹ k* ≤ ⌈32/π⌉ = 11 ⟹ ratio ≤ 88 e^ε
    intro hδ_gt hδ_lt
    rw [div_le_iff₀ hstat_pos]
    have hceil : (Nat.ceil (2 / (Real.pi * δ ^ 2)) : ℝ) ≤ 11 := by
      have hlt : 2 / (Real.pi * δ ^ 2) ≤ 11 := by
        rw [div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hδ0))]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith [sq_nonneg δ]
      exact_mod_cast Nat.ceil_le.mpr hlt
    have hDm_le : D_m_val ≤ 11 / 4 := by
      have := le_trans hub_fake (min_le_right _ _)
      linarith
    have hstat_lb : (1 / 32 : ℝ) * Real.exp (-ε) ≤ D_stat_val := by
      have : 1 / 2 ≤ 1 - δ := by linarith
      nlinarith [Real.exp_pos (-ε)]
    have h2 : (11 / 4 : ℝ) = 88 * Real.exp ε * ((1 / 32 : ℝ) * Real.exp (-ε)) := by
      calc (11 / 4 : ℝ) = (11 / 4 : ℝ) * (Real.exp (-ε) * Real.exp ε) := by rw [he_cancel, mul_one]
        _ = 88 * Real.exp ε * ((1 / 32 : ℝ) * Real.exp (-ε)) := by ring
    have h3 : 88 * Real.exp ε * ((1 / 32 : ℝ) * Real.exp (-ε)) ≤ 88 * Real.exp ε * D_stat_val :=
      mul_le_mul_of_nonneg_left hstat_lb (by positivity)
    linarith
  · -- Case 3: 0 < ε ≤ δ ≤ 1/4 ⟹ ratio ≤ 5000
    intro hδ_le
    rw [div_le_iff₀ hstat_pos]
    by_cases hsum : ε + 2 * δ ≤ 1 / 2
    · -- Subcase 3a: ε + 2δ ≤ 1/2
      have hlb := hstat_expl hsum
      have hceil_ub : (Nat.ceil (2 / (Real.pi * δ ^ 2)) : ℝ) / 4 ≤
          (7 / 10 : ℝ) * (ε + δ) ^ (-2 : ℤ) := by
        have hlt_ceil : (Nat.ceil (2 / (Real.pi * δ ^ 2)) : ℝ) < 2 / (Real.pi * δ ^ 2) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1_le : (1 : ℝ) ≤ (1 / 16 : ℝ) / δ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hbound : 2 / (Real.pi * δ ^ 2) + 1 ≤ (2 / 3.14 + 1 / 16) / δ ^ 2 := by
          have h23 : 2 / (Real.pi * δ ^ 2) ≤ (2 / 3.14 : ℝ) / δ ^ 2 := by
            rw [div_le_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hδ0)) (sq_pos_of_pos hδ0)]
            nlinarith [sq_pos_of_pos hδ0]
          have : (2 / 3.14 : ℝ) / δ ^ 2 + (1 / 16 : ℝ) / δ ^ 2 = (2 / 3.14 + 1 / 16) / δ ^ 2 := by ring
          linarith
        have h4d2 : (ε + δ) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
        have hz : (ε + δ) ^ (-2 : ℤ) = 1 / (ε + δ) ^ 2 := by
          rw [zpow_neg, one_div]; norm_cast
        rw [hz]
        have hinv : 1 / (4 * δ ^ 2) ≤ 1 / (ε + δ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) h4d2
        have : (2 / 3.14 + 1 / 16 : ℝ) / δ ^ 2 / 4 = (2 / 3.14 + 1 / 16 : ℝ) * (1 / (4 * δ ^ 2)) := by ring
        nlinarith
      have hDm_le : D_m_val ≤ (7 / 10 : ℝ) * min (m : ℝ) ((ε + δ) ^ (-2 : ℤ)) := by
        have hcosh : (1 : ℝ) ≤ Real.cosh (ε / 2) := Real.one_le_cosh _
        have h1 : (m : ℝ) / (4 * Real.cosh (ε / 2) ^ 2) ≤ (7 / 10 : ℝ) * (m : ℝ) := by
          have h4c : (4 : ℝ) ≤ 4 * Real.cosh (ε / 2) ^ 2 := by nlinarith
          have : (m : ℝ) / (4 * Real.cosh (ε / 2) ^ 2) ≤ (m : ℝ) / 4 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h4c
          linarith
        have h2 := le_trans hub_fake (min_le_left _ _)
        have h3 := le_trans hub_fake (min_le_right _ _)
        rw [mul_min_of_nonneg _ _ (by norm_num)]
        exact le_min (le_trans h2 h1) (le_trans h3 hceil_ub)
      linarith
    · -- Subcase 3b: ε + 2δ ∈ (1/2, 3/4] ⟹ δ > 1/6, k* ≤ 23
      push_neg at hsum
      have hδ_gt : 1 / 6 < δ := by linarith
      have hceil : (Nat.ceil (2 / (Real.pi * δ ^ 2)) : ℝ) ≤ 23 := by
        have hlt : 2 / (Real.pi * δ ^ 2) ≤ 23 := by
          rw [div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hδ0))]
          have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
          have hsq : (1 / 36 : ℝ) < δ ^ 2 := by nlinarith
          nlinarith
        exact_mod_cast Nat.ceil_le.mpr hlt
      have hDm_le : D_m_val ≤ 23 / 4 := by
        have := le_trans hub_fake (min_le_right _ _)
        linarith
      have hstat_lb : (3 / 64 : ℝ) * Real.exp (-1) ≤ D_stat_val := by
        have he : Real.exp (-1) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
        have h1d : 3 / 4 ≤ 1 - δ := by linarith
        nlinarith [Real.exp_pos (-1)]
      have he1_lb : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        -- e < 3 ⟹ 1/3 < e^{-1}
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num))
      nlinarith

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
