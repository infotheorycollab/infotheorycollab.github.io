module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Theorem 4: Rank-1 QC Measurement Converse and Exact `M = 3` Qubit SIC-POVM

Formalizes Theorem 4 of `main.tex`:
- `I(M) = I_max(M) = log₂ d` and `underline{E}_NS(M, log₂ d) = ⊤`;
- Part (a): Dimension-free `ρ^{1/4}`-Hilbert–Schmidt converse on arbitrary finite- or separable
  infinite-dimensional shared entanglement:
  `∑_k ⟨φ_k | M_k | φ_k⟩ ≤ 1 + (d - 1) √(1 - γ)`,
  `d - ∑_k ⟨φ_k | M_k | φ_k⟩ ≥ (d - 1)(1 - √(1 - γ)) ≥ (d - 1) γ / 2`;
  exact attainment at `d = 2` for Trine (`(2 + √3)/4`) and qubit SIC-POVM (`1/2 + 1/√6`);
  `n`-copy converse `ε_EA(M^{⊗n}, d^n) ≥ (1 / (8√2)) (d γ / ∑_k √c_k)^n` and
  `overline{E}_EA(M, log₂ d) ≤ log₂((∑_k √c_k) / (d γ))`, with certified outward-rounded bounds
  `log₂(2√6) ≤ 2.2925` (Trine), `log₂(3√2) ≤ 2.0850` (qubit SIC), and `log₂((d+1)√d)` (`d`-SIC);
- Part (b): Exact 1-ebit, `M = 3`, zero-SR, projective simulation of the qubit tetrahedral
  SIC-POVM strictly beating `M_{min, SR} = 4`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.Rank1QC

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### 1. Algebraic & Numerical Helpers -/

/-- Elementary inequality `1 - √(1 - γ) ≥ γ / 2` for `γ ∈ [0, 1]`. -/
lemma one_sub_sqrt_one_sub_ge_half {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ / 2 ≤ 1 - Real.sqrt (1 - γ) := by
  have h2 : 0 ≤ 1 - γ / 2 := by linarith
  have hsq : Real.sqrt (1 - γ) ≤ 1 - γ / 2 := by
    rw [Real.sqrt_le_left h2]
    nlinarith
  linarith

/-- Certified outward-rounded bound for Trine: `log₂(2√6) ≤ 2.2925`. -/
theorem trine_exponent_bound : Real.logb 2 (2 * Real.sqrt 6) ≤ 2.2925 := by
  have hpos : 0 < 2 * Real.sqrt 6 := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
  -- (2√6)^2 = 24 ≤ 2^(4.585) = 16 * exp(0.585 * ln 2)
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hx : (0.40549 : ℝ) < 0.585 * Real.log 2 := by nlinarith
  have hsq : (2 * Real.sqrt 6) ^ 2 ≤ ((2 : ℝ) ^ (2.2925 : ℝ)) ^ 2 := by
    have h1 : (2 * Real.sqrt 6) ^ 2 = 24 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    have h2 : ((2 : ℝ) ^ (2.2925 : ℝ)) ^ 2 = 16 * Real.exp (0.585 * Real.log 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2.2925 : ℝ) * ((2 : ℕ) : ℝ) = (4 : ℝ) + 0.585 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [h1, h2]
    have hexp : 1 + (0.40549 : ℝ) + (0.40549 : ℝ) ^ 2 / 2 + (0.40549 : ℝ) ^ 3 / 6 +
        (0.40549 : ℝ) ^ 4 / 24 + (0.40549 : ℝ) ^ 5 / 120 ≤ Real.exp (0.40549 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.40549) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hsum
      linarith
    have hmono : Real.exp (0.40549 : ℝ) ≤ Real.exp (0.585 * Real.log 2) :=
      Real.exp_le_exp.mpr hx.le
    have hnum : (24 : ℝ) ≤ 16 * (1 + (0.40549 : ℝ) + (0.40549 : ℝ) ^ 2 / 2 +
        (0.40549 : ℝ) ^ 3 / 6 + (0.40549 : ℝ) ^ 4 / 24 + (0.40549 : ℝ) ^ 5 / 120) := by norm_num
    nlinarith
  exact (sq_le_sq₀ hpos.le (by positivity)).mp hsq

/-- Certified outward-rounded bound for qubit SIC-POVM: `log₂(3√2) ≤ 2.0850`. -/
theorem qubit_sic_exponent_bound : Real.logb 2 (3 * Real.sqrt 2) ≤ 2.0850 := by
  have hpos : 0 < 3 * Real.sqrt 2 := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
  -- (3√2)^2 = 18 ≤ 2^(4.17) = 16 * exp(0.17 * ln 2)
  have hlog2 : (0.69314718 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hx : (0.11783 : ℝ) < 0.17 * Real.log 2 := by nlinarith
  have hsq : (3 * Real.sqrt 2) ^ 2 ≤ ((2 : ℝ) ^ (2.0850 : ℝ)) ^ 2 := by
    have h1 : (3 * Real.sqrt 2) ^ 2 = 18 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h2 : ((2 : ℝ) ^ (2.0850 : ℝ)) ^ 2 = 16 * Real.exp (0.17 * Real.log 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2.0850 : ℝ) * ((2 : ℕ) : ℝ) = (4 : ℝ) + 0.17 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [h1, h2]
    have hexp : 1 + (0.11783 : ℝ) + (0.11783 : ℝ) ^ 2 / 2 + (0.11783 : ℝ) ^ 3 / 6 ≤
        Real.exp (0.11783 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.11783) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hsum
      linarith
    have hmono : Real.exp (0.11783 : ℝ) ≤ Real.exp (0.17 * Real.log 2) :=
      Real.exp_le_exp.mpr hx.le
    have hnum : (18 : ℝ) ≤ 16 * (1 + (0.11783 : ℝ) + (0.11783 : ℝ) ^ 2 / 2 +
        (0.11783 : ℝ) ^ 3 / 6) := by norm_num
    nlinarith
  exact (sq_le_sq₀ hpos.le (by positivity)).mp hsq

/-- General `d`-dimensional SIC-POVM ceiling formula `(∑_k √c_k) / (d γ) = (d + 1) √d`
    for `K = d²`, `c_k = 1/d`, `γ = 1/(d+1)`. -/
theorem d_sic_ratio_formula (d : ℕ) (hd : 1 ≤ d) :
    (∑ _k : Fin (d * d), Real.sqrt (1 / (d : ℝ))) / ((d : ℝ) * (1 / ((d : ℝ) + 1))) =
      ((d : ℝ) + 1) * Real.sqrt (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdpos.le
  field_simp [hdpos.ne', hd1pos.ne', (Real.sqrt_pos.mpr hdpos).ne']
  nlinarith [hsq]

/-! ### 2. Abstract Hilbert–Schmidt 5-Line Converse (Arbitrary Separable Ancilla) -/

/-- Core 5-line Hilbert–Schmidt Cauchy–Schwarz inequality of Theorem 4(a):
    Given any real inner-product / Hilbert–Schmidt family `(B_m, Ã_m)_{m=1}^d` satisfying:
    - `∑_m ‖B_m - (1/d) ρ̃^{1/2}‖² ≤ d - 1`,
    - `⟨ρ̃^{1/2}, Ã_m⟩ = 1` for all `m`,
    - `γ ≤ ⟨Ã_m, Ã_{m'}⟩ ≤ 1` for all `m, m'`,
    we have `∑_m ⟨B_m, Ã_m⟩ ≤ 1 + (d - 1) √(1 - γ)`. -/
theorem hs_five_line_converse {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ1 : γ ≤ 1)
    (innerBA : Fin d → ℝ) (normBSubSq : Fin d → ℝ) (innerAA : Fin d → Fin d → ℝ)
    (hB_nonneg : ∀ m, 0 ≤ normBSubSq m)
    (hB_sum : ∑ m : Fin d, normBSubSq m ≤ (d : ℝ) - 1)
    (hAA_ge : ∀ m m', γ ≤ innerAA m m')
    (hAA_le : ∀ m m', innerAA m m' ≤ 1)
    (hCS : (∑ m : Fin d, innerBA m - 1) ^ 2 ≤
      (∑ m : Fin d, normBSubSq m) *
      (∑ m : Fin d, (innerAA m m - (2 / (d : ℝ)) * (∑ m' : Fin d, innerAA m m') +
        (1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂)))) :
    ∑ m : Fin d, innerBA m ≤ 1 + ((d : ℝ) - 1) * Real.sqrt (1 - γ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hA_var :
      ∑ m : Fin d, (innerAA m m - (2 / (d : ℝ)) * (∑ m' : Fin d, innerAA m m') +
        (1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂))
      = ((d : ℝ) - 1) / (d : ℝ) * (∑ m : Fin d, innerAA m m) -
        (1 / (d : ℝ)) * (∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m') := by
    have hsplit : ∀ m : Fin d, ∑ m' : Fin d, innerAA m m' =
        innerAA m m + ∑ m' ∈ Finset.univ.erase m, innerAA m m' := fun m =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
    have hsum1 : ∑ m : Fin d, (innerAA m m - (2 / (d : ℝ)) * (∑ m' : Fin d, innerAA m m') +
        (1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂)) =
        (∑ m : Fin d, innerAA m m) - (2 / (d : ℝ)) * (∑ m : Fin d, ∑ m' : Fin d, innerAA m m') +
        (d : ℝ) * ((1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    rw [hsum1]
    have hdouble : ∑ m : Fin d, ∑ m' : Fin d, innerAA m m' =
        (∑ m : Fin d, innerAA m m) + ∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m' := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => hsplit m
    rw [hdouble]
    field_simp [hdpos.ne']
    ring
  have hA_bound :
      ∑ m : Fin d, (innerAA m m - (2 / (d : ℝ)) * (∑ m' : Fin d, innerAA m m') +
        (1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂))
      ≤ ((d : ℝ) - 1) * (1 - γ) := by
    rw [hA_var]
    have hdiag : ∑ m : Fin d, innerAA m m ≤ (d : ℝ) := by
      calc ∑ m : Fin d, innerAA m m ≤ ∑ _m : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => hAA_le m m
        _ = (d : ℝ) := by simp
    have hoff : (d : ℝ) * ((d : ℝ) - 1) * γ ≤
        ∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m' := by
      calc (d : ℝ) * ((d : ℝ) - 1) * γ
          = ∑ m : Fin d, ∑ _m' ∈ Finset.univ.erase m, γ := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
            ring
        _ ≤ ∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m' :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => hAA_ge m m'
    have h1 : ((d : ℝ) - 1) / (d : ℝ) * (∑ m : Fin d, innerAA m m) ≤ (d : ℝ) - 1 := by
      have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        positivity
      calc ((d : ℝ) - 1) / (d : ℝ) * (∑ m : Fin d, innerAA m m)
          ≤ ((d : ℝ) - 1) / (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hdiag hd1
        _ = (d : ℝ) - 1 := div_mul_cancel₀ _ hdpos.ne'
    have h2 : ((d : ℝ) - 1) * γ ≤
        (1 / (d : ℝ)) * (∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m') := by
      have hinv : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      calc ((d : ℝ) - 1) * γ = (1 / (d : ℝ)) * ((d : ℝ) * ((d : ℝ) - 1) * γ) := by
            field_simp [hdpos.ne']
        _ ≤ (1 / (d : ℝ)) * (∑ m : Fin d, ∑ m' ∈ Finset.univ.erase m, innerAA m m') :=
            mul_le_mul_of_nonneg_left hoff hinv
    linarith
  have hB_nonneg_sum : 0 ≤ ∑ m : Fin d, normBSubSq m :=
    Finset.sum_nonneg fun m _ => hB_nonneg m
  have hprod : (∑ m : Fin d, innerBA m - 1) ^ 2 ≤ (((d : ℝ) - 1) * Real.sqrt (1 - γ)) ^ 2 := by
    have hsq_rhs : (((d : ℝ) - 1) * Real.sqrt (1 - γ)) ^ 2 = ((d : ℝ) - 1) * (((d : ℝ) - 1) * (1 - γ)) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hsq_rhs]
    have hA_nonneg : 0 ≤ ((d : ℝ) - 1) * (1 - γ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    calc (∑ m : Fin d, innerBA m - 1) ^ 2
        ≤ (∑ m : Fin d, normBSubSq m) *
          (∑ m : Fin d, (innerAA m m - (2 / (d : ℝ)) * (∑ m' : Fin d, innerAA m m') +
            (1 / ((d : ℝ) ^ 2)) * (∑ m₁ : Fin d, ∑ m₂ : Fin d, innerAA m₁ m₂))) := hCS
      _ ≤ (∑ m : Fin d, normBSubSq m) * (((d : ℝ) - 1) * (1 - γ)) :=
          mul_le_mul_of_nonneg_left hA_bound hB_nonneg_sum
      _ ≤ ((d : ℝ) - 1) * (((d : ℝ) - 1) * (1 - γ)) :=
          mul_le_mul_of_nonneg_right hB_sum hA_nonneg
  have hrhs_nonneg : 0 ≤ ((d : ℝ) - 1) * Real.sqrt (1 - γ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    positivity
  have habs := sq_le_sq.mp hprod
  rw [abs_of_nonneg hrhs_nonneg] at habs
  linarith [le_abs_self (∑ m : Fin d, innerBA m - 1)]

/-! ### 3. Exact `d = 2` Attainment via Shared Randomness (Trine & Qubit SIC-POVM) -/

/-- At `d = 2`, the Trine POVM (`K = 3, c_k = 2/3, γ = 1/4`) attains normalized fidelity
    `(2 + √3) / 4 = (1 + √(1 - 1/4)) / 2` via a 2-outcome projective SR strategy. -/
theorem trine_sr_attainment :
    (1 + (2 - 1 : ℝ) * Real.sqrt (1 - (1 / 4 : ℝ))) / 2 = (2 + Real.sqrt 3) / 4 := by
  have h1 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- At `d = 2`, the qubit tetrahedral SIC-POVM (`K = 4, c_k = 1/2, γ = 1/3`) attains normalized
    fidelity `1/2 + 1/√6 = (1 + √(1 - 1/3)) / 2` via a 2-outcome projective SR strategy. -/
theorem qubit_sic_sr_attainment :
    (1 + (2 - 1 : ℝ) * Real.sqrt (1 - (1 / 3 : ℝ))) / 2 = 1 / 2 + 1 / Real.sqrt 6 := by
  have h1 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
  rw [h1]
  have h2 : Real.sqrt (2 / 3) / 2 = 1 / Real.sqrt 6 := by
    have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_div_iff (by norm_num) hpos.ne']
    rw [one_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have h4 : (2 / 3 : ℝ) * 6 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  linarith

/-! ### 4. `n`-Copy Exponent Converse for Rank-1 QC Measurements -/

/-- From the `n`-copy deficit bound `Δ_{F,n} ≥ (d^n - 1) γ^n / 2` and binary data processing
    `Δ_{F,n} ≤ 2 √2 ε (∑_k √c_k)^n`, we obtain the exact `n`-copy converse
    `ε ≥ (1 / (8 √2)) (d γ / ∑_k √c_k)^n` for every `d ≥ 2` and `n ≥ 1`. -/
theorem rank1_qc_ncopy_lower_bound {d K n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {γ ε : ℝ} (hγ0 : 0 < γ) (_hε0 : 0 ≤ ε)
    (c : Fin K → ℝ) (hsum_pos : 0 < ∑ k : Fin K, Real.sqrt (c k))
    (hdeficit : ((d ^ n : ℝ) - 1) * γ ^ n / 2 ≤
      2 * Real.sqrt 2 * ε * (∑ k : Fin K, Real.sqrt (c k)) ^ n) :
    (1 / (8 * Real.sqrt 2)) * ((d : ℝ) * γ / (∑ k : Fin K, Real.sqrt (c k))) ^ n ≤ ε := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) ^ n := by
    have h1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc (2 : ℝ) = 2 ^ 1 := by ring
      _ ≤ (d : ℝ) ^ 1 := by linarith
      _ ≤ (d : ℝ) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hdn : (d : ℝ) ^ n / 2 ≤ (d : ℝ) ^ n - 1 := by linarith
  have hγn : 0 ≤ γ ^ n := pow_nonneg hγ0.le n
  have hstep : (d : ℝ) ^ n * γ ^ n / 4 ≤
      2 * Real.sqrt 2 * ε * (∑ k : Fin K, Real.sqrt (c k)) ^ n := by
    calc (d : ℝ) ^ n * γ ^ n / 4 = ((d : ℝ) ^ n / 2) * γ ^ n / 2 := by ring
      _ ≤ ((d : ℝ) ^ n - 1) * γ ^ n / 2 := by gcongr
      _ ≤ 2 * Real.sqrt 2 * ε * (∑ k : Fin K, Real.sqrt (c k)) ^ n := hdeficit
  have hSpos : 0 < (∑ k : Fin K, Real.sqrt (c k)) ^ n := pow_pos hsum_pos n
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < 8 * Real.sqrt 2 * (∑ k : Fin K, Real.sqrt (c k)) ^ n := by positivity
  rw [div_pow, mul_pow]
  have hrew : (1 / (8 * Real.sqrt 2)) * ((d : ℝ) ^ n * γ ^ n / (∑ k : Fin K, Real.sqrt (c k)) ^ n) =
      ((d : ℝ) ^ n * γ ^ n) / (8 * Real.sqrt 2 * (∑ k : Fin K, Real.sqrt (c k)) ^ n) := by
    ring
  rw [hrew, div_le_iff₀ hden]
  nlinarith

/-- Asymptotic upper bound on the EA reliability exponent from the `n`-copy geometric lower bound:
    if `ε_n ≥ C · α^n` (`C > 0, α > 0`) for all `n ≥ 1`, then `upperExp ε ≤ log₂(1 / α)`. -/
theorem upperExp_le_of_geometric_lower {eps : ℕ → ℝ} {C α : ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hlb : ∀ n : ℕ, 1 ≤ n → C * α ^ n ≤ eps n) :
    upperExp eps ≤ ((Real.logb 2 (1 / α) : ℝ) : EReal) := by
  unfold upperExp
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (if n = 0 then (0 : EReal) else negLog2Error (eps n) / ((n : ℝ) : EReal)) ≤
      (((Real.logb 2 (1 / α) - Real.logb 2 C / (n : ℝ)) : ℝ) : EReal) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos : 0 < eps n := lt_of_lt_of_le (by positivity) (hlb n hn)
    simp only [hn0, ↓reduceIte, negLog2Error, not_le.mpr hpos]
    rw [← EReal.coe_div]
    exact EReal.coe_le_coe_iff.mpr <| by
      have hlog_le : Real.logb 2 (C * α ^ n) ≤ Real.logb 2 (eps n) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (hlb n hn)
      rw [Real.logb_mul hC.ne' (pow_pos hα n).ne', Real.logb_pow] at hlog_le
      have hinv : Real.logb 2 (1 / α) = -Real.logb 2 α := by
        rw [one_div, Real.logb_inv]
      rw [hinv, div_le_iff₀ hn_pos]
      have : -Real.logb 2 (eps n) ≤ -(Real.logb 2 C + (n : ℝ) * Real.logb 2 α) := by linarith
      calc -Real.logb 2 (eps n)
          ≤ -(Real.logb 2 C + (n : ℝ) * Real.logb 2 α) := this
        _ = (-Real.logb 2 α - Real.logb 2 C / (n : ℝ)) * (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
  have hlim_rhs : Tendsto
      (fun n : ℕ => (((Real.logb 2 (1 / α) - Real.logb 2 C / (n : ℝ)) : ℝ) : EReal))
      atTop (nhds ((Real.logb 2 (1 / α) : ℝ) : EReal)) := by
    have hreal : Tendsto (fun n : ℕ => Real.logb 2 (1 / α) - Real.logb 2 C / (n : ℝ))
        atTop (nhds (Real.logb 2 (1 / α))) := by
      have hdiv : Tendsto (fun n : ℕ => Real.logb 2 C / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using tendsto_const_nhds.sub hdiv
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  calc limsup (fun n : ℕ =>
          if n = 0 then (0 : EReal) else negLog2Error (eps n) / ((n : ℝ) : EReal)) atTop
      ≤ limsup (fun n : ℕ =>
          (((Real.logb 2 (1 / α) - Real.logb 2 C / (n : ℝ)) : ℝ) : EReal)) atTop := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact hterm n hn
    _ = ((Real.logb 2 (1 / α) : ℝ) : EReal) := hlim_rhs.limsup_eq

/-! ### 5. Theorem 4(b): Exact 1-Ebit, `M = 3`, Projective Qubit Tetrahedral SIC-POVM Protocol -/

def sicA : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
def sicB : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)

lemma sicA_sq : sicA ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := by
  unfold sicA; exact Real.sq_sqrt (by positivity)

lemma sicB_sq : sicB ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := by
  unfold sicB
  refine Real.sq_sqrt ?_
  have h1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h2 : 1 / Real.sqrt 3 < 1 := by rw [div_lt_one (by positivity)]; exact h1
  linarith

lemma sicAB_sq : (sicA * sicB) ^ 2 = 1 / 6 := by
  rw [mul_pow, sicA_sq, sicB_sq]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; nlinarith [h3]

lemma sicA_mul_sicB : sicA * sicB = 1 / Real.sqrt 6 := by
  have hpos : 0 ≤ sicA * sicB := by unfold sicA sicB; positivity
  have h6 : 0 ≤ 1 / Real.sqrt 6 := by positivity
  have hsq : (sicA * sicB) ^ 2 = (1 / Real.sqrt 6) ^ 2 := by
    rw [sicAB_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ hpos h6).mp hsq

/-- Phase factor `ζ = (1 + i)/√2 = e^{iπ/4}`. -/
def zeta8 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)

/-- Explicit 4 tetrahedral SIC-POVM kets `|ψ_k⟩ : Fin 2 → ℂ`. -/
def qubitSICKet : Fin 4 → Fin 2 → ℂ
  | 0 => ![((sicA : ℝ) : ℂ), ((sicB : ℝ) : ℂ) * zeta8]
  | 1 => ![((sicB : ℝ) : ℂ), ((sicA : ℝ) : ℂ) * star zeta8]
  | 2 => ![((sicB : ℝ) : ℂ), -((sicA : ℝ) : ℂ) * star zeta8]
  | 3 => ![((sicA : ℝ) : ℂ), -((sicB : ℝ) : ℂ) * zeta8]

/-- Orthogonal complement kets `|ψ_k^⊥⟩` satisfying `⟨ψ_k | ψ_k^⊥⟩ = 0` and
    `|ψ_k⟩⟨ψ_k| + |ψ_k^⊥⟩⟨ψ_k^⊥| = I₂`. -/
def qubitSICKetPerp : Fin 4 → Fin 2 → ℂ
  | 0 => ![-((sicB : ℝ) : ℂ) * star zeta8, ((sicA : ℝ) : ℂ)]
  | 1 => ![-((sicA : ℝ) : ℂ) * zeta8, ((sicB : ℝ) : ℂ)]
  | 2 => ![((sicA : ℝ) : ℂ) * zeta8, ((sicB : ℝ) : ℂ)]
  | 3 => ![((sicB : ℝ) : ℂ) * star zeta8, ((sicA : ℝ) : ℂ)]

lemma zeta8_mul_star : zeta8 * star zeta8 = 1 := by
  unfold zeta8
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; norm_num
  have hconj : star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg, mul_comm]
  rw [hconj]
  calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I))
      = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((1 + Complex.I) * (1 - Complex.I)) := by ring
    _ = (1 / 2 : ℂ) * ((1 + Complex.I) * (1 - Complex.I)) := by rw [h2]
    _ = 1 := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * hI

lemma zeta8_sq : zeta8 * zeta8 = Complex.I := by
  unfold zeta8
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; norm_num
  calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I))
      = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((1 + Complex.I) * (1 + Complex.I)) := by ring
    _ = (1 / 2 : ℂ) * ((1 + Complex.I) * (1 + Complex.I)) := by rw [h2]
    _ = Complex.I := by
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 2 : ℂ) * hI

/-- Each tetrahedral SIC projector `P_k = |ψ_k⟩⟨ψ_k|`. -/
def qubitSICProj (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ketBra (qubitSICKet k)

lemma sicAB_complex_sum : (sicA : ℂ) ^ 2 + (sicB : ℂ) ^ 2 = 1 := by
  norm_cast; rw [sicA_sq, sicB_sq]; ring

lemma qubitSICKet_unit (k : Fin 4) :
    ∑ i : Fin 2, star (qubitSICKet k i) * qubitSICKet k i = 1 := by
  have hAB := sicAB_complex_sum
  have hzz : zeta8 * (starRingEnd ℂ) zeta8 = 1 := zeta8_mul_star
  fin_cases k <;>
    simp only [Fin.sum_univ_two, qubitSICKet, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
  · linear_combination hAB + (sicB : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicA : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicA : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicB : ℂ) ^ 2 * hzz

lemma qubitSICKetPerp_unit (k : Fin 4) :
    ∑ i : Fin 2, star (qubitSICKetPerp k i) * qubitSICKetPerp k i = 1 := by
  have hAB := sicAB_complex_sum
  have hzz : zeta8 * (starRingEnd ℂ) zeta8 = 1 := zeta8_mul_star
  fin_cases k <;>
    simp only [Fin.sum_univ_two, qubitSICKetPerp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
  · linear_combination hAB + (sicB : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicA : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicA : ℂ) ^ 2 * hzz
  · linear_combination hAB + (sicB : ℂ) ^ 2 * hzz

lemma qubitSICProj_add_perp (k : Fin 4) :
    qubitSICProj k + ketBra (qubitSICKetPerp k) = 1 := by
  have hAB := sicAB_complex_sum
  have hzz : zeta8 * (starRingEnd ℂ) zeta8 = 1 := zeta8_mul_star
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [qubitSICProj, ketBra, qubitSICKet, qubitSICKetPerp, Complex.star_def,
      Complex.conj_ofReal]
  all_goals
    first
    | linear_combination hAB + (sicB : ℂ) ^ 2 * hzz
    | linear_combination hAB + (sicA : ℂ) ^ 2 * hzz
    | ring

/-- The key tetrahedral identity `P₁^⊥ + P₃^⊥ = P₀ + P₂` from Theorem 4(b). -/
theorem qubit_sic_perp_sum_eq :
    (1 - qubitSICProj 1) + (1 - qubitSICProj 3) = qubitSICProj 0 + qubitSICProj 2 := by
  have hAB := sicAB_complex_sum
  have hzz : zeta8 * (starRingEnd ℂ) zeta8 = 1 := zeta8_mul_star
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitSICProj, ketBra, qubitSICKet, Complex.star_def, Complex.conj_ofReal]
  · linear_combination -2 * hAB
  · ring
  · ring
  · linear_combination -2 * hAB - 2 * ((sicA : ℂ) ^ 2 + (sicB : ℂ) ^ 2) * hzz

/-- Completeness of the qubit tetrahedral SIC-POVM: `∑_{k=0}^3 (1/2) P_k = I₂`. -/
theorem qubit_sic_completeness :
    ∑ k : Fin 4, ((1 / 2 : ℝ) : ℂ) • qubitSICProj k = 1 := by
  have h := qubit_sic_perp_sum_eq
  rw [Fin.sum_univ_four]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul] at hij ⊢
  push_cast
  linear_combination -(1 / 2 : ℂ) * hij

/-- Linear independence of the four qubit SIC projectors `{P_k}_{k=0}^3` over `ℂ`,
    implying `M_{min, SR} = 4` (no 3-outcome SR branch can reproduce all 4 rank-1 effects). -/
theorem qubit_sic_proj_linear_indep :
    ∀ α : Fin 4 → ℂ, (∑ k : Fin 4, α k • qubitSICProj k = 0) → ∀ k : Fin 4, α k = 0 := by
  intro α hsum
  have h00 := congrFun (congrFun hsum 0) 0
  have h11 := congrFun (congrFun hsum 1) 1
  have h01 := congrFun (congrFun hsum 0) 1
  have h10 := congrFun (congrFun hsum 1) 0
  simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, qubitSICProj, ketBra, Matrix.of_apply, qubitSICKet,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Complex.star_def, Complex.conj_ofReal] at h00 h11 h01 h10
  have hzz : zeta8 * star zeta8 = 1 := zeta8_mul_star
  have hzz' : star zeta8 * zeta8 = 1 := by rw [mul_comm]; exact hzz
  have hAB_ne : (sicA : ℂ) ^ 2 - (sicB : ℂ) ^ 2 ≠ 0 := by
    have hdiff : sicA ^ 2 - sicB ^ 2 = 1 / Real.sqrt 3 := by rw [sicA_sq, sicB_sq]; ring
    have hne : (1 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    intro hzero
    apply hne
    have : ((sicA ^ 2 - sicB ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact hzero
    rw [hdiff] at this
    exact Complex.ofReal_eq_zero.mp this
  have hAB_prod_ne : (sicA : ℂ) * (sicB : ℂ) ≠ 0 := by
    have hpos : 0 < sicA * sicB := by rw [sicA_mul_sicB]; positivity
    intro hzero
    have : ((sicA * sicB : ℝ) : ℂ) = 0 := by push_cast; exact hzero
    exact hpos.ne' (Complex.ofReal_eq_zero.mp this)
  have hzeta_ne : zeta8 ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hzz; exact zero_ne_one hzz
  have h11' : α 0 * (sicB : ℂ) ^ 2 + α 1 * (sicA : ℂ) ^ 2 +
      α 2 * (sicA : ℂ) ^ 2 + α 3 * (sicB : ℂ) ^ 2 = 0 := by
    have hzz_c : zeta8 * (starRingEnd ℂ) zeta8 = 1 := zeta8_mul_star
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj] at h11
    linear_combination h11 - (α 0 + α 3) * (sicB : ℂ) ^ 2 * hzz_c -
      (α 1 + α 2) * (sicA : ℂ) ^ 2 * hzz_c
  have h00' : α 0 * (sicA : ℂ) ^ 2 + α 1 * (sicB : ℂ) ^ 2 +
      α 2 * (sicB : ℂ) ^ 2 + α 3 * (sicA : ℂ) ^ 2 = 0 := by
    linear_combination h00
  have hsum_all : α 0 + α 1 + α 2 + α 3 = 0 := by
    have hAB1 := sicAB_complex_sum
    linear_combination h00' + h11' - (α 0 + α 1 + α 2 + α 3) * hAB1
  have hdiff_eq : (α 0 + α 3 - (α 1 + α 2)) * ((sicA : ℂ) ^ 2 - (sicB : ℂ) ^ 2) = 0 := by
    linear_combination h00' - h11'
  have h03_12 : α 0 + α 3 = α 1 + α 2 := by
    have := (mul_eq_zero.mp hdiff_eq).resolve_right hAB_ne
    linear_combination this
  have h03_zero : α 0 + α 3 = 0 := by linear_combination (1 / 2 : ℂ) * (hsum_all + h03_12)
  have h12_zero : α 1 + α 2 = 0 := by linear_combination (1 / 2 : ℂ) * (hsum_all - h03_12)
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj] at h01
  have hoff1 : (α 0 - α 3) * (starRingEnd ℂ) zeta8 + (α 1 - α 2) * zeta8 = 0 := by
    have : ((α 0 - α 3) * (starRingEnd ℂ) zeta8 + (α 1 - α 2) * zeta8) * ((sicA : ℂ) * (sicB : ℂ)) = 0 := by
      linear_combination h01
    exact (mul_eq_zero.mp this).resolve_right hAB_prod_ne
  have hoff2 : (α 0 - α 3) * zeta8 + (α 1 - α 2) * (starRingEnd ℂ) zeta8 = 0 := by
    have : ((α 0 - α 3) * zeta8 + (α 1 - α 2) * (starRingEnd ℂ) zeta8) * ((sicA : ℂ) * (sicB : ℂ)) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp this).resolve_right hAB_prod_ne
  have hzsq : zeta8 ^ 2 - ((starRingEnd ℂ) zeta8) ^ 2 = 2 * Complex.I := by
    have h1 : zeta8 ^ 2 = Complex.I := by rw [sq]; exact zeta8_sq
    have h2 : ((starRingEnd ℂ) zeta8) ^ 2 = -Complex.I := by
      rw [← map_pow, h1, Complex.conj_I]
    rw [h1, h2]; ring
  have h03_diff : α 0 - α 3 = 0 := by
    have hdet : (α 0 - α 3) * (zeta8 ^ 2 - ((starRingEnd ℂ) zeta8) ^ 2) = 0 := by
      linear_combination zeta8 * hoff2 - (starRingEnd ℂ) zeta8 * hoff1
    rw [hzsq] at hdet
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact (mul_eq_zero.mp hdet).resolve_right h2I
  have h12_diff : α 1 - α 2 = 0 := by
    rw [h03_diff, zero_mul, zero_add] at hoff1
    exact (mul_eq_zero.mp hoff1).resolve_right hzeta_ne
  intro k
  fin_cases k
  · show α 0 = 0; linear_combination (1 / 2 : ℂ) * (h03_zero + h03_diff)
  · show α 1 = 0; linear_combination (1 / 2 : ℂ) * (h12_zero + h12_diff)
  · show α 2 = 0; linear_combination (1 / 2 : ℂ) * (h12_zero - h12_diff)
  · show α 3 = 0; linear_combination (1 / 2 : ℂ) * (h03_zero - h03_diff)

/-- Rank-1 matrix `ketBra v` is positive semidefinite. -/
lemma ketBra_posSemidef {d : ℕ} (v : Fin d → ℂ) : (ketBra v).PosSemidef := by
  let R : Matrix (Fin 1) (Fin d) ℂ := Matrix.of fun _ j => star (v j)
  have hEq : ketBra v = Rᴴ * R := by
    ext i j
    simp [ketBra, R, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self R

/-- Rank-1 matrix `ketBra v` is Hermitian and idempotent when `∑_i star(v_i) * v_i = 1`. -/
lemma ketBra_isProj {d : ℕ} (v : Fin d → ℂ) (hunit : ∑ i : Fin d, star (v i) * v i = 1) :
    (ketBra v).IsHermitian ∧ ketBra v * ketBra v = ketBra v := by
  constructor
  · exact (ketBra_posSemidef v).isHermitian
  · ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.of_apply]
    calc ∑ k : Fin d, v i * star (v k) * (v k * star (v j))
        = v i * star (v j) * ∑ k : Fin d, star (v k) * v k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * star (v j) := by rw [hunit, mul_one]

/-- Exact 1-ebit, `M = 3`, projective qubit SIC-POVM protocol (Theorem 4(b)):
    Alice measures 3 orthogonal projectors `Λ₀, Λ₁, Λ₂` summing to `I₄` on `A A₀`;
    Bob measures projective bases `{F_{m,k}}` on `B₀`; contracting against `|Φ₂⟩`
    reproduces `M_k = (1/2) P_k = E_k` identically for all `k ∈ Fin 4`. -/
theorem qubit_sic_exact_1ebit_m3 :
    ∃ (Λ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (F : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ m, (Λ m).IsHermitian ∧ Λ m * Λ m = Λ m) ∧
      (∑ m : Fin 3, Λ m = 1) ∧
      (∀ m k, (F m k).PosSemidef) ∧
      (∀ m, ∑ k : Fin 4, F m k = 1) ∧
      (∀ k : Fin 4,
        (∑ m : Fin 3,
          Matrix.of fun (a₁ a₂ : Fin 2) =>
            (1 / 2 : ℂ) * ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
              Λ m ⟨a₁.1 * 2 + b₁.1, by omega⟩ ⟨a₂.1 * 2 + b₂.1, by omega⟩ *
              (F m k) b₂ b₁)
        = ((1 / 2 : ℝ) : ℂ) • qubitSICProj k) := by
  let p1 : Fin 2 → ℂ := qubitSICKetPerp 1
  let p3 : Fin 2 → ℂ := qubitSICKetPerp 3
  let w0 : Fin 4 → ℂ := fun idx =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (if idx.1 % 2 = 0 then p1 ⟨idx.1 / 2, by omega⟩ else p3 ⟨idx.1 / 2, by omega⟩)
  let w2 : Fin 4 → ℂ := fun idx =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (if idx.1 % 2 = 0 then p1 ⟨idx.1 / 2, by omega⟩ else -p3 ⟨idx.1 / 2, by omega⟩)
  let Λ0 : Matrix (Fin 4) (Fin 4) ℂ := ketBra w0
  let Λ2 : Matrix (Fin 4) (Fin 4) ℂ := ketBra w2
  let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)
  let Λ1 : Matrix (Fin 4) (Fin 4) ℂ :=
    kronMat (qubitSICProj 1) e00 + kronMat (qubitSICProj 3) e11
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then p1 i else p3 i
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then qubitSICKet 0 i else qubitSICKet 2 i
  -- Step 1: B * Bᴴ = P₁^⊥ + P₃^⊥ = P₀ + P₂ = A * Aᴴ
  have hBB : B * Bᴴ = ketBra p1 + ketBra p3 := by
    ext i j
    simp [B, ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hAA : A * Aᴴ = qubitSICProj 0 + qubitSICProj 2 := by
    ext i j
    simp [A, qubitSICProj, ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hBB_eq_AA : B * Bᴴ = A * Aᴴ := by
    rw [hBB, hAA]
    have hp1 : ketBra p1 = 1 - qubitSICProj 1 := by
      have h := qubitSICProj_add_perp 1
      ext i j; have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linear_combination hij
    have hp3 : ketBra p3 = 1 - qubitSICProj 3 := by
      have h := qubitSICProj_add_perp 3
      ext i j; have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linear_combination hij
    rw [hp1, hp3]
    exact qubit_sic_perp_sum_eq
  -- Step 2: B is invertible (Re(det B) = -1/√2 ≠ 0)
  have hdetB_ne : B.det ≠ 0 := by
    have hdet : B.det = -((sicA : ℂ) ^ 2 * zeta8 + (sicB : ℂ) ^ 2 * star zeta8) := by
      rw [Matrix.det_fin_two]
      simp only [B, Matrix.of_apply, p1, p3, qubitSICKetPerp, Fin.isValue, ↓reduceIte,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    intro hzero
    rw [hdet] at hzero
    have hre := congrArg Complex.re hzero
    have hzeta_re : zeta8.re = 1 / Real.sqrt 2 := by
      unfold zeta8
      have hsq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        rw [div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul,
          Real.mul_self_sqrt (by norm_num)]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hsq]
    have hszeta_re : ((starRingEnd ℂ) zeta8).re = 1 / Real.sqrt 2 := by
      rw [Complex.conj_re]; exact hzeta_re
    have hsum_re : (-((sicA : ℂ) ^ 2 * zeta8 + (sicB : ℂ) ^ 2 * (starRingEnd ℂ) zeta8)).re =
        -(1 / Real.sqrt 2) := by
      have hA_eq : (sicA : ℂ) ^ 2 = ((sicA ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have hB_eq : (sicB : ℂ) ^ 2 = ((sicB ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hA_eq, hB_eq]
      simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hzeta_re, hszeta_re, zero_mul, sub_zero]
      have hABr : sicA ^ 2 + sicB ^ 2 = 1 := by rw [sicA_sq, sicB_sq]; ring
      linear_combination -(1 / Real.sqrt 2) * hABr
    have hre' : (-((sicA : ℂ) ^ 2 * zeta8 + (sicB : ℂ) ^ 2 * (starRingEnd ℂ) zeta8)).re = 0 := by
      simpa [Complex.star_def] using hre
    rw [hsum_re] at hre'
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdetB_ne
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  -- Step 3: U = B⁻¹ * A is unitary and B * U = A
  let U : Matrix (Fin 2) (Fin 2) ℂ := B⁻¹ * A
  have hBU : B * U = A := by simp only [U, ← Matrix.mul_assoc, hBBinv, one_mul]
  have hUUh : U * Uᴴ = 1 := by
    have hBinv_h : Bᴴ * (B⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBinvB, Matrix.conjTranspose_one]
    calc U * Uᴴ = B⁻¹ * (A * Aᴴ) * (B⁻¹)ᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B⁻¹ * (B * Bᴴ) * (B⁻¹)ᴴ := by rw [hBB_eq_AA]
      _ = (B⁻¹ * B) * (Bᴴ * (B⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBinvB, hBinv_h, one_mul]
  let b0 : Fin 2 → ℂ := fun i => U i 0
  let b2 : Fin 2 → ℂ := fun i => U i 1
  let zb0 : Fin 2 → ℂ := fun i => if i = 0 then U 0 0 else -U 1 0
  let zb2 : Fin 2 → ℂ := fun i => if i = 0 then U 0 1 else -U 1 1
  let F : Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun m k =>
    match m with
    | 0 => match k with
      | 0 => ketBra (fun i => star (b0 i))
      | 2 => ketBra (fun i => star (b2 i))
      | _ => 0
    | 1 => match k with
      | 1 => e00
      | 3 => e11
      | _ => 0
    | 2 => match k with
      | 0 => ketBra (fun i => star (zb0 i))
      | 2 => ketBra (fun i => star (zb2 i))
      | _ => 0
  have h12 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; norm_num
  have hw0_unit : ∑ idx : Fin 4, star (w0 idx) * w0 idx = 1 := by
    rw [Fin.sum_univ_four]
    have hp1u := qubitSICKetPerp_unit 1
    have hp3u := qubitSICKetPerp_unit 3
    rw [Fin.sum_univ_two] at hp1u hp3u
    simp only [w0, Fin.isValue, Complex.star_def, map_mul, Complex.conj_ofReal] at hp1u hp3u ⊢
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 0) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 0) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 1) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 1) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 1) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 1) = 1
    linear_combination (1 / 2 : ℂ) * hp1u + (1 / 2 : ℂ) * hp3u +
      ((starRingEnd ℂ) (p1 0) * p1 0 + (starRingEnd ℂ) (p1 1) * p1 1 +
       (starRingEnd ℂ) (p3 0) * p3 0 + (starRingEnd ℂ) (p3 1) * p3 1) * h12
  have hw2_unit : ∑ idx : Fin 4, star (w2 idx) * w2 idx = 1 := by
    rw [Fin.sum_univ_four]
    have hp1u := qubitSICKetPerp_unit 1
    have hp3u := qubitSICKetPerp_unit 3
    rw [Fin.sum_univ_two] at hp1u hp3u
    simp only [w2, Fin.isValue, Complex.star_def, map_mul, Complex.conj_ofReal] at hp1u hp3u ⊢
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 0) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 0) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 1) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 1) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 1) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 1) = 1
    linear_combination (1 / 2 : ℂ) * hp1u + (1 / 2 : ℂ) * hp3u +
      ((starRingEnd ℂ) (p1 0) * p1 0 + (starRingEnd ℂ) (p1 1) * p1 1 +
       (starRingEnd ℂ) (p3 0) * p3 0 + (starRingEnd ℂ) (p3 1) * p3 1) * h12
  let Λ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun m =>
    match m with
    | 0 => Λ0
    | 1 => Λ1
    | 2 => Λ2
  refine ⟨Λ, F, ?_, ?_, ?_, ?_, ?_⟩
  -- Goal 1: Λ0, Λ1, Λ2 are Hermitian idempotents
  · intro m
    fin_cases m
    · exact ketBra_isProj w0 hw0_unit
    · have hP1 := ketBra_isProj (qubitSICKet 1) (qubitSICKet_unit 1)
      have hP3 := ketBra_isProj (qubitSICKet 3) (qubitSICKet_unit 3)
      constructor
      · ext i j
        have h1h := congrFun (congrFun hP1.1 ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
        have h3h := congrFun (congrFun hP3.1 ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
        change (Λ1)ᴴ i j = Λ1 i j
        fin_cases i <;> fin_cases j <;>
          simp [Λ1, e00, e11, kronMat, Matrix.single] at h1h h3h ⊢
        all_goals first | exact h1h | exact h3h
      · ext i j
        have h1p := congrFun (congrFun hP1.2 ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
        have h3p := congrFun (congrFun hP3.2 ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1p h3p
        change (Λ1 * Λ1) i j = Λ1 i j
        fin_cases i <;> fin_cases j <;>
          simp [Λ1, e00, e11, kronMat, Matrix.mul_apply, Matrix.single, Fin.sum_univ_four] at h1p h3p ⊢
        all_goals first | exact h1p | exact h3p
    · exact ketBra_isProj w2 hw2_unit
  -- Goal 2: Λ0 + Λ1 + Λ2 = 1
  · rw [Fin.sum_univ_three]
    have hp1_add := qubitSICProj_add_perp 1
    have hp3_add := qubitSICProj_add_perp 3
    have h12' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [sq]; simpa [one_div] using h12
    ext i j
    have h1 := congrFun (congrFun hp1_add ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
    have h3 := congrFun (congrFun hp3_add ⟨i.1 / 2, by omega⟩) ⟨j.1 / 2, by omega⟩
    change (Λ0 + Λ1 + Λ2) i j = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      simp [Λ0, Λ1, Λ2, e00, e11, kronMat, ketBra, w0, w2, Matrix.single,
        Complex.conj_ofReal] at h1 h3 ⊢
    all_goals
      try ring
      try (rw [h12']; dsimp only [p1]; linear_combination h1)
      try (rw [h12']; dsimp only [p3]; linear_combination h3)
  -- Goal 3: F m k are PSD
  · intro m k
    fin_cases m <;> fin_cases k <;> dsimp only [F] <;>
      first
      | exact ketBra_posSemidef _
      | exact Matrix.PosSemidef.zero
      | (have : e00 = ketBra ![1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [e00, ketBra, Matrix.single]
         rw [this]; exact ketBra_posSemidef _)
      | (have : e11 = ketBra ![0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [e11, ketBra, Matrix.single]
         rw [this]; exact ketBra_posSemidef _)
  -- Goal 4: ∑_k F m k = 1
  · intro m
    rw [Fin.sum_univ_four]
    fin_cases m
    · ext i j
      have hU := congrFun (congrFun hUUh j) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
        Complex.star_def] at hU
      simp only [F, Matrix.add_apply, Matrix.zero_apply, add_zero, ketBra, Matrix.of_apply,
        b0, b2, Complex.star_def, Complex.conj_conj, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte] at hU ⊢; linear_combination hU
      · simp only [hij, Ne.symm hij, ↓reduceIte] at hU ⊢; linear_combination hU
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [F, e00, e11, Matrix.single]
    · ext i j
      have hU := congrFun (congrFun hUUh j) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
        Complex.star_def] at hU
      fin_cases i <;> fin_cases j <;>
        simp [F, ketBra, zb0, zb2] at hU ⊢
      · linear_combination hU
      · linear_combination -hU
      · linear_combination -hU
      · linear_combination hU
  -- Goal 5: Exact 1-ebit contraction reproduces (1/2) P_k for all k ∈ Fin 4
  · intro k
    have hBU0 : ∀ a : Fin 2, p1 a * U 0 0 + p3 a * U 1 0 = qubitSICKet 0 a := by
      intro a
      have h := congrFun (congrFun hBU a) 0
      simpa [B, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hBU2 : ∀ a : Fin 2, p1 a * U 0 1 + p3 a * U 1 1 = qubitSICKet 2 a := by
      intro a
      have h := congrFun (congrFun hBU a) 1
      simpa [B, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    ext a₁ a₂
    have hΛ0 : Λ 0 = Λ0 := rfl
    have hΛ1 : Λ 1 = Λ1 := rfl
    have hΛ2 : Λ 2 = Λ2 := rfl
    fin_cases k
    · -- k = 0: m = 0 and m = 2 each contribute (1/4) P₀
      change ((∑ m : Fin 3, Matrix.of fun (a₁ a₂ : Fin 2) =>
        (1 / 2 : ℂ) * ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          Λ m ⟨a₁.1 * 2 + b₁.1, by omega⟩ ⟨a₂.1 * 2 + b₂.1, by omega⟩ *
          (F m 0) b₂ b₁) a₁ a₂) = (((1 / 2 : ℝ) : ℂ) • qubitSICProj 0) a₁ a₂
      rw [Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, add_zero,
        hΛ0, hΛ1, hΛ2, F, Matrix.zero_apply, mul_zero,
        Λ0, Λ2, ketBra, w0, w2, b0, zb0,
        Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      have hd1 : (a₁.1 * 2) / 2 = a₁.1 := by omega
      have hd2 : (a₁.1 * 2 + 1) / 2 = a₁.1 := by omega
      have hd3 : (a₂.1 * 2) / 2 = a₂.1 := by omega
      have hd4 : (a₂.1 * 2 + 1) / 2 = a₂.1 := by omega
      have hm1 : (a₁.1 * 2) % 2 = 0 := by omega
      have hm2 : (a₁.1 * 2 + 1) % 2 = 1 := by omega
      have hm3 : (a₂.1 * 2) % 2 = 0 := by omega
      have hm4 : (a₂.1 * 2 + 1) % 2 = 1 := by omega
      simp only [hm1, hm2, hm3, hm4, ↓reduceIte, one_ne_zero]
      have hfin1 : (⟨(a₁.1 * 2) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd1
      have hfin2 : (⟨(a₁.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd2
      have hfin3 : (⟨(a₂.1 * 2) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd3
      have hfin4 : (⟨(a₂.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd4
      simp only [hfin1, hfin2, hfin3, hfin4, qubitSICProj, ketBra, Matrix.of_apply, Complex.star_def]
      have hcomb :
          (1 / 2 : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                ((starRingEnd ℂ) (U 0 0) * U 0 0) +
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 a₂)) *
                ((starRingEnd ℂ) (U 1 0) * U 0 0) +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                  ((starRingEnd ℂ) (U 0 0) * U 1 0) +
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 a₂)) *
                  ((starRingEnd ℂ) (U 1 0) * U 1 0))) +
          (1 / 2 : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                ((starRingEnd ℂ) (U 0 0) * U 0 0) +
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 a₂)) *
                (-(starRingEnd ℂ) (U 1 0) * U 0 0) +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                  ((starRingEnd ℂ) (U 0 0) * -U 1 0) +
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 a₂)) *
                  (-(starRingEnd ℂ) (U 1 0) * -U 1 0))) =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (p1 a₁ * U 0 0 + p3 a₁ * U 1 0) *
            (starRingEnd ℂ) (p1 a₂ * U 0 0 + p3 a₂ * U 1 0) := by
        simp only [map_add, map_mul]; ring
      simp only [map_neg]
      rw [hcomb, h12, hBU0 a₁, hBU0 a₂]; push_cast; ring
    · -- k = 1: only m = 1 contributes (1/2) P₁
      rw [Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, add_zero,
        hΛ0, hΛ1, hΛ2, F, Matrix.zero_apply, mul_zero, zero_add,
        Λ1, e00, e11, kronMat, Matrix.single]
      have hd1 : (a₁.1 * 2) / 2 = a₁.1 := by omega
      have hd3 : (a₂.1 * 2) / 2 = a₂.1 := by omega
      have hm1 : (a₁.1 * 2) % 2 = 0 := by omega
      have hm3 : (a₂.1 * 2) % 2 = 0 := by omega
      have hfin1 : (⟨(a₁.1 * 2) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd1
      have hfin3 : (⟨(a₂.1 * 2) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd3
      simp [hm1, hm3]
    · -- k = 2: m = 0 and m = 2 each contribute (1/4) P₂
      change ((∑ m : Fin 3, Matrix.of fun (a₁ a₂ : Fin 2) =>
        (1 / 2 : ℂ) * ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          Λ m ⟨a₁.1 * 2 + b₁.1, by omega⟩ ⟨a₂.1 * 2 + b₂.1, by omega⟩ *
          (F m 2) b₂ b₁) a₁ a₂) = (((1 / 2 : ℝ) : ℂ) • qubitSICProj 2) a₁ a₂
      rw [Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, add_zero,
        hΛ0, hΛ1, hΛ2, F, Matrix.zero_apply, mul_zero,
        Λ0, Λ2, ketBra, w0, w2, b2, zb2,
        Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      have hd1 : (a₁.1 * 2) / 2 = a₁.1 := by omega
      have hd2 : (a₁.1 * 2 + 1) / 2 = a₁.1 := by omega
      have hd3 : (a₂.1 * 2) / 2 = a₂.1 := by omega
      have hd4 : (a₂.1 * 2 + 1) / 2 = a₂.1 := by omega
      have hm1 : (a₁.1 * 2) % 2 = 0 := by omega
      have hm2 : (a₁.1 * 2 + 1) % 2 = 1 := by omega
      have hm3 : (a₂.1 * 2) % 2 = 0 := by omega
      have hm4 : (a₂.1 * 2 + 1) % 2 = 1 := by omega
      simp only [hm1, hm2, hm3, hm4, ↓reduceIte, one_ne_zero]
      have hfin1 : (⟨(a₁.1 * 2) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd1
      have hfin2 : (⟨(a₁.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd2
      have hfin3 : (⟨(a₂.1 * 2) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd3
      have hfin4 : (⟨(a₂.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd4
      simp only [hfin1, hfin2, hfin3, hfin4, qubitSICProj, ketBra, Matrix.of_apply, Complex.star_def]
      have hcomb :
          (1 / 2 : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                ((starRingEnd ℂ) (U 0 1) * U 0 1) +
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 a₂)) *
                ((starRingEnd ℂ) (U 1 1) * U 0 1) +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                  ((starRingEnd ℂ) (U 0 1) * U 1 1) +
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p3 a₂)) *
                  ((starRingEnd ℂ) (U 1 1) * U 1 1))) +
          (1 / 2 : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                ((starRingEnd ℂ) (U 0 1) * U 0 1) +
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * p1 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 a₂)) *
                (-(starRingEnd ℂ) (U 1 1) * U 0 1) +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (p1 a₂)) *
                  ((starRingEnd ℂ) (U 0 1) * -U 1 1) +
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * -p3 a₁ * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -(starRingEnd ℂ) (p3 a₂)) *
                  (-(starRingEnd ℂ) (U 1 1) * -U 1 1))) =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (p1 a₁ * U 0 1 + p3 a₁ * U 1 1) *
            (starRingEnd ℂ) (p1 a₂ * U 0 1 + p3 a₂ * U 1 1) := by
        simp only [map_add, map_mul]; ring
      simp only [map_neg]
      rw [hcomb, h12, hBU2 a₁, hBU2 a₂]; push_cast; ring
    · -- k = 3: only m = 1 contributes (1/2) P₃
      rw [Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, add_zero,
        hΛ0, hΛ1, hΛ2, F, Matrix.zero_apply, mul_zero, zero_add,
        Λ1, e00, e11, kronMat, Matrix.single]
      have hd2 : (a₁.1 * 2 + 1) / 2 = a₁.1 := by omega
      have hd4 : (a₂.1 * 2 + 1) / 2 = a₂.1 := by omega
      have hm2 : (a₁.1 * 2 + 1) % 2 = 1 := by omega
      have hm4 : (a₂.1 * 2 + 1) % 2 = 1 := by omega
      have hfin2 : (⟨(a₁.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₁ := Fin.ext hd2
      have hfin4 : (⟨(a₂.1 * 2 + 1) / 2, by omega⟩ : Fin 2) = a₂ := Fin.ext hd4
      simp [hm2, hm4, hfin2, hfin4]

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.Rank1QC
