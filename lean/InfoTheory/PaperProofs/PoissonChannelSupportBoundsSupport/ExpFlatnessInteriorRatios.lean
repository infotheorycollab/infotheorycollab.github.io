import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-factor cancellation for the Poisson gamma weight

The count shifts cancel the first-order log term for any gamma order
and positive scale. The bound is quadratic in the change of scale.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem log_one_sub_add_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * |x| ^ 2 := by
  have hseries := Real.abs_log_sub_add_sum_range_le (by linarith : |x| < 1) 1
  calc
    _ ≤ |x| ^ 2 / (1 - |x|) := by
      simpa [Finset.sum_range_one, add_comm] using hseries
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - |x|)]
      nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg |x|)]

/-- In the conjugated output weight, the powers of the shifted scales
and the compensating exponential have no linear error in the scale increment. -/
theorem gammaScale_log_ratio_abs_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 2)
    {k y : ℕ} (hk : k ≤ y) :
    |Real.log ((1 - t) ^ (y - k) / (1 + t) ^ (y + k) *
      Real.exp (2 * t * (y : ℝ)))| ≤ 4 * (y : ℝ) * t ^ 2 := by
  have hmpos : 0 < 1 - t := by linarith
  have hppos : 0 < 1 + t := by linarith
  have hdiff : 0 ≤ (y : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hsum : 0 ≤ (y : ℝ) + k := by positivity
  have hm : |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
    simpa only [abs_of_nonneg ht] using
      log_one_sub_add_abs_le (x := t) (by rwa [abs_of_nonneg ht])
  have hp : |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg, abs_neg, abs_of_nonneg ht]
      using log_one_sub_add_abs_le (x := -t) (by rwa [abs_neg, abs_of_nonneg ht])
  rw [Real.log_mul (div_pos (pow_pos hmpos _) (pow_pos hppos _)).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_div (pow_pos hmpos _).ne' (pow_pos hppos _).ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hk, Nat.cast_add]
  rw [show ((y : ℝ) - k) * Real.log (1 - t) - ((y : ℝ) + k) * Real.log (1 + t) + 2 * t * y =
    ((y : ℝ) - k) * (Real.log (1 - t) + t) - ((y : ℝ) + k) * (Real.log (1 + t) - t) by ring]
  calc
    _ ≤ |((y : ℝ) - k) * (Real.log (1 - t) + t)| +
          |((y : ℝ) + k) * (Real.log (1 + t) - t)| := abs_sub _ _
    _ ≤ ((y : ℝ) - k) * (2 * t ^ 2) + ((y : ℝ) + k) * (2 * t ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hdiff, abs_of_nonneg hsum]
      exact add_le_add (mul_le_mul_of_nonneg_left hm hdiff) (mul_le_mul_of_nonneg_left hp hsum)
    _ = _ := by ring

/-- The quadratic logarithmic estimate bounds the positive scale factor
on both sides without a particular choice of gamma parameters. -/
theorem gammaScale_factor_bounds {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {k y : ℕ} (hk : k ≤ y) :
    let s := (1 - γ / 2) ^ (y - k) / (1 + γ / 2) ^ (y + k) * Real.exp (γ * (y : ℝ))
    Real.exp (-((y : ℝ) * γ ^ 2)) ≤ s ∧ s ≤ Real.exp ((y : ℝ) * γ ^ 2) := by
  intro s
  have hs : 0 < s := by
    dsimp only [s]
    exact mul_pos (div_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)) (Real.exp_pos _)
  have hlog := gammaScale_log_ratio_abs_le (t := γ / 2) (by linarith) (by linarith) hk
  rw [show 2 * (γ / 2) * (y : ℝ) = γ * y by ring,
    show 4 * (y : ℝ) * (γ / 2) ^ 2 = (y : ℝ) * γ ^ 2 by ring] at hlog
  obtain ⟨hl, hu⟩ := abs_le.mp (show |Real.log s| ≤ (y : ℝ) * γ ^ 2 from hlog)
  exact ⟨(Real.le_log_iff_exp_le hs).mp hl, (Real.log_le_iff_le_exp hs).mp hu⟩

/-- In the product of the two shifted scales, the linear term depends only
on the order, and the remaining logarithmic error is quadratic. -/
theorem gammaConjScale_log_product_abs_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 2)
    {k y : ℕ} (hk : k ≤ y) :
    |Real.log ((1 - t) ^ (y - k) * (1 + t) ^ (y + k)) - 2 * (k : ℝ) * t| ≤
      4 * (y : ℝ) * t ^ 2 := by
  have hmpos : 0 < 1 - t := by linarith
  have hppos : 0 < 1 + t := by linarith
  have hdiff : 0 ≤ (y : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  have hsum : 0 ≤ (y : ℝ) + k := by positivity
  have hm : |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
    simpa only [abs_of_nonneg ht] using
      log_one_sub_add_abs_le (x := t) (by rwa [abs_of_nonneg ht])
  have hp : |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg, abs_neg, abs_of_nonneg ht]
      using log_one_sub_add_abs_le (x := -t) (by rwa [abs_neg, abs_of_nonneg ht])
  rw [Real.log_mul (pow_pos hmpos _).ne' (pow_pos hppos _).ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hk, Nat.cast_add]
  rw [show ((y : ℝ) - k) * Real.log (1 - t) + ((y : ℝ) + k) * Real.log (1 + t) - 2 * k * t =
    ((y : ℝ) - k) * (Real.log (1 - t) + t) + ((y : ℝ) + k) * (Real.log (1 + t) - t) by ring]
  calc
    _ ≤ |((y : ℝ) - k) * (Real.log (1 - t) + t)| +
          |((y : ℝ) + k) * (Real.log (1 + t) - t)| := abs_add_le _ _
    _ ≤ ((y : ℝ) - k) * (2 * t ^ 2) + ((y : ℝ) + k) * (2 * t ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hdiff, abs_of_nonneg hsum]
      exact add_le_add (mul_le_mul_of_nonneg_left hm hdiff) (mul_le_mul_of_nonneg_left hp hsum)
    _ = _ := by ring

/-- Two-sided estimate for the common scale factor of the conjugated
Poisson kernels, with no restriction to the canonical fractional window. -/
theorem gammaConjScale_bounds {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {k y : ℕ} (hk : k ≤ y) :
    let s := Real.sqrt ((1 - γ / 2) ^ (y - k) / (1 + γ / 2) ^ (y + k)) /
      (1 - γ / 2) ^ (y - k)
    let e := ((k : ℝ) * γ + (y : ℝ) * γ ^ 2) / 2
    Real.exp (-e) ≤ s ∧ s ≤ Real.exp e := by
  intro s e
  let m := (1 - γ / 2) ^ (y - k)
  let p := (1 + γ / 2) ^ (y + k)
  have hm : 0 < m := pow_pos (by linarith) _
  have hp : 0 < p := pow_pos (by linarith) _
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr (div_pos hm hp)) hm
  have hsq : s ^ 2 = (m * p)⁻¹ := by
    change (Real.sqrt (m / p) / m) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (div_nonneg hm.le hp.le)]
    field_simp
  have hlogs : 2 * Real.log s = -Real.log (m * p) := by
    have h := congrArg Real.log hsq
    simpa only [Real.log_pow, Real.log_inv, Nat.cast_ofNat] using h
  have hlog := gammaConjScale_log_product_abs_le (t := γ / 2) (by linarith) (by linarith) hk
  rw [show 2 * (k : ℝ) * (γ / 2) = (k : ℝ) * γ by ring,
    show 4 * (y : ℝ) * (γ / 2) ^ 2 = (y : ℝ) * γ ^ 2 by ring] at hlog
  change |Real.log (m * p) - (k : ℝ) * γ| ≤ _ at hlog
  obtain ⟨hl, hh⟩ := abs_le.mp hlog
  refine ⟨(Real.le_log_iff_exp_le hs).mp ?_, (Real.log_le_iff_le_exp hs).mp ?_⟩
  · dsimp [e]
    linarith only [hh, hlogs]
  · dsimp [e]
    have hkg : 0 ≤ (k : ℝ) * γ := by positivity
    linarith only [hl, hlogs, hkg]

run_cmd do
  for result in #[``gammaScale_log_ratio_abs_le, ``gammaScale_factor_bounds,
      ``gammaConjScale_log_product_abs_le, ``gammaConjScale_bounds] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
