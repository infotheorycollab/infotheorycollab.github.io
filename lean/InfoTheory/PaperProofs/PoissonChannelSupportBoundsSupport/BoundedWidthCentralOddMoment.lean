import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion

/-!
# Centered Poisson expectations of odd smooth functions

The Gaussian expectation vanishes by reflection. A first-order Stein bound
therefore controls the centered Poisson expectation at rate (r^{-1}).
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma tilted_binary_weight_eq_tanh {p x : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p * Real.exp x / (1 - p + p * Real.exp x) =
      (1 + Real.tanh ((x + Real.log (p / (1 - p))) / 2)) / 2 := by
  let w := (x + Real.log (p / (1 - p))) / 2
  have hq : 0 < 1 - p := by linarith
  have hE : Real.exp (2 * w) = p / (1 - p) * Real.exp x := by
    rw [show 2 * w = x + Real.log (p / (1 - p)) by unfold w; ring,
      Real.exp_add, Real.exp_log (div_pos hp hq), mul_comm]
  have hE' : Real.exp w = Real.exp (2 * w) * Real.exp (-w) := by
    rw [← Real.exp_add, show 2 * w + -w = w by ring]
  change p * Real.exp x / (1 - p + p * Real.exp x) = (1 + Real.tanh w) / 2
  rw [Real.tanh_eq, hE', hE]
  have hD : 0 < 1 - p + p * Real.exp x := add_pos hq (mul_pos hp (Real.exp_pos _))
  have hS : 0 < p / (1 - p) * Real.exp x * Real.exp (-w) + Real.exp (-w) := by positivity
  field_simp [hq.ne', hD.ne', hS.ne']
  ring

/-- The quadratic error in a forward difference of the binary log mixture is bounded
uniformly in the affine log likelihood and the binary weight. -/
theorem binary_log_mixture_forward_difference {p x δ : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let F := fun z : ℝ => Real.log (1 - p + p * Real.exp z)
    let w := (x + Real.log (p / (1 - p))) / 2
    |F (x + δ) - F x - δ * (1 + Real.tanh w) / 2| ≤ δ ^ 2 / 8 := by
  intro F w
  let η := p * Real.exp x / (1 - p + p * Real.exp x)
  have hq : 0 < 1 - p := by linarith
  have hD (z : ℝ) : 0 < 1 - p + p * Real.exp z := add_pos hq (mul_pos hp (Real.exp_pos _))
  have hη₀ : 0 ≤ η := (div_pos (mul_pos hp (Real.exp_pos x)) (hD x)).le
  have hη₁ : η ≤ 1 := (div_le_one (hD x)).2 (by linarith)
  have hratio :
      (1 - p + p * Real.exp (x + δ)) / (1 - p + p * Real.exp x) =
        (1 - η) * Real.exp 0 + η * Real.exp δ := by
    unfold η
    rw [Real.exp_add, Real.exp_zero]
    field_simp [(hD x).ne']
    ring
  have h := popoviciu_log_two_point_exp (p := η) (x := 0) (y := δ) hη₀ hη₁
  rw [← hratio, Real.log_div (hD _).ne' (hD _).ne', mul_zero, zero_add, zero_sub, neg_sq] at h
  have htilt : η = (1 + Real.tanh w) / 2 := tilted_binary_weight_eq_tanh hp hp'
  change |Real.log (1 - p + p * Real.exp (x + δ)) - Real.log (1 - p + p * Real.exp x) -
    δ * (1 + Real.tanh w) / 2| ≤ δ ^ 2 / 8
  rw [show δ * (1 + Real.tanh w) / 2 = η * δ by rw [htilt]; ring]
  rw [abs_of_nonneg h.1]
  exact h.2

/-- A centered Poisson expectation of an odd smooth test function with bounded derivatives. -/
theorem poisson_centered_odd_expectation_le {F : ℝ → ℝ} {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hF : ContDiff ℝ 3 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ v : ℝ, |iteratedDeriv j F v| ≤ M)
    (hodd : ∀ v, F (-v) = -F v) :
    |∑' y : ℕ, poissonPmf (r ^ 2) y * F (((y : ℝ) - r ^ 2) / r)| ≤ M / (6 * r) := by
  have rhs := (stein_poisson_interp_core hM hF hbd (sq_pos_of_pos hr) hr 0).2.2 1
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have h1 : poissonGaussInterp F (r ^ 2) r 0 1 =
      ∑' y : ℕ, poissonPmf (r ^ 2) y * F (((y : ℝ) - r ^ 2) / r) := by
    simp only [poissonGaussInterp, gaussSmooth, one_mul, sub_self, zero_mul, Real.sqrt_zero,
      zero_div, zero_add, add_zero, integral_mul_const, integral_gaussPdf_eq_one]
  have hint : ∫ z : ℝ, gaussPdf z * F z = 0 := by
    have hreflect : (fun z : ℝ => gaussPdf (-z) * F (-z)) = fun z => -(gaussPdf z * F z) := by
      funext z
      rw [hodd, mul_neg, show gaussPdf (-z) = gaussPdf z by simp only [gaussPdf, neg_sq]]
    have h := integral_neg_eq_self (fun z : ℝ => gaussPdf z * F z) volume
    change (∫ z : ℝ, gaussPdf (-z) * F (-z)) = ∫ z : ℝ, gaussPdf z * F z at h
    rw [hreflect, integral_neg] at h
    linarith
  have h0 : poissonGaussInterp F (r ^ 2) r 0 0 = 0 := by
    unfold poissonGaussInterp
    rw [zero_mul, sub_zero, one_mul, Real.sqrt_sq hr.le, div_self hr.ne',
      tsum_eq_single 0 (fun y hy => by rw [show poissonPmf 0 y = 0 by
        unfold poissonPmf; rw [zero_pow hy, mul_zero, zero_div], zero_mul])]
    simp only [poissonPmf_zero_zero, Nat.cast_zero, sub_self, zero_div, zero_add,
      gaussSmooth, one_mul, hint]
  rw [h1, h0, sub_zero, one_mul] at rhs
  convert rhs using 1
  field_simp [hr.ne']

/-- The centered Poisson expectation of the scaled Gaussian score is of order (r^{-1}). -/
theorem poisson_centered_scaled_tanh_expectation_le (a : ℝ) {r : ℝ} (hr : 0 < r) :
    |∑' y : ℕ, poissonPmf (r ^ 2) y * (a * Real.tanh (a * (((y : ℝ) - r ^ 2) / r)))| ≤
      (256 * (|a| + 1) ^ 6) / (6 * r) := by
  let L : ℝ → ℝ := fun x => Real.log (Real.cosh (a * x))
  obtain ⟨hL, hbd⟩ := log_cosh_contDiff_bounds a
  have hL₁ : ContDiff ℝ 5 (deriv L) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) L from hL)).2.2
  have hderiv (x : ℝ) : deriv L x = a * Real.tanh (a * x) := by
    have h := (Real.hasDerivAt_cosh (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    exact ((h.log (Real.cosh_pos _).ne').congr_deriv
      (by rw [Real.tanh_eq_sinh_div_cosh]; simp only [Function.comp_apply]; ring)).deriv
  have hodd (x : ℝ) : deriv L (-x) = -deriv L x := by
    rw [hderiv, hderiv, mul_neg, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_neg, Real.cosh_neg, neg_div, mul_neg]
  have h₁ (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ 3) (x : ℝ) :
      |iteratedDeriv j (deriv L) x| ≤ 256 * (|a| + 1) ^ 6 := by
    rw [← iteratedDeriv_succ']
    exact hbd (j + 1) (by omega) (by omega) x
  simpa only [hderiv] using poisson_centered_odd_expectation_le (by positivity) hr
    (hL₁.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)) h₁ hodd

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_centered_odd_expectation_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_centered_scaled_tanh_expectation_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.binary_log_mixture_forward_difference] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
