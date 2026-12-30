import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

import Mathlib.Algebra.QuadraticDiscriminant
/-!
# Exact Gaussian inner product for arbitrary matched Poisson weights
-/

open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The positive output weight cancels in the inner product of the two
conjugated sequences. The remaining expression is the exact Gaussian
convolution inner product of the original and input-weighted measures. -/
theorem weighted_poisson_inner_eq_gauss {χ : ℝ → ℝ} {η : ℕ → ℝ}
    (hχ : Measurable χ) (hη : ∀ y, 0 < η y) {M : ℝ} (hM : 0 ≤ M)
    (hχbound : ∀ u : ℝ, 0 ≤ u → 0 ≤ χ u ∧ χ u ≤ M)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ (Iio 0) = 0) (hμ₂ : μ₂ (Iio 0) = 0) :
    let ν₁ := μ₁.withDensity (fun u => ENNReal.ofReal (χ u))
    let ν₂ := μ₂.withDensity (fun u => ENNReal.ofReal (χ u))
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
      ((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂)
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
      ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)
    let F (μ ν : Measure ℝ) (x : ℝ) := evenGaussConvMeasure 1 μ x - evenGaussConvMeasure 1 ν x
    Summable (fun y => Wm y * Wp y) ∧ Integrable (fun x => F μ₁ μ₂ x * F ν₁ ν₂ x) ∧
      (∑' y, Wm y * Wp y) = Real.sqrt (4 * Real.pi) * ∫ x, F μ₁ μ₂ x * F ν₁ ν₂ x := by
  intro ν₁ ν₂ Wm Wp F
  have hae {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) : ∀ᵐ u ∂μ, 0 ≤ u := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hu => by simpa using hu) hμ
  have hν₁ : ν₁ (Iio 0) = 0 := withDensity_Iio_zero hμ₁ _
  have hν₂ : ν₂ (Iio 0) = 0 := withDensity_Iio_zero hμ₂ _
  have : IsFiniteMeasure ν₁ :=
    withDensity_isFiniteMeasure_of_le hM ((hae hμ₁).mono fun u hu => (hχbound u hu).2)
  have : IsFiniteMeasure ν₂ :=
    withDensity_isFiniteMeasure_of_le hM ((hae hμ₂).mono fun u hu => (hχbound u hu).2)
  have hunit := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos μ₁ μ₂ ν₁ ν₂
    hμ₁ hμ₂ hν₁ hν₂
  have hterm (y : ℕ) : Wm y * Wp y =
      (weightedPoissonMeasureOp 1 μ₁ y - weightedPoissonMeasureOp 1 μ₂ y) *
        (weightedPoissonMeasureOp 1 ν₁ y - weightedPoissonMeasureOp 1 ν₂ y) := by
    let w := centralBinomWeight y
    have hw : 0 ≤ w := (centralBinomWeight_pos y).le
    have hprod : Real.sqrt (η y * w) * Real.sqrt (w / η y) = w := by
      rw [← Real.sqrt_mul (mul_nonneg (hη y).le hw)]
      rw [show (η y * w) * (w / η y) = w ^ 2 by field_simp [(hη y).ne'] <;> ring,
        Real.sqrt_sq hw]
    have h₁ : ∫ u, poissonPmf u y ∂ν₁ = ∫ u, χ u * poissonPmf u y ∂μ₁ :=
      integral_withDensity_ofReal_mul hχ ((hae hμ₁).mono fun u hu => (hχbound u hu).1)
        (measurable_poissonPmf y)
    have h₂ : ∫ u, poissonPmf u y ∂ν₂ = ∫ u, χ u * poissonPmf u y ∂μ₂ :=
      integral_withDensity_ofReal_mul hχ ((hae hμ₂).mono fun u hu => (hχbound u hu).1)
        (measurable_poissonPmf y)
    unfold weightedPoissonMeasureOp
    simp only [one_mul, h₁, h₂]
    change _ = (Real.sqrt w * _ - Real.sqrt w * _) * (Real.sqrt w * _ - Real.sqrt w * _)
    rw [← mul_sub, ← mul_sub]
    dsimp only [Wm, Wp]
    have hw_eq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
    calc
      _ = (Real.sqrt (η y * w) * Real.sqrt (w / η y)) *
          (((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂) *
           ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)) := by
        dsimp only [w]
        ring
      _ = (Real.sqrt w * Real.sqrt w) *
          (((∫ u, poissonPmf u y ∂μ₁) - ∫ u, poissonPmf u y ∂μ₂) *
           ((∫ u, χ u * poissonPmf u y ∂μ₁) - ∫ u, χ u * poissonPmf u y ∂μ₂)) := by
        rw [hprod, hw_eq]
      _ = _ := by ring
  simp_rw [hterm]
  exact hunit

private theorem integral_mul_abs_le_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have hquad (t : ℝ) :
      0 ≤ (∫ x, v x ^ 2 ∂μ) * (t * t) + (2 * (∫ x, u x * v x ∂μ)) * t + ∫ x, u x ^ 2 ∂μ := by
    calc
      0 ≤ ∫ x, (t * v x + u x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      _ = _ := by
        simp_rw [show ∀ x, (t * v x + u x) ^ 2 =
            t ^ 2 * v x ^ 2 + (2 * t) * (u x * v x) + u x ^ 2 by intro x; ring]
        have hsum : Integrable (fun x => t ^ 2 * v x ^ 2 + (2 * t) * (u x * v x)) μ :=
          (hv.const_mul (t ^ 2)).add (huv.const_mul (2 * t))
        rw [integral_add hsum hu, integral_add (hv.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
          integral_const_mul, integral_const_mul]
        ring
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hsq : (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
    nlinarith only [hdisc]
  calc
    _ = Real.sqrt ((∫ x, u x * v x ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ)) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _) _

private theorem integrable_product_of_sq {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ) :
    Integrable (fun x => u x * v x) μ :=
  (hu.add hv).mono' (hu_meas.mul hv_meas) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)])

set_option maxHeartbeats 400000 in
/-- Controlled errors on the retained spatial window give a lower bound
on the full inner product once the complementary integrals are bounded. -/
theorem gaussian_window_product_lower {S : Set ℝ} (hS : MeasurableSet S)
    {F Dm Dp P : ℝ → ℝ} {A Cm Cp : ℝ} (hA : 0 ≤ A)
    (hF : Integrable (fun x => F x ^ 2)) (hP : Integrable P)
    (hF_meas : AEStronglyMeasurable F (volume.restrict S))
    (hm : IntegrableOn (fun x => Dm x ^ 2) S) (hp : IntegrableOn (fun x => Dp x ^ 2) S)
    (hm_meas : AEStronglyMeasurable Dm (volume.restrict S))
    (hp_meas : AEStronglyMeasurable Dp (volume.restrict S))
    (hprod : ∀ x ∈ S, P x = (F x + Dm x) * (F x + Dp x))
    (hFtail : (∫ x in Sᶜ, F x ^ 2) ≤ Cm) (hPtail : -Cp ≤ ∫ x in Sᶜ, P x)
    (hm_bound : Real.sqrt (∫ x in S, Dm x ^ 2) ≤ (1 / 20 : ℝ) *
      Real.sqrt (∫ x, F x ^ 2) + A)
    (hp_bound : Real.sqrt (∫ x in S, Dp x ^ 2) ≤ (1 / 20 : ℝ) *
      Real.sqrt (∫ x, F x ^ 2) + A) :
    (89 / 100 : ℝ) * (∫ x, F x ^ 2) - (Cm + Cp + 442 * A ^ 2) ≤ ∫ x, P x := by
  let T := Real.sqrt (∫ x, F x ^ 2)
  let E := (1 / 20 : ℝ) * T + A
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hT_sq : T ^ 2 = ∫ x, F x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hFlocal : Real.sqrt (∫ x in S, F x ^ 2) ≤ T :=
    Real.sqrt_le_sqrt (setIntegral_le_integral hF (Eventually.of_forall fun _ => sq_nonneg _))
  have hFm := integrable_product_of_sq hF.integrableOn hm hF_meas hm_meas
  have hFp := integrable_product_of_sq hF.integrableOn hp hF_meas hp_meas
  have hmp := integrable_product_of_sq hm hp hm_meas hp_meas
  have hFm_abs := (integral_mul_abs_le_sqrt hF.integrableOn hm hFm).trans
    (mul_le_mul hFlocal hm_bound (Real.sqrt_nonneg _) hT₀)
  have hFp_abs := (integral_mul_abs_le_sqrt hF.integrableOn hp hFp).trans
    (mul_le_mul hFlocal hp_bound (Real.sqrt_nonneg _) hT₀)
  have hmp_abs := (integral_mul_abs_le_sqrt hm hp hmp).trans
    (mul_le_mul hm_bound hp_bound (Real.sqrt_nonneg _) hE₀)
  change |∫ x in S, F x * Dm x| ≤ T * E at hFm_abs
  change |∫ x in S, F x * Dp x| ≤ T * E at hFp_abs
  change |∫ x in S, Dm x * Dp x| ≤ E * E at hmp_abs
  have hsplit : ∫ x in S, P x =
      (∫ x in S, F x ^ 2) + (∫ x in S, F x * Dm x) +
        (∫ x in S, F x * Dp x) + (∫ x in S, Dm x * Dp x) := by
    rw [setIntegral_congr_fun hS hprod]
    simp_rw [show ∀ x, (F x + Dm x) * (F x + Dp x) =
        F x ^ 2 + F x * Dm x + F x * Dp x + Dm x * Dp x by intro x; ring]
    have h12 : IntegrableOn (fun x => F x ^ 2 + F x * Dm x) S := hF.integrableOn.add hFm
    have h123 : IntegrableOn (fun x => F x ^ 2 + F x * Dm x + F x * Dp x) S := h12.add hFp
    rw [integral_add h123 hmp, integral_add h12 hFp, integral_add hF.integrableOn hFm]
  have hFsplit := integral_add_compl hS hF
  have hPsplit := integral_add_compl hS hP
  have hlower : ∫ x, P x ≥ (∫ x, F x ^ 2) - (Cm + Cp + 2 * T * E + E * E) := by
    linarith only [hsplit, hFsplit, hPsplit, hFtail, hPtail, (abs_le.mp hFm_abs).1,
      (abs_le.mp hFp_abs).1, (abs_le.mp hmp_abs).1]
  refine le_trans ?_ hlower
  rw [← hT_sq]
  dsimp only [E]
  nlinarith only [sq_nonneg (T / 20 - 21 * A), sq_nonneg T]

run_cmd do
  for result in #[``weighted_poisson_inner_eq_gauss, ``gaussian_window_product_lower] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
