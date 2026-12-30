import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessMain

/-!
# Summing the finite Hermite expansion on an arbitrary spatial window
-/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The two gamma ratios have the exact generating functions required by
the polynomial expansion, for any normalization, order, and scale. -/
theorem sqrt_gammaInputWeight_ratio {C γ x r : ℝ} (hC : 0 < C) (hx : 0 < x) (k : ℕ) :
    let t := (r - x) / x
    let a := γ * x ^ 2 / 4
    let b := γ * x ^ 2 / 8
    let w (s : ℝ) := Real.sqrt (gammaInputWeight C γ k (s ^ 2 / 4))
    w x / w r = Real.exp (a * t + b * t ^ 2) * ((1 + t) ^ (2 * k))⁻¹ ∧
    w r / w x = Real.exp ((-a) * t + (-b) * t ^ 2) * (1 + t) ^ (2 * k) := by
  intro t a b w
  have ht : 1 + t = r / x := by dsimp [t]; field_simp; ring
  have hab : a * t + b * t ^ 2 = γ * (r ^ 2 - x ^ 2) / 8 := by
    dsimp [a, b, t]
    field_simp
    ring
  have hW (s : ℝ) : w s =
      Real.sqrt C * Real.exp (-(γ * s ^ 2 / 8)) * (s / 2) ^ (2 * k) := by
    have hpow : (s ^ 2 / 4) ^ (2 * k) = ((s / 2) ^ (2 * k)) ^ 2 := by
      rw [show s ^ 2 / 4 = (s / 2) ^ 2 by ring, ← pow_mul, ← pow_mul, mul_comm 2 (2 * k)]
    have hnn : 0 ≤ (s / 2) ^ (2 * k) := by rw [pow_mul]; positivity
    dsimp [w, gammaInputWeight]
    rw [Real.sqrt_mul (mul_nonneg hC.le (Real.exp_nonneg _)), Real.sqrt_mul hC.le,
      ← Real.exp_half, hpow, Real.sqrt_sq hnn]
    congr 2
    ring
  have hrat : (r / 2) ^ (2 * k) / (x / 2) ^ (2 * k) = (1 + t) ^ (2 * k) := by
    rw [ht, ← div_pow]
    congr 1
    field_simp
  have hplus : w r / w x = Real.exp ((-a) * t + (-b) * t ^ 2) * (1 + t) ^ (2 * k) := by
    rw [hW r, hW x]
    calc
      _ = (Real.exp (-(γ * r ^ 2 / 8)) / Real.exp (-(γ * x ^ 2 / 8))) *
          ((r / 2) ^ (2 * k) / (x / 2) ^ (2 * k)) := by
        have hc := (Real.sqrt_pos.mpr hC).ne'
        have hxp : 0 < (x / 2) ^ (2 * k) := by positivity
        field_simp [hc, hxp.ne', Real.exp_ne_zero]
      _ = _ := by rw [← Real.exp_sub, hrat]; congr 2; linarith only [hab]
  refine ⟨?_, hplus⟩
  rw [← inv_div, hplus, mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- A finite collection of Hermite convolution terms has a uniform
squared-integral bound controlled by the coefficient majorant. -/
theorem hermite_polynomial_convolution_norm {Ω q : ℝ}
    (hΩ : 0 < Ω) (hΩ_sq : 400 ≤ Ω ^ 2) (hq : 0 ≤ q) (hq₁ : q < 1)
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmass : ((μ₁ univ).toReal + (μ₂ univ).toReal) ^ 2 *
      Real.exp (-(97 / 100 : ℝ) * Ω ^ 2) ≤ 1 / 10)
    {S : Set ℝ} (hS : MeasurableSet S) (N : ℕ) {c : ℕ → ℝ → ℝ}
    (hc_meas : ∀ m ∈ Finset.Icc 1 N, Measurable (c m))
    (hc : ∀ m ∈ Finset.Icc 1 N, ∀ x ∈ S,
      |c m x| * ((m.factorial : ℝ) * Ω ^ m) ≤ Real.exp 1 * (m : ℝ) * q ^ m) :
    let G (m : ℕ) (x : ℝ) := evenHermiteConvMeasure m μ₁ x - evenHermiteConvMeasure m μ₂ x
    let P (x : ℝ) := ∑ m ∈ Finset.Icc 1 N, c m x * G m x
    let E := 9 * (∫ x, (evenGaussConvMeasure 1 μ₁ x - evenGaussConvMeasure 1 μ₂ x) ^ 2) + 1
    IntegrableOn (fun x => P x ^ 2) S ∧
      Real.sqrt (∫ x in S, P x ^ 2) ≤
        Real.exp 1 * (q / (1 - q) ^ 2) * Real.sqrt E := by
  intro G P E
  let b (m : ℕ) (x : ℝ) := c m x * G m x
  let amp (m : ℕ) := (m.factorial : ℝ) * Ω ^ m
  let K (m : ℕ) := Real.exp 1 * (m : ℝ) * q ^ m / amp m
  have hamp (m : ℕ) : 0 < amp m := by
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hΩ _)
  have hK (m : ℕ) : 0 ≤ K m := by
    exact div_nonneg (by positivity) (hamp m).le
  have hb_meas (m : ℕ) (hm : m ∈ Finset.Icc 1 N) : Measurable (b m) :=
    (hc_meas m hm).mul ((continuous_evenHermiteConvMeasure m μ₁).sub
      (continuous_evenHermiteConvMeasure m μ₂)).measurable
  have hg (m : ℕ) : Integrable (fun x => G m x ^ 2) :=
    (evenHermiteConvDiff_l2_eq_plancherel m μ₁ μ₂).1
  have hdom (m : ℕ) (hm : m ∈ Finset.Icc 1 N) (x : ℝ) (hx : x ∈ S) :
      b m x ^ 2 ≤ K m ^ 2 * G m x ^ 2 := by
    have hcm := (le_div_iff₀ (hamp m)).mpr (hc m hm x hx)
    have hsq : (c m x) ^ 2 ≤ K m ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcm 2
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hb (m : ℕ) (hm : m ∈ Finset.Icc 1 N) : IntegrableOn (fun x => b m x ^ 2) S :=
    (((hg m).const_mul (K m ^ 2)).integrableOn).mono'
      (((hb_meas m hm).pow_const _).aestronglyMeasurable)
      ((ae_restrict_mem hS).mono fun x hx => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (b m x))] using hdom m hm x hx)
  have hcros (m : ℕ) (hm : m ∈ Finset.Icc 1 N)
      (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : IntegrableOn (fun x => b m x * b n x) S := by
    refine ((hb m hm).add (hb n hn)).mono' ((hb_meas m hm).mul (hb_meas n hn)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (|b m x| - |b n x|), sq_abs (b m x), sq_abs (b n x)]
  have hb_norm (m : ℕ) (hm : m ∈ Finset.Icc 1 N) :
      Real.sqrt (∫ x in S, b m x ^ 2) ≤ Real.exp 1 * (m : ℝ) * q ^ m * Real.sqrt E := by
    have hlocal : ∫ x in S, b m x ^ 2 ≤ K m ^ 2 * (∫ x in S, G m x ^ 2) := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hb m hm) ((hg m).const_mul _).integrableOn
        ((ae_restrict_mem hS).mono fun x hx => hdom m hm x hx)
    have hglobal : (∫ x in S, G m x ^ 2) ≤ ∫ x, G m x ^ 2 :=
      setIntegral_le_integral (hg m) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hG_sq : (∫ x, G m x ^ 2) ≤ amp m ^ 2 * E :=
      evenHermiteConvDiff_l2_bound_of_frequency_cutoff m hΩ hΩ_sq μ₁ μ₂ hmass
    have hsqrt := Real.sqrt_le_sqrt
      (hlocal.trans (mul_le_mul_of_nonneg_left (hglobal.trans hG_sq) (sq_nonneg _)))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hK m),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hamp m).le] at hsqrt
    exact hsqrt.trans_eq (by
      rw [← mul_assoc]
      dsimp only [K]
      rw [div_mul_cancel₀ _ (hamp m).ne'])
  constructor
  · change IntegrableOn (fun x => (∑ m ∈ Finset.Icc 1 N, b m x) ^ 2) S
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => hcros m hm n hn
  · calc
      _ ≤ ∑ m ∈ Finset.Icc 1 N, Real.sqrt (∫ x in S, b m x ^ 2) :=
        sqrt_integral_sum_sq_le _ hb hcros
      _ ≤ ∑ m ∈ Finset.Icc 1 N, Real.exp 1 * (m : ℝ) * q ^ m * Real.sqrt E :=
        Finset.sum_le_sum hb_norm
      _ = Real.exp 1 * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * q ^ m) * Real.sqrt E := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        gcongr
        exact sum_mul_pow_le_div_sq hq hq₁ N

run_cmd do
  for result in #[``sqrt_gammaInputWeight_ratio, ``hermite_polynomial_convolution_norm] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
