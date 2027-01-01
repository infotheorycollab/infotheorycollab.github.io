import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.SmoothDensity
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianCore
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Gibbs
import Mathlib.Probability.Moments.Variance

/-! A diagonal Gaussian comparison for the logarithms of posterior variances. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos measurable_gd noise_eq sqn)
open InfoTheory.PaperProofs.RdpLimitedCommonRandomness
  (shiftedGaussPdf shiftedGaussPdf_pos log_shiftedGaussPdf integrable_shiftedGaussPdf integral_shiftedGaussPdf)

/-- Relative entropy to a standard Gaussian controls the sum of the
logarithms of marginal variances, with no independence assumption on the input. -/
theorem gaussian_kl_ge_coordinateVariances {k : ℕ} (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hX : ∀ i : Fin k, MemLp (fun x : Fin k → ℝ => x i) 2 μ)
    (hv : ∀ i : Fin k, 0 < Var[fun x : Fin k → ℝ => x i; μ])
    (hFin : klDiv μ (awgnNoise k 1) ≠ ∞) :
    (∫ x, sqn x ∂μ) - (k : ℝ) - ∑ i : Fin k, Real.log (Var[fun x : Fin k → ℝ => x i; μ]) ≤
      2 * (klDiv μ (awgnNoise k 1)).toReal := by
  let m (i : Fin k) := ∫ x : Fin k → ℝ, x i ∂μ
  let v (i : Fin k) := Var[fun x : Fin k → ℝ => x i; μ]
  let g (x : Fin k → ℝ) := shiftedGaussPdf m v x
  let r (x : Fin k → ℝ) := g x / gd 1 x
  let L (i : Fin k) (x : Fin k → ℝ) :=
    -(Real.log (v i)) / 2 - (x i - m i) ^ 2 / (2 * v i) + (x i) ^ 2 / 2
  have hg (x : Fin k → ℝ) : 0 < g x := shiftedGaussPdf_pos hv x
  have hgm : Measurable g := by
    unfold g shiftedGaussPdf InfoTheory.gaussianPdf1D
    fun_prop
  have hrm : Measurable r := hgm.div (measurable_gd _)
  have hrp (x : Fin k → ℝ) : 0 < r x := div_pos (hg x) (gd_pos zero_lt_one x)
  have hDensity (x : Fin k → ℝ) : gd 1 x * r x = g x := by
    unfold r
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (gd_pos zero_lt_one x).ne']
  have hDensityReal (x : Fin k → ℝ) : (ENNReal.ofReal (gd 1 x)).toReal = gd 1 x :=
    ENNReal.toReal_ofReal (gd_pos zero_lt_one x).le
  have hrI : Integrable r (awgnNoise k 1) := by
    rw [noise_eq zero_lt_one,
      integrable_withDensity_iff_integrable_smul' (measurable_gd (n := k) 1).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [hDensityReal, smul_eq_mul, hDensity] using
      integrable_shiftedGaussPdf (μ := m) hv
  have hrOne : (∫ x, r x ∂awgnNoise k 1) = 1 := by
    rw [noise_eq zero_lt_one,
      integral_withDensity_eq_integral_toReal_smul (measurable_gd (n := k) 1).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [hDensityReal, smul_eq_mul, hDensity] using
      integral_shiftedGaussPdf (μ := m) hv
  have hStd (x : Fin k → ℝ) : gd 1 x = shiftedGaussPdf 0 1 x := by
    simp only [gd, shiftedGaussPdf, Pi.one_apply, Pi.zero_apply, sub_zero]
  have hLog (x : Fin k → ℝ) : Real.log (r x) = ∑ i, L i x := by
    unfold r g
    rw [Real.log_div (hg x).ne' (gd_pos zero_lt_one x).ne', hStd,
      log_shiftedGaussPdf hv x,
      log_shiftedGaussPdf (μ := (0 : Fin k → ℝ)) (v := (1 : Fin k → ℝ)) (fun _ => zero_lt_one) x,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, sub_zero, Pi.one_apply, mul_one, L]
    rw [Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (hv i).ne']
    ring
  have hCenterSq (i : Fin k) : Integrable (fun x : Fin k → ℝ => (x i - m i) ^ 2) μ := by
    have hCenter : MemLp (fun x : Fin k → ℝ => x i - m i) 2 μ :=
      (hX i).sub (memLp_const (m i))
    exact hCenter.integrable_sq
  have hL (i : Fin k) : Integrable (L i) μ :=
    ((integrable_const _).sub ((hCenterSq i).div_const _)).add ((hX i).integrable_sq.div_const _)
  have hLogInt : Integrable (fun x => Real.log (r x)) μ := by
    simp_rw [hLog]
    exact integrable_finsetSum _ fun i _ => hL i
  have hGibbs := (GaussianDhtAffineBridge.integral_log_le_klDiv_add_log hFin hrm
    (fun x => (hrp x).le) hrI (ae_of_all _ hrp) hLogInt).2
  rw [hrOne, Real.log_one, add_zero] at hGibbs
  have hLogValue (i : Fin k) :
      (∫ x, L i x ∂μ) = (∫ x : Fin k → ℝ, (x i) ^ 2 ∂μ) / 2 - 1 / 2 - Real.log (v i) / 2 := by
    unfold L
    have hPart : Integrable
        (fun x : Fin k → ℝ => -Real.log (v i) / 2 - (x i - m i) ^ 2 / (2 * v i)) μ :=
      (integrable_const _).sub ((hCenterSq i).div_const _)
    rw [integral_add hPart ((hX i).integrable_sq.div_const _),
      integral_sub (f := fun _ => -Real.log (v i) / 2) (integrable_const _) ((hCenterSq i).div_const _),
      integral_div, integral_div, integral_const, probReal_univ, one_smul]
    have hVar : (∫ x : Fin k → ℝ, (x i - m i) ^ 2 ∂μ) = v i :=
      (variance_eq_integral (hX i).aemeasurable).symm
    rw [hVar]
    have hVi : v i ≠ 0 := (hv i).ne'
    have hHalf : v i / (2 * v i) = 1 / 2 := by
      rw [mul_comm (2 : ℝ) (v i), ← div_div, div_self hVi]
    rw [hHalf]
    simp only [div_eq_mul_inv, integral_mul_const]
    ring
  simp_rw [hLog] at hGibbs
  rw [integral_finsetSum _ (fun i _ => hL i)] at hGibbs
  simp only [hLogValue, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hGibbs
  rw [← Finset.sum_div, ← Finset.sum_div] at hGibbs
  dsimp only [v] at hGibbs
  unfold sqn
  rw [integral_finsetSum _ (fun i _ => (hX i).integrable_sq)]
  linarith only [hGibbs]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
