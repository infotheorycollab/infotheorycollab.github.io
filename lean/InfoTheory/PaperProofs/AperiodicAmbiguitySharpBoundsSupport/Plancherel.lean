module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Translation

/-! L² convolution bound on arbitrary supports. The pairing is written
in its weak form, integrating against translations of the second signal. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real MeasureTheory FourierTransform

def pairing (f : Signals) := ∫ t, (extended t : ℂ) * inner ℂ f (shiftL2 t f)

theorem extended_integrable : Integrable (fun t => (extended t : ℂ)) := by
  apply (Complex.continuous_ofReal.comp extended_continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Set.Icc (-1 : ℝ) 1)
  intro t ht
  exact Set.Ioo_subset_Icc_self (abs_lt.mp (lt_of_not_ge fun h =>
    ht (by simp [extended_vanish h])))

def integrand (f : Signals) (t x : ℝ) :=
  ((extended t : ℂ)*plane t x) * inner ℂ (f x) (f x)

theorem product_integrable (f : Signals) :
    Integrable (Function.uncurry (integrand f)) (volume.prod volume) := by
  have hg := L2.integrable_inner (𝕜 := ℂ) f f
  apply (extended_integrable.mul_prod hg).mono
  · have hc : Continuous (fun p : ℝ × ℝ => (extended p.1 : ℂ)*plane p.1 p.2) := by
      unfold extended plane
      fun_prop
    exact hc.aestronglyMeasurable.mul
      (((Lp.stronglyMeasurable f).inner (Lp.stronglyMeasurable f)).comp_measurable measurable_snd).aestronglyMeasurable
  · filter_upwards with p
    simp [Function.uncurry,integrand,plane_norm]

theorem pairing_symbol (f : Signals) :
    pairing f = ∫ x : ℝ, angular (2*π*x) * inner ℂ (𝓕 f x) (𝓕 f x) := by
  calc
    _ = ∫ t, ∫ x, integrand (𝓕 f) t x := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← Lp.inner_fourier_eq, shift_fourier, L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(plane_mem t (𝓕 f)).coeFn_toLp] with x hx
      unfold planeL2
      rw [hx,← smul_eq_mul (plane t x),inner_smul_right]
      simp [integrand,mul_assoc]
    _ = _ := by
      rw [integral_integral_swap (product_integrable (𝓕 f))]
      exact integral_congr_ae (ae_of_all _ fun x => integral_mul_const _ _)

theorem convolution_bound (f : Signals) : (pairing f).re ≤ 4/π^2 * ‖f‖^2 := by
  let g := 𝓕 f
  have hi : Integrable (fun x => angular (2*π*x) * inner ℂ (g x) (g x)) := by
    refine (product_integrable g).integral_prod_right.congr ?_
    exact ae_of_all _ fun x => integral_mul_const (inner ℂ (g x) (g x)) (fun t => (extended t : ℂ)*plane t x)
  have hg := L2.integrable_inner (𝕜 := ℂ) g g
  have he : (∫ x, (inner ℂ (g x) (g x)).re) = ‖f‖^2 := by
    erw [integral_re hg,← L2.inner_def,inner_self_eq_norm_sq_to_K]
    simp [g,← Complex.ofReal_pow]
  have hre : (∫ x, (angular (2*π*x) * inner ℂ (g x) (g x)).re) =
      (∫ x, angular (2*π*x) * inner ℂ (g x) (g x)).re := integral_re hi
  rw [pairing_symbol,← hre,← he,← integral_const_mul]
  apply integral_mono hi.re (hg.re.const_mul _)
  intro x
  change (angular (2*π*x)*inner ℂ (g x) (g x)).re ≤ 4/π^2*(inner ℂ (g x) (g x)).re
  simp only [angular_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_right (cosine_max.2 _)
  simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
