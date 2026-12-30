module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Cone
/-! # Fourier transform and quadratic zeros of the sine profile -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def cyc (ξ : ℝ) := ξ/(2*π)
def ang (w : ℝ) := 2*π*w

theorem cyc_ang (w : ℝ) : cyc (ang w) = w := by
  unfold cyc ang
  field_simp

theorem ang_cyc (ξ : ℝ) : ang (cyc ξ) = ξ := by
  unfold cyc ang
  field_simp

theorem spec_eq {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    spec f (cyc ξ) = ∫ x, cos (ξ*x) * f x := by
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(-2 * π * x * cyc ξ) * Complex.I) • cm f x) := by
    apply (cInt hf).bdd_mul (c := 1) (by fun_prop)
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  rw [spec,Real.fourier_real_eq_integral_exp_smul]
  change RCLike.re (_ : ℂ) = _
  rw [← integral_re hi]
  have h (x : ℝ) : -2*π*x*cyc ξ = -(ξ*x) := by unfold cyc;field_simp
  simp only [RCLike.re_to_complex,cm,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,h,cos_neg]

theorem spec_interval {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) (ξ : ℝ) :
    spec ((Icc a b).indicator f) (cyc ξ) = ∫ x in a..b, cos (ξ*x) * f x := by
  rw [spec_eq ((hf.integrableOn_Icc).integrable_indicator measurableSet_Icc),
    intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  simp only [indicator]
  apply integral_congr_ae
  filter_upwards with x
  split <;> simp

theorem power_spec {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (w : ℝ) :
    power f w = spec f w ^ 2 := by
  rw [power,real_spec hf]
  simp [cm,sq_abs]

def centered := (Icc (-(π/2)) (π/2)).indicator (fun x => cos x/2)

theorem sine_centered : sine = fun x => centered (x-π/2) := by
  funext x
  have h : x-π/2 ∈ Icc (-(π/2)) (π/2) ↔ x ∈ Icc 0 π := by
    simp only [mem_Icc]
    constructor <;> intro hh <;> constructor <;> linarith
  simp only [sine,centered,indicator,h,cos_sub_pi_div_two]

theorem centered_even (x : ℝ) : centered (-x) = centered x := by
  have h : -x ∈ Icc (-(π/2)) (π/2) ↔ x ∈ Icc (-(π/2)) (π/2) := by
    simp only [mem_Icc]
    constructor <;> intro hh <;> constructor <;> linarith
  simp only [centered,indicator,h,cos_neg]

theorem centered_spec (ξ : ℝ) :
    (1-ξ^2)*spec centered (cyc ξ) = cos (π*ξ/2) := by
  let F (x : ℝ) := (sin x * cos (ξ*x) - ξ*cos x*sin (ξ*x))/2
  have hd (x : ℝ) : HasDerivAt F ((1-ξ^2)*(cos (ξ*x)*(cos x/2))) x := by
    have hx := (hasDerivAt_id' x).const_mul ξ
    convert (((Real.hasDerivAt_sin x).mul hx.cos).sub
      (((Real.hasDerivAt_cos x).const_mul ξ).mul hx.sin)).div_const (2:ℝ) using 1
    ring
  rw [centered,spec_interval (by linarith [pi_pos]) (by fun_prop),← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
      ((show Continuous (fun x => (1-ξ^2)*(cos (ξ*x)*(cos x/2))) by fun_prop).intervalIntegrable _ _)]
  simp only [F,sin_neg,cos_neg,cos_pi_div_two,sin_pi_div_two,mul_neg,
    show ξ*(π/2) = π*ξ/2 by ring]
  ring

theorem power_sine (ξ : ℝ) :
    power sine (cyc ξ) * (1-ξ^2)^2 = cos (π*ξ/2)^2 := by
  rw [sine_centered,power,ft_shift,norm_mul,phase_norm,one_mul,← power, power_spec centered_even,
    mul_comm,← mul_pow,centered_spec]

theorem sine_fourier {ξ : ℝ} (h : 1-ξ^2 ≠ 0) :
    power sine (cyc ξ) = (cos (π*ξ/2)/(1-ξ^2))^2 := by
  rw [div_pow,eq_div_iff (pow_ne_zero _ h),power_sine]

theorem sine_contact {ξ : ℝ} (h : ξ^2 = 1) :
    power sine (cyc ξ) = (π/4)^2 := by
  have hi (x : ℝ) : cos (ξ*x)*(cos x/2) = (cos x)^2/2 := by
    rcases sq_eq_one_iff.mp h with hξ|hξ <;> simp [hξ,sq]; all_goals ring
  rw [sine_centered,power,ft_shift,norm_mul,phase_norm,one_mul,← power,power_spec centered_even,
    centered,spec_interval (by linarith [pi_pos]) (by fun_prop)]
  simp_rw [hi]
  rw [intervalIntegral.integral_div,integral_cos_sq]
  simp only [sin_neg,cos_neg,cos_pi_div_two,sin_pi_div_two]
  ring

/-- A square with a simple vanishing factor, locally. -/
def DoubleZero (f : ℝ → ℝ) (x : ℝ) :=
  ∃ g : ℝ → ℝ, ∃ d : ℝ, g x = 0 ∧ d ≠ 0 ∧ HasDerivAt g d x ∧
    ∀ᶠ y in 𝓝 x, f y = (g y)^2

theorem sine_double {k : ℝ} (hk : 1 < k^2) (hc : cos (π*k/2) = 0) :
    DoubleZero (fun ξ => power sine (cyc ξ)) k := by
  have hn : 1-k^2 ≠ 0 := sub_ne_zero.mpr hk.ne
  have hs : sin (π*k/2) ≠ 0 := by
    intro h
    have he := sin_sq_add_cos_sq (π*k/2)
    rw [h,hc] at he
    norm_num at he
  have hd := (((hasDerivAt_id' k).const_mul π).div_const (2:ℝ)).cos.div
    (((hasDerivAt_id' k).pow 2).const_sub (1:ℝ)) hn
  refine ⟨fun x => cos (π*x/2)/(1-x^2),_,by simp [hc],?_,hd,?_⟩
  · simp only [hc,zero_mul,sub_zero,mul_one]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs)
      (div_ne_zero pi_pos.ne' (by norm_num))) hn) (pow_ne_zero _ hn)
  have he : Continuous (fun x : ℝ => 1-x^2) := by fun_prop
  filter_upwards [he.continuousAt.eventually_ne hn] with ξ h
  exact sine_fourier h

theorem odd_cos (n : ℤ) : cos (π*(2*n+1)/2) = 0 := by
  rw [show π*(2*n+1)/2 = π/2+n*π by ring,cos_add_int_mul_pi,cos_pi_div_two,mul_zero]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
