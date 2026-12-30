module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Perturb
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-! # Real Gaussian atoms and their modulation -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def bell (s x : ℝ) := exp (-(s*x)^2/2)
def decay (s ξ : ℝ) := exp (-(ξ/s)^2/2)
def osc (s w x : ℝ) := bell s x*cos (w*x)

variable {s : ℝ}

theorem bell_int (h : 0 < s) : Integrable (bell s) := by
  have he (x : ℝ) : bell s x = exp (-(s^2/2)*x^2) := by rw [bell];congr 1;ring
  rw [funext he]
  exact integrable_exp_neg_mul_sq (by positivity)

theorem bell_vanish (h : 0 < s) : Tendsto (bell s) (cocompact ℝ) (𝓝 0) := by
  have ht := (tendsto_norm_cocompact_atTop (E := ℝ)).atTop_mul_atTop₀
    (tendsto_norm_cocompact_atTop (E := ℝ))
  have he := ht.const_mul_atTop_of_neg (by exact neg_neg_of_pos (by positivity) : -(s^2/2) < 0)
  apply (Real.tendsto_exp_atBot.comp he).congr
  intro x
  simp only [Function.comp_apply,Real.norm_eq_abs,← sq,sq_abs,bell]
  congr 1
  ring

theorem bell_ft (h : 0 < s) :
    𝓕 (cm (bell s)) = cm (fun u => √(2*π)/s*decay s (ang u)) := by
  funext u
  let b := s^2/2
  have hb : 0 < b := by unfold b;positivity
  have hi : 0 < (b:ℂ).re := hb
  have he (x : ℝ) : Complex.exp (↑(-2*π*x*u)*Complex.I) • cm (bell s) x =
      Complex.exp (Complex.I*(-(ang u:ℂ))*x)*Complex.exp (-(b:ℂ)*x^2) := by
    simp only [cm,bell,smul_eq_mul,Complex.ofReal_exp]
    congr 2 <;> simp only [b,ang] <;> push_cast <;> ring
  have hr : √(2*π)/s = √(π/b) := by
    rw [show π/b = 2*π/s^2 by unfold b;ring,Real.sqrt_div (by positivity),Real.sqrt_sq h.le]
  have hu : -(ang u/s)^2/2 = -((-ang u)^2)/(4*b) := by unfold b;ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [fourierIntegral_gaussian hi,cm,hr,decay,hu,Real.sqrt_eq_rpow,
    Complex.ofReal_mul,Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem bell_pair (h : 0 < s) :
    Pair (bell s) (fun u => √(2*π)/s*decay s (ang u)) where
  cont := by unfold bell;fun_prop
  vanish := bell_vanish h
  even := by simp [bell]
  int := bell_int h
  ft := bell_ft h

theorem bell_spec (h : 0 < s) (ξ : ℝ) :
    (∫ x, cos (ξ*x)*bell s x) = √(2*π)/s*decay s ξ := by
  rw [← spec_eq (bell_int h),spec,bell_ft h,cm,ang_cyc,Complex.ofReal_re]

theorem Pair.scaled {f F : ℝ → ℝ} (hf : Pair f F) (c : ℝ) :
    Pair (fun x => c*f x) (fun w => c*F w) where
  cont := continuous_const.mul hf.cont
  vanish := by simpa using hf.vanish.const_mul c
  even x := by rw [hf.even]
  int := hf.int.const_mul _
  ft := by rw [raw_scale,hf.ft];funext x;simp [cm]

theorem normal_pair (h : 0 < s) :
    Pair (fun x => s/√(2*π)*bell s x) (fun u => decay s (ang u)) := by
  have he (x : ℝ) : s/√(2*π)*(√(2*π)/s*decay s (ang x)) = decay s (ang x) := by field_simp
  simpa only [he] using (bell_pair h).scaled (s/√(2*π))

theorem osc_int (h : 0 < s) (w : ℝ) : Integrable (osc s w) :=
  (bell_int h).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)

theorem osc_even (s w x : ℝ) : osc s w (-x) = osc s w x := by simp [osc,bell]

theorem osc_spec (h : 0 < s) (w ξ : ℝ) :
    spec (osc s w) (cyc ξ) = √(π/2)/s*(decay s (ξ-w)+decay s (ξ+w)) := by
  have hi (t : ℝ) : Integrable (fun x => cos (t*x)*bell s x) :=
    (bell_int h).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  have he (x : ℝ) : cos (ξ*x)*osc s w x = 1/2*(cos ((ξ-w)*x)*bell s x+
      cos ((ξ+w)*x)*bell s x) := by
    rw [osc,sub_mul,add_mul,cos_sub,cos_add]
    ring
  have hh : √(π/2) = √(2*π)/2 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [show π/2 = 2*π/2^2 by ring,Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num)]
  rw [spec_eq (osc_int h w)]
  simp_rw [he]
  rw [integral_const_mul,integral_add (hi _) (hi _),bell_spec h,bell_spec h,hh]
  ring

theorem osc_pair (h : 0 < s) (w : ℝ) :
    Pair (osc s w) (fun u => √(π/2)/s*(decay s (ang u-w)+decay s (ang u+w))) where
  cont := by unfold osc bell;fun_prop
  vanish := by
    refine squeeze_zero_norm (fun x => ?_) (bell_vanish h)
    rw [Real.norm_eq_abs,osc,abs_mul,abs_of_nonneg (by unfold bell;positivity : 0 ≤ bell s x)]
    exact mul_le_of_le_one_right (by unfold bell;positivity) (abs_cos_le_one _)
  even := osc_even _ _
  int := osc_int h w
  ft := by
    rw [real_spec (osc_even _ _)]
    funext u
    have he := osc_spec h w (ang u)
    rw [cyc_ang] at he
    rw [cm,cm,he]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
