module
public import Mathlib.Analysis.Real.Pi.Bounds
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Residue
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Gauss
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! A scaled steepest-descent parameterization. The strip has height two,
and the Gaussian parameter x occurs only in the exponent. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter MeasureTheory
open Complex (I)
open scoped Topology

def ray : ℂ := (1-I)/4
def raySlope : ℂ := 2*π*ray
def mid : ℂ := -1+I

theorem B_re (z : ℂ) : (raySlope*z).re = π/2 * (z.re+z.im) := by
  simp [raySlope,ray]
  ring

theorem B_mid : raySlope*mid = π*I := by
  unfold raySlope mid ray
  linear_combination -π/2 * Complex.I_sq

theorem B_nonzero : raySlope ≠ 0 := by
  intro h
  have hh := B_mid
  rw [h,zero_mul] at hh
  exact mul_ne_zero (show (π:ℂ) ≠ 0 by exact_mod_cast pi_ne_zero) Complex.I_ne_zero hh.symm

def amp (x s : ℝ) (z : ℂ) := Complex.exp (-(π*x/8 : ℝ)*z^2+raySlope*s*z)
def poleDenom (z : ℂ) := 1 - Complex.exp (raySlope*z)
def mr (x s : ℝ) (t : ℝ) := amp x s t / (1 + Complex.exp (raySlope*t))
def Jm (x s : ℝ) := ∫ t, mr x s t

theorem denom_ne (z : ℂ) (hz : z ∈ Strip) (hne : z ≠ 0) : poleDenom z ≠ 0 := by
  intro he
  unfold poleDenom at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he).symm
  have h : z = 2*k*mid := by
    apply mul_left_cancel₀ B_nonzero
    rw [hk, mul_left_comm raySlope,B_mid]
    ring
  have hz' : |z.im| ≤ 1 := hz
  rw [h] at hz'
  simp [mid] at hz'
  have hk0 : k = 0 := by
    have hh : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := by constructor <;> linarith [le_abs_self (k:ℝ),neg_le_abs (k:ℝ)]
    have h' : (-1 : ℤ) < k ∧ k < 1 := by exact_mod_cast hh
    omega
  apply hne
  simp [h,hk0]

theorem half_lower {z : ℂ} (h : 1 ≤ |z.re|) :
    (1/2:ℝ) ≤ ‖1 - Complex.exp z‖ ∧ (1/2:ℝ) ≤ ‖1 + Complex.exp z‖ := by
  have he := abs_norm_sub_norm_le 1 (Complex.exp z)
  have he' := abs_norm_sub_norm_le 1 (-Complex.exp z)
  rw [norm_neg,sub_neg_eq_add] at he'
  suffices (1/2:ℝ) ≤ |‖(1:ℂ)‖ - ‖Complex.exp z‖| from ⟨this.trans he,this.trans he'⟩
  rw [norm_one,Complex.norm_exp]
  rcases le_abs.mp h with h|h
  · apply le_trans _ (neg_le_abs _)
    linarith [add_one_le_exp z.re]
  apply le_trans _ (le_abs_self _)
  have ht : exp z.re ≤ 1/2 := by
    rw [← neg_neg z.re,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (-z.re)])
  linarith

theorem mr_den (t : ℝ) : (1/2:ℝ) ≤ ‖1 + Complex.exp (raySlope*t)‖ := by
  by_cases h : 1 ≤ |(raySlope*t).re|
  · exact (half_lower h).2
  have he : (raySlope*t).im = -(raySlope*t).re := by
    simp [raySlope,ray]
    ring
  have hp : 0 ≤ cos (raySlope*t).im := by
    rw [he,cos_neg]
    exact cos_nonneg_of_mem_Icc (by
      have hf := abs_lt.mp (lt_of_not_ge h)
      exact ⟨by linarith [pi_gt_d2],by linarith [pi_gt_d2]⟩)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re,Complex.exp_re]
  linarith [mul_nonneg (exp_pos (raySlope*t).re).le hp]

theorem mr_ne (t : ℝ) : 1 + Complex.exp (raySlope*t) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (mr_den t))

theorem mr_integrable {x : ℝ} (hx : 0 < x) (s : ℝ) : Integrable (mr x s) := by
  have ha : Integrable (fun t : ℝ => amp x s t) := by
    have hp : 0 < (((π*x/8 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    simpa only [amp,add_zero] using integrable_cexp_quadratic hp (raySlope*s) 0
  have hc : Continuous (mr x s) := by
    unfold mr amp; apply Continuous.div _ _ mr_ne <;> fun_prop
  apply (ha.norm.const_mul (2:ℝ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [mr,norm_div,div_le_iff₀ (norm_pos_iff.mpr (mr_ne t))]
    nlinarith [mul_le_mul_of_nonneg_left (mr_den t) (norm_nonneg (amp x s t))]

theorem amp_center (x s : ℝ) (w : ℂ) :
    amp x s (w+mid) = ph (x/8+s/2) * amp x (s+x/2) w := by
  unfold amp ph raySlope ray mid
  rw [← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-π*x/8 - π*s/2) * Complex.I_sq

theorem amp_upper (x s : ℝ) (t : ℝ) :
    amp x s (t+2*mid) = ph (x/2+s) * amp x (s+x) t := by
  unfold amp ph raySlope ray mid
  rw [← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-π*x/2 - π*s) * Complex.I_sq

theorem amp_decay {x : ℝ} (hx : 0 < x) (s : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, |z.re| = R → z ∈ Strip → ‖amp x s z‖ ≤ 1/R := by
  have hx' : 0 < π*x/8 := by positivity
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ((1+π*x/8+π*|s|)/(π*x/8))] with R hR hL
  intro z hz hs
  have hh : |z.im| ≤ 1 := hs
  have hm : |s*(z.re+z.im)| ≤ |s| *(2*R) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have h : (-(↑(π*x/8 : ℝ) : ℂ)*z^2+raySlope*s*z).re ≤ -R := by
    rw [mul_right_comm raySlope,Complex.add_re, Complex.mul_re _ (s:ℂ),Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,B_re]
    simp only [sq,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im, neg_zero,zero_mul,sub_zero]
    have h1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hm) pi_pos.le
    have h2 : z.re*z.re = R^2 := by rw [← hz,sq_abs,sq]
    have h3 : z.im*z.im ≤ R := by nlinarith [abs_le.mp hh |>.1, abs_le.mp hh |>.2]
    have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx').mp hL) (by linarith : 0 ≤ R)
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left h3 hx'.le]
  rw [amp,Complex.norm_exp]
  apply le_trans (exp_le_exp.mpr h)
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp R])

def mc (x s : ℝ) (z : ℂ) := amp x s (z+mid) / poleDenom z

theorem mc_decay {x : ℝ} (hx : 0 < x) (s : ℝ) : StripDecay (mc x s) := by
  refine ⟨2,?_⟩
  filter_upwards [amp_decay hx (s+x/2),eventually_ge_atTop 2] with R hR hR'
  intro z hz hs
  have h : 1 ≤ |(raySlope*z).re| := by
    have hh : |z.im| ≤ 1 := hs
    have hi : 1 ≤ |z.re+z.im| := by
      have hhx27 := abs_add_le (z.re+z.im) (-z.im)
      rw [add_neg_cancel_right,abs_neg] at hhx27
      linarith
    rw [B_re,abs_mul,abs_of_pos (show 0 < π/2 by positivity)]
    nlinarith [pi_gt_d2]
  have hd : 1/2 ≤ ‖poleDenom z‖ := (half_lower h).1
  rw [mc,amp_center,norm_div,norm_mul,ph_norm,one_mul]
  have hR0 : 0 < R := by linarith
  rw [div_le_iff₀ (by linarith : 0 < ‖poleDenom z‖)]
  exact (hR z hz hs).trans (by rw [div_mul_eq_mul_div];gcongr;linarith)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
