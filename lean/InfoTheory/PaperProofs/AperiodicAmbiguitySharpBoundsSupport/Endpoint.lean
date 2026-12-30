module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Jump
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Paired rays have modulus at most that of the real Gaussian. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter MeasureTheory
open Complex (I)
open scoped Topology ComplexConjugate

theorem hyper_mono : MonotoneOn (fun x => cosh x + cos x) (Set.Ici 0) := by
  have h : Monotone (fun x => sinh x - sin x) := by
    have hd (x) := (hasDerivAt_sinh x).sub (hasDerivAt_sin x)
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    exact sub_nonneg.mpr ((cos_le_one _).trans (one_le_cosh _))
  have hd (x) := (hasDerivAt_cosh x).add (hasDerivAt_cos x)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (show Continuous (fun x => cosh x + cos x) by fun_prop).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  erw [(hd x).deriv]
  simpa [sub_eq_add_neg] using h (show 0 ≤ x from interior_subset hx)

theorem hyper_abs (x : ℝ) : cosh |x| + cos |x| = cosh x + cos x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,cosh_neg,cos_neg]

theorem hyper_norm (z : ℂ) : 2 * ‖Complex.cosh z‖^2 = cosh (2*z.re) + cos (2*z.im) := by
  have hh : z + conj z = ↑(2*z.re : ℝ) := by apply Complex.ext <;> simp; ring
  have ht : z - conj z = ↑(2*z.im : ℝ)*I := by apply Complex.ext <;> simp; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow, ← Complex.mul_conj',
    Complex.ofReal_add,Complex.ofReal_cosh,Complex.ofReal_cos,← Complex.cosh_mul_I,← hh,← ht,
    Complex.cosh_add,Complex.cosh_sub,Complex.cosh_conj]
  ring

theorem hyper_contract (z : ℂ) (hz : z.im = -z.re) {s : ℝ} (h : |s| ≤ 1) :
    ‖Complex.cosh (s*z)‖ ≤ ‖Complex.cosh z‖ := by
  have hh : |2*(s*z).re| ≤ |2*z.re| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,
      mul_left_comm,abs_mul s]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  have ht := hyper_mono (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _)) hh
  have he : (s*z).im = -(s*z).re := by simp [hz]
  dsimp only at ht
  rw [hyper_abs,hyper_abs] at ht
  have h1 := hyper_norm (s*z)
  have h2 := hyper_norm z
  rw [he,mul_neg,cos_neg] at h1
  rw [hz,mul_neg,cos_neg] at h2
  nlinarith [norm_nonneg (Complex.cosh z)]

theorem exp_pair (z : ℂ) (s : ℂ) :
    Complex.exp (s*z) + Complex.exp ((1-s)*z) =
    Complex.exp (z/2) * (2*Complex.cosh ((2*s-1)*(z/2))) := by
  rw [Complex.two_cosh,mul_add,← Complex.exp_add,← Complex.exp_add]
  congr 2 <;> ring

theorem mr_pair (x s t : ℝ) :
    (mr x s t + mr x s (-t)) * (1 + Complex.exp (raySlope*t)) =
      amp x 0 t * (Complex.exp (s*(raySlope*t)) + Complex.exp ((1-s)*(raySlope*t))) := by
  rw [add_mul,mr,mr,div_mul_cancel₀ _ (mr_ne _), ← mul_div_right_comm]
  rw [show 1 + Complex.exp (raySlope*↑(-t)) = (1 + Complex.exp (raySlope*t)) / Complex.exp (raySlope*t) by
    rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg,add_div,div_self (Complex.exp_ne_zero _),
      one_div,add_comm]]
  rw [div_div_eq_mul_div,mul_right_comm, mul_div_cancel_right₀ _ (mr_ne _)]
  rw [mul_add]
  congr 1
  · unfold amp; rw [← Complex.exp_add]; congr 1;push_cast;ring
  unfold amp; rw [← Complex.exp_add,← Complex.exp_add];congr 1;push_cast;ring

theorem mr_pair_norm (x t : ℝ) {s : ℝ} (hs : |2*s-1| ≤ 1) :
    ‖mr x s t + mr x s (-t)‖ ≤ ‖amp x 0 t‖ := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (mr_ne t))
  rw [← norm_mul,mr_pair,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_pair,show 1 + Complex.exp (raySlope*t) = Complex.exp (0*(raySlope*t)) +
      Complex.exp ((1-0)*(raySlope*t)) by simp,exp_pair]
  simp only [mul_zero,zero_sub,neg_mul,one_mul,Complex.cosh_neg,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : (raySlope*t/2).im = -(raySlope*t/2).re := by simp [raySlope,ray];ring
  simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one] using
    hyper_contract _ h hs

theorem amp_integrable {x : ℝ} (hx : 0 < x) (s : ℝ) :
    Integrable (fun t : ℝ => amp x s t) := by
  have hp : 0 < (((π*x/8 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  simpa only [amp,add_zero] using integrable_cexp_quadratic hp (raySlope*s) 0

theorem amp_gaussian {x : ℝ} (hx : 0 < x) : (∫ t : ℝ, ‖amp x 0 t‖) = √(8/x) := by
  have he (t : ℝ) : ‖amp x 0 t‖ = exp (-(π*x/8)*t^2) := by
    simp [amp,Complex.norm_exp,sq]
  simp_rw [he]
  rw [integral_gaussian]
  congr 1
  have := pi_pos
  field_simp

theorem norm_scale {x : ℝ} (hx : 0 < x) :
    ‖I*ray‖ * √(8/x) = 1/√x := by
  have h : ‖ray‖^2 = 1/8 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [ray]
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,h,sq_sqrt (by positivity),div_pow,sq_sqrt hx.le]
  ring

theorem endpoint_bound {x s : ℝ} (hx : 0 < x) (hs : |2*s-1| ≤ 1) :
    ‖I*ray‖ * ‖Jm x s‖ ≤ (1/√x)/2 := by
  have hi := mr_integrable hx s
  have hn : Integrable (fun t => mr x s (-t)) := hi.comp_neg
  have ht : ‖Jm x s + Jm x s‖ ≤ √(8/x) := by
    have hh := integral_mono (hi.add hn).norm (amp_integrable hx 0).norm
      (fun t => mr_pair_norm x t hs)
    have h := (norm_integral_le_integral_norm (fun t => mr x s t + mr x s (-t))).trans hh
    rw [integral_add hi hn,integral_neg_eq_self,amp_gaussian hx] at h
    exact h
  rw [← norm_scale hx,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← two_mul,norm_mul,Complex.norm_ofNat] at ht
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
