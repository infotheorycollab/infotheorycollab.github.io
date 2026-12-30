module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Translate
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Primal

/-! # The explicit separation of the nonnegative-factor cone -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def eps := width^2/160
def adjust (x : ℝ) := acor sine x + (-eps)*acor parabola x +
  eps * bump (acor parabola) (2*π) x
def adjusted (w : ℝ) := power sine w + (-eps)*power parabola w +
  eps * (cos (-2*π*(2*π)*w)*power parabola w)

theorem adjust_kernel : Kernel adjust adjusted :=
  ((acor_kernel sine_cont sine_compact).add (par_kernel.scale (-eps))).add
    ((par_kernel.bump_kernel (2*π)).scale eps)

theorem adjust_mass : (∫ x, adjust x) = 1 := by
  unfold adjust
  have hi : Integrable (fun x => acor sine x+(-eps)*acor parabola x) :=
    sine_dual.int.add (par_kernel.int.const_mul _)
  rw [integral_add hi ((par_kernel.bump_kernel _).int.const_mul _),
    integral_add sine_dual.int (par_kernel.int.const_mul _),integral_const_mul,integral_const_mul,
    sine_dual.mass,bump_mass par_kernel.int]
  ring

theorem near_sine {x : ℝ} (hx : |x| ≤ 2*width) : 1/4 ≤ acor sine x := by
  norm_num [width] at hx
  have hp : |x| ≤ π := by linarith [pi_gt_d2]
  have hc : 9/10 ≤ cos x := by
    nlinarith [one_sub_sq_div_two_le_cos (x := x),sq_abs x,abs_nonneg x]
  rw [sine_profile,ite_eq_left hp]
  have h := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) hp
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp),pi_gt_d2]

theorem adjust_pos (x : ℝ) : 0 ≤ adjust x := by
  have he : 0 ≤ eps := by unfold eps;positivity
  apply add_nonneg _ (mul_nonneg he (bump_pos (acor_positive par_pos) _ _))
  rcases le_or_gt |x| (2*width) with h|h
  · have hu := acor_bounded (square_compact par_cont par_compact) x
    rw [par_square] at hu
    norm_num [eps,width]
    linarith [near_sine h]
  rw [par_support h,mul_zero,add_zero]
  exact sine_dual.pos x

theorem phase_loss (ξ : ℝ) : 1-cos (2*π*ξ) = 8*sin (π*ξ/2)^2*cos (π*ξ/2)^2 := by
  rw [show 2*π*ξ = 2*(π*ξ) by ring,cos_two_mul',
    show cos (π*ξ)^2 = 1-sin (π*ξ)^2 by linarith [sin_sq_add_cos_sq (π*ξ)],
    show sin (π*ξ) = 2*sin (π*ξ/2)*cos (π*ξ/2) by rw [← sin_two_mul];ring_nf]
  ring

theorem adjust_freq (w : ℝ) : 0 ≤ adjusted w := by
  obtain ⟨ξ,rfl⟩ : ∃ ξ, w = cyc ξ := ⟨ang w,(cyc_ang _).symm⟩
  have h : adjusted (cyc ξ) = power sine (cyc ξ) *
      (1 - eps*8*sin (π*ξ/2)^2*((1-ξ^2)^2 * power parabola (cyc ξ))) := by
    rw [adjusted,show -2*π*(2*π)*cyc ξ = -(2*π*ξ) by unfold cyc;field_simp,cos_neg,
      show cos (2*π*ξ) = 1-8*sin (π*ξ/2)^2*cos (π*ξ/2)^2 by linarith [phase_loss ξ],
      ← power_sine]
    ring
  rw [h]
  refine mul_nonneg (show 0 ≤ power sine (cyc ξ) from sq_nonneg _) (sub_nonneg.mpr ?_)
  have he : 0 ≤ eps := by unfold eps;positivity
  apply (mul_le_mul_of_nonneg_left (par_cap ξ) (by positivity : 0 ≤ eps*8*sin (π*ξ/2)^2)).trans
  have hs : sin (π*ξ/2)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (π*ξ/2),sq_nonneg (cos (π*ξ/2))]
  norm_num [eps,width]
  linarith

theorem adjust_dual : Dual adjust adjusted where
  toPair := adjust_kernel.toPair
  pos := adjust_pos
  freq := adjust_freq
  mass := adjust_mass
  finite := adjust_kernel.finite

def par_bound := π-width^2/160*(64/15*width+64/35*width^3-64*π/9*width^2)

theorem adjust_cost : cost adjust = par_bound := by
  have hu : 2*width < 2*π := by norm_num [width];linarith [pi_gt_d2]
  have he : bump (acor parabola) (2*π) 0 = 0 := by
    simp [bump,acor_even,par_support (x := 2*π) (hu.trans_le (le_abs_self _))]
  have hm := far_moment par_kernel (y := 2*π)
    (fun x h => par_support (hu.trans ((le_abs_self _).trans_lt h)))
  rw [acor_mass par_int,par_mass,abs_of_pos (by positivity : 0 < 2*π)] at hm
  let K := acor_kernel sine_cont sine_compact
  unfold cost adjust
  rw [moment_add (K.add (par_kernel.scale _)) ((par_kernel.bump_kernel _).scale _),
    moment_add K (par_kernel.scale _),moment_mul,moment_mul,hm,par_moment,he,par_square]
  have h := sine_cost
  unfold cost at h
  unfold par_bound eps width
  linarith only [h]

theorem Dual.upper {f F : ℝ → ℝ} (hf : Dual f F) : dStar ≤ cost f := by
  rw [← extremal.2.2.2.1]
  apply csInf_le _ (show cost f ∈ {d | dual d} from ⟨f,F,hf,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨g,G,hg,rfl⟩
  obtain ⟨_,u,U,hu,_⟩ := zero_primal
  exact weak hu hg

theorem Primal.lower {g G : ℝ → ℝ} {d : ℝ} (hg : Primal d g G) : d ≤ dStar := by
  rw [← extremal.2.2.2.1]
  apply le_csInf dual_ne
  rintro _ ⟨f,F,hf,rfl⟩
  exact weak hg hf

/-- Theorem 2(c). -/
theorem parabola_bound :
    dStar ≤ par_bound ∧ par_bound < π-0.000020182 ∧ π-0.000020182 < 3.1415725 := by
  refine ⟨adjust_cost ▸ adjust_dual.upper,?_,?_⟩
  · unfold par_bound width
    linarith [pi_lt_d20]
  linarith [pi_lt_d20]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
