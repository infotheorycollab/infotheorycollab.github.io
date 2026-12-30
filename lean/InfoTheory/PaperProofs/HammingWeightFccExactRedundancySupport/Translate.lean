module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Ripple
/-! # Symmetric translation of compact Fourier kernels -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Complex Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

variable {f g F G : ℝ → ℝ}

def bump (f : ℝ → ℝ) (y x : ℝ) := 1/2*(f (x-y)+f (x-(-y)))

theorem Kernel.translate (hf : Kernel f F) (y : ℝ) : HasCompactSupport (fun x => f (x-y)) := by
  simp only [sub_eq_add_neg]
  exact hf.supp.comp_homeomorph (Homeomorph.addRight (-y))

theorem Kernel.bump_kernel (hf : Kernel f F) (y : ℝ) :
    Kernel (bump f y) (fun w => Real.cos (-2*π*y*w)*F w) := by
  have hc : Continuous (bump f y) :=
    continuous_const.mul ((hf.cont.comp (continuous_id.sub continuous_const)).add
      (hf.cont.comp (continuous_id.sub continuous_const)))
  have hs : HasCompactSupport (bump f y) := HasCompactSupport.mul_left (f := fun _ => 1/2)
    ((hf.translate y).add (hf.translate (-y)))
  refine ⟨⟨hc,vanish_compact hs,?_,hc.integrable_of_hasCompactSupport hs,?_⟩,hs,?_⟩
  · intro x
    simp only [bump,show -x-y = -(x-(-y)) by ring,show -x-(-y) = -(x-y) by ring,
      hf.even,add_comm]
  · funext w
    unfold bump
    rw [raw_scale,raw_add (hf.int.comp_sub_right y) (hf.int.comp_sub_right (-y))]
    dsimp only
    rw [ft_shift f y w,ft_shift f (-y) w,hf.ft,← add_mul,
      ← mul_assoc,ofReal_div,ofReal_one,ofReal_ofNat,phase_sym]
    simp [cm]
  · exact hf.hat.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun w => Real.abs_cos_le_one _)

theorem bump_mass (hf : Integrable f) (y : ℝ) :
    (∫ x, bump f y x) = ∫ x, f x := by
  unfold bump
  rw [integral_const_mul,integral_add (hf.comp_sub_right y) (hf.comp_sub_right (-y)),
    integral_sub_right_eq_self,integral_sub_right_eq_self]
  ring

theorem bump_pos (hp : ∀ x, 0 ≤ f x) (y x : ℝ) : 0 ≤ bump f y x :=
  mul_nonneg (by norm_num) (add_nonneg (hp _) (hp _))

theorem Kernel.finite (hf : Kernel f F) : Integrable (fun x => |x| * f x) :=
  moment_compact hf.cont hf.supp

theorem moment_add (hf : Kernel f F) (hg : Kernel g G) :
    moment (fun x => f x+g x) = moment f+moment g := by
  unfold moment
  simp_rw [mul_add]
  rw [integral_add hf.finite hg.finite]

theorem bump_moment (hf : Kernel f F) (y : ℝ) :
    moment (bump f y) = ∫ x, max |x| |y| * f x := by
  have hi (t : ℝ) : Integrable (fun x => |x| * f (x-t)) :=
    moment_compact (hf.cont.comp (continuous_id.sub continuous_const)) (hf.translate _)
  have hj (t : ℝ) : Integrable (fun x => |x+t| * f x) :=
    ((continuous_id.add continuous_const).abs.mul hf.cont).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun x => |x+t|) hf.supp)
  have ha (t : ℝ) : (∫ x, |x| * f (x-t)) = ∫ x, |x+t| * f x := by
    rw [← integral_add_right_eq_self (fun x => |x| * f (x-t)) t]
    simp
  have he (x : ℝ) : |x| * bump f y x =
      1/2 * (|x| * f (x-y) + |x| * f (x-(-y))) := by unfold bump;ring
  unfold moment
  simp only [he]
  rw [integral_const_mul,integral_add (hi _) (hi _),ha,ha,
    ← integral_add (hj y) (hj (-y)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← add_mul,← mul_assoc]
  congr 1
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem far_moment (hf : Kernel f F) {y : ℝ} (h : ∀ x, |y| < |x| → f x = 0) :
    moment (bump f y) = |y| * ∫ x, f x := by
  rw [bump_moment hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_or_gt |x| |y| with hx|hx
  · rw [max_eq_right hx]
  rw [h x hx,mul_zero,mul_zero]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
