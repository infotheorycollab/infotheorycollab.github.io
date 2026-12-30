module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Mordell

/-! The two recurrence equations of the scaled Mordell integral. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter MeasureTheory
open Complex (I)
open scoped Topology

variable {x : ℝ}

theorem mc_lower (x s t : ℝ) : mc x s (t-I) = mr x s (t-1) := by
  have he : (t:ℂ)-I = ((t-1 : ℝ) : ℂ) - mid := by unfold mid; push_cast; ring
  rw [mc,poleDenom,he,sub_add_cancel,mul_sub,B_mid,Complex.exp_sub,Complex.exp_pi_mul_I]
  simp [mr,div_neg]

theorem mc_upper (x s t : ℝ) :
    mc x s (t+I) = ph (x/2+s) * mr x (s+x) (t+1) := by
  have he : (t:ℂ)+I = ((t+1 : ℝ) : ℂ) + mid := by unfold mid; push_cast; ring
  rw [mc,poleDenom,he,add_assoc,← two_mul,amp_upper,mul_add,B_mid,Complex.exp_add,Complex.exp_pi_mul_I]
  simp [mr,mul_div_assoc]

theorem jump (hx : 0 < x) (s : ℝ) :
    I * ray * (Jm x s - ph (x/2+s) * Jm x (s+x)) = ph (x/8+s/2) := by
  have hA : DifferentiableOn ℂ (fun z => amp x s (z+mid)) Strip := by unfold amp;fun_prop
  have hD : DifferentiableOn ℂ poleDenom Strip := by unfold poleDenom;fun_prop
  have h₀ : poleDenom 0 = 0 := by simp [poleDenom]
  have h₁ : deriv poleDenom 0 = -raySlope := by
    have hd := (((hasDerivAt_id' (0:ℂ)).const_mul raySlope).cexp).const_sub 1
    unfold poleDenom; simpa only [mul_zero,Complex.exp_zero,one_mul,mul_one] using hd.deriv
  obtain ⟨g,hg,he⟩ := regularize _ _ hA hD h₀ (h₁ ▸ neg_ne_zero.mpr B_nonzero) denom_ne
  have hl : Integrable (fun t : ℝ => mc x s (t-I)) := by
    simp_rw [mc_lower]
    exact (mr_integrable hx s).comp_sub_right 1
  have hu : Integrable (fun t : ℝ => mc x s (t+I)) := by
    simp_rw [mc_upper]
    exact ((mr_integrable hx (s+x)).comp_add_right 1).const_mul _
  have h := simple_pole (f := mc x s) _ hg he (mc_decay hx s) hl hu
  simp_rw [mc_lower,mc_upper,integral_const_mul, integral_sub_right_eq_self,
    integral_add_right_eq_self] at h
  unfold Jm
  rw [h,amp_center,h₁]
  rw [show amp x (s+x/2) 0 = 1 by simp [amp], mul_one]
  generalize ph (x/8+s/2) = y
  have hb := B_nonzero
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hr : ray ≠ 0 := by intro hh; simp [raySlope,hh] at hb
  unfold raySlope
  field_simp
  linear_combination -y * Complex.I_sq

theorem mr_step (x s t : ℝ) : mr x s t + mr x (s+1) t = amp x s t := by
  have h : amp x (s+1) t = amp x s t * Complex.exp (raySlope*t) := by
    unfold amp
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mr,mr,h, ← add_div,div_eq_iff (mr_ne _)]
  ring

theorem shift_one (hx : 0 < x) (s : ℝ) :
    Jm x s + Jm x (s+1) = (√(8/x) : ℂ) * ph (-s^2/(2*x)) := by
  unfold Jm
  rw [← integral_add (mr_integrable hx s) (mr_integrable hx (s+1))]
  simp_rw [mr_step,amp]
  have h : ((-((π*x/8 : ℝ) : ℂ))).re < 0 := by
    rw [Complex.neg_re,Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have he := integral_cexp_quadratic h (raySlope*s) 0
  simp only [add_zero,neg_neg,zero_sub] at he
  rw [he]
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  congr 1
  · rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0 ≤ (8:ℝ)/x)]
    push_cast
    congr 1
    field_simp
  unfold ph raySlope ray
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq];ring
end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
