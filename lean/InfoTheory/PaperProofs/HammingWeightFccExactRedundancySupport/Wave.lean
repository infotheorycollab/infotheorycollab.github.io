module
public import Mathlib.Analysis.PSeries
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Spectrum
public import Mathlib.Analysis.Fourier.PoissonSummation

/-! # Triangle wave via Poisson summation -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology Asymptotics
open scoped Topology FourierTransform SchwartzMap
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def oddPart (k : ℤ) : ℝ := if Odd k then 1 else 0
def triCoeff (k : ℤ) := oddPart k / (k:ℝ)^2
def triangle (x : ℝ) := π*((∑' n : ℤ, tent (1/2) (cyc x+n))-1/4)

theorem oddPart_mem (k : ℤ) : oddPart k ∈ Icc (0:ℝ) 1 := by unfold oddPart;split <;> simp

theorem tri_nn (k : ℤ) : 0 ≤ triCoeff k :=
  div_nonneg (oddPart_mem _).1 (sq_nonneg _)

theorem tri_sum : Summable triCoeff := by
  refine Summable.of_nonneg_of_le tri_nn ?_
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ)))
  exact fun k => div_le_div_of_nonneg_right (oddPart_mem k).2 (sq_nonneg _)

theorem int_sq {k : ℤ} (hk : k ≠ 0) : (1:ℝ) ≤ (k:ℝ)^2 := by
  rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with h|h
  · have he : (k:ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith
  have he : (1:ℝ) ≤ k := by exact_mod_cast h
  nlinarith

theorem tri_le (k : ℤ) : triCoeff k ≤ oddPart k := by
  by_cases hk : k = 0
  · simp [hk,triCoeff,oddPart]
  exact div_le_self (oddPart_mem _).1 (int_sq hk)

theorem sin_odd (k : ℤ) : sin (π*k/2)^2 = oddPart k := by
  unfold oddPart
  split
  next h =>
    obtain ⟨n,rfl⟩ := h
    push_cast
    have hc := odd_cos n
    have he := sin_sq_add_cos_sq (π*(2*n+1)/2)
    rw [hc] at he
    linarith
  next h =>
    obtain ⟨n,rfl⟩ := Int.not_odd_iff_even.mp h
    push_cast
    rw [show π*((n:ℝ)+n)/2 = n*π by ring,sin_int_mul_pi]
    norm_num

theorem box_spec {ξ : ℝ} (h : ξ ≠ 0) (a : ℝ) (ha : 0 ≤ a) :
    spec (box a) (cyc ξ) = 2*sin (ξ*a/2)/ξ := by
  rw [box,spec_interval (by linarith) continuous_const]
  simp only [mul_one]
  rw [intervalIntegral.integral_comp_mul_left Real.cos h,integral_cos,smul_eq_mul,
    show ξ*(-a/2) = -(ξ*a/2) by ring,show ξ*(a/2) = ξ*a/2 by ring,sin_neg]
  ring

theorem tent_spec (k : ℤ) :
    𝓕 (cm (tent (1/2))) k =
      (if k = 0 then (1:ℂ)/4 else 0) + (↑(triCoeff k) : ℂ)/(π:ℂ)^2 := by
  rw [(tent_pair _).ft]
  by_cases h : k = 0
  · subst k
    have he := (tent_pair (1/2)).origin
    rw [tent_area (by norm_num)] at he
    norm_num [cm,← he,triCoeff,← Complex.ofReal_pow]
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast h
  have hu : ang k ≠ 0 := by unfold ang;positivity
  have he := box_spec hu (1/2) (by norm_num)
  rw [cyc_ang,ang,show 2*π*k*(1/2)/2 = π*k/2 by ring] at he
  simp only [cm,he,ite_eq_right h,zero_add,div_pow,mul_pow,sin_odd,triCoeff]
  push_cast
  have hh : (k:ℂ) ≠ 0 := by exact_mod_cast h
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem tri_csum : Summable (fun k : ℤ => (↑(triCoeff k):ℂ)) :=
  Complex.summable_ofReal.mpr tri_sum

theorem tent_summable : Summable (fun k : ℤ => 𝓕 (cm (tent (1/2))) k) := by
  simp_rw [tent_spec]
  exact (hasSum_ite_eq 0 (1/4:ℂ)).summable.add (tri_csum.div_const _)

def tone (k : ℤ) (t : ℝ) := fourier k (t : UnitAddCircle)

theorem tone_eq (k : ℤ) (t : ℝ) :
    tone k t = Complex.exp (↑(2*π*k*t : ℝ)*Complex.I) := by
  rw [tone,fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem tone_norm (k : ℤ) (t : ℝ) : ‖tone k t‖ = 1 := by
  rw [tone_eq,Complex.norm_exp_ofReal_mul_I]

theorem tri_series (t : ℝ) : Summable (fun k : ℤ => (↑(triCoeff k) : ℂ) * tone k t) := by
  apply Summable.of_norm
  simp only [norm_mul,tone_norm,mul_one]
  exact tri_csum.norm

theorem periodize (t : ℝ) :
    (∑' k : ℤ, (tent (1/2) (t+k):ℂ)) =
      1/4 + (∑' k : ℤ, (triCoeff k:ℂ) * tone k t)/(π:ℂ)^2 := by
  have hc : Continuous (cm (tent (1/2))) := Complex.continuous_ofReal.comp (tent_cont _)
  have hd : cm (tent (1/2)) =O[cocompact ℝ] (fun x => |x| ^ (-(2:ℝ))) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [(tent_compact (1/2)).compl_mem_cocompact] with x hx
    simp only [cm,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,norm_zero,one_mul]
    exact norm_nonneg _
  have he (k : ℤ) : 𝓕 (cm (tent (1/2))) k * fourier k (t : UnitAddCircle) =
      (if k = 0 then (1:ℂ)/4 else 0) + (triCoeff k:ℂ)*tone k t/(π:ℂ)^2 := by
    rw [tent_spec,add_mul,div_mul_eq_mul_div,tone]
    by_cases hk : k = 0
    · subst k
      simp
    rw [ite_eq_right hk,zero_mul]
  change (∑' k : ℤ, cm (tent (1/2)) (t+k)) = _
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hd tent_summable]
  simp_rw [he]
  rw [Summable.tsum_add (hasSum_ite_eq 0 (1/4:ℂ)).summable ((tri_series t).div_const _),
    (hasSum_ite_eq 0 (1/4:ℂ)).tsum_eq,tsum_div_const]

theorem triangle_series (t : ℝ) :
    (triangle (ang t) : ℂ) = (∑' k : ℤ, (triCoeff k:ℂ) * tone k t)/(π:ℂ) := by
  rw [triangle,cyc_ang,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_tsum,periodize]
  push_cast
  field_simp
  ring

theorem triangle_base {x : ℝ} (hx : |x| ≤ π) :
    triangle x = π/4-|x|/2 := by
  have h : |cyc x| ≤ 1/2 := by
    rw [cyc,abs_div,abs_of_pos (by positivity : 0 < 2*π),div_le_iff₀ (by positivity)]
    linarith
  have he (n : ℤ) (hn : n ≠ 0) : tent (1/2) (cyc x+n) = 0 := by
    have hh : 1 ≤ |(n:ℝ)| := by nlinarith [int_sq hn,sq_abs (n:ℝ),abs_nonneg (n:ℝ)]
    have ht := abs_sub (cyc x+n) (cyc x)
    rw [add_sub_cancel_left] at ht
    exact max_eq_right (by linarith)
  rw [triangle,tsum_eq_single 0 he,Int.cast_zero,add_zero,tent,max_eq_left (sub_nonneg.mpr h),
    cyc,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  field_simp
  ring

theorem triangle_period : Function.Periodic triangle (2*π) := by
  intro x
  have he : cyc (x+2*π) = cyc x+1 := by unfold cyc; field_simp
  have hs := (Equiv.addLeft (1:ℤ)).tsum_eq (fun n : ℤ => tent (1/2) (cyc x+n))
  simp only [Equiv.coe_addLeft,Int.cast_add,Int.cast_one,← add_assoc] at hs
  rw [triangle,triangle,he,hs]

theorem triangle_cos (x : ℝ) :
    triangle x = (∑' k : ℤ, triCoeff k * cos (k*x))/π := by
  have h := congrArg Complex.re (triangle_series (cyc x))
  rw [ang_cyc,Complex.ofReal_re,Complex.div_ofReal_re,Complex.re_tsum (tri_series _)] at h
  have he (k : ℤ) : 2*π*k*cyc x = k*x := by unfold cyc;field_simp
  simpa only [tone_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re,he] using h

theorem triangle_major (x : ℝ) : π/4-|x|/2 ≤ triangle x := by
  by_cases h : |x| ≤ π
  · exact (triangle_base h).ge
  have he : 0 ≤ ∑' k : ℤ, tent (1/2) (cyc x+k) := tsum_nonneg fun _ => tent_pos _ _
  unfold triangle
  nlinarith [pi_pos]

theorem coeff_even (k : ℤ) : triCoeff (-k) = triCoeff k := by
  simp [triCoeff,oddPart]

theorem triangle_neg_series (t : ℝ) :
    (triangle (ang t) : ℂ) = (∑' k : ℤ, (triCoeff k:ℂ) * tone (-k) t)/(π:ℂ) := by
  rw [triangle_series,← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => (triCoeff k:ℂ)*tone k t)]
  simp [coeff_even]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
