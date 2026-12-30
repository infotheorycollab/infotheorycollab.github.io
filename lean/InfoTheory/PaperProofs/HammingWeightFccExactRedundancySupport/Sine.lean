module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Cdf

/-! # Sine factor and its autocorrelation -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def sine : ℝ → ℝ := (Icc 0 π).indicator (fun x => sin x/2)

theorem sine_cont : Continuous sine := by
  apply continuous_indicator _ (by fun_prop)
  rw [frontier_Icc Real.pi_pos.le]
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> simp

theorem sine_compact : HasCompactSupport sine :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset

theorem sine_mass : (∫ x, sine x) = 1 := by
  rw [sine,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_div,integral_sin]
  norm_num

theorem sine_factor : Factor sine where
  int := sine_cont.integrable_of_hasCompactSupport sine_compact
  finite := moment_compact sine_cont sine_compact
  pos := indicator_nonneg fun _ h => div_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 h.2) (by norm_num)
  square := by
    simp_rw [sq]
    exact (sine_cont.mul sine_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := sine) sine_compact)
  mass := sine_mass

theorem sine_cdf {x : ℝ} (hx : x ∈ Icc 0 π) :
    cdf sine x = (1 - cos x)/2 := by
  have h : Iic x ∩ Icc 0 π = Icc 0 x := by
    ext t
    simp
    grind
  rw [cdf,sine,setIntegral_indicator measurableSet_Icc,h,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_div,integral_sin,cos_zero]

theorem sine_half : cdf sine (π/2) = 1/2 := by
  rw [sine_cdf ⟨by positivity, by linarith [pi_pos]⟩,cos_pi_div_two,sub_zero]

theorem sine_eq (x : ℝ) : sine x = psi (cdf sine x) := by
  by_cases hx : x ∈ Icc 0 π
  · rw [sine_cdf hx,sine,indicator_of_mem hx,psi]
    have h := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    have he : (1-cos x)/2*(1-(1-cos x)/2) = (sin x/2)^2 := by
      nlinarith [sin_sq_add_cos_sq x]
    rw [he,Real.sqrt_sq (by positivity)]
  rw [sine,indicator_of_notMem hx]
  rcases lt_or_ge x 0 with h|h
  · have hu := sine_factor.cdf_mono h.le
    rw [sine_cdf ⟨le_rfl,pi_pos.le⟩,cos_zero,sub_self,zero_div] at hu
    change 0 = psi (cdf sine x)
    rw [le_antisymm hu (sine_factor.cdf_mem _).1]
    simp [psi]
  have hu := sine_factor.cdf_mono (le_of_not_ge fun ht => hx ⟨h,ht⟩ : π ≤ x)
  rw [sine_cdf ⟨pi_pos.le,le_rfl⟩,cos_pi] at hu
  norm_num at hu
  change 0 = psi (cdf sine x)
  rw [le_antisymm (sine_factor.cdf_mem _).2 hu]
  simp [psi]

theorem sine_cost : cost (acor sine) = π := by
  rw [← sub_eq_zero,sine_factor.deficit]
  have he (x : ℝ) : err sine x = 0 := sub_eq_zero.mpr (sine_eq _)
  simp [he]

theorem sine_dual : Dual (acor sine) (power sine) where
  toPair := (acor_kernel sine_cont sine_compact).toPair
  pos := acor_positive sine_factor.pos
  mass := by rw [acor_mass sine_factor.int,sine_mass,one_pow]
  freq := fun _ => sq_nonneg _
  finite := sine_factor.abs_int

theorem sine_product {x : ℝ} (hx : 0 ≤ x) :
    acor sine x = ∫ y in Icc x π, (cos x - cos (2*y-x))/8 := by
  have h (y : ℝ) : sine y*sine (y-x) =
      (Icc x π).indicator (fun t => (cos x - cos (2*t-x))/8) y := by
    by_cases hy : y ∈ Icc x π
    · rw [sine,indicator_of_mem (show y ∈ Icc 0 π from ⟨hx.trans hy.1,hy.2⟩),
        indicator_of_mem (show y-x ∈ Icc 0 π from ⟨sub_nonneg.mpr hy.1,
          (sub_le_self _ hx).trans hy.2⟩),indicator_of_mem hy]
      have h1 := cos_sub y (y-x)
      have h2 := cos_add y (y-x)
      rw [sub_sub_cancel] at h1
      rw [show y+(y-x) = 2*y-x by ring] at h2
      linarith
    rw [indicator_of_notMem hy]
    by_cases ht : y ∈ Icc 0 π
    · have hn : y-x ∉ Icc 0 π := fun h => hy ⟨sub_nonneg.mp h.1,ht.2⟩
      rw [sine,indicator_of_notMem hn,mul_zero]
    rw [sine,indicator_of_notMem ht,zero_mul]
  unfold acor
  simp_rw [h,integral_indicator measurableSet_Icc]

theorem sine_profile (x : ℝ) :
    acor sine x = if |x| ≤ π then ((π-|x|)*cos x+sin |x|)/8 else 0 := by
  have ha : acor sine x = acor sine |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,acor_even]
  rw [ha,sine_product (abs_nonneg _)]
  split
  next h =>
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_div,intervalIntegral.integral_sub
      (by exact intervalIntegrable_const) ((show Continuous (fun y : ℝ => cos (2*y-|x|))
        by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_sub Real.cos (by norm_num : (2:ℝ) ≠ 0),
      integral_cos,smul_eq_mul,smul_eq_mul,show 2*|x|-|x|=|x| by ring,
      sin_two_pi_sub,cos_abs]
    ring
  next h => simp [Icc_eq_empty (lt_of_not_ge h).not_ge]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
