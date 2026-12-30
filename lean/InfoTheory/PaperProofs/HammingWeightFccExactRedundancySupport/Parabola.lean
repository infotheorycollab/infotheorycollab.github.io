module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
/-! # Exact moments of the perturbing parabola -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def width : ℝ := 3/20
def parabola : ℝ → ℝ := (Icc (-width) width).indicator (fun x => 1-(x/width)^2)
def arc (x : ℝ) := 5*parabola x

theorem width_pos : 0 < width := by norm_num [width]

theorem par_cont : Continuous parabola := by
  apply continuous_indicator _ (by fun_prop)
  rw [frontier_Icc (by linarith [width_pos])]
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> norm_num [width]

theorem par_compact : HasCompactSupport parabola :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset

theorem par_pos (x : ℝ) : 0 ≤ parabola x := by
  apply indicator_nonneg
  intro y hy
  apply sub_nonneg.mpr
  rw [sq_le_one_iff_abs_le_one,abs_div,abs_of_pos width_pos,div_le_one width_pos]
  exact abs_le.mpr hy

theorem par_even (x : ℝ) : parabola (-x) = parabola x := by
  have h : -x ∈ Icc (-width) width ↔ x ∈ Icc (-width) width := by
    simp only [mem_Icc]
    constructor <;> intro hh <;> constructor <;> linarith
  simp only [parabola,indicator,h,neg_div,neg_sq]

theorem par_int : Integrable parabola := par_cont.integrable_of_hasCompactSupport par_compact

theorem square_compact {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => (f x)^2) := by
  simp_rw [sq]
  exact (hc.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f := f) hs)

theorem par_partial (x : ℝ) :
    (∫ y in (-width)..x, 1-(y/width)^2) = 1/10+x-400/27*x^3 := by
  let F (z : ℝ) := z-400/27*z^3
  have hd (z : ℝ) : HasDerivAt F (1-(z/width)^2) z := by
    convert (hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).const_mul (400/27:ℝ)) using 1
    norm_num [width]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun z _ => hd z)
    ((show Continuous (fun y => 1-(y/width)^2) by fun_prop).intervalIntegrable _ _)]
  unfold F width
  ring

theorem par_mass : (∫ x, parabola x) = 1/5 := by
  rw [parabola,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [width_pos] : -width ≤ width),par_partial]
  norm_num [width]

theorem par_square : acor parabola 0 = 4/25 := by
  let F (z : ℝ) := z-2/3*z^3/width^2+z^5/5/width^4
  have hd (z : ℝ) : HasDerivAt F ((1-(z/width)^2)^2) z := by
    have h := hasDerivAt_id' z
    convert (h.sub (((h.pow 3).const_mul (2/3:ℝ)).div_const (width^2))).add
      (((h.pow 5).div_const (5:ℝ)).div_const (width^4)) using 1
    norm_num
    ring
  have he : (fun x => (parabola x)^2) =
      (Icc (-width) width).indicator (fun x => (1-(x/width)^2)^2) := by
    funext x
    simp only [parabola,indicator]
    split <;> simp
  rw [acor_zero,he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [width_pos] : -width ≤ width),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun z _ => hd z)
      ((show Continuous (fun y => (1-(y/width)^2)^2) by fun_prop).intervalIntegrable _ _)]
  norm_num [F,width]

theorem arc_factor : Factor arc where
  pos := fun x => mul_nonneg (by norm_num) (par_pos _)
  int := par_int.const_mul _
  finite := moment_compact (continuous_const.mul par_cont) (HasCompactSupport.mul_left par_compact)
  square := square_compact (continuous_const.mul par_cont) (HasCompactSupport.mul_left par_compact)
  mass := by unfold arc;rw [integral_const_mul,par_mass];norm_num

theorem arc_cdf {x : ℝ} (hx : x ∈ Icc (-width) width) :
    cdf arc x = 1/2+5*x-2000/27*x^3 := by
  have h : Iic x ∩ Icc (-width) width = Icc (-width) x := by
    ext t
    simp
    grind
  unfold cdf arc parabola
  rw [integral_const_mul,setIntegral_indicator measurableSet_Icc,h,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.1,par_partial]
  ring

theorem arc_auto : acor arc = fun x => 25 * acor parabola x := by
  funext x
  rw [acor,acor,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by unfold arc;ring)

theorem arc_ends (x : ℝ) :
    cdf arc x * (1-cdf arc x) =
      (Icc (-width) width).indicator (fun y =>
        (1/2+5*y-2000/27*y^3)*(1-(1/2+5*y-2000/27*y^3))) x := by
  by_cases hx : x ∈ Icc (-width) width
  · rw [indicator_of_mem hx,arc_cdf hx]
  rw [indicator_of_notMem hx]
  have hw : -width ≤ width := by linarith [width_pos]
  rcases le_total x (-width) with h|h
  · have hu := arc_factor.cdf_mono h
    rw [arc_cdf ⟨le_rfl,hw⟩] at hu
    norm_num [width] at hu
    rw [le_antisymm hu (arc_factor.cdf_mem _).1,zero_mul]
  have hu := arc_factor.cdf_mono (le_of_not_ge fun ht => hx ⟨h,ht⟩ : width ≤ x)
  rw [arc_cdf ⟨hw,le_rfl⟩] at hu
  norm_num [width] at hu
  rw [le_antisymm (arc_factor.cdf_mem _).2 hu,sub_self,mul_zero]

theorem moment_mul (c : ℝ) (f : ℝ → ℝ) :
    moment (fun x => c*f x) = c*moment f := by
  unfold moment
  simp_rw [mul_left_comm _ c,integral_const_mul]

theorem par_moment : moment (acor parabola) = 32/35*width^3 := by
  let F (x : ℝ) := x/4-25/3*x^3+4000/27*x^5-4000000/5103*x^7
  let f (x : ℝ) := (1/2+5*x-2000/27*x^3)*(1-(1/2+5*x-2000/27*x^3))
  have hd (z : ℝ) : HasDerivAt F (f z) z := by
    have h := hasDerivAt_id' z
    convert (((h.div_const (4:ℝ)).sub ((h.pow 3).const_mul (25/3:ℝ))).add
      ((h.pow 5).const_mul (4000/27:ℝ))).sub ((h.pow 7).const_mul (4000000/5103:ℝ)) using 1
    norm_num [f]
    ring
  have he := arc_factor.distance_cdf
  simp_rw [arc_auto,moment_mul,arc_ends,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by linarith [width_pos] : -width ≤ width)] at he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := f) (fun z _ => hd z)
      ((show Continuous f by unfold f;fun_prop).intervalIntegrable _ _)] at he
  norm_num [F,width] at he ⊢
  linarith

theorem par_support {x : ℝ} (hx : 2*width < |x|) : acor parabola x = 0 := by
  have he (y : ℝ) : parabola y*parabola (y-x) = 0 := by
    by_cases hy : y ∈ Icc (-width) width
    · have hn : y-x ∉ Icc (-width) width := by
        intro hz
        rcases lt_abs.mp hx with h|h <;> linarith [hy.1,hy.2,hz.1,hz.2]
      rw [parabola,indicator_of_notMem hn,mul_zero]
    rw [parabola,indicator_of_notMem hy,zero_mul]
  simp [acor,he]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
