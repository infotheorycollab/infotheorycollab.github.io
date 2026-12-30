import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Convex
import Mathlib.Analysis.Asymptotics.Lemmas

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

def linearWeight (y v : ℝ) := (1-v)*(1-y*v)

lemma linearIntegral (y : ℝ) : (∫ v in (0:ℝ)..1, linearWeight y v) = 1/2-y/6 := by
  let f := fun v : ℝ ↦ v - (1+y)*v^2/2 + y*v^3/3
  have h (v : ℝ) : HasDerivAt f (linearWeight y v) v := by
    have hd := hasDerivAt_id' v
    convert (hd.sub (((hd.pow 2).const_mul (1+y)).div_const 2)).add
      (((hd.pow 3).const_mul y).div_const 3) using 1
    unfold linearWeight
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ h v)
    ((show Continuous (linearWeight y) by unfold linearWeight; fun_prop).intervalIntegrable _ _)]
  unfold f
  ring

lemma weight_error {y v : ℝ} (hy : -(1/2:ℝ) ≤ y) (hv : v ∈ Icc (0:ℝ) 1) :
    weight y v - linearWeight y v ∈ Icc 0 (2*y^2) := by
  have hn : 1/2 ≤ 1+y*v := by
    linarith [mul_le_mul_of_nonneg_right hy hv.1,hv.2]
  have hp : 0 < 1+y*v := by linarith
  have he : weight y v - linearWeight y v = (1-v)*v^2*y^2/(1+y*v) := by
    rw [weight,if_neg (by linarith : y ≠ -1),linearWeight]
    rw [div_sub' hp.ne',div_left_inj' hp.ne']
    ring
  rw [he]
  have hu : (1-v)*v^2 ≤ 1 :=
    mul_le_one₀ (by linarith [hv.1]) (sq_nonneg v) (by nlinarith [hv.1,hv.2])
  have hlo := sub_nonneg.mpr hv.2
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg y),
    mul_le_mul_of_nonneg_right hn (sq_nonneg y)]

theorem log_error {y : ℝ} (hy : -(1/2:ℝ) ≤ y) :
    remLog y - (1/2-y/6) ∈ Icc 0 (2*y^2) := by
  have hw := weight_int (by linarith : -1 ≤ y)
  have hl := (show Continuous (linearWeight y) by unfold linearWeight; fun_prop).intervalIntegrable
    (μ := volume) 0 1
  rw [← linearIntegral,remLog,← intervalIntegral.integral_sub hw hl]
  have hlo := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := (0:ℝ))) (hw.sub hl) (fun v hv ↦ (weight_error hy hv).1)
  have hup := intervalIntegral.integral_mono_on zero_le_one
    (hw.sub hl) (intervalIntegrable_const (c := 2*y^2)) (fun v hv ↦ (weight_error hy hv).2)
  constructor
  · simpa using hlo
  · simpa using hup

open Asymptotics
variable {q : ℕ} (hq : 2 ≤ q)
include hq

theorem H_expansion :
    (fun x : ℝ ↦ H q x - ((q:ℝ)-1)/2 - x * (-((q:ℝ)-1)*((q:ℝ)-2)/6)) =O[𝓝 0]
      fun x ↦ x^2 := by
  let a := (q:ℝ)-1
  have ha : 0 < a := sub_pos.mpr (q_gt hq)
  have hq0 := zero_lt_one.trans (q_gt hq)
  refine isBigO_iff.mpr ⟨2*(a^4+a)/q,?_⟩
  have ev : ∀ᶠ x : ℝ in 𝓝 0, -(1/2:ℝ) < a*x ∧ -(1/2:ℝ) < -x :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).eventually_mem
      (show 0 ∈ {x : ℝ | -(1/2:ℝ) < a*x} by norm_num)).and
      ((isOpen_lt continuous_const continuous_id.neg).eventually_mem
        (show 0 ∈ {x : ℝ | -(1/2:ℝ) < -x} by norm_num))
  filter_upwards [ev] with x hx
  have hx' : x ∈ domain q := (domain_iff hq).mpr
    ⟨show -1 ≤ a*x by linarith [hx.1],by linarith [hx.2]⟩
  let E := fun y ↦ remLog y - (1/2-y/6)
  have h₁ : E (a*x) ∈ Icc 0 (2*(a*x)^2) := log_error hx.1.le
  have h₂ : E (-x) ∈ Icc 0 (2*(-x)^2) := log_error hx.2.le
  have he : H q x - ((q:ℝ)-1)/2 - x * (-((q:ℝ)-1)*((q:ℝ)-2)/6) =
      (a^2 * E (a*x) + a * E (-x)) / q := by
    rw [H_split hq hx']
    unfold E a
    field_simp
    ring
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₁.1)
      (mul_nonneg ha.le h₂.1)) hq0.le),div_mul_eq_mul_div,div_le_div_iff_of_pos_right hq0]
  linarith [mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg a),mul_le_mul_of_nonneg_left h₂.2 ha.le]

theorem H_deriv : HasDerivAt (H q) (-((q:ℝ)-1)*((q:ℝ)-2)/6) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [H_zero,sub_zero,smul_eq_mul]
  exact (H_expansion hq).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
