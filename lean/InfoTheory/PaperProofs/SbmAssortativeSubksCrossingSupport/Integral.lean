import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral representation of the scalar logarithm remainder, with a
continuous representative in the integration variable at the lower endpoint. -/
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

def weight (y v : ℝ) := if y = -1 then 1 else (1-v)/(1+y*v)
def remLog (y : ℝ) := ∫ v in (0:ℝ)..1, weight y v

lemma denom_pos {y v : ℝ} (hy : -1 < y) (hv : v ∈ Icc (0:ℝ) 1) : 0 < 1+y*v := by
  rcases hv.1.eq_or_lt with h|h
  · simp [← h]
  linarith [mul_lt_mul_of_pos_right hy h,hv.2]

lemma weight_cont {y : ℝ} (hy : -1 ≤ y) : ContinuousOn (weight y) (Icc (0:ℝ) 1) := by
  unfold weight
  rcases hy.eq_or_lt with h|h
  · simp [← h,continuousOn_const]
  simp only [if_neg h.ne']
  exact (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun v hv ↦ (denom_pos h hv).ne'

lemma weight_int {y : ℝ} (hy : -1 ≤ y) :
    IntervalIntegrable (weight y) volume 0 1 :=
  (weight_cont hy).intervalIntegrable_of_Icc zero_le_one

@[simp] lemma rem_zero : remLog 0 = 1/2 := by
  simp only [remLog,weight,show (0:ℝ) ≠ -1 by norm_num,if_false,zero_mul,add_zero,div_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ ↦ x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id]
  norm_num

lemma rem_identity {y : ℝ} (hy : -1 ≤ y) :
    remLog y * y^2 = (1+y)*Real.log (1+y) - y := by
  by_cases he : y = -1
  · subst y; norm_num [remLog,weight,intervalIntegral.integral_const]
  by_cases hz : y = 0
  · simp [hz]
  let f := fun v : ℝ ↦ ((1+y)*Real.log (1+y*v) - y*v)/y^2
  have hd (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) : HasDerivAt f (weight y v) v := by
    rw [uIcc_of_le zero_le_one] at hv
    have hn := (denom_pos (lt_of_le_of_ne hy (Ne.symm he)) hv).ne'
    have h := (hasDerivAt_id' v).const_mul y
    have h' := ((((h.const_add 1).log hn).const_mul (1+y)).sub h).div_const (y^2)
    convert h' using 1
    rw [weight,if_neg he]
    rw [eq_div_iff (pow_ne_zero 2 hz),div_mul_eq_mul_div,← mul_div_assoc,eq_sub_iff_add_eq,div_add' _ _ _ hn,div_left_inj' hn]
    ring
  rw [remLog,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (weight_int hy)]
  simp only [f,mul_one,mul_zero,add_zero,Real.log_one,sub_zero,zero_div]
  field_simp

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
