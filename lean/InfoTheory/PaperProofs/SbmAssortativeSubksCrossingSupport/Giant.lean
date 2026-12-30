import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Cutoffs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt

/-! The giant-component correction admits a grid-free lower bound.
The dual parameter τ obeys d τ ≤ 1 by the hyperbolic sine inequality. -/
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real

variable {d τ : ℝ}

lemma dual_product (hd : 1 < d) (ht : τ ∈ Ioo (0:ℝ) 1)
    (he : τ * exp (-τ) = d * exp (-d)) : d*τ ≤ 1 := by
  have hd0 : 0 < d := by linarith
  have ht0 := ht.1
  have hs := ht.2.trans hd
  let z := exp ((d-τ)/2)
  have hz : 0 < z := exp_pos _
  have ht' : τ*z^2 = d := by
    unfold z
    rw [sq,← exp_add,show (d-τ)/2+(d-τ)/2 = -τ+d by ring,exp_add,
      ← mul_assoc,he,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have h := self_le_sinh_iff.mpr (show 0 ≤ (d-τ)/2 by linarith)
  rw [sinh_eq,exp_neg] at h
  change (d-τ)/2 ≤ (z-z⁻¹)/2 at h
  have hl : (d-τ)*z ≤ z^2-1 := by
    have hl' := mul_le_mul_of_nonneg_right (by linarith : d-τ ≤ z-z⁻¹) hz.le
    rwa [sub_mul z,inv_mul_cancel₀ hz.ne',← sq] at hl'
  have hu : τ*z ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hs)
    nlinarith [mul_le_mul_of_nonneg_left hl ht0.le]
  rw [← ht']
  nlinarith [sq_nonneg (τ*z),mul_self_le_mul_self (mul_pos ht0 hz).le hu]

lemma giant_lower (hd : 1 < d) (ht : τ ∈ Ioo (0:ℝ) 1)
    (he : τ * exp (-τ) = d * exp (-d)) :
    2 - 1 / √d ≤ 2 * ((1-τ)/(1-τ/d)) := by
  have hd0 : 0 < d := by linarith
  have hp := dual_product hd ht he
  have h1 : (d+1)*(1-τ) ≥ d-τ := by linarith
  have h2 : d/(d+1) ≤ (1-τ)/(1-τ/d) := by
    rw [div_le_div_iff₀ (by linarith) (sub_pos.mpr ((div_lt_one hd0).mpr (ht.2.trans hd)))]
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hd0.ne']
    linarith
  have h3 : 2*√d ≤ d+1 := by nlinarith [sq_sqrt hd0.le,sq_nonneg (√d-1)]
  have h4 : 2/(d+1) ≤ 1/√d := by
    rw [div_le_div_iff₀ (by linarith) (sqrt_pos.mpr hd0)]; linarith
  have h5 : 2/(d+1) + 2*(d/(d+1)) = 2 := by
    rw [← mul_div_assoc,← add_div,div_eq_iff (by linarith : d+1 ≠ 0)]; ring
  linarith

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
