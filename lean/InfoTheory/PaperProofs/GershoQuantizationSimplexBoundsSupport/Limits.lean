import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.DSlope

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Filter Real
open scoped Topology

theorem scaled_change (f : ℝ → ℝ) (x y z : ℝ) (hf : HasDerivAt f y x)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun d : ℕ => d * (f (x + u d/d) - f x)) atTop (𝓝 (z*y)) := by
  have ht : Tendsto (fun d : ℕ => x + u d/d) atTop (𝓝 x) := by
    simpa using (hu.div_atTop tendsto_natCast_atTop_atTop).const_add x
  have hs := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp ht
  rw [dslope_same, hf.deriv] at hs
  apply (hu.mul hs).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h := sub_smul_dslope f x (x + u d / d)
  rw [add_sub_cancel_left, smul_eq_mul] at h
  simp only [Function.comp_apply]
  rw [← h]
  field_simp

theorem zador_asymptotic :
    Tendsto (fun d : ℕ => d * ((1+2/(d:ℝ))*Gamma (1+2/(d:ℝ)) - 1)) atTop
      (𝓝 (2*(1-eulerMascheroniConstant))) := by
  have h : HasDerivAt (fun x : ℝ => x*Gamma x) (1-eulerMascheroniConstant) 1 := by
    simpa [Gamma_one, sub_eq_add_neg] using! ((hasDerivAt_id' (1:ℝ)).mul hasDerivAt_Gamma_one)
  simpa [Gamma_one] using scaled_change _ _ _ 2 h (fun _ => 2) tendsto_const_nhds

theorem log_margin : (0.075364:ℝ) < 2*log (4/3) - 1/2 := by
  have h := sum_range_le_log_div (x := 1/7) (by norm_num) (by norm_num) 5
  rw [show (1+(1:ℝ)/7)/(1-1/7) = 4/3 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem gain_limit (τ : ℕ → ℝ)
    (h : Tendsto τ atTop (𝓝 (3/4 * exp (1/4)))) :
    Tendsto (fun d : ℕ => d * ((τ d) ^ ((-2:ℝ)/d) - 1)) atTop
      (𝓝 (2*log (4/3) - 1/2)) := by
  have hp : (0:ℝ) < 3/4 * exp (1/4) := by positivity
  have ht := (h.log hp.ne').const_mul (-2)
  have h₀ : HasDerivAt exp 1 0 := by simpa using hasDerivAt_exp 0
  have hl := scaled_change _ _ _ _ h₀ _ ht
  rw [log_mul (by norm_num) (by positivity), log_exp,
    show (3:ℝ)/4 = (4/3 : ℝ)⁻¹ by norm_num, log_inv,
    show (-2:ℝ)*(-log (4/3)+1/4)*1 = 2*log (4/3)-1/2 by ring] at hl
  apply hl.congr'
  filter_upwards [h.eventually (lt_mem_nhds hp)] with d hd
  rw [rpow_def_of_pos hd, exp_zero, zero_add]
  ring_nf

theorem ridge_ratio :
    Tendsto (fun d : ℕ => (((d:ℝ)+1)/(d+1/2)) ^ ((d:ℝ)/2))
      atTop (𝓝 (exp (1/4))) := by
  have hu : Tendsto (fun d : ℕ => 1/(2+1/(d:ℝ))) atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [add_zero] using! (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 2) (by norm_num)
  have h : HasDerivAt log 1 1 := by simpa using hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)
  have hl := Real.continuous_exp.continuousAt.tendsto.comp ((scaled_change _ _ _ _ h _ hu).div_const 2)
  rw [show (1:ℝ)/2*1/2 = 1/4 by norm_num] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have eq : 1 + 1 / (2 + 1 / (d:ℝ)) / d = (d+1)/(d+1/2 : ℝ) := by
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [eq, log_one, sub_zero, rpow_def_of_pos (by positivity)]
  ring_nf

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
