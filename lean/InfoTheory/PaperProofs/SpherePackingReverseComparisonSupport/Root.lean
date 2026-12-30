import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.CapLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

theorem sqrt_root :
    Tendsto (fun m : ℕ => (√((m:ℝ)+1)) ^ (((m:ℝ)+1)⁻¹ : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hh := (h.div_const 2).rexp
  rw [zero_div, exp_zero] at hh
  apply hh.congr'
  filter_upwards with m
  simp only [Function.comp_apply, pow_one, one_mul, add_zero, rpow_def_of_pos
    (by positivity : 0 < √((m:ℝ)+1)), log_sqrt (by positivity : 0 ≤ (m:ℝ)+1)]
  congr 1
  ring

theorem lune_root {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) :
    Tendsto (fun m => slicedLune m t a ^ (((m:ℝ)+1)⁻¹ : ℝ)) atTop (𝓝 (√(1-t^2))) := by
  let r := √(1-t^2)
  have hr : 0 < r := sqrt_pos_of_pos (by nlinarith)
  let C := fun m => slicedLune m t a / lead m t * (r/(√(2*π)*t))
  have h := (lune_limit ht ht' ha).mul_const (r/(√(2*π)*t))
  have hp : 0 < 1/(1+2*a*t)*(r/(√(2*π)*t)) := by positivity
  have hi : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hh := ((h.rpow hi (Or.inl hp.ne')).div sqrt_root one_ne_zero).mul_const r
  rw [rpow_zero, div_one, one_mul] at hh
  apply hh.congr'
  filter_upwards [h.eventually (lt_mem_nhds hp)] with m hm
  change 0 < C m at hm
  change C m ^ (((m:ℝ)+1)⁻¹:ℝ) / ((√((m:ℝ)+1)) ^ (((m:ℝ)+1)⁻¹:ℝ)) * r = _
  have he : slicedLune m t a = C m / √((m:ℝ)+1) * r^(m+1) := by
    unfold C lead
    rw [sqrt_mul (by positivity : 0 ≤ 2*π), pow_succ (√(1-t^2)) (m+1)]
    change _ = _ / (r^(m+1)*r / _) * _ / _ * _
    field_simp
  rw [he, mul_rpow (div_nonneg hm.le (sqrt_nonneg ((m:ℝ)+1))) (pow_nonneg hr.le (m+1)),
    div_rpow hm.le (by positivity), ← Nat.cast_add_one, pow_rpow_inv_natCast hr.le
      (Nat.succ_ne_zero _)]

open Lean in
run_cmd do
  for result in [``sqrt_root, ``lune_root] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
