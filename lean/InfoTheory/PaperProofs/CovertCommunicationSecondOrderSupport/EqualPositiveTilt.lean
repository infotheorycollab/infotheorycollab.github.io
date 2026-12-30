import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveDeleted

/-! Shell tilt at the critical exponent. The additional square-root weight term suffices for logarithmic slack at the dispersion endpoint. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_tilt {V r b : ℝ} (hv : 0 < V) (hr : 0 < r) (hb : 0 < b) :
    ∃ C > 0, ∀ᶠ w : ℕ in atTop, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*b ≤ 1 ∧
      w*V*t + w*t^2*b^3 + √(w*V) + 4*log w ≤ √((2*r*V)*w*log w) + C*√w ∧
      exp (-(w*V*t^2)/2)/t = (√V/√(2*r))*(w:ℝ)^(1/2-r)/√(log w) ∧
      exp (-(w*V*t^2)/2 - t*√(w*V)) ≤ (1/√(2*r))*(w:ℝ)^(-r)/√(log w) := by
  let C := 2*r*b^3/V
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2*C+√V+8,by positivity,?_⟩
  let f := fun w : ℕ => √((2*r/V)*(log w/(w:ℝ)))
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun w : ℕ => log w / (w:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (isLittleO_log_rpow_atTop
        (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero,sqrt_zero,f] using (h.const_mul (2*r/V)).sqrt
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 1/b)),eventually_gt_atTop 1]
      with w ht1 ht2 hw
  have hw1 : (1:ℝ) < w := by exact_mod_cast hw
  have hp := zero_lt_one.trans hw1
  have hl := log_pos hw1
  let t := f w
  have ht0 : 0 < t := by unfold t f; positivity
  have he : (w:ℝ)*V*t^2 = 2*r*log w := by
    unfold t f
    rw [sq_sqrt (by positivity)]
    field_simp
  have hx : t*√(w*V) = √(2*r)*√(log w) := by
    rw [← sqrt_mul (show 0 ≤ 2*r by positivity),← he,mul_comm ((w:ℝ)*V),sqrt_mul (sq_nonneg _),
      sqrt_sq ht0.le]
  have he' : exp (-(w*V*t^2)/2) = (w:ℝ)^(-r) := by
    rw [he,Real.rpow_def_of_pos hp]
    congr 1
    ring
  refine ⟨t,ht0,ht1.le,((lt_div_iff₀ hb).mp ht2).le,?_,?_,?_⟩
  · have hroot : (w:ℝ)*V*t = √((2*r*V)*w*log w) := by
      rw [show 2*r*V*w*log w = (w:ℝ)*V*(2*r*log w) by ring,← he,
        show (w:ℝ)*V*((w:ℝ)*V*t^2) = ((w:ℝ)*V*t)^2 by ring,sqrt_sq (by positivity)]
    have hc' : (w:ℝ)*t^2*b^3 = C*log w := by
      unfold C
      field_simp
      linarith only [he]
    have hl' := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at hl'
    rw [hroot,hc',sqrt_mul hp.le]
    linarith only [hl',hc,mul_le_mul_of_nonneg_left hl' hc.le]
  · rw [he',sub_eq_add_neg,Real.rpow_add hp,← sqrt_eq_rpow]
    rw [sqrt_mul hp.le] at hx
    field_simp
    rw [mul_comm r (2:ℝ)]
    linarith only [hx]
  · rw [exp_sub,he',hx]
    refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < √(2*r)*√(log w)) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) ?_
    exact le_of_eq (by ring)

end
open Lean in
run_cmd do
  for decl in [``equalPositive_tilt] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
