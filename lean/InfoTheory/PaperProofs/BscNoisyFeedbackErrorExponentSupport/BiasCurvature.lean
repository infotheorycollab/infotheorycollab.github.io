import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CouplingMinima
import Mathlib.Analysis.Convex.Deriv

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

theorem bern_half {p : ℝ} (hp : 0 < p ∧ p < 1) :
    bernCost (1/2) (1-p) = -log (2*sqrt (p*(1-p))) := by
  have h := mul_pos hp.1 (sub_pos.mpr hp.2)
  unfold bernCost
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, sub_sub_cancel, one_div, log_inv,
    log_mul (by norm_num) (sqrt_pos.mpr h).ne',log_sqrt h.le,log_mul hp.1.ne' (sub_pos.mpr hp.2).ne']
  ring

def biasSlope (v x : ℝ) :=
  (log ((1+x)/2) - log (1-(1+x)/2) - log ((1+v)/2) + log (1-(1+v)/2))/2

theorem bias_deriv (v x : ℝ) (hx : |x| < 1) :
    HasDerivAt (fun t => biasCost t v) (biasSlope v x) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have h₁ : (1+x)/2 ≠ 0 := by linarith
  have h₂ : 1-(1+x)/2 ≠ 0 := by linarith
  have h := ((hasDerivAt_id' x).const_add 1).div_const 2
  have h' := h.const_sub 1
  unfold biasCost bernCost biasSlope
  convert (((h.mul (h.log h₁)).sub (h.mul_const (log ((1+v)/2)))).add
    ((h'.mul (h'.log h₂)).sub (h'.mul_const (log (1-(1+v)/2))))) using 1
  have hp : 1-x ≠ 0 := by linarith
  have hq : 1+x ≠ 0 := by linarith
  rw [show 1-(1+x)/2 = (1-x)/2 by ring]
  field_simp
  ring

theorem bias_second (v x : ℝ) (hx : |x| < 1) :
    HasDerivAt (biasSlope v) (1/(1-x^2)) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have h₁ : (1+x)/2 ≠ 0 := by linarith
  have h₂ : 1-(1+x)/2 ≠ 0 := by linarith
  have h₃ : 1-x^2 ≠ 0 := by nlinarith [mul_pos (by linarith : 0 < 1+x) (by linarith : 0 < 1-x)]
  have h := ((hasDerivAt_id' x).const_add 1).div_const 2
  unfold biasSlope
  convert (((((h.log h₁).sub ((h.const_sub 1).log h₂)).sub_const
    (log ((1+v)/2))).add_const (log (1-(1+v)/2))).div_const 2) using 1
  have hp : 1-x ≠ 0 := by linarith
  have hq : 1+x ≠ 0 := by linarith
  rw [show 1-(1+x)/2 = (1-x)/2 by ring]
  field_simp
  ring

theorem bias_quadratic {a u v : ℝ} (ha : a < 1) (hu : |u| ≤ a) (hv : |v| ≤ a) :
    biasCost u v ≤ (u-v)^2 / (2*(1-a^2)) := by
  let F := fun x => (x-v)^2 / (2*(1-a^2)) - biasCost x v
  let G := fun x => (x-v)/(1-a^2) - biasSlope v x
  let D := Icc (-a) a
  have h₀ (x : ℝ) (hx : x ∈ D) : |x| < 1 := (abs_le.mpr hx).trans_lt ha
  have h₁ (x : ℝ) (hx : x ∈ D) : HasDerivAt F (G x) x := by
    unfold F G
    convert ((((hasDerivAt_id' x).sub_const v).pow 2).div_const (2*(1-a^2))).sub
      (bias_deriv v x (h₀ x hx)) using 1
    dsimp
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have h₂ (x : ℝ) (hx : x ∈ D) : HasDerivAt G (1/(1-a^2) - 1/(1-x^2)) x :=
    (((hasDerivAt_id' x).sub_const v).div_const _).sub (bias_second v x (h₀ x hx))
  have hc : ConvexOn ℝ D F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (h₁ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h₁ x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (h₂ x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have ht : |x| ≤ a := abs_le.mpr (show x ∈ D from interior_subset hx)
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le
    · nlinarith [abs_nonneg x]
    · nlinarith [sq_abs x,abs_nonneg x]
  have hz : HasDerivAt F 0 v := by
    have h := h₁ v (abs_le.mp hv)
    simpa [G,biasSlope] using h
  have he : F v ≤ F u := by
    rcases lt_trichotomy v u with h|h|h
    · have hh := hc.le_slope_of_hasDerivAt (abs_le.mp hv) (abs_le.mp hu) h hz
      rw [slope_def_field] at hh
      rw [le_div_iff₀ (sub_pos.mpr h)] at hh; linarith only [hh]
    · rw [h]
    · have hh := hc.slope_le_of_hasDerivAt (abs_le.mp hu) (abs_le.mp hv) h hz
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
      linarith only [hh]
  have hfv : F v = 0 := by simp [F,biasCost,bernCost]
  rw [hfv] at he
  exact sub_nonneg.mp he
end

open Lean Elab Command in
run_cmd do
  for result in #[``bern_half, ``bias_quadratic] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
