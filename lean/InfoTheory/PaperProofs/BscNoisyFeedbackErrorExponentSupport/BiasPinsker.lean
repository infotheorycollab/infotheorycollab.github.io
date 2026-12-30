import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasCurvature

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Set

theorem bias_pinsker {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| < 1) :
    (u-v)^2/2 ≤ biasCost u v := by
  let F := fun x => biasCost x v - (x-v)^2/2
  let G := fun x => biasSlope v x - (x-v)
  let D := Icc (-1:ℝ) 1
  have h₀ (x : ℝ) (hx : x ∈ interior D) : |x| < 1 := by
    rw [abs_lt]
    simpa only [D,interior_Icc,mem_Ioo] using hx
  have h₁ (x : ℝ) (hx : |x| < 1) : HasDerivAt F (G x) x := by
    unfold F G
    convert (bias_deriv v x hx).sub
      ((((hasDerivAt_id' x).sub_const v).pow 2).div_const 2) using 1
    dsimp
    ring
  have h₂ (x : ℝ) (hx : |x| < 1) : HasDerivAt G (1/(1-x^2)-1) x :=
    (bias_second v x hx).sub ((hasDerivAt_id' x).sub_const v)
  have hcont : Continuous F := (biasCost_cont v).sub (by fun_prop)
  have hc : ConvexOn ℝ D F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn
      (fun x hx => (h₁ x (h₀ x hx)).hasDerivWithinAt)
      (fun x hx => (h₂ x (h₀ x hx)).hasDerivWithinAt) ?_
    intro x hx
    have ht := h₀ x hx
    have hp : 0 < 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [sub_nonneg,le_div_iff₀ hp]
    nlinarith [sq_nonneg x]
  have hz : HasDerivAt F 0 v := by simpa [G,biasSlope] using h₁ v hv
  have he : F v ≤ F u := by
    rcases lt_trichotomy v u with h|h|h
    · have hh := hc.le_slope_of_hasDerivAt (abs_le.mp hv.le) (abs_le.mp hu) h hz
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
      linarith only [hh]
    · rw [h]
    · have hh := hc.slope_le_of_hasDerivAt (abs_le.mp hu) (abs_le.mp hv.le) h hz
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
      linarith only [hh]
  have hfv : F v = 0 := by simp [F,biasCost,bernCost]
  rw [hfv] at he
  exact sub_nonneg.mp he

theorem bern_pinsker {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 < v ∧ v < 1) :
    2*(u-v)^2 ≤ bernCost u v := by
  have h₁ : |2*u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h₂ : |2*v-1| < 1 := abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have h := bias_pinsker h₁ h₂
  unfold biasCost at h
  rw [show (1+(2*u-1))/2 = u by ring,show (1+(2*v-1))/2 = v by ring] at h
  linarith only [h]

theorem agree_quadratic_lower {p r γ : ℝ} (hp : 0 < p ∧ p < 1) (hr : |r| < 1)
    {x : Params} (hx : x ∈ agreeSet γ) :
    2*(x.1-(1-p))^2 + (γ-(1-2*p)*r-2*(x.1-(1-p))*r)^2/2 ≤ agreeObj p r x := by
  rcases x with ⟨u,a,b⟩
  have hu : 0 ≤ u ∧ u ≤ 1 := hx.1.1
  have ha : |a| ≤ 1 := abs_le.mpr hx.1.2.1
  have hb : |b| ≤ 1 := abs_le.mpr hx.1.2.2
  have he : u*a+(1-u)*b = γ := hx.2.1
  have h₀ := bern_pinsker hu (v := 1-p) ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩
  have h₁ := mul_le_mul_of_nonneg_left (bias_pinsker ha hr) hu.1
  have h₂ := mul_le_mul_of_nonneg_left (bias_pinsker hb (v := -r) (by simpa using hr))
    (sub_nonneg.mpr hu.2)
  have h₃ := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg (a-b-2*r))
  rw [← he]
  simp only [agreeObj]
  linarith only [h₀,h₁,h₂,h₃]

theorem disagree_quadratic_lower {p r γ t : ℝ} (hr : |r| < 1)
    (hg : 0 ≤ γ ∧ γ ≤ 1) (ht : |t| ≤ (1-γ^2)/2) :
    bernCost (1/2) (1-p) + γ^2/2 ≤ disagreeObj p r γ t := by
  obtain ⟨ha,hb,_⟩ := disagree_to_agree hg ht
  have hh := bias_pinsker hb (v := -r) (by simpa using hr)
  unfold disagreeObj
  linarith only [bias_pinsker ha hr,hh,sq_nonneg (t-r)]

open Lean Elab Command in
run_cmd do
  for result in #[``agree_quadratic_lower,``disagree_quadratic_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
