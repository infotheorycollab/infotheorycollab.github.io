import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltResidual

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def logError (x : ℝ) := -log (1-x) - x - x^2/2

theorem logError_bounds {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1/2) :
    0 ≤ logError x ∧ logError x ≤ x^3 := by
  let D := Icc (0:ℝ) (1/2)
  have hd (y : ℝ) (hy : y ∈ D) : HasDerivAt logError (y^2/(1-y)) y := by
    have h : 0 < 1-y := by linarith [hy.2]
    unfold logError
    convert (((((hasDerivAt_id' y).const_sub 1).log h.ne').neg.sub
      (hasDerivAt_id' y)).sub (((hasDerivAt_id' y).pow 2).div_const 2)) using 1
    dsimp
    field_simp
    ring
  have h₁ : MonotoneOn logError D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    exact div_nonneg (sq_nonneg _) (by linarith [(show y ∈ D from interior_subset hy).2])
  have he (y : ℝ) (hy : y ∈ D) : HasDerivAt (fun t => t^3 - logError t)
      (3*y^2 - y^2/(1-y)) y := by
    simpa using! (((hasDerivAt_id' y).pow 3).sub (hd y hy))
  have h₂ : MonotoneOn (fun y => y^3 - logError y) D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => (he y hy).continuousAt.continuousWithinAt)
      (fun y hy => (he y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have ht : y ≤ 1/2 := (show y ∈ D from interior_subset hy).2
    rw [sub_nonneg,div_le_iff₀ (show 0 < 1-y by linarith)]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg y),sq_nonneg y]
  have hz : (0 : ℝ) ∈ D := ⟨le_rfl, by norm_num⟩
  have h₀ : logError 0 = 0 := by simp [logError]
  have ha := h₁ hz hx hx.1
  have hb := h₂ hz hx hx.1
  constructor <;> linarith

def fourthPolynomial (p r : ℝ) :=
  let a := 1-2*p
  bernCost (1/2) (1-p)/2 + a^2*r^2/8 + a^2*(4+3*a^2)*r^4/64

theorem benchmark_error {p r s : ℝ} (hr : 0 < r ∧ r ≤ 1/8) (hs : 0 ≤ s ∧ s ≤ r)
    (he : (1-2*p)*r = 2*s) :
    |tiltBenchmark p r s - fourthPolynomial p r| ≤ 8*r^6 := by
  have hsq : s^2 ≤ r^2 := pow_le_pow_left₀ hs.1 hs.2 _
  have hr' : r^2 ≤ 1/4 := by nlinarith [hr.1,hr.2]
  have hv : (r*s)^2 ≤ r^2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by linarith) (sq_nonneg r)]
  have h₁ := logError_bounds (x := s^2) ⟨sq_nonneg _,by linarith⟩
  have h₂ := logError_bounds (x := 2*s^2) ⟨by positivity,by linarith⟩
  have h₃ := logError_bounds (x := (r*s)^2) ⟨sq_nonneg _,by linarith⟩
  have h₄ : ((r*s)^2)^2 ≤ r^6 := by
    rw [mul_pow, mul_pow]
    have hsq' : (s^2)^2 ≤ r^2 := by nlinarith [sq_nonneg s]
    linarith only [mul_le_mul_of_nonneg_left hsq' (sq_nonneg (r^2))]
  have hh₁ := pow_le_pow_left₀ (sq_nonneg _) hsq 3
  have hh₂ := pow_le_pow_left₀ (sq_nonneg _) hv 3
  have hp : fourthPolynomial p r =
      bernCost (1/2) (1-p)/2 + s^2/2 + (r*s)^2/4 + 3*s^4/4 := by
    rw [show s = (1-2*p)*r/2 by linarith only [he]]
    unfold fourthPolynomial
    ring
  rw [hp,tiltBenchmark,tiltBase,he,show 2*s*s = 2*s^2 by ring,abs_le]
  unfold logError at h₁ h₂ h₃
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,
    hh₁,hh₂,sq_nonneg ((r*s)^2),pow_nonneg hr.1.le 6]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``benchmark_error
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "benchmark_error depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
