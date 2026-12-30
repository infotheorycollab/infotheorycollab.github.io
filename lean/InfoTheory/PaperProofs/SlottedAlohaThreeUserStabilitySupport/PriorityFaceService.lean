import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceCovariance

/-! The independent service comparison remains strict at the actual
priority endpoint whenever the dominant queue attempts with positive
probability. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityCollisions (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues) : ℝ :=
  (P.contend : ℝ) * π.toMeasure.real alohaQuadrant11

def priorityService (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues) : ℝ :=
  (1 - (P.clear : ℝ)) *
    (π.toMeasure.real {(0, 0)} + (1 - (P.contend : ℝ)) * π.toMeasure.real alohaQuadrant01)

def priorityIndependentCollisions (a₂ a₃ : ℝ) : ℝ :=
  ((1 - a₂ - a₃) - Real.sqrt ((1 - a₂ - a₃)^2 - 4 * a₂ * a₃)) / 2

def priorityIndependentService (P : PriorityFaceAccess) (A2 A3 : PMF ℕ) : ℝ :=
  let a₂ := priorityArrivalMean A2 / (P.clear : ℝ)
  let a₃ := priorityArrivalMean A3 / (P.clear : ℝ)
  (1 - (P.clear : ℝ)) * (1 - a₂ - a₃ - priorityIndependentCollisions a₂ a₃)

private theorem root_less_of_positive_gap {a b x : ℝ}
    (h : 0 < x - (a + x) * (b + x)) : priorityIndependentCollisions a b < x := by
  let d := (1 - a - b)^2 - 4 * a * b
  have hpositive : 0 < d := by
    nlinarith only [h, sq_nonneg (2 * x - (1 - a - b))]
  have hs := Real.sq_sqrt hpositive.le
  have hn := Real.sqrt_nonneg d
  by_contra! hx
  have hdiff : Real.sqrt d ≤ (1 - a - b) - 2 * x := by
    unfold priorityIndependentCollisions at hx
    dsimp only [d] at hs hn
    linarith only [hx]
  have hsq := mul_self_le_mul_self hn hdiff
  dsimp only [d] at hs
  nlinarith only [hs, hsq, h]

/-- The stationary service rate with user 2 transmitting whenever busy
is strictly below the independent outer service expression for p₁>0. -/
theorem priority_face_strict_service (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3)
    (hp₁ : (P.clear : ℝ) < 1) :
    priorityService P π < priorityIndependentService P A2 A3 := by
  obtain ⟨_, _, hcpos, hcov⟩ := priority_face_positive_covariance P π A2 A3 hinv h2 h3 hmean2 hmean3
  have hpos := hcpos.trans_le hcov
  rw [priority_occupancy_covariance] at hpos
  obtain ⟨hb2, hb3⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  let p := (P.contend : ℝ)
  let a := priorityArrivalMean A2 / (P.clear : ℝ)
  let b := priorityArrivalMean A3 / (P.clear : ℝ)
  let t := π.toMeasure.real alohaQuadrant10
  let u := π.toMeasure.real alohaQuadrant01
  let v := π.toMeasure.real alohaQuadrant11
  let x := priorityCollisions P π
  have hx : x = p * v := rfl
  have ha : a = t + (1 - p) * v := by
    apply (div_eq_iff P.clear_pos.ne').mpr
    linear_combination hb2
  have hb : b = p * u := by
    apply (div_eq_iff P.clear_pos.ne').mpr
    linear_combination hb3
  have hgap : x - (a + x) * (b + x) = p * (v - (t + v) * priorityRho3 π) := by
    rw [ha, hb, hx, priorityRho3]
    dsimp only [u,v]
    ring
  have hgap' : 0 < x - (a + x) * (b + x) := by
    rw [hgap]
    exact mul_pos P.contend_pos hpos
  have hs : priorityService P π = (1 - (P.clear : ℝ)) * (1 - a - b - x) := by
    rw [ha, hb, hx]
    unfold priorityService
    dsimp only [p, t, u, v]
    linear_combination (1 - (P.clear : ℝ)) * aloha_quadrants_total π
  rw [hs]
  change _ < (1 - (P.clear : ℝ)) * (1 - a - b - priorityIndependentCollisions a b)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (root_less_of_positive_gap hgap') _) (sub_pos.mpr hp₁)

open Lean Elab Command in
run_cmd do
  for n in [``priorityCollisions, ``priorityService, ``priorityIndependentCollisions,
      ``priorityIndependentService, ``priority_face_strict_service] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
