import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TwoUserDelay
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Lean.Util.CollectAxioms

/-! The probability law of an actual slot in the symmetric two-user MPR queue. -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams

noncomputable section

variable (P : TwoUserParams)

private def marks (i : Fin 4) : ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (1, 1)] i

private def arrivalMass (i : Fin 4) : ℝ :=
  ![(1 - P.lam) * (1 - P.lam), P.lam * (1 - P.lam),
    (1 - P.lam) * P.lam, P.lam * P.lam] i

private def departureMass (x : ℕ × ℕ) (i : Fin 4) : ℝ :=
  if x.1 = 0 ∧ x.2 = 0 then ![1, 0, 0, 0] i
  else if 0 < x.1 ∧ x.2 = 0 then ![1 - P.p * P.q1, P.p * P.q1, 0, 0] i
  else if x.1 = 0 ∧ 0 < x.2 then ![1 - P.p * P.q1, 0, P.p * P.q1, 0] i
  else
    let both := P.p ^ 2 * P.q12
    let single := P.p * (1 - P.p) * P.q1 + P.p ^ 2 * (P.q2 - P.q12)
    ![1 - muTwoUser P.q1 P.q2 P.p + both, single, single, both] i

private theorem arrivalMass_nonneg (i : Fin 4) : 0 ≤ P.arrivalMass i := by
  have h₀ := P.lam_pos.le
  have h₁ := sub_nonneg.mpr P.lam_lt_one.le
  fin_cases i
  · exact mul_nonneg h₁ h₁
  · exact mul_nonneg h₀ h₁
  · exact mul_nonneg h₁ h₀
  · exact mul_nonneg h₀ h₀

private theorem departureMass_nonneg (x : ℕ × ℕ) (i : Fin 4) :
    0 ≤ P.departureMass x i := by
  have hpq : 0 ≤ P.p * P.q1 := mul_nonneg P.p_pos.le P.q1_pos.le
  have hpq' : 0 ≤ 1 - P.p * P.q1 := by
    apply sub_nonneg.mpr
    exact mul_le_one₀ P.p_le_one P.q1_pos.le P.q1_le_one
  obtain ⟨hBoth, hSingle, hNeither⟩ := P.twoUserP_prob_nonneg_int
  unfold departureMass
  split_ifs <;> fin_cases i <;> simp [hpq, hpq', hBoth, hSingle, hNeither]

private theorem arrivalMass_sum : ∑ i : Fin 4, P.arrivalMass i = 1 := by
  simp [Fin.sum_univ_succ, arrivalMass]
  ring

private theorem departureMass_sum (x : ℕ × ℕ) : ∑ i : Fin 4, P.departureMass x i = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, departureMass]
  split_ifs <;> simp [muTwoUser] <;> ring

private def marksLaw (x : ℕ × ℕ) : PMF (Fin 4 × Fin 4) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (P.departureMass x z.1 * P.arrivalMass z.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
      mul_nonneg (P.departureMass_nonneg x z.1) (P.arrivalMass_nonneg z.2))]
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, P.arrivalMass_sum, P.departureMass_sum])

private def nextState (x : ℕ × ℕ) (z : Fin 4 × Fin 4) : ℕ × ℕ :=
  (x.1 - (marks z.1).1 + (marks z.2).1, x.2 - (marks z.1).2 + (marks z.2).2)

/-- Independent Bernoulli arrivals following a reception with the specified joint law. -/
def slotLaw (x : ℕ × ℕ) : PMF (ℕ × ℕ) := (P.marksLaw x).map (nextState x)

/-- The four occupancy cases in the delay proof calculate actual conditional expectations. -/
theorem integral_slotLaw (f : ℕ × ℕ → ℝ) (x : ℕ × ℕ) :
    (∫ y, f y ∂(P.slotLaw x).toMeasure) = P.twoUserP f x := by
  rw [slotLaw, ← PMF.toMeasure_map (nextState x) (P.marksLaw x) Measurable.of_discrete,
    integral_map_of_stronglyMeasurable Measurable.of_discrete Measurable.of_discrete.stronglyMeasurable,
    PMF.integral_eq_sum]
  have hmass (z : Fin 4 × Fin 4) :
      (P.marksLaw x z).toReal = P.departureMass x z.1 * P.arrivalMass z.2 := by
    rw [marksLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
    exact mul_nonneg (P.departureMass_nonneg x z.1) (P.arrivalMass_nonneg z.2)
  simp only [hmass, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rcases x with ⟨i, j⟩
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [Fin.sum_univ_succ, departureMass, arrivalMass, nextState, marks, twoUserP, arrivalExpect] <;> ring

/-- One-step expectations are defined for every real test, since a slot has finite support. -/
theorem integrable_slotLaw (f : ℕ × ℕ → ℝ) (x : ℕ × ℕ) :
    Integrable f (P.slotLaw x).toMeasure := by
  rw [slotLaw, ← PMF.toMeasure_map (nextState x) (P.marksLaw x) Measurable.of_discrete]
  rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

open Lean Elab Command in
run_cmd do
  for n in [``integral_slotLaw, ``integrable_slotLaw] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay.TwoUserParams
