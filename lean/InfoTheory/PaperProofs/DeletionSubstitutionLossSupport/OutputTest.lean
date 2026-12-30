import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EffectiveWord
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem variational_point {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (v : ℝ) :
    p*v + p - q*exp v ≤ p*log (p/q) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - log (p/q))) hp.le
  rw [exp_sub,exp_log (div_pos hp hq),div_div_eq_mul_div] at h
  field_simp at h
  linarith

noncomputable def normScore (g : Word k → ℝ) (y : Word k) :=
  g y + 1 - ∑ z, ProbDist.uniform.pmf z * exp (g z)

theorem variational_score (P : ProbDist (Word k)) (hp : ∀ i, 0 < P.pmf i) (g : Word k → ℝ) :
    ∑ y, P.pmf y * normScore g y ≤ cost P ProbDist.uniform := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => variational_point (hp y) (uniform_pos y) (g y))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  simpa only [normScore,mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,P.sum_one,one_mul,cost] using h

theorem output_test (P : ProbDist (Word n)) (g : ∀ k, Word k → ℝ) :
    (∑ x, P.pmf x * ∑ u, (masks hq n).pmf u *
      ∑ y, (row hr (extract u x)).pmf y * normScore (g (count u)) y) ≤
    outputCost hr hq P := by
  rw [variable_average hr hq P (fun k => normScore (g k))]
  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (variational_score _ (marginal_pos hr hq P k) _) ?_
  exact (slice_positive hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).le

theorem uniform_weight (y : Word k) :
    ProbDist.uniform.pmf y = Quadratic.weight (Quadratic.fair (Fin k)) y := by
  simp [ProbDist.uniform,Word,Fintype.card_fun,Quadratic.weight,Quadratic.fair,one_div]

run_cmd do
  for result in #[``variational_point, ``variational_score, ``output_test, ``uniform_weight] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
