import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetPrecisionAfter
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NamedBudgetAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableRationalLower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveErrorConvergence

/-! Draft: a strict candidate has accepted rational lower outputs close to its objective. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem strict_candidate_lower_precise {l u : ℚ} (hl : 1 < l) (hlu : l ≤ u)
    (a : List ℚ) {A : ℝ} (hcomp : entropyBudgetComputable A)
    (hzero : (∫ r, |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 1)
    (htwo : (∫ r, r^2 * |computableSpectrumInverse l u (rationalPolynomialOfList a) r|) < 4*A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (name : ℕ → ℕ), Computable name ∧ ∃ (R : ℚ) (N n k m : ℕ),
      0 < R ∧ 0 < N ∧ 1 ≤ k ∧
      (executableBudgetUpper l u R a N n k 0 : ℝ) < 1 ∧
      (executableBudgetUpper l u R a N n k 2 : ℝ) < 4*(rationalBudgetLower name m : ℝ) ∧
      (rationalBudgetLower name m : ℝ) ≤ A ∧
      (∫ s in (l : ℝ)..(u : ℝ),
        ((computableSpectrumPolynomial l u (rationalPolynomialOfList a)).map (Rat.castHom ℝ)).eval s *
          s ^ (-(3 : ℝ))) - ε < (executableObjectiveLower l u a N : ℝ) := by
  obtain ⟨name,hname,hfast⟩ := hcomp
  obtain ⟨η,hη,haccept⟩ := strict_budget_acceptance hzero htwo
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  have he := (objective_rational_error_tendsto_zero p l u).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε/2 by linarith))
  obtain ⟨Nmin,hNmin⟩ := Filter.eventually_atTop.mp he
  obtain ⟨R,hR,N,hNmin',hN,n,k,hk,h0,h2⟩ :=
    executable_budgets_precise_after (by linarith : 0 ≤ l) hlu a Nmin hη
  have hm : ∃ m, A-η/4 < (rationalBudgetLower name m : ℝ) :=
    ((rationalBudgetLower_tendsto name hfast).eventually
      (Ioi_mem_nhds (by linarith : A-η/4 < A))).exists
  obtain ⟨m,hm⟩ := hm
  obtain ⟨hpass0,hpass2⟩ := haccept _ _ _ h0 h2 hm
  have hobj := objective_rational_enclosure (by linarith : 1 ≤ l) hlu a hN
  dsimp only at hobj
  have herr := hNmin N hNmin'
  refine ⟨name,hname,R,N,n,k,m,hR,hN,hk,hpass0,hpass2,
    rationalBudgetLower_le name hfast m, ?_⟩
  unfold executableObjectiveLower
  push_cast
  dsimp [p] at herr
  linarith [(abs_le.mp hobj).2]

run_cmd do
  for declaration in #[``strict_candidate_lower_precise] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
