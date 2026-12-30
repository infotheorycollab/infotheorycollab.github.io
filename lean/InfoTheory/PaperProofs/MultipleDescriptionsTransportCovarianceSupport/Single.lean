import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Block

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

/-- Single-bit form of the dependence-constrained relaxation. -/
noncomputable def phiOne (σ : ℝ) : ℝ :=
  sInf {d | ∃ P : ProbDist Triple, P.fst.pmf true = 1 / 2 ∧
    mutualInfo P.snd ≤ σ ∧ d = cost P}

/-- Single-letter Pinsker bound for each feasible law. -/
theorem single_information_bound (P : ProbDist Triple) (h : P.fst.pmf true = 1 / 2)
    {σ : ℝ} (hs : mutualInfo P.snd ≤ σ) :
    Real.sqrt 2 - 1 - Real.sqrt (Real.log 2 / 2 * σ) ≤ cost P := by
  refine le_trans (sub_le_sub_left ?_ _) (single_cov P h)
  have hp : 0 ≤ Real.log 2 / 2 := by positivity
  exact (mul_le_mul_of_nonneg_left
    (max_le (le_abs_self (cov P.snd)) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((cov_pinsker P.snd).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs hp)))

run_cmd do
  for result in [``phiOne, ``single_information_bound] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
