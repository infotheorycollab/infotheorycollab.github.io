import InfoTheory.Bridge.Coding

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

open InfoTheory.Bridge

/-- Covariance of the two indicator random variables. -/
noncomputable def cov (P : ProbDist (Bool × Bool)) : ℝ :=
  P.pmf (true,true) - P.fst.pmf true * P.snd.pmf true

/-- Each signed discrepancy has magnitude exactly the absolute covariance. -/
theorem tv_eq_cov (P : ProbDist (Bool × Bool)) :
    tvDistance P (P.fst.prod P.snd) = 2 * |cov P| := by
  have hf := P.fst.sum_one
  have hg := P.snd.sum_one
  rw [Fintype.sum_bool] at hf hg
  have h₁ : P.pmf (true,false) - P.fst.pmf true * P.snd.pmf false = -cov P := by
    rw [show P.snd.pmf false = 1 - P.snd.pmf true by linarith]
    simp only [cov, ProbDist.fst, Fintype.sum_bool]
    ring
  have h₂ : P.pmf (false,true) - P.fst.pmf false * P.snd.pmf true = -cov P := by
    rw [show P.fst.pmf false = 1 - P.fst.pmf true by linarith]
    simp only [cov, ProbDist.snd, Fintype.sum_bool]
    ring
  have h₃ : P.pmf (false,false) - P.fst.pmf false * P.snd.pmf false = cov P := by
    rw [show P.snd.pmf false = 1 - P.snd.pmf true by linarith]
    have he : P.fst.pmf false = P.pmf (false,true) + P.pmf (false,false) := by
      simp only [ProbDist.fst, Fintype.sum_bool]
    linarith
  simp only [tvDistance, Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.prod, h₁, h₂,
    h₃, abs_neg, ← show cov P = P.pmf (true,true) - P.fst.pmf true * P.snd.pmf true from rfl]
  ring

/-- Theorem 1(a), Pinsker step with mutual information measured in bits. -/
theorem cov_pinsker (P : ProbDist (Bool × Bool)) :
    2 * |cov P| ≤ Real.sqrt (Real.log 2 / 2 * mutualInfo P) := by
  have h := pinsker_inequality P _ (absCont_prod_marginals P)
  rw [tv_eq_cov, ← mutualInfo_eq_klDivergence] at h
  apply Real.le_sqrt_of_sq_le
  linarith

run_cmd do
  for result in [``cov, ``tv_eq_cov, ``cov_pinsker] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
