import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Equality
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Pinsker

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

open MdBinaryTransportCovariance

abbrev Triple := Bool × Bool × Bool

/-- Sum of the two side Hamming distortions. -/
noncomputable def cost (P : ProbDist Triple) : ℝ :=
  (P.pmf (false,true,false) + P.pmf (false,true,true) +
   P.pmf (true,false,false) + P.pmf (true,false,true)) +
  (P.pmf (false,false,true) + P.pmf (false,true,true) +
   P.pmf (true,false,false) + P.pmf (true,true,false))

theorem single_cov (P : ProbDist Triple) (h : P.fst.pmf true = 1 / 2) :
    Real.sqrt 2 - 1 - 2 * max (cov P.snd) 0 ≤ cost P := by
  have hs := P.sum_one
  simp only [ProbDist.fst, Fintype.sum_prod_type, Fintype.sum_bool] at hs h
  have hb := side_sum_ge _ _ _ _ _ _ _ _
    (P.nonneg (false,false,false)) (P.nonneg (false,false,true))
    (P.nonneg (false,true,false)) (P.nonneg (false,true,true))
    (P.nonneg (true,false,false)) (P.nonneg (true,false,true))
    (P.nonneg (true,true,false)) (P.nonneg (true,true,true))
    (by linarith) (by linarith)
  simp only [cost, cov, ProbDist.fst, ProbDist.snd, Fintype.sum_bool]
  convert hb using 1 <;> ring_nf

/-- Theorem 1(a). No joint independence across the block is required. -/
theorem block_cov (n : ℕ) (hn : 0 < n) (P : Fin n → ProbDist Triple)
    (h : ∀ t, (P t).fst.pmf true = 1 / 2) :
    let s := Real.sqrt 2 - 1
    let bound := s - 2 * ((∑ t, max (cov (P t).snd) 0) / n)
    bound ≤ (∑ t, cost (P t)) / n ∧
      s - (∑ t, Real.sqrt (Real.log 2 / 2 * mutualInfo (P t).snd)) / n ≤ bound := by
  intro s bound
  refine ⟨block_average n hn _ _ (fun t => single_cov (P t) (h t)), ?_⟩
  apply sub_le_sub_left
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro t _
  exact le_trans (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
    (by norm_num)) (cov_pinsker _)

run_cmd do
  for result in [``Triple, ``cost, ``single_cov, ``block_cov] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
