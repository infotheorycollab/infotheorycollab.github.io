import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BinaryChi

/-! Mutual information of binary signs versus squared correlation.
A constant marginal gives zero information. In that case the numerator
also vanishes, so the totalized real quotient in Lean is zero. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

lemma binary_fractions {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : a+b = 1) (hq : c+d = 1) (z : ℝ) :
    ((z/4)^2/(a*c)+(z/4)^2/(a*d))+((z/4)^2/(b*c)+(z/4)^2/(b*d)) =
      z^2/(4*a*b*(4*c*d)) := by
  have he : (a+b)*(c+d) = 1 := by rw [hp,hq,mul_one]
  field_simp
  linarith only [congrArg (fun w => z^2*w) he]

lemma sign_chisq (P : ProbDist (Bool × Bool)) :
    (∑ z, (P.pmf z-(P.fst.prod P.snd).pmf z)^2/(P.fst.prod P.snd).pmf z) =
      (signCov P)^2/(signVar P.fst*signVar P.snd) := by
  simp_rw [centered_binary]
  by_cases h : signCov P = 0
  · simp [h]
  have hu (a b : Bool) : P.fst.pmf a ≠ 0 ∧ P.snd.pmf b ≠ 0 := by
    apply mul_ne_zero_iff.mp
    change (P.fst.prod P.snd).pmf (a,b) ≠ 0
    intro hz
    have hh := centered_binary P (a,b)
    rw [absCont_prod_marginals P _ hz,hz] at hh
    have hc : signCov P/4 ≠ 0 := div_ne_zero h (by norm_num)
    exact (pow_ne_zero 2 hc) (by simpa using hh.symm)
  have hp := P.fst.sum_one
  have hq := P.snd.sum_one
  rw [Fintype.sum_bool] at hp hq
  rw [Fintype.sum_prod_type,(sign_variance P.fst).1,(sign_variance P.snd).1]
  simp only [Fintype.sum_bool,ProbDist.prod]
  exact binary_fractions (hu true true).1 (hu false false).1
    (hu true true).2 (hu false false).2 hp hq _

theorem binary_information_covariance (P : ProbDist (Bool × Bool)) :
    Real.log 2 * mutualInfo P ≤ (signCov P)^2/(signVar P.fst*signVar P.snd) := by
  rw [mutualInfo_eq_klDivergence]
  exact (kl_centered_bound _ _ (absCont_prod_marginals P)).trans_eq (sign_chisq P)

end
run_cmd do
  for result in #[``binary_fractions, ``sign_chisq, ``binary_information_covariance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
