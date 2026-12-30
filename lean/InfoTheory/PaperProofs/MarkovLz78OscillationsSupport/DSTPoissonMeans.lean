import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTBinomialDifferences
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Poissonization of the finite stack-count recurrences. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem countMean_eq_sum_poissonAffineCoeff {s : ℕ} (M : PosMarkov s) (a b : Fin s → ℝ)
    (mean : Fin s → ℕ → ℝ) (hZero : ∀ i, mean i 0 = 0)
    (hRec : ∀ i n, mean i (n + 1) = a i + b i * (n : ℝ) +
      ∑ j, binomialSampleMean (M.P i j) (mean j) n) (n : ℕ) (i : Fin s) :
    mean i n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * poissonAffineCoeff M a b k i := by
  have hDiff : fwdDiff (1 : ℕ) = stackDifference := rfl
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (mean i) n 0
  simpa only [hDiff, zero_add, nsmul_eq_mul, mul_one, Nat.cast_id,
    dst_poissonAffineCoeff_of_countRecurrence M a b mean hZero hRec] using h

private theorem poisson_cauchy_term (c z : ℝ) {n k : ℕ} (hk : k ≤ n) :
    c * z ^ k / (k.factorial : ℝ) * (z ^ (n - k) / ((n - k).factorial : ℝ)) =
      (n.choose k : ℝ) * c * z ^ n / (n.factorial : ℝ) := by
  have hChoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk' : 0 < (k.factorial : ℝ) := by positivity
  have hnk' : 0 < ((n - k).factorial : ℝ) := by positivity
  have hn' : 0 < (n.factorial : ℝ) := by positivity
  have hInv : 1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.choose k : ℝ) / (n.factorial : ℝ) := by
    apply (div_eq_div_iff (mul_ne_zero hk'.ne' hnk'.ne') hn'.ne').mpr
    rw [one_mul]
    nlinarith only [hChoose]
  calc
    _ = c * (z ^ k * z ^ (n - k)) * (1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) := by
      field_simp
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk, hInv]; ring

/-- Once the finite stack-count recurrence is established, its genuine
Poisson expectation equals the analytic solution already used in the
renewal data. This equality follows by a Cauchy product with the
exponential series, using the forward-difference coefficients. -/
theorem poissonMean_eq_canonical_of_countRecurrence {s : ℕ} (M : PosMarkov s)
    (a b : Fin s → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) (hb : ∀ i, |b i| ≤ C)
    (mean : Fin s → ℕ → ℝ) (hZero : ∀ i, mean i 0 = 0)
    (hRec : ∀ i n, mean i (n + 1) = a i + b i * (n : ℝ) +
      ∑ j, binomialSampleMean (M.P i j) (mean j) n) (i : Fin s) (z : ℝ) :
    Real.exp (-z) * (∑' n : ℕ, mean i n * z ^ n / (n.factorial : ℝ)) =
      poissonAffineSeries M a b i z := by
  let f (n : ℕ) := poissonAffineCoeff M a b n i * z ^ n / (n.factorial : ℝ)
  let g (n : ℕ) := z ^ n / (n.factorial : ℝ)
  have hF : Summable (fun n => ‖f n‖) := summable_poissonAffineCoeff_egf M a b hC ha hb i z
  have hG : Summable (fun n => ‖g n‖) := by
    convert Real.summable_pow_div_factorial |z| using 1
    funext n
    dsimp [g]
    rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  have hExp : (∑' n, g n) = Real.exp z := by
    simpa only [g, Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
  have hPart (n : ℕ) : (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
      mean i n * z ^ n / (n.factorial : ℝ) := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          poissonAffineCoeff M a b k i * z ^ n / (n.factorial : ℝ) := by
        exact Finset.sum_congr rfl fun k hk => poisson_cauchy_term _ _
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul,
        ← countMean_eq_sum_poissonAffineCoeff M a b mean hZero hRec n i]
  have hProd := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF hG
  simp_rw [hPart, hExp, show (∑' n, f n) = poissonAffineSeries M a b i z from rfl] at hProd
  rw [← hProd, ← mul_assoc, mul_comm (Real.exp (-z)), mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
