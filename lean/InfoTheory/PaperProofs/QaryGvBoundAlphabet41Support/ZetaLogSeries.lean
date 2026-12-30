import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The log of the norm of the zeta numerator is the convergent series
of its reciprocal-root traces, inside their common disk of convergence. -/
theorem logNorm_rootProduct {ι : Type*} [Fintype ι] (root : ι → ℂ) {z : ℝ}
    (h : ∀ i, ‖(z : ℂ) * root i‖ < 1) :
    Real.log ‖∏ i, (1 - (z : ℂ) * root i)‖ =
      ∑' j : ℕ, -(∑ i, (root i ^ (j + 1)).re) * (z ^ (j + 1) / (j + 1)) := by
  let w (i : ι) := (z : ℂ) * root i
  let term (i : ι) (j : ℕ) := (w i ^ (j + 1) / (j + 1 : ℂ)).re
  have hRoot (i : ι) : HasSum (term i) (-Real.log ‖1 - w i‖) := by
    simpa only [term, Complex.reCLM_apply, Complex.neg_re, Complex.log_re] using
      Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' (h i))
  have hNonzero (i : ι) : ‖1 - w i‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro he
    have hwi : 1 = w i := sub_eq_zero.mp he
    have hi : ‖w i‖ < 1 := h i
    rw [← hwi, norm_one] at hi
    exact (lt_irrefl _ hi).elim
  have hTerm (i : ι) (j : ℕ) :
      term i j = (root i ^ (j + 1)).re * (z ^ (j + 1) / (j + 1)) := by
    have hcast : (j + 1 : ℂ) = (((j : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
    dsimp only [term, w]
    rw [hcast, Complex.div_ofReal_re, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    ring
  change Real.log ‖∏ i, (1 - w i)‖ = _
  calc
    _ = ∑ i, Real.log ‖1 - w i‖ := by
      rw [Complex.norm_prod, Real.log_prod (fun i _ => hNonzero i)]
    _ = -(∑ i, ∑' j, term i j) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [(hRoot i).tsum_eq, neg_neg]
    _ = -(∑' j, ∑ i, term i j) := by
      rw [Summable.tsum_finsetSum (fun i _ => (hRoot i).summable)]
    _ = _ := by
      rw [← tsum_neg]
      apply tsum_congr
      intro j
      simp only [hTerm, ← sum_mul, neg_mul]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``logNorm_rootProduct do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "logNorm_rootProduct depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
