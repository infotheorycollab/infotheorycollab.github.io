import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy

open Polynomial

/-- Enumerate degree-d monomials in r variables with every exponent less than p.
No primality or positivity assumptions are needed. -/
theorem coefficient (r p d : ℕ) :
    Fintype.card { e : Fin r → Fin p // ∑ i, (e i).val = d } =
      ((∑ i ∈ Finset.range p, (X : Polynomial ℕ) ^ i)^r).coeff d := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_pow', finsetSum_coeff, Fintype.card_subtype]
  simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow, Fintype.piFinset_univ]
  simp [eq_comm]

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy

open Lean InfoTheory.PaperProofs.BatchCodesMultisetRedundancy in
run_cmd do
  let axs ← collectAxioms ``coefficient
  unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Untrusted axioms for coefficient: {axs}"
