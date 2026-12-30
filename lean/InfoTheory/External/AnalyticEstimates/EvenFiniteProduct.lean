import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Expressing the even part of a finite product in the squared radius. -/

namespace InfoTheory.External.AnalyticEstimates

private theorem average_powers (t : ℝ) (k : ℕ) :
    (t ^ k + (-t) ^ k) / 2 = if k % 2 = 0 then (t ^ 2) ^ (k / 2) else 0 := by
  by_cases h : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    rw [if_pos h]
    nth_rw 1 2 [hk]
    rw [pow_mul, pow_mul, neg_sq]
    ring
  · have hk : k = 2 * (k / 2) + 1 := by omega
    rw [if_neg h, hk, pow_add, pow_add, pow_mul, pow_mul, neg_sq, pow_one, pow_one]
    ring

/-- The symmetrized product of the factors cᵢ + t bᵢ is a polynomial in t²,
with its even coefficients indexed by subsets. -/
theorem even_finiteProduct_eq_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c b : ι → ℝ) (t : ℝ) :
    ((∏ i ∈ s, (t * b i + c i)) + ∏ i ∈ s, ((-t) * b i + c i)) / 2 =
      ∑ a ∈ s.powerset, if a.card % 2 = 0 then
        (t ^ 2) ^ (a.card / 2) * (∏ i ∈ a, b i) * ∏ i ∈ s \ a, c i else 0 := by
  rw [Finset.prod_add, Finset.prod_add, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hf : (t ^ a.card * (∏ i ∈ a, b i) * ∏ i ∈ s \ a, c i) +
      (-t) ^ a.card * (∏ i ∈ a, b i) * ∏ i ∈ s \ a, c i =
      (t ^ a.card + (-t) ^ a.card) * (∏ i ∈ a, b i) * ∏ i ∈ s \ a, c i := by ring
  rw [hf]
  calc
    _ = ((t ^ a.card + (-t) ^ a.card) / 2) * (∏ i ∈ a, b i) * ∏ i ∈ s \ a, c i := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [average_powers]; split <;> simp

end InfoTheory.External.AnalyticEstimates

open InfoTheory.External.AnalyticEstimates in
run_cmd do
  let result := ``even_finiteProduct_eq_sum_sq
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
