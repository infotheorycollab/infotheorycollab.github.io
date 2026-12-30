import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FixedRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open Finset

variable {ζ : ℂ} {n i j k : ℕ} {r M : ℝ}

theorem character_sum (h : IsPrimitiveRoot ζ n) (hj : j < n) (hk : k < n) :
    (∑ i ∈ range n, (ζ^j/ζ^k)^i) = if j = k then (n:ℂ) else 0 := by
  have hn : n ≠ 0 := by omega
  have hz : ζ ≠ 0 := h.ne_zero hn
  split
  · subst j
    simp [div_self (pow_ne_zero k hz)]
  next he =>
    have hd : ζ^j / ζ^k ≠ 1 :=
      fun ht => he (h.pow_inj hj hk ((div_eq_one_iff_eq (pow_ne_zero k hz)).mp ht))
    rw [geom_sum_eq hd,div_pow,pow_right_comm ζ j n,pow_right_comm ζ k n,h.pow_eq_one]
    simp

theorem extract (h : IsPrimitiveRoot ζ n) (hk : k < n) (a : ℕ → ℂ) (r : ℝ) :
    (∑ i ∈ range n, (∑ j ∈ range n, a j * (↑r * ζ^i)^j) / (ζ^k)^i) =
      a k * (↑r : ℂ)^k * n := by
  have sd (f : ℕ → ℂ) (x : ℂ) : (∑ j ∈ range n, f j) / x = ∑ j ∈ range n, f j / x := by
    simp only [div_eq_mul_inv,sum_mul]
  simp_rw [sd]
  rw [Finset.sum_comm]
  have he (j i : ℕ) :
      a j * (↑r * ζ^i)^j / (ζ^k)^i = a j * (↑r:ℂ)^j * (ζ^j/ζ^k)^i := by
    rw [mul_pow,pow_right_comm ζ i j,div_pow]
    ring
  simp_rw [he,← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [character_sum h hk hk,if_pos rfl]
  intro j hj hne
  rw [character_sum h (mem_range.mp hj) hk,if_neg hne,mul_zero]

/-- Finite Fourier averaging on the circle replaces complex integration. -/
theorem circle (a : ℕ → ℂ) (hk : k < n) (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖∑ j ∈ range n, a j*z^j‖ ≤ M) :
    ‖a k‖ * r^k ≤ M := by
  have hn : n ≠ 0 := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hu : ‖ζ‖ = 1 := hz.norm'_eq_one hn
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
  rw [show ‖a k‖ * r^k * n = ‖a k * (↑r:ℂ)^k * n‖ by
    simp [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hr],← extract hz hk a r]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ range n, M)
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_div,norm_pow,norm_pow,hu,one_pow,one_pow,div_one]
    exact h _ (by simp [norm_mul,norm_pow,hu,Real.norm_eq_abs,abs_of_nonneg hr])
  simp [mul_comm]

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.character_sum, ``Boundary.extract, ``Boundary.circle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
