import InfoTheory.Core.Quantum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Von Neumann entropy on arbitrary finite index types

`S A` is the entropy in bits of the multiset of roots of the characteristic polynomial; for a
Hermitian matrix these roots are its eigenvalues.  The basic lemmas follow the same pattern as the
generic entropy used in the superactivation paper module.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Polynomial
open scoped Matrix ComplexOrder ComplexConjugate Kronecker BigOperators

/-- Von Neumann entropy (bits) of a square matrix on a finite index type. -/
def S {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map (fun z => negPLogP z.re)).sum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem S_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    S A = ∑ i, negPLogP (hA.eigenvalues i) := by
  unfold S
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

theorem S_cycle (M : Matrix ι κ ℂ) (N : Matrix κ ι ℂ) : S (M * N) = S (N * M) := by
  have h := congrArg Polynomial.roots (charpoly_mul_comm' M N)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero)] at h
  have hv := congrArg (fun s => (Multiset.map (fun z : ℂ => negPLogP z.re) s).sum) h
  simp only [roots_X_pow, Multiset.map_add, Multiset.sum_add,
    Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
    Complex.zero_re] at hv
  have h0 : negPLogP 0 = 0 := by simp [negPLogP]
  simp only [h0, smul_zero, zero_add] at hv
  exact hv

theorem S_reindex (e : ι ≃ κ) (A : Matrix ι ι ℂ) : S (Matrix.reindex e e A) = S A := by
  unfold S
  rw [charpoly_reindex]

theorem S_diag (p : ι → ℂ) : S (Matrix.diagonal p) = ∑ i, negPLogP (p i).re := by
  rw [S, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem S_unitary_conj (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (A : Matrix ι ι ℂ) :
    S (U * A * Uᴴ) = S A := by
  rw [S_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem negPLogP_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p * q) = p * negPLogP q + negPLogP p * q := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, negPLogP]
  rcases hq.eq_or_lt with k | k
  · simp [← k, negPLogP]
  simp only [negPLogP, if_neg (not_le.mpr h), if_neg (not_le.mpr k),
    if_neg (not_le.mpr (mul_pos h k)), log2, Real.log_mul h.ne' k.ne']
  ring

/-- Spectral data of a Hermitian matrix in coordinates. -/
theorem spectral_coords {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    (∀ r s, A r s = ∑ i, U r i * (hA.eigenvalues i : ℂ) * star (U s i)) ∧
    (∀ i j, ∑ r, star (U r i) * U r j = if i = j then 1 else 0) ∧
    (∀ r s, ∑ i, U r i * star (U s i) = if r = s then 1 else 0) := by
  intro U
  have hu1 : Uᴴ * U = 1 := (hA.eigenvectorUnitary).2.1
  have hu2 : U * Uᴴ = 1 := (hA.eigenvectorUnitary).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro r s
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      Matrix.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · intro i j
    have := congrFun (congrFun hu1 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · intro r s
    have := congrFun (congrFun hu2 r) s
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
