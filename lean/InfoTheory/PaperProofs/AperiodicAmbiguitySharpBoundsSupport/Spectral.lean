module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Hull
public import Mathlib.Analysis.Matrix.PosDef

/-! Simultaneous Schur inequalities via unitary diagonalization and
the rectangular characteristic polynomial identity. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset Matrix Unitary
open scoped Matrix ComplexConjugate ComplexOrder
variable {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℂ}

def diagonalR (A : Matrix α α ℂ) (i : α) := (A i i).re

theorem unit_row (U : unitary (Matrix α α ℂ)) (i : α) :
    ∑ j, ‖U.val i j‖^2 = 1 := by
  have hh := congrArg (fun M : Matrix α α ℂ => M i i) (coe_mul_star_self U)
  apply Complex.ofReal_injective
  simpa only [Unitary.coe_star,Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Complex.mul_conj',Complex.ofReal_sum,Complex.ofReal_pow,one_apply_eq,Complex.ofReal_one] using hh

theorem unit_col (U : unitary (Matrix α α ℂ)) (i : α) :
    ∑ j, ‖U.val j i‖^2 = 1 := by
  simpa using unit_row (star U) i

theorem diagonal_expansion (hA : A.IsHermitian) (i : α) :
    diagonalR A i = ∑ j, ‖hA.eigenvectorUnitary.val i j‖^2 * hA.eigenvalues j := by
  unfold diagonalR
  conv_lhs => rw [hA.spectral_theorem,conjStarAlgAut_apply,Matrix.mul_apply]
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,Matrix.star_apply,Function.comp_apply]
  rw [mul_right_comm]
  simp [Complex.mul_conj',← Complex.ofReal_pow]

theorem diag_excess (hA : A.IsHermitian) (t : ℝ) :
    excess (diagonalR A) t ≤ excess hA.eigenvalues t := by
  let U := hA.eigenvectorUnitary
  calc
    _ ≤ ∑ i, ∑ j, ‖U.val i j‖^2 * max (hA.eigenvalues j - t) 0 := by
      refine sum_le_sum fun i _ => max_le ?_ (sum_nonneg fun _ _ => by positivity)
      rw [diagonal_expansion hA]
      conv_lhs => rhs;rw [← one_mul t,← unit_row U i,sum_mul]
      rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
    _ = _ := by rw [sum_comm];simp only [← sum_mul,unit_col,one_mul,excess]

theorem diag_total (hA : A.IsHermitian) :
    ∑ i, diagonalR A i = ∑ i, hA.eigenvalues i := by
  simp_rw [diagonal_expansion hA]
  rw [sum_comm]
  simp only [← sum_mul,unit_col,one_mul]

theorem trace_sq (hA : A.IsHermitian) :
    ∑ i, ∑ j, ‖A i j‖^2 = ∑ i, hA.eigenvalues i ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = (A*A).trace := by
      simp only [trace,diag_apply, Matrix.mul_apply,Complex.ofReal_sum, Complex.ofReal_pow,
        ← Complex.mul_conj']
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [show conj (A i j) = A j i from congrArg (fun M : Matrix α α ℂ => M j i) hA.eq]
    _ = _ := by
      conv_lhs => rw [hA.spectral_theorem,← map_mul,diagonal_mul_diagonal,
        conjStarAlgAut_apply,trace_mul_cycle, coe_star_mul_self, one_mul,trace_diagonal]
      simp [sq]

open Polynomial in
theorem same_roots (Z : Matrix α β ℂ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((posSemidef_self_mul_conjTranspose Z).1.eigenvalues i) =
      ∑ i, f ((posSemidef_conjTranspose_mul_self Z).1.eigenvalues i) := by
  have h := congrArg (fun p : ℂ[X] => (p.roots.map (fun z => f z.re)).sum)
    (charpoly_mul_comm' Z Zᴴ)
  simp only [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_X_pow,(posSemidef_self_mul_conjTranspose Z).1.roots_charpoly_eq_eigenvalues,
    (posSemidef_conjTranspose_mul_self Z).1.roots_charpoly_eq_eigenvalues] at h
  have hz (n : ℕ) : (Multiset.map (fun z : ℂ => f z.re) (n • ({0} : Multiset ℂ))).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [add_smul,ih,hf]
  simpa [Function.comp_def,hz] using h

theorem spectral_feasible (Z : Matrix α β ℂ) :
    rankSum (posSemidef_self_mul_conjTranspose Z).1.eigenvalues ∈
    feasible (diagonalR (Zᴴ*Z)) (diagonalR (Z*Zᴴ)) := by
  have hp := posSemidef_self_mul_conjTranspose Z
  rw [feasible,Set.mem_ofPred_eq,diag_total hp.1]
  refine ⟨prefix_profile hp.eigenvalues_nonneg,
    prefix_dom hp.eigenvalues_nonneg ?_,prefix_dom hp.eigenvalues_nonneg (fun t _ => diag_excess hp.1 t)⟩
  intro t ht
  apply le_trans (diag_excess (posSemidef_conjTranspose_mul_self Z).1 t)
  exact (same_roots Z (fun u => max (u-t) 0) (max_eq_right (by linarith))).ge

theorem schur (Z : Matrix α β ℂ) :
    Phi (diagonalR (Zᴴ*Z)) (diagonalR (Z*Zᴴ)) ≤
      ∑ i, ∑ j, ‖(Zᴴ*Z) i j‖^2 := by
  rw [trace_sq (posSemidef_conjTranspose_mul_self Z).1,← same_roots Z (· ^ 2) (by norm_num),
    ← prefix_cost _ le_rfl]
  exact phi_upper (spectral_feasible Z)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
