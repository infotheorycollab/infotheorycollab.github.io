import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.DepolarizingFactorization

/-! # Operational Choi extremal eigenvalues after output depolarization -/

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix ComplexOrder

noncomputable section

private theorem unitEigenvector_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    let x : ι → ℂ := hA.eigenvectorBasis i
    (∑ j, Complex.normSq (x j) = 1) ∧ (star x ⬝ᵥ (A *ᵥ x)).re = hA.eigenvalues i := by
  intro x
  have hn : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn
  exact ⟨by simpa [x, Complex.normSq_eq_norm_sq] using hn,
    by simpa [x, RCLike.re_to_complex] using (hA.eigenvalues_eq i).symm⟩

private theorem choiMinimum_rayleigh_attains {d : ℕ} (hd : 0 < d) (N : QuantumChannel d 2) :
    ∃ x : Fin d × Fin 2 → ℂ, (∑ j, Complex.normSq (x j) = 1) ∧
      (star x ⬝ᵥ (choiMat N *ᵥ x)).re = choiMinimum hd N := by
  let eig := (choiMat_posSemidef hd N).isHermitian.eigenvalues
  have hm := Finset.min'_mem (Finset.univ.image eig)
    ⟨_, Finset.mem_image.mpr ⟨(⟨0, hd⟩, 0), Finset.mem_univ _, rfl⟩⟩
  change choiMinimum hd N ∈ Finset.univ.image eig at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨_, (unitEigenvector_rayleigh (choiMat_posSemidef hd N).isHermitian i).1,
    (unitEigenvector_rayleigh (choiMat_posSemidef hd N).isHermitian i).2.trans hi⟩

/-- Output depolarization scales the original Choi matrix and fills the remainder uniformly. -/
theorem choiMat_depolarization {d : ℕ} (hd : 0 < d) (N Nₗ : QuantumChannel d 2)
    (lam : ℝ) (hN : ∀ X, Nₗ.applyMat X = depolMap lam (N.applyMat X)) :
    choiMat Nₗ = (lam : ℂ) • choiMat N + (((1 - lam) / (2 * (d : ℝ)) : ℝ) : ℂ) • 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [choiMat, Matrix.of_apply, hN, depolMap, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, applyMat_trace]
  have htr : (Matrix.single a c (1 : ℂ)).trace = if a = c then 1 else 0 := by
    simp [Matrix.trace, Matrix.single_apply, ite_and, eq_comm]
  rw [htr]
  by_cases hac : a = c <;> by_cases hbe : b = e <;>
    simp [hac, hbe, Prod.mk.injEq] <;> push_cast <;> field_simp <;> ring

private theorem depolarized_choi_rayleigh {d : ℕ} (hd : 0 < d)
    (N Nₗ : QuantumChannel d 2) (lam : ℝ)
    (hN : ∀ X, Nₗ.applyMat X = depolMap lam (N.applyMat X))
    (x : Fin d × Fin 2 → ℂ) (hx : ∑ j, Complex.normSq (x j) = 1) :
    (star x ⬝ᵥ (choiMat Nₗ *ᵥ x)).re =
      lam * (star x ⬝ᵥ (choiMat N *ᵥ x)).re + (1 - lam) / (2 * (d : ℝ)) := by
  have hunit : star x ⬝ᵥ x = 1 := by
    simp only [dotProduct, Pi.star_apply]
    simp_rw [mul_comm (star _) _, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, hx,
      Complex.ofReal_one]
  rw [choiMat_depolarization hd N Nₗ lam hN]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hunit, mul_one, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact scaling for the actual spectral shrinkage of the depolarized channel. -/
theorem thm_spin_depol_scaling_spectral {d : ℕ} (hd : 0 < d) (N Nₗ : QuantumChannel d 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hN : ∀ X, Nₗ.applyMat X = depolMap lam (N.applyMat X)) :
    maxBlochRadius Nₗ = lam * maxBlochRadius N ∧
      depolShrinkage d (choiMinimum hd Nₗ) =
        lam * depolShrinkage d (choiMinimum hd N) := by
  have h := thm_spin_depol_scaling hd N Nₗ (choiMinimum hd N) lam hlam hN
  refine ⟨h.1, ?_⟩
  have hmin : choiMinimum hd Nₗ =
      lam * choiMinimum hd N + (1 - lam) / (2 * (d : ℝ)) := by
    apply le_antisymm
    · obtain ⟨x, hx, heq⟩ := choiMinimum_rayleigh_attains hd N
      have hle := choiMinimum_rayleigh_lower hd Nₗ x hx
      rwa [depolarized_choi_rayleigh hd N Nₗ lam hN x hx, heq] at hle
    · obtain ⟨x, hx, heq⟩ := choiMinimum_rayleigh_attains hd Nₗ
      have hle := mul_le_mul_of_nonneg_left (choiMinimum_rayleigh_lower hd N x hx) hlam
      rw [depolarized_choi_rayleigh hd N Nₗ lam hN x hx] at heq
      rw [← heq]
      linarith only [hle]
  rw [hmin]
  exact h.2

/-- The spin raising operator has the exact rank of its nonzero superdiagonal. -/
theorem spinRaisingMat_rank (n : ℕ) : (spinRaisingMat n).rank = n := by
  apply le_antisymm ?_ (spinRaisingMat_rank_ge n)
  have hr := Matrix.rank_le_card_of_support_subset (spinRaisingMat n)
    (Finset.univ.erase (Fin.last n))
  have hs : Function.support (spinRaisingMat n).row ⊆ (↑(Finset.univ.erase (Fin.last n)) : Set (Fin (n + 1))) := by
    intro i hi
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]
    intro he
    subst i
    apply hi
    ext j
    simp [Matrix.row, spinRaisingMat, show j.val ≠ n + 1 by omega]
  simpa using hr hs

end

end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
