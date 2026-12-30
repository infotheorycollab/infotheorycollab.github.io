import Mathlib.Analysis.Matrix.Order
import Lean

/-! The largest eigenvalue of a positive input is its operator norm. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem posSemidef_isGreatest_eigenvalue_norm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    IsGreatest (Set.range hX.isHermitian.eigenvalues) ‖X‖ := by
  let w := hX.isHermitian.eigenvalues
  let u : I → ℂ := fun i => w i
  have hu (i : I) : ‖u i‖ = w i := by
    simp [u, w, abs_of_nonneg (hX.eigenvalues_nonneg i)]
  have hNorm : ‖X‖ = ‖u‖ := by
    conv_lhs => rw [hX.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hEq : ‖X‖ = w i := by
    rw [hNorm, ← hu i]
    apply le_antisymm _ (norm_le_pi_norm u i)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      rw [hu, hu]
      exact hi j (Finset.mem_univ j)
  rw [hEq]
  refine ⟨⟨i, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hi j (Finset.mem_univ j)

run_cmd do
  let result := ``posSemidef_isGreatest_eigenvalue_norm
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
