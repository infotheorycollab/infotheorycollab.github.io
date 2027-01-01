import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.TensorDiagonal

/-! Auxiliary consequences used in the statements of Lemma 1 and Proposition 2. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

lemma diag_feasible (u : α → β → ℂ) (hu : ∀ i j, star (u i j) * u i j = 1) :
    Feasible (choiMat (diagUnitary u)) := by
  rw [diag_indexed]
  apply exists_lo_decomp_of_controlled _ _ ctrl_system.1
  intro i
  unfold IsUnitary
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b; simp only [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply,hu]

lemma prop_schmidt_scalar_ray {r : ℕ} {A : Fin r → Matrix α α ℂ}
    (ha : ∑ i, (A i)ᴴ * A i = 1) {c : ℝ} (hc : 0 ≤ c) :
    (c:ℂ) • (1 : Matrix α α ℂ) ∈ povmCone (Submodule.span ℂ (Set.range A)) := by
  refine ⟨r,fun i => (Real.sqrt c : ℂ) • A i, fun i =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)),?_⟩
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hc,
    ← Finset.smul_sum,ha]

open Filter in
lemma thm_b3_liminf (g : ℕ → ℝ)
    (h : ∀ᶠ r : ℕ in atTop, (2 * (r:ℝ) - 1) + b3Excess r ≤ g r ∧
      g r ≤ (8 / Real.pi) * r) :
    11 / 2 - 2 * Real.sqrt 5 ≤ liminf (fun r => g r / (2 * (r:ℝ) - 1)) atTop := by
  have ht := thm_b3_linear_excess_and_ratio.2.1
  rw [← ht.liminf_eq]
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun r : ℕ => g r / (2 * (r:ℝ) - 1)) := by
    refine ⟨8 / Real.pi,?_⟩
    change ∀ᶠ r : ℕ in atTop, g r / (2*(r:ℝ)-1) ≤ 8 / Real.pi
    filter_upwards [h,eventually_ge_atTop 1] with r hr hp
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hp
    exact (div_le_iff₀ (by linarith : 0 < 2*(r:ℝ)-1)).mpr (hr.2.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  refine liminf_le_liminf ?_ ht.isBoundedUnder_ge hb.isCoboundedUnder_ge
  filter_upwards [h,eventually_ge_atTop 1] with r hr hp
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hp
  exact div_le_div_of_nonneg_right hr.1 (by linarith)
end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
