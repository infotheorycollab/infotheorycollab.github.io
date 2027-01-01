module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open InnerProductSpace Module MeasureTheory Submodule
open scoped BigOperators

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Gram–Schmidt removes precisely the projection onto the span of earlier columns. -/
theorem gramSchmidt_eq_starProjection_orthogonal {n : ℕ} (f : Fin n → E) (j : Fin n) :
    gramSchmidt 𝕜 f j = (span 𝕜 (f '' Set.Iio j))ᗮ.starProjection (f j) := by
  let G := gramSchmidt 𝕜 f
  let V := span 𝕜 (G '' Set.Iio j)
  rw [← span_gramSchmidt_Iio 𝕜]
  change G j = Vᗮ.starProjection (f j)
  symm
  apply eq_starProjection_of_mem_orthogonal
  · change G j ∈ Vᗮ
    have h : V ⟂ span 𝕜 ({G j} : Set E) := by
      dsimp [V]
      rw [isOrtho_span]
      rintro v ⟨i, hi, rfl⟩ w hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact gramSchmidt_orthogonal 𝕜 f hi.ne
    exact (isOrtho_iff_le.mp h.symm) (mem_span_singleton_self _)
  · rw [Submodule.orthogonal_orthogonal]
    change f j - gramSchmidt 𝕜 f j ∈ V
    rw [gramSchmidt_def, sub_sub_cancel]
    dsimp [V]
    apply Submodule.sum_mem
    intro i hi
    rw [starProjection_singleton]
    exact smul_mem _ _ (subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)

omit [FiniteDimensional 𝕜 E] in
/-- The residuals used in QR are Borel functions, even on rank-deficient inputs. -/
theorem measurable_gramSchmidt_fin {n : ℕ} [SecondCountableTopology 𝕜] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (j : Fin n) :
    Measurable (fun f : Fin n → E => gramSchmidt 𝕜 f j) := by
  let M : Fin n → Prop := fun i => Measurable (fun f : Fin n → E => gramSchmidt 𝕜 f i)
  show M j
  let hlt : WellFounded (fun i j : Fin n => i < j) := (measure Fin.val).wf
  induction j using hlt.induction with
  | h j ih =>
    let : MeasurableSpace 𝕜 := borel 𝕜
    let : BorelSpace 𝕜 := ⟨rfl⟩
    have H : ∀ i ∈ Finset.Iio j, Measurable (fun f : Fin n → E =>
        (⟪gramSchmidt 𝕜 f i, f j⟫ / (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f i) := by
      intro i hi
      have hm : Measurable (fun f : Fin n → E => gramSchmidt 𝕜 f i) := ih i (Finset.mem_Iio.mp hi)
      have hi' : Measurable (fun f : Fin n → E => ⟪gramSchmidt 𝕜 f i, f j⟫) :=
        continuous_inner.measurable2 hm (measurable_pi_apply j)
      have hnorm : Measurable (fun f : Fin n → E => (‖gramSchmidt 𝕜 f i‖ : 𝕜)) :=
        RCLike.continuous_ofReal.measurable.comp hm.norm
      exact (hi'.div (hnorm.pow_const 2)).smul hm
    have hf : (fun f : Fin n → E => gramSchmidt 𝕜 f j) =
        fun f => f j - ∑ i ∈ Finset.Iio j,
          (⟪gramSchmidt 𝕜 f i, f j⟫ / (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f i := by
      funext f
      exact eq_sub_of_add_eq ((gramSchmidt_def'' 𝕜 f j).symm)
    change Measurable (fun f : Fin n → E => gramSchmidt 𝕜 f j)
    rw [hf]
    exact (measurable_pi_apply j).sub (Finset.measurable_sum _ H)

/-- The determinant modulus in an orthonormal basis is the product of all QR residual norms.
    This identity includes singular inputs, for which both sides vanish. -/
theorem norm_det_eq_prod_gramSchmidt {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (f : Fin n → E) :
    ‖b.toBasis.det f‖ = ∏ j, ‖gramSchmidt 𝕜 f j‖ := by
  classical
  let hdim := Module.finrank_eq_card_basis b.toBasis
  let q := gramSchmidtOrthonormalBasis hdim f
  let L := q.toBasis.constr 𝕜 f
  have hL : (L ∘ q) = f := by ext j; simp [L]
  have heq : ‖b.toBasis.det f‖ = ‖q.toBasis.det f‖ := by
    change L ∘ (q.toBasis : Fin n → E) = f at hL
    rw [← hL, Basis.det_comp, Basis.det_comp, norm_mul, norm_mul]
    change ‖LinearMap.det L‖ * ‖b.toBasis.det q‖ = ‖LinearMap.det L‖ * ‖q.toBasis.det q‖
    rw [b.det_to_matrix_orthonormalBasis q, q.det_to_matrix_orthonormalBasis q]
  rw [heq, gramSchmidtOrthonormalBasis_det, norm_prod]
  apply Finset.prod_congr rfl
  intro j _
  let g := gramSchmidt 𝕜 f j
  by_cases h : gramSchmidtNormed 𝕜 f j = 0
  · have hg : g = 0 := by
      by_contra hn
      exact (show gramSchmidtNormed 𝕜 f j ≠ 0 by
        simpa [gramSchmidtNormed] using hn) h
    simp [inner_gramSchmidtOrthonormalBasis_eq_zero hdim h, show gramSchmidt 𝕜 f j = 0 from hg]
  · have hg : g ≠ 0 := by
      intro H
      exact h (by simp [gramSchmidtNormed, show gramSchmidt 𝕜 f j = 0 from H])
    have H : ⟪g, f j⟫ = ⟪g, g⟫ := by
      let V := span 𝕜 (f '' Set.Iio j)
      have hproj : g = Vᗮ.starProjection (f j) := gramSchmidt_eq_starProjection_orthogonal f j
      rw [hproj]
      have hzero := Vᗮ.starProjection_inner_eq_zero (f j) (Vᗮ.starProjection (f j))
        (Vᗮ.orthogonalProjectionOnto (f j)).property
      have H := inner_eq_zero_symm.mp hzero
      rwa [inner_sub_right, sub_eq_zero] at H
    rw [gramSchmidtOrthonormalBasis_apply hdim h, gramSchmidtNormed,
      inner_smul_left, H, norm_mul]
    change ‖(starRingEnd 𝕜) ((‖g‖ : 𝕜)⁻¹)‖ * ‖⟪g, g⟫‖ = ‖g‖
    rw [RCLike.norm_conj, norm_inv, RCLike.norm_ofReal, abs_norm,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    field_simp [norm_ne_zero_iff.mpr hg]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
