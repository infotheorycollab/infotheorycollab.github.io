import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianDesignConditioning
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealMeasurementProjection

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

attribute [local irreducible] complexHouseholder complexAlignedColumn

/-- Coordinates of the orthogonal shadow in a fixed complex subspace. -/
noncomputable def complexShadow {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
  (stdOrthonormalBasis ℂ V).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    V.orthogonalProjectionOnto

theorem stdGaussian_map_complex_shadow {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (stdGaussian (EuclideanSpace ℂ ι)).map (complexShadow V) =
      stdGaussian (EuclideanSpace ℂ (Fin (finrank ℂ V))) := by
  let D := EuclideanSpace ℂ (Fin (finrank ℂ V))
  let e := (stdOrthonormalBasis ℂ V).repr
  let J := V.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let J₀ : D →ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    { toLinearMap := J.toLinearMap.restrictScalars ℝ, norm_map' := J.norm_map }
  let A := (complexShadow V).restrictScalars ℝ
  have h : J₀.toContinuousLinearMap.adjoint = A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro t
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, (e.symm t : EuclideanSpace ℂ ι)⟫_ℝ = ⟪e (V.orthogonalProjectionOnto x), t⟫_ℝ
    rw [complex_euclidean_real_inner, complex_euclidean_real_inner, ← e.apply_symm_apply t,
      e.inner_map_map, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, e.symm_apply_apply]
  have H := stdGaussian_map_adjoint_isometry J₀
  rw [h] at H
  exact H

theorem norm_complex_shadow {m : ℕ} (V : Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (x : EuclideanSpace ℂ (Fin m)) :
    ‖complexShadow V x‖ = ‖V.orthogonalProjectionOnto x‖ := by
  exact (stdOrthonormalBasis ℂ V).repr.norm_map _

/-- The norm of a residual in the shadow coordinates is the physical residual norm. -/
theorem norm_complex_shadow_span_residual {m : ℕ} {ι : Type*}
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (f : ι → EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin m)) :
    ‖(span ℂ (range (complexShadow V ∘ f)))ᗮ.starProjection (complexShadow V y)‖ =
      ‖(span ℂ (range (V.orthogonalProjectionOnto ∘ f)))ᗮ.starProjection
        (V.orthogonalProjectionOnto y)‖ := by
  let e := (stdOrthonormalBasis ℂ V).repr
  let W : Submodule ℂ V := span ℂ (range (V.orthogonalProjectionOnto ∘ f))
  have h : (span ℂ (range (complexShadow V ∘ f)))ᗮ =
      Wᗮ.map (e.toLinearEquiv : V →ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V))) := by
    change (span ℂ (range (e ∘ (V.orthogonalProjectionOnto ∘ f))))ᗮ = _
    rw [Set.range_comp, Submodule.map_orthogonal_equiv]
    exact congrArg Submodule.orthogonal (Submodule.span_image_linearEquiv e.toLinearEquiv)
  change ‖(span ℂ (range (complexShadow V ∘ f)))ᗮ.starProjection (e (V.orthogonalProjectionOnto y))‖ = _
  let D := EuclideanSpace ℂ (Fin (finrank ℂ V))
  have hp := congrArg (fun K : Submodule ℂ D => ‖K.starProjection (e (V.orthogonalProjectionOnto y))‖) h
  rw [hp, Submodule.starProjection_map_apply, e.symm_apply_apply, e.norm_map]

attribute [local irreducible] complexShadow complexResidualFraction

set_option maxHeartbeats 1800000 in
/-- Projected circular Gaussian columns have the exact conditional residual law
    for measurable rotations and queries determined by the independent data. -/
theorem map_complex_conditional_projected_residual {X : Type*} [MeasurableSpace X]
    {m : ℕ} (κ : Measure X) [IsProbabilityMeasure κ] {d : ℕ}
    (e : EuclideanSpace ℂ (Fin m)) (V : Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hd : 1 ≤ d) (hv : d < finrank ℂ V)
    (angle : X → EuclideanSpace ℂ (Fin m)) (ha : Measurable angle)
    (query : X → EuclideanSpace ℂ (Fin (finrank ℂ V)))
    (hq : Measurable query) (hnz : ∀ᵐ x ∂κ, query x ≠ 0) :
    let F := EuclideanSpace ℂ (Fin m)
    let τ : Measure (Fin d → F) := Measure.pi fun _ => stdGaussian F
    let r (q : X × (Fin d → F)) (j : Fin d) := complexShadow V
      (complexHouseholder e (angle q.1) (q.2 j))
    (κ.prod τ).map (fun p => (p.1, complexResidualFraction (r p) (query p.1))) =
      κ.prod (betaMeasure ((finrank ℂ V - d : ℕ) : ℝ) (d : ℝ)) := by
  intro F τ r
  let D := EuclideanSpace ℂ (Fin (finrank ℂ V))
  let τD : Measure (Fin d → D) := Measure.pi fun _ => stdGaussian D
  let R (q : X × (Fin d → F)) := (q.1, fun j => complexHouseholder e (angle q.1) (q.2 j))
  let P (w : Fin d → F) (j : Fin d) := complexShadow V (w j)
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_complex_householder e).comp ((ha.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)))
  have hRlaw : (κ.prod τ).map R = κ.prod τ :=
    map_complex_gaussian_design_rotation κ angle ha e
  have hP₀ : Measurable (complexShadow V) := (complexShadow V).continuous.measurable
  have hP : Measurable P := Measurable.of_eval fun j => hP₀.comp (measurable_pi_apply j)
  have hPlaw : τ.map P = τD := by
    rw [Measure.pi_map_pi (fun _ => hP₀.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin d => stdGaussian_map_complex_shadow V)
  let B (q : X × (Fin d → D)) := (q.1, complexResidualFraction q.2 (query q.1))
  have hPair : Measurable (fun q : X × (Fin d → D) => (q.2, query q.1)) :=
    measurable_snd.prodMk (hq.comp measurable_fst)
  have hB : Measurable B := measurable_fst.prodMk
    ((measurable_complexResidualFraction (n := d)).comp hPair)
  have hdim : finrank ℂ D = finrank ℂ V := by simp [D]
  let βD := betaMeasure ((finrank ℂ D - d : ℕ) : ℝ) (d : ℝ)
  let β := betaMeasure ((finrank ℂ V - d : ℕ) : ℝ) (d : ℝ)
  have hβ : βD = β := congrArg (fun n : ℕ => betaMeasure ((n - d : ℕ) : ℝ) (d : ℝ)) hdim
  have hB₀ : (κ.prod τD).map B = κ.prod βD :=
    map_complex_random_span_residual_conditional (ι := Fin (finrank ℂ V)) κ hd
      (show d < finrank ℂ D from hdim.symm ▸ hv) hq hnz
  have hBlaw : (κ.prod τD).map B = κ.prod β := hB₀.trans (congrArg (Measure.prod κ) hβ)
  have hprod : Measurable (Prod.map (id : X → X) P) := measurable_id.prodMap hP
  change (κ.prod τ).map (B ∘ Prod.map id P ∘ R) = _
  rw [← Measure.map_map hB (hprod.comp hR), ← Measure.map_map hprod hR,
    hRlaw, ← Measure.map_prod_map _ _ measurable_id hP, Measure.map_id, hPlaw, hBlaw]

/-- The observed measurement vector and tail columns span the original complex sensing image. -/
theorem complex_measurement_tail_span_eq_range {m d : ℕ}
    (a : Fin m → EuclideanSpace ℂ (Fin (d + 1)))
    {x : EuclideanSpace ℂ (Fin (d + 1))} (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℂ 0
    let z := (Real.sqrt (d + 1) : ℂ)⁻¹ • complexSensingMap a x
    let f (j : Fin d) := complexAlignedColumn e x a j.succ
    span ℂ (insert z (range f)) = (complexSensingMap a).toLinearMap.range := by
  intro e z f
  let E := EuclideanSpace ℂ (Fin (d + 1))
  let F := EuclideanSpace ℂ (Fin m)
  let c := complexAlignedColumn e x a
  let Q := complexHouseholder e x
  let A : E →ₗ[ℂ] F := (complexSensingMap a).toLinearMap
  let A' : E →ₗ[ℂ] F := (Real.sqrt 2 : ℂ) • A
  let basis := EuclideanSpace.basisFun (Fin (d + 1)) ℂ
  have h₂ : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc (j : Fin (d + 1)) : c j = A' (Q.symm (basis j)) := complex_aligned_column_eq_sensing_basis e x a j
  have hspan : span ℂ (range c) = A.range := by
    have hfun : c = (A'.comp (Q.symm.toLinearEquiv : E →ₗ[ℂ] E)) ∘ basis := funext hc
    have hb : span ℂ (range (basis : Fin (d + 1) → E)) = ⊤ := basis.toBasis.span_eq
    rw [hfun, Set.range_comp, Submodule.span_image, hb, Submodule.map_top, LinearMap.range_comp]
    have hQR : (Q.symm.toLinearEquiv : E →ₗ[ℂ] E).range = ⊤ := LinearMap.range_eq_top.mpr Q.symm.surjective
    rw [hQR, Submodule.map_top, LinearMap.range_smul A (Real.sqrt 2 : ℂ) h₂]
  have hrange : range c = insert (c 0) (range f) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨j, rfl⟩
      · exact Set.mem_range_self _
      · exact Set.mem_range_self j.succ
  have hhead : c 0 = ((Real.sqrt 2 : ℂ) * (‖x‖ : ℂ)⁻¹) • A x := complex_aligned_first_column a hx
  let s := (Real.sqrt 2 : ℂ) * (‖x‖ : ℂ)⁻¹ * (Real.sqrt (d + 1) : ℂ)
  have hd : (Real.sqrt (d + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero h₂ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))) hd
  have hzc : c 0 = s • z := by
    rw [hhead]
    change _ = s • (Real.sqrt (d + 1) : ℂ)⁻¹ • A x
    rw [smul_smul]
    unfold s
    rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  rw [hrange, hzc, Submodule.span_insert,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs), ← Submodule.span_insert] at hspan
  exact hspan

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
