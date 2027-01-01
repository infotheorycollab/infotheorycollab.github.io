import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianDesignConditioning
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRandomProjection

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

attribute [local irreducible] realHouseholder realResidualFraction

/-- Standard Gaussian columns projected to a fixed real subspace remain independent
    standard Gaussians in the subspace. -/
theorem map_stdGaussian_projected_columns {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (V : Submodule ℝ F) {d : ℕ} :
    (Measure.pi fun _ : Fin d => stdGaussian F).map
      (fun f : Fin d → F => fun j => V.orthogonalProjectionOnto (f j)) =
      Measure.pi (fun _ : Fin d => stdGaussian V) := by
  have hP : Measurable V.orthogonalProjectionOnto := by fun_prop
  rw [Measure.pi_map_pi (fun _ => hP.aemeasurable)]
  simp only [stdGaussian_map_orthogonalProjection]

set_option maxHeartbeats 800000 in
/-- Projected Gaussian columns have the exact conditional residual law for arbitrary
    measurable reference rotation and query determined by the independent data. -/
theorem map_real_conditional_projected_residual {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (κ : Measure X) [IsProbabilityMeasure κ] {d : ℕ} (e : F) (V : Submodule ℝ F)
    (hd : 1 ≤ d) (hv : d < finrank ℝ V) (angle : X → F) (ha : Measurable angle)
    (query : X → V) (hq : Measurable query) (hnz : ∀ᵐ x ∂κ, query x ≠ 0) :
    let τ : Measure (Fin d → F) := Measure.pi fun _ => stdGaussian F
    let r (q : X × (Fin d → F)) (j : Fin d) := V.orthogonalProjectionOnto
      (realHouseholder e (angle q.1) (q.2 j))
    (κ.prod τ).map (fun p => (p.1, realResidualFraction (r p) (query p.1))) =
      κ.prod (betaMeasure (((finrank ℝ V - d : ℕ) : ℝ) / 2) ((d : ℝ) / 2)) := by
  intro τ r
  let τV : Measure (Fin d → V) := Measure.pi fun _ => stdGaussian V
  let R (q : X × (Fin d → F)) := (q.1, fun j => realHouseholder e (angle q.1) (q.2 j))
  let P (w : Fin d → F) (j : Fin d) := V.orthogonalProjectionOnto (w j)
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_real_householder e).comp ((ha.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)))
  have hRlaw : (κ.prod τ).map R = κ.prod τ :=
    map_real_gaussian_design_rotation κ angle ha e
  have hP : Measurable P := by fun_prop
  have hPlaw : τ.map P = τV := map_stdGaussian_projected_columns V
  let B (q : X × (Fin d → V)) := (q.1, realResidualFraction q.2 (query q.1))
  have hPair : Measurable (fun q : X × (Fin d → V) => (q.2, query q.1)) :=
    measurable_snd.prodMk (hq.comp measurable_fst)
  have hB : Measurable B := measurable_fst.prodMk
    ((measurable_realResidualFraction (E := V) (n := d)).comp hPair)
  have hBlaw : (κ.prod τV).map B = _ :=
    map_real_random_span_residual_conditional κ hd hv hq hnz
  have hprod : Measurable (Prod.map (id : X → X) P) := measurable_id.prodMap hP
  change (κ.prod τ).map (B ∘ Prod.map id P ∘ R) = _
  rw [← Measure.map_map hB (hprod.comp hR), ← Measure.map_map hprod hR,
    hRlaw, ← Measure.map_prod_map _ _ measurable_id hP, Measure.map_id, hPlaw, hBlaw]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open InnerProductSpace Submodule Set
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

private theorem mem_orthogonal_span_iff {s : Set F} (x : F) :
    x ∈ (span 𝕜 s)ᗮ ↔ ∀ w ∈ s, ⟪w, x⟫_𝕜 = 0 := by
  constructor
  · intro hx w hw
    exact (Submodule.mem_orthogonal _ _).mp hx w (subset_span hw)
  · intro h
    have ho : span 𝕜 s ⟂ span 𝕜 ({x} : Set F) := by
      rw [Submodule.isOrtho_span]
      intro w hw z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact h w hw
    exact (Submodule.isOrtho_iff_le.mp ho.symm) (Submodule.mem_span_singleton_self _)

/-- Projecting columns into a subspace and taking their orthogonal complement
    there keeps precisely the directions in the subspace orthogonal to every original column. -/
theorem projected_column_span_orthogonal {ι : Type*} (V : Submodule 𝕜 F) (f : ι → F) :
    ((span 𝕜 (range (V.orthogonalProjectionOnto ∘ f)))ᗮ).map V.subtype =
      V ⊓ (span 𝕜 (range f))ᗮ := by
  have h : (span 𝕜 (range (V.orthogonalProjectionOnto ∘ f)))ᗮ =
      ((span 𝕜 (range f))ᗮ).comap V.subtype := by
    ext x
    rw [mem_orthogonal_span_iff, Submodule.mem_comap, mem_orthogonal_span_iff]
    simp only [Set.forall_mem_range, Function.comp_def, Submodule.subtype_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [h, Submodule.map_comap_subtype]

/-- Residual projection after removing one direction and the projected columns
    is isometric to the ambient residual after removing the direction and all columns. -/
theorem norm_projected_column_span_residual {ι : Type*} (e : F) (f : ι → F) (y : F) :
    let V := (𝕜 ∙ e)ᗮ
    ‖(span 𝕜 (range (V.orthogonalProjectionOnto ∘ f)))ᗮ.starProjection
        (V.orthogonalProjectionOnto y)‖ =
      ‖(span 𝕜 (insert e (range f)))ᗮ.starProjection y‖ := by
  intro V
  let W := span 𝕜 (range (V.orthogonalProjectionOnto ∘ f))
  let U := V ⊓ (span 𝕜 (range f))ᗮ
  have hMap : Wᗮ.map V.subtype = U := projected_column_span_orthogonal V f
  have hspan : (span 𝕜 (insert e (range f)))ᗮ = U := by
    rw [Submodule.span_insert, ← Submodule.inf_orthogonal]
  have hP : (V.subtypeₗᵢ (Wᗮ.starProjection (V.orthogonalProjectionOnto y))) =
      U.starProjection (V.starProjection y) := by
    have H := V.subtypeₗᵢ.map_starProjection' Wᗮ (V.orthogonalProjectionOnto y)
    have hMaps := congrArg (fun K : Submodule 𝕜 F => K.starProjection (V.starProjection y)) hMap
    exact H.trans hMaps
  change ‖Wᗮ.starProjection (V.orthogonalProjectionOnto y)‖ = _
  rw [← V.subtypeₗᵢ.norm_map, hP]
  have hh : U.starProjection (V.starProjection y) = U.starProjection y :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
      (show U ≤ V from inf_le_left)) y
  rw [hh]
  exact congrArg (fun K : Submodule 𝕜 F => ‖K.starProjection y‖) hspan.symm

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open InnerProductSpace Submodule Set
open scoped InnerProductSpace RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- Transporting the observed column to the reference axis preserves both the
    full residual norm and the distance to the observed line. -/
theorem norm_aligned_column_span_residual {ι : Type*} (z e : F) (f : ι → F) (y : F)
    (g : F ≃ₗᵢ[𝕜] F) {c : 𝕜} (hc : c ≠ 0) (hg : g z = c • e) :
    let V := (𝕜 ∙ e)ᗮ
    ‖(span 𝕜 (range (V.orthogonalProjectionOnto ∘ g ∘ f)))ᗮ.starProjection
        (V.orthogonalProjectionOnto (g y))‖ =
      ‖(span 𝕜 (insert z (range f)))ᗮ.starProjection y‖ ∧
    ‖V.orthogonalProjectionOnto (g y)‖ = Metric.infDist y (𝕜 ∙ z : Submodule 𝕜 F) := by
  intro V
  let W := span 𝕜 (insert z (range f))
  let W' := span 𝕜 (insert e (range (g ∘ f)))
  let G := (g.toLinearEquiv : F →ₗ[𝕜] F)
  have hline : (𝕜 ∙ z).map G = 𝕜 ∙ e := by
    rw [Submodule.map_span, Set.image_singleton]
    change 𝕜 ∙ g z = 𝕜 ∙ e
    rw [hg, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
  have hW : W.map G = W' := by
    dsimp only [W, W']
    rw [Submodule.span_insert, Submodule.span_insert, Submodule.map_sup, hline,
      Set.range_comp]
    exact congrArg (fun U => (𝕜 ∙ e) ⊔ U)
      (Submodule.span_image_linearEquiv (s := range f) g.toLinearEquiv).symm
  have hperp : Wᗮ.map G = W'ᗮ := (Submodule.map_orthogonal_equiv _ g).trans
    (congrArg Submodule.orthogonal hW)
  have hproj : (Wᗮ.map G).starProjection (g y) = W'ᗮ.starProjection (g y) :=
    congrArg (fun U : Submodule 𝕜 F => U.starProjection (g y)) hperp
  constructor
  · change ‖(span 𝕜 (range (V.orthogonalProjectionOnto ∘ (g ∘ f))))ᗮ.starProjection
       (V.orthogonalProjectionOnto (g y))‖ = _
    rw [norm_projected_column_span_residual e (g ∘ f) (g y)]
    change ‖W'ᗮ.starProjection (g y)‖ = _
    rw [← hproj, Submodule.starProjection_map_apply, g.symm_apply_apply, g.norm_map]
  · have hlineperp : ((𝕜 ∙ z)ᗮ).map G = V := (Submodule.map_orthogonal_equiv _ g).trans
      (congrArg Submodule.orthogonal hline)
    have H := congrArg (fun U : Submodule 𝕜 F => U.starProjection (g y)) hlineperp
    change ‖V.starProjection (g y)‖ = _
    rw [← H, Submodule.starProjection_map_apply, g.symm_apply_apply, g.norm_map,
      Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]

/-- The real Householder rotation sends a nonzero signal to its norm times the
    reference axis, using its involutive inverse. -/
theorem realHouseholder_maps_normalized_signal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {z e : F} (hz : z ≠ 0) (he : ‖e‖ = 1) :
    realHouseholder e z z = ‖z‖ • e := by
  let Q := realHouseholder e z
  have hQe : Q e = ‖z‖⁻¹ • z := real_householder_at_unit he hz
  have hQQ (x : F) : Q (Q x) = x := Submodule.reflection_reflection _ _
  apply smul_right_injective F (inv_ne_zero (norm_ne_zero_iff.mpr hz))
  change ‖z‖⁻¹ • Q z = ‖z‖⁻¹ • ‖z‖ • e
  rw [← map_smul, ← hQe, hQQ, inv_smul_smul₀ (norm_ne_zero_iff.mpr hz)]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

-- Append after the real Gaussian design conditioning support.

open InnerProductSpace Module Submodule Set
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The observed measurement vector and tail columns span exactly the image
    of the original real sensing map. -/
theorem real_measurement_tail_span_eq_range {m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ 0
    let z := (Real.sqrt (d + 1))⁻¹ • realSensingMap a x
    let f (j : Fin d) := WithLp.toLp 2 (fun i => realHouseholder e x (a i) j.succ)
    span ℝ (insert z (range f)) = (realSensingMap a).toLinearMap.range := by
  intro e z f
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let F := EuclideanSpace ℝ (Fin m)
  let c (j : Fin (d + 1)) : F := WithLp.toLp 2 (fun i => realHouseholder e x (a i) j)
  let Q := realHouseholder e x
  let A : E →ₗ[ℝ] F := (realSensingMap a).toLinearMap
  let basis := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hQ (w : E) : Q (Q w) = w := Submodule.reflection_reflection _ _
  have hc (j : Fin (d + 1)) : c j = A (Q (basis j)) := by
    apply WithLp.ofLp_injective 2
    funext i
    change Q (a i) j = ⟪a i, Q (basis j)⟫
    rw [← EuclideanSpace.inner_basisFun_real]
    rw [← Q.inner_map_map (a i), hQ]
  have hspan : span ℝ (range c) = A.range := by
    have hfun : c = (A.comp (Q.toLinearEquiv : E →ₗ[ℝ] E)) ∘ basis := funext hc
    have hb : span ℝ (range (basis : Fin (d + 1) → E)) = ⊤ := basis.toBasis.span_eq
    rw [hfun, Set.range_comp, Submodule.span_image, hb, Submodule.map_top, LinearMap.range_comp]
    have hQR : (Q.toLinearEquiv : E →ₗ[ℝ] E).range = ⊤ := LinearMap.range_eq_top.mpr Q.surjective
    rw [hQR, Submodule.map_top]
  have hrange : range c = insert (c 0) (range f) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · intro hy
      have hh := Set.mem_insert_iff.mp hy
      rcases hh with rfl | ⟨j, rfl⟩
      · exact Set.mem_range_self _
      · exact Set.mem_range_self j.succ
  have hhead : c 0 = ‖x‖⁻¹ • A x := real_householder_first_column a hx
  have hcoeff : ((Real.sqrt (d + 1)) * ‖x‖⁻¹) ≠ 0 :=
    mul_ne_zero (by positivity) (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hzc : c 0 = ((Real.sqrt (d + 1)) * ‖x‖⁻¹) • z := by
    rw [hhead]
    change ‖x‖⁻¹ • A x = ((Real.sqrt (d + 1)) * ‖x‖⁻¹) • ((Real.sqrt (d + 1))⁻¹ • A x)
    rw [smul_smul]
    congr 1
    field_simp
  rw [← hspan, hrange, hzc, Submodule.span_insert, Submodule.span_insert,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hcoeff)]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
