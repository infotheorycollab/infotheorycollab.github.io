import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianQR
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianProjectionRatio

import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRandomProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open InnerProductSpace Submodule
open scoped InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A perpendicular complex reflection exchanges two equal-norm vectors
    whenever their inner product is real. -/
theorem complex_perp_reflection_exchange {u v : E} (h : ‖u‖ = ‖v‖)
    (him : (⟪u, v⟫_ℂ).im = 0) : (ℂ ∙ (u - v))ᗮ.reflection u = v := by
  let R := (ℂ ∙ (u - v))ᗮ.reflection
  have hp : u + v ∈ (ℂ ∙ (u - v))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, inner_add_left, inner_add_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h]
    have hEq : ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ := by
      calc
        _ = conj ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
        _ = _ := by
          apply Complex.ext
          · exact Complex.conj_re _
          · rw [Complex.conj_im, him, neg_zero]
    rw [hEq]
    ring
  have hsum : R u + R v = u + v := by
    rw [← map_add]
    exact Submodule.reflection_mem_subspace_eq_self hp
  have hdiff : R u - R v = -(u - v) := by
    rw [← map_sub]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg (u - v)
  have htwice : R u + R u = v + v := by
    calc
      _ = (R u + R v) + (R u - R v) := by abel
      _ = (u + v) + (-(u - v)) := by rw [hsum, hdiff]
      _ = _ := by abel
  apply smul_right_injective E (show (2 : ℂ) ≠ 0 by norm_num)
  simpa only [two_smul] using htwice

/-- An explicitly chosen unit scalar makes the cross inner product real. -/
private noncomputable def alignmentMultiplier (u v : E) : ℂ :=
  if ⟪u, v⟫_ℂ = 0 then 1 else conj ⟪u, v⟫_ℂ / (‖⟪u,v⟫_ℂ‖ : ℂ)

private theorem alignmentMultiplier_norm (u v : E) : ‖alignmentMultiplier u v‖ = 1 := by
  unfold alignmentMultiplier
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private theorem alignmentMultiplier_inner_im (u v : E) :
    (⟪u, alignmentMultiplier u v • v⟫_ℂ).im = 0 := by
  unfold alignmentMultiplier
  rw [inner_smul_right]
  split_ifs with h
  · simp [h]
  · let α := ⟪u,v⟫_ℂ
    change ((conj α / (‖α‖ : ℂ)) * α).im = 0
    rw [div_mul_eq_mul_div, Complex.div_im]
    simp [Complex.mul_im]
    left
    ring

/-- A chosen unitary aligning two vectors when their norms agree. -/
noncomputable def complexAlignment (u v : E) : E ≃ₗᵢ[ℂ] E := by
  let phase := alignmentMultiplier u v
  have hPhase : ‖phase‖ = 1 := alignmentMultiplier_norm u v
  have hl : phase ≠ 0 := norm_ne_zero_iff.mp (by rw [hPhase]; norm_num)
  let S : E ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ E phase⁻¹ (inv_ne_zero hl)
      norm_map' := fun x => by change ‖phase⁻¹ • x‖ = ‖x‖; simp [norm_smul, norm_inv, hPhase] }
  exact ((ℂ ∙ (u - phase • v))ᗮ.reflection).trans S

theorem complex_alignment_at_reference {u v : E} (h : ‖u‖ = ‖v‖) :
    complexAlignment u v u = v := by
  let phase := alignmentMultiplier u v
  have hPhase : ‖phase‖ = 1 := alignmentMultiplier_norm u v
  have hnz : phase ≠ 0 := norm_ne_zero_iff.mp (by rw [hPhase]; norm_num)
  let R := (ℂ ∙ (u - phase • v))ᗮ.reflection
  have hr : R u = phase • v := complex_perp_reflection_exchange
    (by rw [norm_smul, hPhase, one_mul, h]) (alignmentMultiplier_inner_im u v)
  change phase⁻¹ • (R u) = v
  rw [hr, inv_smul_smul₀ hnz]

/-- The inverse alignment can be evaluated measurably even when the reference
    vector and the vector being rotated vary. -/
theorem measurable_complex_alignment_symm [MeasurableSpace E] [BorelSpace E]
    (u : E) : Measurable (fun p : E × E => (complexAlignment u p.1).symm p.2) := by
  let phase (v : E) := alignmentMultiplier u v
  let axis (v : E) := u - phase v • v
  let w (p : E × E) := phase p.1 • p.2
  have hinner : Measurable (fun v : E => ⟪u, v⟫_ℂ) :=
    (innerSL ℂ u).continuous.measurable
  have hPhase : Measurable phase := by
    refine Measurable.ite (hinner (measurableSet_singleton (0 : ℂ))) measurable_const ?_
    exact (Complex.continuous_conj.measurable.comp hinner).div (Complex.continuous_ofReal.measurable.comp hinner.norm)
  have hAxis : Measurable axis := measurable_const.sub (hPhase.smul measurable_id)
  have hw : Measurable w := (hPhase.comp measurable_fst).smul measurable_snd
  have hform (p : E × E) : (complexAlignment u p.1).symm p.2 =
      (ℂ ∙ axis p.1)ᗮ.reflection (w p) := by
    let R := (ℂ ∙ axis p.1)ᗮ.reflection
    have hnz : phase p.1 ≠ 0 := norm_ne_zero_iff.mp (by change ‖alignmentMultiplier u p.1‖ ≠ 0; rw [alignmentMultiplier_norm]; norm_num)
    apply (complexAlignment u p.1).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change p.2 = (phase p.1)⁻¹ • (R (R (w p)))
    rw [Submodule.reflection_reflection]
    exact (inv_smul_smul₀ hnz p.2).symm
  have hexp (p : E × E) : (ℂ ∙ axis p.1)ᗮ.reflection (w p) =
      -(2 • (⟪axis p.1, w p⟫_ℂ / ‖axis p.1‖ ^ 2) • axis p.1 - w p) := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    rfl
  simp_rw [hform, hexp, two_nsmul]
  have ha : Measurable (fun p : E × E => axis p.1) := hAxis.comp measurable_fst
  let q (p : E × E) := (⟪axis p.1, w p⟫_ℂ / ‖axis p.1‖ ^ 2) • axis p.1
  have hq : Measurable q := ((continuous_inner.measurable2 ha hw).div
    ((Complex.continuous_ofReal.measurable.comp ha.norm).pow_const 2)).smul ha
  change Measurable (-(q + q - w))
  exact ((hq.add hq).sub hw).neg

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule
open scoped InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Realification preserves the orthogonal complement of a complex subspace. -/
theorem complex_orthogonal_restrictScalars {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Vᗮ.restrictScalars ℝ = (V.restrictScalars ℝ)ᗮ := by
  ext x
  change x ∈ Vᗮ ↔ x ∈ (V.restrictScalars ℝ)ᗮ
  constructor
  · intro hx
    apply ((V.restrictScalars ℝ).mem_orthogonal x).mpr
    intro u hu
    rw [complex_euclidean_real_inner, (V.mem_orthogonal x).mp hx u hu]
    simp
  · intro hx
    apply (V.mem_orthogonal x).mpr
    intro u hu
    have hreal := ((V.restrictScalars ℝ).mem_orthogonal x).mp hx u
      (show u ∈ V.restrictScalars ℝ from hu)
    have him := ((V.restrictScalars ℝ).mem_orthogonal x).mp hx (Complex.I • u)
      (show Complex.I • u ∈ V.restrictScalars ℝ from V.smul_mem _ hu)
    rw [complex_euclidean_real_inner] at hreal
    rw [complex_euclidean_real_inner, inner_smul_left, Complex.mul_re] at him
    apply Complex.ext
    · simpa using hreal
    · simpa using him

/-- The energy fraction in a fixed complex subspace has Beta shape parameters
    equal to the complex dimensions of the two summands. -/
theorem stdGaussian_complex_map_projection_ratio {ι : Type*} [Fintype ι]
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) (hV : 1 ≤ finrank ℂ V) (hVperp : 1 ≤ finrank ℂ Vᗮ) :
    (stdGaussian (EuclideanSpace ℂ ι)).map
      (fun x => ‖V.orthogonalProjectionOnto x‖ ^ 2 / ‖x‖ ^ 2) =
      betaMeasure (finrank ℂ V : ℝ) (finrank ℂ Vᗮ : ℝ) := by
  let V₀ := V.restrictScalars ℝ
  have h₀ : finrank ℝ V₀ = 2 * finrank ℂ V := finrank_real_of_complex V
  have h₁ : finrank ℝ V₀ᗮ = 2 * finrank ℂ Vᗮ := by
    change finrank ℝ (V.restrictScalars ℝ)ᗮ = _
    rw [← complex_orthogonal_restrictScalars]
    exact finrank_real_of_complex Vᗮ
  have H := stdGaussian_map_projection_ratio V₀ (by omega) (by omega)
  rw [h₀, h₁] at H
  have heq (x : EuclideanSpace ℂ ι) :
      ‖V₀.orthogonalProjectionOnto x‖ = ‖V.orthogonalProjectionOnto x‖ := by
    change ‖V₀.starProjection x‖ = ‖V.starProjection x‖
    rw [complex_projection_eq_real]
  simp_rw [heq] at H
  push_cast at H
  convert H using 2 <;> ring

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Module Set

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι

/-- Circular Gaussian columns span an exactly `n`-dimensional subspace almost surely
    when the ambient dimension is at least `n`. -/
theorem ae_linearIndependent_complex_gaussian_cols {n : ℕ} (hn : n ≤ finrank ℂ E) :
    ∀ᵐ f ∂(Measure.pi fun _ : Fin n => stdGaussian E), LinearIndependent ℂ f := by
  let rad (j : Fin n) := gammaMeasure ((finrank ℂ E - j.val : ℕ) : ℝ) 1
  let G (f : Fin n → E) (j : Fin n) := (1 / 2 : ℝ) * ‖gramSchmidt ℂ f j‖ ^ 2
  have hG : Measurable G := Measurable.of_eval fun j => measurable_const.mul ((measurable_gramSchmidt_fin j).norm.pow_const 2)
  have hLaw := complex_qr_residuals_product_law (ι := ι) hn
  haveI (j : Fin n) : IsProbabilityMeasure (rad j) := isProbabilityMeasure_gammaMeasure
    (by
      have H : 0 < finrank ℂ E - j.val := by omega
      positivity) (by norm_num)
  have hpos : ∀ᵐ w ∂(Measure.pi rad), ∀ j : Fin n, 0 < w j := by
    rw [ae_all_iff]
    intro j
    have heval := (measurePreserving_eval rad j).map_eq
    have hzero : rad j (Iic 0) = 0 := by
      dsimp only [rad]
      rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
        setLIntegral_congr_fun measurableSet_Iio (fun x (hx : x < 0) => gammaPDF_of_neg hx), lintegral_zero]
    have H : ∀ᵐ x ∂(Measure.pi rad).map (Function.eval j), 0 < x := by
      rw [heval, ae_iff]
      simp only [not_lt]
      change rad j (Iic 0) = 0
      exact hzero
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable H
  change (Measure.pi fun _ : Fin n => stdGaussian E).map G = Measure.pi rad at hLaw
  rw [← hLaw] at hpos
  filter_upwards [ae_of_ae_map hG.aemeasurable hpos] with f hf
  have hne (j : Fin n) : gramSchmidt ℂ f j ≠ 0 := by
    intro hz
    simpa [G, hz] using hf j
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hne (gramSchmidt_pairwise_orthogonal ℂ f)
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin n) = finrank ℂ (span ℂ (range f))
  rw [← span_gramSchmidt ℂ]
  exact linearIndependent_iff_card_eq_finrank_span.mp hli

/-- Relative squared energy left after projecting away the complex column span. -/
noncomputable def complexResidualFraction {n : ℕ} (f : Fin n → E) (x : E) : ℝ :=
  ‖(span ℂ (range f))ᗮ.starProjection x‖ ^ 2 / ‖x‖ ^ 2

/-- The residual energy fraction is jointly measurable in the columns and query. -/
theorem measurable_complexResidualFraction {n : ℕ} :
    Measurable (fun p : (Fin n → E) × E => complexResidualFraction p.1 p.2) := by
  have heq (f : Fin n → E) (x : E) :
      gramSchmidt ℂ (Fin.snoc f x) (Fin.last n) = (span ℂ (range f))ᗮ.starProjection x := by
    have hs : Fin.snoc f x '' Iio (Fin.last n) = range f := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : (i : ℕ) < n := hi
        let j : Fin n := ⟨i, hi'⟩
        have he : j.castSucc = i := Fin.ext rfl
        exact ⟨j, by rw [← he, Fin.snoc_castSucc]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.castSucc, by simp, by simp⟩
    rw [gramSchmidt_eq_starProjection_orthogonal, hs, Fin.snoc_last]
  simp only [complexResidualFraction, ← heq]
  apply Measurable.div _ (measurable_snd.norm.pow_const 2)
  have hs : Measurable (fun p : (Fin n → E) × E => Fin.snoc (α := fun _ => E) p.1 p.2) := by
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : (Fin n → E) × E → E))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (Fin n → E) × E → (Fin n → E)))
  exact ((measurable_gramSchmidt_fin (𝕜 := ℂ) (Fin.last n)).comp hs).norm.pow_const 2

private theorem measurable_complex_residual_fraction_constant_query {n : ℕ} (x : E) :
    Measurable (fun f : Fin n → E => complexResidualFraction f x) := by
  let L (p : (Fin n → E) × E) := complexResidualFraction p.1 p.2
  let P (f : Fin n → E) := (f, x)
  have hL : Measurable L := measurable_complexResidualFraction
  have hP : Measurable P := measurable_id.prodMk measurable_const
  change Measurable (L ∘ P)
  exact hL.comp hP

private theorem complex_residual_fraction_smul {n : ℕ} (f : Fin n → E) {s : ℂ} (hs : s ≠ 0) (x : E) :
    complexResidualFraction f (s • x) = complexResidualFraction f x := by
  simp only [complexResidualFraction, map_smul, norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))

private theorem complex_residual_fraction_rot {n : ℕ} (f : Fin n → E) (g : E ≃ₗᵢ[ℂ] E) (x : E) :
    complexResidualFraction (g ∘ f) (g x) = complexResidualFraction f x := by
  have h : (span ℂ (range (g ∘ f)))ᗮ = ((span ℂ (range f))ᗮ).map (g.toLinearEquiv : E →ₗ[ℂ] E) := by
    rw [Set.range_comp, Submodule.map_orthogonal_equiv]
    exact congrArg Submodule.orthogonal (Submodule.span_image_linearEquiv g.toLinearEquiv)
  have hp := congrArg (fun K : Submodule ℂ E => K.starProjection (g x)) h
  change ‖(span ℂ (range (g ∘ f)))ᗮ.starProjection (g x)‖ ^ 2 / ‖g x‖ ^ 2 = _
  rw [hp, Submodule.starProjection_map_apply, g.symm_apply_apply,
    g.norm_map, g.norm_map, complexResidualFraction]

attribute [local irreducible] complexResidualFraction

set_option maxHeartbeats 800000 in
/-- The squared residual fraction of a fixed nonzero query against the span of
    independent circular Gaussian columns has the exact Beta distribution. -/
theorem complex_gaussian_random_span_residual_fraction {n : ℕ} (hn : 1 ≤ n) (hD : n < finrank ℂ E)
    {v : E} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => stdGaussian E).map (fun f => complexResidualFraction f v) =
      betaMeasure ((finrank ℂ E - n : ℕ) : ℝ) (n : ℝ) := by
  let μ := Measure.pi fun _ : Fin n => stdGaussian E
  let ν := stdGaussian E
  let R := betaMeasure ((finrank ℂ E - n : ℕ) : ℝ) (n : ℝ)
  have hm := measurable_complexResidualFraction (ι := ι) (n := n)
  have : IsProbabilityMeasure R := isProbabilityMeasureBeta
    (by
      have H := Nat.sub_pos_of_lt hD
      positivity) (by positivity)
  have hnonzero : ∀ᵐ x ∂ν, x ≠ 0 := by
    have hdreal : 1 ≤ finrank ℝ E := by rw [finrank_real_of_complex]; omega
    have henergy : (stdGaussian E).map (fun z => ‖z‖ ^ 2) =
        gammaMeasure ((finrank ℝ E : ℝ) / 2) (1 / 2) := stdGaussian_map_norm_sq hdreal
    have hzero : gammaMeasure ((finrank ℝ E : ℝ) / 2) (1 / 2) {0} = 0 := by
      rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
    rw [← henergy, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hzero
    rw [ae_iff]
    simpa [ν, Set.preimage, norm_eq_zero] using hzero
  have hμ : ∀ᵐ f ∂μ, ν.map (fun x => complexResidualFraction f x) = R := by
    filter_upwards [ae_linearIndependent_complex_gaussian_cols (ι := ι) (n := n) hD.le] with f hf
    let W := span ℂ (range f)
    have hW : finrank ℂ W = n := by
      change Set.finrank ℂ (range f) = n
      simpa using (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
    have hC : finrank ℂ Wᗮ = finrank ℂ E - n := by
      have H := W.finrank_add_finrank_orthogonal
      omega
    unfold complexResidualFraction
    change ν.map (fun x => ‖Wᗮ.orthogonalProjectionOnto x‖ ^ 2 / ‖x‖ ^ 2) = R
    rw [stdGaussian_complex_map_projection_ratio Wᗮ (by omega) (by rwa [Submodule.orthogonal_orthogonal, hW]),
      Submodule.orthogonal_orthogonal, hC, hW]
  let Q := μ.map (fun f => complexResidualFraction f v)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_complex_residual_fraction_constant_query (n := n) v).aemeasurable).2 inferInstance
  have hν : ∀ᵐ x ∂ν, μ.map (fun f => complexResidualFraction f x) = Q := by
    filter_upwards [hnonzero] with x hx
    let u := ((‖v‖ : ℂ)⁻¹) • v
    let w := ((‖x‖ : ℂ)⁻¹) • x
    have hnU : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hnW : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    let g := complexAlignment u w
    have hgw : g u = w := complex_alignment_at_reference (hnU.trans hnW.symm)
    let gR : E ≃ₗᵢ[ℝ] E := { toLinearEquiv := g.toLinearEquiv.restrictScalars ℝ, norm_map' := g.norm_map }
    let G (f : Fin n → E) := g ∘ f
    have hG : Measurable G := Measurable.of_eval fun j => g.continuous.measurable.comp (measurable_pi_apply j)
    have hGμ : μ.map G = μ := by
      change (Measure.pi fun _ : Fin n => stdGaussian E).map
        (fun f j => g (f j)) = _
      rw [Measure.pi_map_pi (fun _ => g.continuous.aemeasurable)]
      have hstd : (stdGaussian E).map (fun z => g z) = stdGaussian E := stdGaussian_map gR
      simp only [hstd, μ]
    have hRw : (fun f : Fin n → E => complexResidualFraction f x) =
        (fun f : Fin n → E => complexResidualFraction f w) := by
      funext f
      symm
      exact complex_residual_fraction_smul f (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))) x
    have hmw : Measurable (fun f : Fin n → E => complexResidualFraction f w) :=
      measurable_complex_residual_fraction_constant_query w
    rw [hRw, ← hGμ, Measure.map_map hmw hG]
    change μ.map (fun f => complexResidualFraction (g ∘ f) w) = Q
    simp only [← hgw, complex_residual_fraction_rot]
    change μ.map (fun f => complexResidualFraction f ((‖v‖ : ℂ)⁻¹ • v)) =
      μ.map (fun f => complexResidualFraction f v)
    congr 1
    funext f
    exact complex_residual_fraction_smul f (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))) v
  exact (equal_constant_fiber_laws μ ν R Q hm hμ hν).symm


set_option maxHeartbeats 800000 in
/-- Allows the query to be chosen from the variables given to the conditioning
    sigma-algebra. A constant conditional Beta law is witnessed by a joint product. -/
theorem map_complex_random_span_residual_conditional {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n) (hD : n < finrank ℂ E)
    {v : X → E} (hv : Measurable v) (hvn : ∀ᵐ z ∂μ, v z ≠ 0) :
    let ν : Measure (Fin n → E) := Measure.pi fun _ => stdGaussian E
    let β := betaMeasure ((finrank ℂ E - n : ℕ) : ℝ) (n : ℝ)
    (μ.prod ν).map (fun p => (p.1, complexResidualFraction p.2 (v p.1))) = μ.prod β := by
  intro ν β
  have : IsProbabilityMeasure β := isProbabilityMeasureBeta
    (by
      have H := Nat.sub_pos_of_lt hD
      positivity) (by positivity)
  have hpair : Measurable (fun p : X × (Fin n → E) => (p.2, v p.1)) :=
    measurable_snd.prodMk (hv.comp measurable_fst)
  have hm : Measurable (fun p : X × (Fin n → E) => complexResidualFraction p.2 (v p.1)) :=
    (measurable_complexResidualFraction (ι := ι) (n := n)).comp hpair
  have hfiber : ∀ᵐ z ∂μ, ν.map (fun f => complexResidualFraction f (v z)) = β := by
    filter_upwards [hvn] with z hz
    exact complex_gaussian_random_span_residual_fraction (v := v z) hn hD hz
  simpa only [Measure.map_id, id_eq] using
    map_prod_of_ae_fiber_law μ ν β measurable_id hm hfiber



end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
