import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianProjectionRatio
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianQR
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Module Set

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Real Gaussian columns span an exactly (n)-dimensional subspace almost surely
    when the ambient dimension is at least (n). -/
theorem ae_linearIndependent_real_gaussian_cols {n : ℕ} (hn : n ≤ finrank ℝ E) :
    ∀ᵐ f ∂(Measure.pi fun _ : Fin n => stdGaussian E), LinearIndependent ℝ f := by
  let rad (j : Fin n) := gammaMeasure (((finrank ℝ E - j.val : ℕ) : ℝ) / 2) (1 / 2)
  let G (f : Fin n → E) (j : Fin n) := ‖gramSchmidt ℝ f j‖ ^ 2
  have hG : Measurable G := Measurable.of_eval fun j => (measurable_gramSchmidt_fin j).norm.pow_const 2
  have hLaw := real_qr_residuals_product_law (E := E) hn
  haveI (j : Fin n) : IsProbabilityMeasure (rad j) := isProbabilityMeasure_gammaMeasure
    (by
      change 0 < (((finrank ℝ E - j.val : ℕ) : ℝ) / 2)
      have H : 0 < finrank ℝ E - j.val := by omega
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
  have hne (j : Fin n) : gramSchmidt ℝ f j ≠ 0 := by
    intro hz
    simpa [G, hz] using hf j
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hne (gramSchmidt_pairwise_orthogonal ℝ f)
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin n) = finrank ℝ (span ℝ (range f))
  rw [← span_gramSchmidt ℝ]
  exact linearIndependent_iff_card_eq_finrank_span.mp hli

/-- Relative squared energy left after projecting away the real column span. -/
noncomputable def realResidualFraction {n : ℕ} (f : Fin n → E) (x : E) : ℝ :=
  ‖(span ℝ (range f))ᗮ.starProjection x‖ ^ 2 / ‖x‖ ^ 2

/-- The residual energy fraction is jointly measurable in the columns and query. -/
theorem measurable_realResidualFraction {n : ℕ} :
    Measurable (fun p : (Fin n → E) × E => realResidualFraction p.1 p.2) := by
  have heq (f : Fin n → E) (x : E) :
      gramSchmidt ℝ (Fin.snoc f x) (Fin.last n) = (span ℝ (range f))ᗮ.starProjection x := by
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
  simp only [realResidualFraction, ← heq]
  apply Measurable.div _ (measurable_snd.norm.pow_const 2)
  have hs : Measurable (fun p : (Fin n → E) × E => Fin.snoc (α := fun _ => E) p.1 p.2) := by
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : (Fin n → E) × E → E))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (Fin n → E) × E → (Fin n → E)))
  exact ((measurable_gramSchmidt_fin (𝕜 := ℝ) (Fin.last n)).comp hs).norm.pow_const 2

private theorem measurable_real_residual_fraction_constant_query {n : ℕ} (x : E) :
    Measurable (fun f : Fin n → E => realResidualFraction f x) := by
  let L (p : (Fin n → E) × E) := realResidualFraction p.1 p.2
  let P (f : Fin n → E) := (f, x)
  have hL : Measurable L := measurable_realResidualFraction
  have hP : Measurable P := measurable_id.prodMk measurable_const
  change Measurable (L ∘ P)
  exact hL.comp hP

private theorem real_residual_fraction_smul {n : ℕ} (f : Fin n → E) {s : ℝ} (hs : s ≠ 0) (x : E) :
    realResidualFraction f (s • x) = realResidualFraction f x := by
  simp only [realResidualFraction, map_smul, norm_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))

private theorem real_residual_fraction_rot {n : ℕ} (f : Fin n → E) (g : E ≃ₗᵢ[ℝ] E) (x : E) :
    realResidualFraction (g ∘ f) (g x) = realResidualFraction f x := by
  have h : (span ℝ (range (g ∘ f)))ᗮ = ((span ℝ (range f))ᗮ).map (g.toLinearEquiv : E →ₗ[ℝ] E) := by
    rw [Set.range_comp, Submodule.map_orthogonal_equiv]
    exact congrArg Submodule.orthogonal (Submodule.span_image_linearEquiv g.toLinearEquiv)
  have hp := congrArg (fun K : Submodule ℝ E => K.starProjection (g x)) h
  change ‖(span ℝ (range (g ∘ f)))ᗮ.starProjection (g x)‖ ^ 2 / ‖g x‖ ^ 2 = _
  rw [hp, Submodule.starProjection_map_apply, g.symm_apply_apply,
    g.norm_map, g.norm_map, realResidualFraction]

private theorem map_prod_of_constant_fiber_law {A B Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (α : Measure A) [IsProbabilityMeasure α] (β : Measure B) [IsProbabilityMeasure β]
    {S : A × B → Z} (hs : Measurable S) (L : Measure Z)
    (hL : ∀ᵐ a ∂α, β.map (fun b => S (a,b)) = L) : (α.prod β).map S = L := by
  ext t ht
  rw [Measure.map_apply hs ht, Measure.prod_apply (hs ht)]
  calc
    _ = ∫⁻ a, L t ∂α := by
      apply lintegral_congr_ae
      filter_upwards [hL] with a ha
      have hm : Measurable (fun b => S (a,b)) := hs.comp (measurable_const.prodMk measurable_id)
      change β ((fun b => S (a,b)) ⁻¹' t) = L t
      rw [← Measure.map_apply hm ht, ha]
    _ = _ := by simp

/-- A jointly measurable statistic with constant conditional laws in the two
    directions has the same law in both directions. -/
theorem equal_constant_fiber_laws {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (P Q : Measure Z) {F : X × Y → Z} (hf : Measurable F)
    (hP : ∀ᵐ x ∂μ, ν.map (fun y => F (x,y)) = P)
    (hQ : ∀ᵐ y ∂ν, μ.map (fun x => F (x,y)) = Q) : P = Q := by
  have hp := map_prod_of_constant_fiber_law μ ν (S := F) hf P hP
  have hq : (ν.prod μ).map (F ∘ Prod.swap) = Q :=
    map_prod_of_constant_fiber_law ν μ (S := F ∘ Prod.swap) (hf.comp measurable_swap) Q hQ
  rw [← Measure.map_map hf measurable_swap, Measure.prod_swap, hp] at hq
  exact hq

attribute [local irreducible] realResidualFraction

set_option maxHeartbeats 800000 in
/-- The squared residual fraction of a fixed nonzero query against the span of
    independent real Gaussian columns has the exact Beta distribution. -/
theorem real_gaussian_random_span_residual_fraction {n : ℕ} (hn : 1 ≤ n) (hD : n < finrank ℝ E)
    {v : E} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => stdGaussian E).map (fun f => realResidualFraction f v) =
      betaMeasure (((finrank ℝ E - n : ℕ) : ℝ) / 2) ((n : ℝ) / 2) := by
  let μ := Measure.pi fun _ : Fin n => stdGaussian E
  let ν := stdGaussian E
  let R := betaMeasure (((finrank ℝ E - n : ℕ) : ℝ) / 2) ((n : ℝ) / 2)
  have hm := measurable_realResidualFraction (E := E) (n := n)
  haveI : IsProbabilityMeasure R := isProbabilityMeasureBeta
    (by have H := Nat.sub_pos_of_lt hD; positivity) (by positivity)
  have hnonzero : ∀ᵐ x ∂ν, x ≠ 0 := by
    have henergy := stdGaussian_map_norm_sq (E := E) (by omega)
    have hzero : gammaMeasure ((finrank ℝ E : ℝ) / 2) (1 / 2) {0} = 0 := by
      rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
    rw [← henergy, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hzero
    rw [ae_iff]
    simpa [ν, Set.preimage, norm_eq_zero] using hzero
  have hμ : ∀ᵐ f ∂μ, ν.map (fun x => realResidualFraction f x) = R := by
    filter_upwards [ae_linearIndependent_real_gaussian_cols (E := E) (n := n) hD.le] with f hf
    let W := span ℝ (range f)
    have hW : finrank ℝ W = n := by
      change Set.finrank ℝ (range f) = n
      simpa using (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
    have hC : finrank ℝ Wᗮ = finrank ℝ E - n := by
      have H := W.finrank_add_finrank_orthogonal
      omega
    unfold realResidualFraction
    change ν.map (fun x => ‖Wᗮ.orthogonalProjectionOnto x‖ ^ 2 / ‖x‖ ^ 2) = R
    rw [stdGaussian_map_projection_ratio Wᗮ (by omega) (by rwa [Submodule.orthogonal_orthogonal, hW]),
      Submodule.orthogonal_orthogonal, hC, hW]
  let Q := μ.map (fun f => realResidualFraction f v)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_real_residual_fraction_constant_query (n := n) v).aemeasurable).2 inferInstance
  have hν : ∀ᵐ x ∂ν, μ.map (fun f => realResidualFraction f x) = Q := by
    filter_upwards [hnonzero] with x hx
    let u := ‖v‖⁻¹ • v
    let w := ‖x‖⁻¹ • x
    have hnU : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hnW : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    let g := (ℝ ∙ (u - w))ᗮ.reflection
    have hgw : g u = w := Submodule.reflection_sub (hnU.trans hnW.symm)
    let G (f : Fin n → E) := g ∘ f
    have hG : Measurable G := Measurable.of_eval fun j => g.continuous.measurable.comp (measurable_pi_apply j)
    have hGμ : μ.map G = μ := by
      change (Measure.pi fun _ : Fin n => stdGaussian E).map
        (fun f j => g (f j)) = _
      rw [Measure.pi_map_pi (fun _ => g.continuous.aemeasurable)]
      simp only [stdGaussian_map, μ]
    have hRw : (fun f : Fin n → E => realResidualFraction f x) =
        (fun f : Fin n → E => realResidualFraction f w) := by
      funext f
      symm
      exact real_residual_fraction_smul f (inv_ne_zero (norm_ne_zero_iff.mpr hx)) x
    have hmw : Measurable (fun f : Fin n → E => realResidualFraction f w) :=
      measurable_real_residual_fraction_constant_query w
    rw [hRw, ← hGμ, Measure.map_map hmw hG]
    change μ.map (fun f => realResidualFraction (g ∘ f) w) = Q
    simp only [← hgw, real_residual_fraction_rot]
    change μ.map (fun f => realResidualFraction f (‖v‖⁻¹ • v)) =
      μ.map (fun f => realResidualFraction f v)
    congr 1
    funext f
    exact real_residual_fraction_smul f (inv_ne_zero (norm_ne_zero_iff.mpr hv)) v
  exact (equal_constant_fiber_laws μ ν R Q hm hμ hν).symm


set_option maxHeartbeats 800000 in
/-- Allows the query to be chosen from the variables given to the conditioning
    sigma-algebra. A constant conditional Beta law is witnessed by a joint product. -/
theorem map_real_random_span_residual_conditional {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n) (hD : n < finrank ℝ E)
    {v : X → E} (hv : Measurable v) (hvn : ∀ᵐ z ∂μ, v z ≠ 0) :
    let ν : Measure (Fin n → E) := Measure.pi fun _ => stdGaussian E
    let β := betaMeasure (((finrank ℝ E - n : ℕ) : ℝ) / 2) ((n : ℝ) / 2)
    (μ.prod ν).map (fun p => (p.1, realResidualFraction p.2 (v p.1))) = μ.prod β := by
  intro ν β
  haveI : IsProbabilityMeasure β := isProbabilityMeasureBeta
    (by have H := Nat.sub_pos_of_lt hD; positivity) (by positivity)
  have hpair : Measurable (fun p : X × (Fin n → E) => (p.2, v p.1)) :=
    measurable_snd.prodMk (hv.comp measurable_fst)
  have hm : Measurable (fun p : X × (Fin n → E) => realResidualFraction p.2 (v p.1)) :=
    (measurable_realResidualFraction (E := E) (n := n)).comp hpair
  have hfiber : ∀ᵐ z ∂μ, ν.map (fun f => realResidualFraction f (v z)) = β := by
    filter_upwards [hvn] with z hz
    exact real_gaussian_random_span_residual_fraction (v := v z) hn hD hz
  simpa only [Measure.map_id, id_eq] using
    map_prod_of_ae_fiber_law μ ν β measurable_id hm hfiber


end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
