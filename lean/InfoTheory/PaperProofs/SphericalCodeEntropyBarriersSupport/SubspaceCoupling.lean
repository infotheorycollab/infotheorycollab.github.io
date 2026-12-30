import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SingleSummandFromL2

/-!
# Rank-Sensitive Subspace Coupling from Theorem 1

This module lifts `theorem_1_single_summand_coupling_from_l2` to any centered square-integrable
probability measure `μ` on `Euc n` supported almost everywhere on a linear subspace `W` of
dimension at most `d`, handling both the positive-second-moment case (via an orthonormal basis
isometry `W ≃ₗᵢ[ℝ] Euc d'`) and the degenerate zero-second-moment / zero-rank case.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

/-- Cited external inputs for Theorem 1 across all finite dimensions:
Csiszár's (1975) finite-support $I$-projection characterization and Prokhorov tightness /
Posner's (1975) weak lower semicontinuity of relative entropy for square-integrable laws. -/
def Theorem1CitedInputs : Prop :=
  (∀ (d : ℕ) (r : ℝ), 1 ≤ d → 0 < r → r < 1 → FiniteCsiszarInput d r) ∧
  (∀ (d : ℕ) (μ : Measure (Euc d)) [IsProbabilityMeasure μ],
    Integrable (fun x : Euc d => ‖x‖ ^ 2) μ →
    ∀ (target B : ℝ), WeakLimitCouplingProp μ target B)

/-- The coordinate subspace of `Euc n` spanned by the standard basis vectors in `S`. -/
noncomputable def coordSubspace {n : ℕ} (S : Finset (Fin n)) : Submodule ℝ (Euc n) :=
  Submodule.span ℝ ((S.image (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) : Finset (Euc n)) : Set (Euc n))

theorem finrank_coordSubspace_le {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace S) ≤ S.card := by
  unfold coordSubspace
  calc Module.finrank ℝ (Submodule.span ℝ
        ((S.image (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) : Finset (Euc n)) : Set (Euc n)))
      ≤ (S.image (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))).card := by
        simpa using finrank_span_le_card
          ((S.image (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) : Finset (Euc n)) : Set (Euc n))
    _ ≤ S.card := Finset.card_image_le

theorem mem_coordSubspace_of_eq_zero {n : ℕ} {S : Finset (Fin n)} {x : Euc n}
    (hx : ∀ i : Fin n, i ∉ S → x i = 0) :
    x ∈ coordSubspace S := by
  have hsum : x = ∑ i ∈ S, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum_apply : ∀ (T : Finset (Fin n)) (g : Fin n → Euc n),
        (∑ i ∈ T, g i) j = ∑ i ∈ T, g i j := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact (h hj).elim
    · rw [hx j hj, Finset.sum_eq_zero]
      intro b hb
      have hbj : j ≠ b := fun h => hj (h ▸ hb)
      simp [hbj]
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))

/-- **Theorem 1 + Remark 1 (Rank-Sensitive Subspace Self-Coupling):**
For any centered square-integrable probability measure `μ` on `Euc n` supported almost surely
on a subspace `W` of dimension at most `d`, and any `r ∈ (0, 1)`, there exists a symmetric
self-coupling `Q ∈ Π(μ, μ)` with `E_Q[⟪U, V⟫] = r · E_μ[‖U‖²]` and
`D_KL(Q ‖ μ ⊗ μ) ≤ d · I(r)`. -/
theorem theorem_1_subspace_coupling {n d : ℕ}
    (μ : Measure (Euc n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) μ)
    (hMean : (∫ x : Euc n, x ∂μ) = 0)
    (hSub : ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d ∧ ∀ᵐ x ∂μ, x ∈ W)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hT1 : Theorem1CitedInputs) :
    ∃ Q : Measure (Euc n × Euc n),
      IsCoupling μ μ Q ∧ Q.map Prod.swap = Q ∧
      (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μ ∧
      klDiv Q (μ.prod μ) ≤ ENNReal.ofReal ((d : ℝ) * gaussianRate r) := by
  have hIs_nonneg : 0 ≤ gaussianRate r := by
    dsimp [gaussianRate]
    have h1 : 0 < 1 - r ^ 2 := by nlinarith
    have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos h1.le h2]
  have hM_nonneg : 0 ≤ ∫ x : Euc n, ‖x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  by_cases hM0 : (∫ x : Euc n, ‖x‖ ^ 2 ∂μ) = 0
  · -- Degenerate zero-second-moment case: `μ = δ_0`, product coupling achieves equality with 0 KL.
    have hae0 : ∀ᵐ x ∂μ, x = 0 := by
      have hsq0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hSq).mp hM0
      filter_upwards [hsq0] with x hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    refine ⟨μ.prod μ, ⟨inferInstance, by simp, by simp⟩, by simp [Measure.prod_swap], ?_, ?_⟩
    · rw [hM0, mul_zero]
      apply integral_eq_zero_of_ae
      have h1 : ∀ᵐ z : Euc n × Euc n ∂(μ.prod μ), z.1 = 0 :=
        (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae0
      filter_upwards [h1] with z hz
      simp [hz]
    · rw [klDiv_self]
      simp
  · -- Non-degenerate case: `∫ ‖x‖² ∂μ > 0`, so `d' := finrank W ≥ 1`.
    have hMpos : 0 < ∫ x : Euc n, ‖x‖ ^ 2 ∂μ := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    obtain ⟨W, hWdim, hWae⟩ := hSub
    set d' : ℕ := Module.finrank ℝ W with hd'_def
    have hd'_pos : 1 ≤ d' := by
      by_contra! h0
      have hd0 : Module.finrank ℝ W = 0 := by omega
      have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd0
      have hae0 : ∀ᵐ x ∂μ, x = 0 := by
        filter_upwards [hWae] with x hx
        rw [hWbot] at hx
        simpa using hx
      have hzero : (∫ x : Euc n, ‖x‖ ^ 2 ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hae0] with x hx
        simp [hx]
      exact hM0 hzero
    -- Construct isometric coordinates on `W`: `π : Euc n →L[ℝ] Euc d'` and `ι : Euc d' →ₗᵢ[ℝ] Euc n`.
    let e : W ≃ₗᵢ[ℝ] Euc d' := (stdOrthonormalBasis ℝ W).repr
    let π : Euc n →L[ℝ] Euc d' := e.toLinearIsometry.toContinuousLinearMap.comp W.orthogonalProjectionOnto
    let ι : Euc d' →ₗᵢ[ℝ] Euc n := W.subtypeₗᵢ.comp e.symm.toLinearIsometry
    have hπm : Measurable π := π.continuous.measurable
    have hιm : Measurable ι := ι.continuous.measurable
    have hιπ : ∀ x : Euc n, x ∈ W → ι (π x) = x := by
      intro x hx
      change ((e.symm (e (W.orthogonalProjectionOnto x)) : W) : Euc n) = x
      rw [e.symm_apply_apply]
      have hproj : W.orthogonalProjectionOnto x = ⟨x, hx⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
      rw [hproj]
    have hnorm_π : ∀ x : Euc n, x ∈ W → ‖π x‖ = ‖x‖ := by
      intro x hx
      rw [← ι.norm_map (π x), hιπ x hx]
    let ν : Measure (Euc d') := μ.map π
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hπm MeasurableSet.univ]; exact measure_univ⟩
    have hν_map_ι : ν.map ι = μ := by
      dsimp [ν]
      rw [Measure.map_map hιm hπm]
      have hae : (⇑ι ∘ ⇑π) =ᵐ[μ] id := by
        filter_upwards [hWae] with x hx
        exact hιπ x hx
      rw [Measure.map_congr hae, Measure.map_id]
    have hν_sq : Integrable (fun y : Euc d' => ‖y‖ ^ 2) ν := by
      dsimp [ν]
      rw [integrable_map_measure (by fun_prop : Continuous (fun y : Euc d' => ‖y‖ ^ 2)).aestronglyMeasurable
        hπm.aemeasurable]
      refine hSq.congr ?_
      filter_upwards [hWae] with x hx
      simp [hnorm_π x hx]
    have hν_mom : (∫ y : Euc d', ‖y‖ ^ 2 ∂ν) = ∫ x : Euc n, ‖x‖ ^ 2 ∂μ := by
      dsimp [ν]
      rw [integral_map hπm.aemeasurable
        (by fun_prop : Continuous (fun y : Euc d' => ‖y‖ ^ 2)).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hWae] with x hx
      rw [hnorm_π x hx]
    have hInt : Integrable (fun x : Euc n => x) μ :=
      ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2 hSq).integrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hν_mean : (∫ y : Euc d', y ∂ν) = 0 := by
      dsimp [ν]
      rw [integral_map hπm.aemeasurable
        (by fun_prop : Continuous (fun y : Euc d' => y)).aestronglyMeasurable]
      rw [π.integral_comp_comm hInt, hMean, map_zero]
    have hd'_rpos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
    let v : ℝ := (∫ x : Euc n, ‖x‖ ^ 2 ∂μ) / (d' : ℝ)
    have hv : 0 < v := div_pos hMpos hd'_rpos
    have hν_mom_eq : (∫ y : Euc d', ‖y‖ ^ 2 ∂ν) = (d' : ℝ) * v := by
      rw [hν_mom]; dsimp [v]; field_simp [hd'_rpos.ne']
    obtain ⟨Qν, ⟨hQν_prob, hQν_fst, hQν_snd⟩, hQν_symm, hQν_inner, hQν_kl⟩ :=
      theorem_1_single_summand_coupling_from_l2 hd'_pos ν hν_sq hν_mean hv hr0 hr1 hν_mom_eq
        (hT1.1 d' r hd'_pos hr0 hr1)
        (hT1.2 d' ν hν_sq (r * (d' : ℝ) * v) ((d' : ℝ) * gaussianRate r))
    have := hQν_prob
    let φ : Euc d' × Euc d' → Euc n × Euc n := Prod.map ι ι
    have hφm : Measurable φ := hιm.prodMap hιm
    let Q : Measure (Euc n × Euc n) := Qν.map φ
    have : IsProbabilityMeasure Q :=
      ⟨by rw [Measure.map_apply hφm MeasurableSet.univ]; exact measure_univ⟩
    have hQ_fst : Q.map Prod.fst = μ := by
      dsimp [Q, φ]
      rw [Measure.map_map measurable_fst hφm]
      have hcomp : Prod.fst ∘ Prod.map (ι : Euc d' → Euc n) (ι : Euc d' → Euc n) = ι ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hιm measurable_fst, hQν_fst, hν_map_ι]
    have hQ_snd : Q.map Prod.snd = μ := by
      dsimp [Q, φ]
      rw [Measure.map_map measurable_snd hφm]
      have hcomp : Prod.snd ∘ Prod.map (ι : Euc d' → Euc n) (ι : Euc d' → Euc n) = ι ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map hιm measurable_snd, hQν_snd, hν_map_ι]
    have hQ_symm : Q.map Prod.swap = Q := by
      dsimp [Q, φ]
      rw [Measure.map_map measurable_swap hφm]
      have hcomp : Prod.swap ∘ Prod.map (ι : Euc d' → Euc n) (ι : Euc d' → Euc n) =
          Prod.map (ι : Euc d' → Euc n) (ι : Euc d' → Euc n) ∘ Prod.swap := by
        ext ⟨a, b⟩ <;> rfl
      rw [hcomp, ← Measure.map_map hφm measurable_swap, hQν_symm]
    have hQ_inner : (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μ := by
      dsimp [Q, φ]
      rw [integral_map hφm.aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).aestronglyMeasurable]
      have heq : (fun w : Euc d' × Euc d' => ⟪(Prod.map ι ι w).1, (Prod.map ι ι w).2⟫_ℝ) =
          fun w => ⟪w.1, w.2⟫_ℝ := by
        ext w; exact ι.inner_map_map w.1 w.2
      rw [heq, hQν_inner, mul_assoc, ← hν_mom_eq, hν_mom]
    have hQ_kl : klDiv Q (μ.prod μ) ≤ ENNReal.ofReal ((d : ℝ) * gaussianRate r) := by
      have hprod : μ.prod μ = (ν.prod ν).map φ := by
        dsimp [φ]
        rw [← hν_map_ι, Measure.map_prod_map ν ν hιm hιm]
      rw [hprod]
      have hdpi := klDiv_map_le Qν (ν.prod ν) hφm
      have hd_le : ((d' : ℝ) * gaussianRate r) ≤ (d : ℝ) * gaussianRate r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hWdim) hIs_nonneg
      exact (hdpi.trans hQν_kl).trans (ENNReal.ofReal_le_ofReal hd_le)
    exact ⟨Q, ⟨inferInstance, hQ_fst, hQ_snd⟩, hQ_symm, hQ_inner, hQ_kl⟩

open Lean in
run_cmd do
  for name in #[``finrank_coordSubspace_le, ``mem_coordSubspace_of_eq_zero,
      ``theorem_1_subspace_coupling] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
