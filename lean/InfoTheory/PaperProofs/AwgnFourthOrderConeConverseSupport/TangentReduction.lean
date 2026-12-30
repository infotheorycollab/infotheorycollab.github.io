import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.TangentLaw

/-! The tangent perturbation turns simultaneous Gaussian slab bounds into cap avoidance. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

private lemma integral_section_indicator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {A : Set (X × Y)} (hA : MeasurableSet A) (x : X) :
    (∫ y, A.indicator (1 : X × Y → ℝ) (x, y) ∂ν) = ν.real (Prod.mk x ⁻¹' A) := by
  rw [← integral_indicator_one (measurable_prodMk_left hA)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change A.indicator (1 : X × Y → ℝ) (x, y) = (Prod.mk x ⁻¹' A).indicator (1 : Y → ℝ) y
    by_cases hy : (x, y) ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Prod.mk x ⁻¹' A from hy)] <;> rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' A from hy)]

private lemma real_prod_eq_integral_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    (μ.prod ν).real A = ∫ x, ν.real (Prod.mk x ⁻¹' A) ∂μ := by
  have hI : Integrable (A.indicator (1 : X × Y → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [← integral_indicator_one hA, integral_prod _ hI]
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_section_indicator hA))

/-- The mass of the simultaneous slabs, less the probability of a short tangent vector,
is a lower bound on the original uncovered fraction. -/
theorem tangent_event_lower_bound (sph : SphericalDisintegrationInput) {n m : ℕ}
    (hn : 4 ≤ n) (x : Fin m → Fin n → ℝ) {k c t B : ℝ}
    (hx : ∀ i, OnUnitSphere (x i)) (hk : 0 < k) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hBad : ∀ u, OnUnitSphere u → (stdGaussN n).real {g | sqNorm (projPerp u g) < t} ≤ B)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    let τ := fun u i => (c * Real.sqrt (1 + k ^ 2 * t) - innerProd (x i) u) / k
    (∫ u in E, (stdGaussN n).real {g | ∀ i, |innerProd (projPerp u (x i)) g| ≤ τ u i}
      ∂(unifSphere n)) - B ≤ uncoveredFrac x c := by
  classical
  let X := Fin n → ℝ
  let ν := unifSphere n
  let γ := stdGaussN n
  let μ := ν.prod γ
  letI : IsProbabilityMeasure ν := sph.unifSphere_prob n (by omega)
  letI : IsProbabilityMeasure γ := by dsimp [γ, stdGaussN]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let τ : X → Fin m → ℝ := fun u i => (c * Real.sqrt (1 + k ^ 2 * t) - innerProd (x i) u) / k
  let A : Set (X × X) := {z | z.1 ∈ E ∧ ∀ i, |innerProd (projPerp z.1 (x i)) z.2| ≤ τ z.1 i}
  let F : Set (X × X) := {z | sqNorm (projPerp z.1 z.2) < t}
  let OFF : Set (X × X) := {z | ¬ OnUnitSphere z.1}
  let C : Set X := {u | ∀ i, innerProd (x i) u ≤ c}
  let T : X × X → X := fun z => tangentStep k z.1 z.2
  have hA : MeasurableSet A := by
    change MeasurableSet (Prod.fst ⁻¹' E ∩
      {z : X × X | ∀ i, |innerProd (projPerp z.1 (x i)) z.2| ≤ τ z.1 i})
    refine (measurable_fst hE).inter ?_
    rw [show {z : X × X | ∀ i, |innerProd (projPerp z.1 (x i)) z.2| ≤ τ z.1 i} =
      ⋂ i : Fin m, {z : X × X | |innerProd (projPerp z.1 (x i)) z.2| ≤ τ z.1 i} by ext; simp]
    exact MeasurableSet.iInter fun i => (isClosed_le (by unfold projPerp innerProd; fun_prop)
      (by unfold τ innerProd; fun_prop)).measurableSet
  have hF : MeasurableSet F :=
    (isOpen_lt (by unfold sqNorm projPerp innerProd; fun_prop) continuous_const).measurableSet
  have hC : MeasurableSet C := by
    rw [show C = ⋂ i : Fin m, {u : X | innerProd (x i) u ≤ c} by ext; simp [C]]
    exact MeasurableSet.iInter fun _ =>
      (isClosed_le (by unfold innerProd; fun_prop) continuous_const).measurableSet
  have hCeq : ν.real C = uncoveredFrac x c := by
    have hnull : ∀ᵐ u ∂ν, ∀ i, innerProd (x i) u ≠ c := by
      rw [ae_all_iff]
      intro i
      apply ae_iff.mpr
      rw [show {u : X | ¬ innerProd (x i) u ≠ c} = {u | innerProd (x i) u = c} by
        ext u
        change (¬ innerProd (x i) u ≠ c) ↔ innerProd (x i) u = c
        exact not_not]
      exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (sph.hyperplane_null hn _ (hx i) c)
    apply measureReal_congr
    filter_upwards [hnull] with u hu
    change (∀ i, innerProd (x i) u ≤ c) ↔ ∀ i, innerProd (x i) u < c
    exact ⟨fun h i => lt_of_le_of_ne (h i) (hu i), fun h i => (h i).le⟩
  have hOFF : μ.real OFF = 0 := by
    have hunit : MeasurableSet {z : X × X | OnUnitSphere z.1} :=
      (isClosed_eq (by unfold sqNorm; fun_prop) continuous_const).measurableSet
    have hu : ∀ᵐ z ∂μ, OnUnitSphere z.1 := by
      rw [Measure.ae_prod_iff_ae_ae hunit]
      exact (sph.unifSphere_ae_unit n (by omega)).mono fun _ hu => Filter.Eventually.of_forall fun _ => hu
    exact (measureReal_eq_zero_iff (measure_ne_top μ OFF)).mpr (ae_iff.mp hu)
  have hFle : μ.real F ≤ B := by
    have hI : Integrable (F.indicator (1 : X × X → ℝ)) (ν.prod γ) :=
      (integrable_const (1 : ℝ)).indicator hF
    have hConst : (∫ _ : X, B ∂ν) = B := by rw [integral_const, probReal_univ, one_smul]
    rw [real_prod_eq_integral_sections hF, ← hConst]
    refine integral_mono_ae ?_ (integrable_const _) ?_
    · exact hI.integral_prod_left.congr (Filter.Eventually.of_forall (integral_section_indicator hF))
    · exact (sph.unifSphere_ae_unit n (by omega)).mono fun u hu => hBad u hu
  have hAeq : μ.real A = ∫ u in E, γ.real {g | ∀ i, |innerProd (projPerp u (x i)) g| ≤ τ u i} ∂ν := by
    rw [real_prod_eq_integral_sections hA, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hu : u ∈ E <;> simp [A, hu] <;> rfl
  have hpre : μ.real (T ⁻¹' C) = uncoveredFrac x c := by
    rw [← map_measureReal_apply (measurable_tangentStep k) hC, tangentStep_map_eq_unifSphere sph (by omega), hCeq]
  have hsub : A ⊆ T ⁻¹' C ∪ (F ∪ OFF) := by
    intro z hz
    by_cases hu : OnUnitSphere z.1
    · by_cases hg : sqNorm (projPerp z.1 z.2) < t
      · exact Or.inr (Or.inl hg)
      · exact Or.inl fun i => innerProd_tangentStep_le hu hk hc ht (le_of_not_gt hg) (hz.2 i)
    · exact Or.inr (Or.inr hu)
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have hrest : μ.real (F ∪ OFF) ≤ B := by
    exact (measureReal_union_le F OFF).trans (by simpa [hOFF] using hFle)
  have hsum : μ.real A ≤ uncoveredFrac x c + B := by
    rw [hpre] at hle
    linarith
  rw [hAeq] at hsum
  exact sub_le_iff_le_add.mpr hsum

run_cmd do
  let result := ``tangent_event_lower_bound
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
