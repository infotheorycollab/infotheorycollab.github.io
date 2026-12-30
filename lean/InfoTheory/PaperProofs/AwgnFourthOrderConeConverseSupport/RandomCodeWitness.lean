import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RandomCovering

/-! A deterministic code with error at most the average of the spherical ensemble. -/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-- The polar ML error is integrable under the independent spherical codebook law.
The polar integrand is continuous and bounded on the almost-sure unit-vector domain. -/
theorem integrable_epsML_ensemble (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hM : 0 < M) (hP : 0 < P) (hn : 1 ≤ n) :
    Integrable (epsML P n M hM) (Measure.pi (fun _ : Fin M => unifSphere n)) := by
  classical
  let X := Fin n → ℝ
  let ν := unifSphere n
  let μ := Measure.pi (fun _ : Fin M => ν)
  letI : IsProbabilityMeasure ν := sph.unifSphere_prob n hn
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let S : ((Fin M → X) × X) → ℝ := fun z =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => innerProd (z.1 i) z.2)
  let K : ((Fin M → X) × X) → ℝ := fun z => psi_n P n (S z)
  have hS : Continuous S := by
    apply Continuous.finset_sup'_apply Finset.univ_nonempty
    intro i _
    unfold innerProd
    fun_prop
  let hunit : ((Fin M → X) × X) → Prop :=
    fun z => (∀ i, OnUnitSphere (z.1 i)) ∧ OnUnitSphere z.2
  have hMeas : MeasurableSet {z | hunit z} := by
    have hSqu : MeasurableSet {v : X | OnUnitSphere v} :=
      (isClosed_eq (by unfold sqNorm; fun_prop) continuous_const).measurableSet
    have hCode : MeasurableSet {u : Fin M → X | ∀ i, OnUnitSphere (u i)} := by
      rw [show {u : Fin M → X | ∀ i, OnUnitSphere (u i)} =
        ⋂ i : Fin M, (fun u => u i) ⁻¹' {v | OnUnitSphere v} by ext; simp]
      exact MeasurableSet.iInter fun _ => (by fun_prop : Measurable _) hSqu
    exact (measurable_fst hCode).inter (measurable_snd hSqu)
  have hμ : ∀ᵐ u ∂μ, ∀ i, OnUnitSphere (u i) :=
    ae_iff.mpr (sphere_catalogue_unit_compl_null sph (m := M) hn)
  have hUnits : ∀ᵐ z ∂μ.prod ν, hunit z := by
    rw [Measure.ae_prod_iff_ae_ae hMeas]
    exact hμ.mono fun _ hu => (sph.unifSphere_ae_unit n hn).mono fun _ hv => ⟨hu, hv⟩
  have hK : Integrable K (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (psi_n P n 1))
      ((psi_n_continuous hP hn).comp hS).aestronglyMeasurable ?_
    filter_upwards [hUnits] with z hz
    have hs : S z ≤ 1 := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hcs : (innerProd (z.1 i) z.2) ^ 2 ≤ sqNorm (z.1 i) * sqNorm z.2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z.1 i) z.2
      rw [show sqNorm (z.1 i) = 1 from hz.1 i, show sqNorm z.2 = 1 from hz.2] at hcs
      nlinarith
    change ‖psi_n P n (S z)‖ ≤ psi_n P n 1
    rw [Real.norm_of_nonneg (psi_n_pos hn _)]
    exact (psi_n_strictMono hP hn).monotone hs
  have hErr := (integrable_const (1 : ℝ)).sub (hK.integral_prod_left.const_mul (1 / (M : ℝ)))
  exact hErr

/-- First-moment extraction from Shannon's published spherical ensemble mean identity.
The conclusion produces a single codebook consisting entirely of unit vectors. -/
theorem exists_random_code_proved (sph : SphericalDisintegrationInput) {P : ℝ} {n M : ℕ}
    (hM : 0 < M) (hP : 0 < P) (hn : 1 ≤ n)
    (hmean : ∫ u, epsML P n M hM u ∂(Measure.pi (fun _ : Fin M => unifSphere n)) = bar_e P n M) :
    ∃ u : Fin M → Fin n → ℝ, (∀ i, OnUnitSphere (u i)) ∧ epsML P n M hM u ≤ bar_e P n M := by
  letI : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n hn
  obtain ⟨u, hu, hle⟩ := exists_notMem_null_le_integral (integrable_epsML_ensemble sph hM hP hn)
    (sphere_catalogue_unit_compl_null sph (m := M) hn)
  exact ⟨u, by simpa only [mem_ofPred_eq, not_not] using hu, hmean ▸ hle⟩

run_cmd do
  for result in #[``integrable_epsML_ensemble, ``exists_random_code_proved] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
