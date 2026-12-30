import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Truncation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem count_integrable (A : ArrayData ι) (j : ℕ) (f : EuclideanSpace ℝ ι → ℝ) :
    Integrable f (countLaw A j : Measure (EuclideanSpace ℝ ι)) := by
  apply Integrable.smul_measure _ (by simp [Fintype.card_ne_zero])
  apply integrable_finsetSum_measure.mpr
  exact fun _ _ => integrable_dirac (by simp)

theorem count_integral (A : ArrayData ι) (j : ℕ) (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, f x ∂(countLaw A j : Measure (EuclideanSpace ℝ ι)) =
      mean (fun σ => f (countVector A j σ)) := by
  simp only [countLaw,ProbabilityMeasure.coe_mk,integral_smul_measure]
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [mean,div_eq_mul_inv,mul_comm]

theorem second_limit (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T))) :
    Tendsto (fun j => ∫ x, ‖x‖^2 ∂(countLaw A j : Measure (EuclideanSpace ℝ ι)))
      atTop (𝓝 (∑ i, bridgeVar T u (Pi.single i 1))) := by
  have hh := tendsto_finsetSum (s := Finset.univ) (fun i _ =>
    variance_limit A hT hw hu (Pi.single i 1))
  apply hh.congr'
  filter_upwards [A.nTop.eventually (eventually_gt_atTop 1)] with j hn
  rw [count_integral]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (σ : Shuffle (A.n j)) :
      countVector A j σ i = score (contrast (A.s j) (Pi.single i 1) (A.w j)) (A.x j ∘ σ) := by
    rw [contrast_score _ _ _ (A.x j ∘ σ) ((Equiv.sum_comp σ (A.x j)).trans (A.weight j))]
    simp [countVector,Pi.single_apply]
  simp_rw [he]
  rw [mask_variance hn (contrast_sum (by omega) _ _ _) (A.binary j) (A.weight j)]
  rfl

theorem bridge_first_moments (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T)))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ ‖x‖) :
    Tendsto (fun j => mean (fun σ => f (countVector A j σ))) atTop
      (𝓝 (∫ x, f x ∂multivariateGaussian 0 (covMatrix T u))) := by
  have hb := (second_limit A hT hw hu).eventually (gt_mem_nhds (lt_add_one _))
  have hi : Integrable (fun x => ‖x‖^2) (multivariateGaussian 0 (covMatrix T u)) := by
    have hM := IsGaussian.memLp_id (multivariateGaussian 0 (covMatrix T u))
      ((2:ℕ) : ℝ≥0∞) (by simp)
    exact hM.integrable_norm_pow'
  have h := first_limit (weak_bridge A hT hw hu) (fun j => count_integrable A j _)
    hi (hb.mono fun j hj => le_of_lt hj) hf hf₀ hf₁
  simp_rw [count_integral] at h
  exact h

run_cmd do
  for result in #[``count_integrable, ``count_integral, ``second_limit, ``bridge_first_moments] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
