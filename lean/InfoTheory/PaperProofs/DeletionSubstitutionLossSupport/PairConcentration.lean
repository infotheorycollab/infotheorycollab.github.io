import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SamplePair
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {A : Type} [MeasurableSpace A]
  {μ : Measure A} [SFinite μ] {D : A → ℝ}
noncomputable section

/-- An integrated random field concentrates if its centered product tends to
zero in mean at almost every pair of points. The label set may change with n. -/
theorem pair_concentration (Q : ∀ n, ProbDist (Ω n)) (f : ∀ n, Ω n → A → ℝ)
    (hD : Integrable D μ)
    (hf : ∀ᶠ n in atTop, ∀ i, Integrable (f n i) μ ∧ ∀ a, |f n i a| ≤ D a)
    (hc : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n =>
      ∑ i, (Q n).pmf i * (f n i z.1 * f n i z.2)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, (Q n).pmf i * (∫ a, f n i a ∂μ)^2) atTop (𝓝 0) := by
  let F (n : ℕ) (z : A × A) := ∑ i, (Q n).pmf i * (f n i z.1 * f n i z.2)
  have hi : ∀ᶠ n in atTop, ∀ i, Integrable
      (fun z : A × A => (Q n).pmf i * (f n i z.1 * f n i z.2)) (μ.prod μ) := by
    filter_upwards [hf] with n hn i
    exact ((hn i).1.mul_prod (hn i).1).const_mul _
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ.prod μ) atTop (𝓝 (∫ _ : A × A, (0:ℝ) ∂μ.prod μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : A × A => D z.1 * D z.2) _ _ (hD.mul_prod hD) hc
    · filter_upwards [hi] with n hn
      exact (integrable_finsetSum _ (fun i _ => hn i)).aestronglyMeasurable
    · filter_upwards [hf] with n hn
      filter_upwards with z
      rw [Real.norm_eq_abs]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        _ ≤ ∑ i, (Q n).pmf i * (D z.1 * D z.2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul,abs_mul,abs_of_nonneg ((Q n).nonneg _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul ((hn i).2 _) ((hn i).2 _) (abs_nonneg _)
            ((abs_nonneg _).trans ((hn i).2 _))) ((Q n).nonneg _)
        _ = _ := by rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [hi] with n hn
  rw [show (∫ z, F n z ∂μ.prod μ) =
      ∑ i, ∫ z, (Q n).pmf i * (f n i z.1 * f n i z.2) ∂μ.prod μ from
        integral_finsetSum Finset.univ (fun i _ => hn i)]
  simp only [integral_const_mul,integral_prod_mul,sq]

end

run_cmd do
  for result in #[``pair_concentration] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
