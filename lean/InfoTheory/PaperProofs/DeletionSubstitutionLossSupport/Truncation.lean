import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WeakBridge

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory Real Filter Topology
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

noncomputable def clipped {f : E → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) M, hf.min continuous_const⟩
    M (by
      intro x y
      change dist (min (f x) M) (min (f y) M) ≤ M
      rw [Real.dist_eq,abs_le]
      have h (z : E) : 0 ≤ min (f z) M := le_min (hf₀ z) hM.le
      constructor <;> linarith [h x,h y,min_le_right (f x) M,min_le_right (f y) M])

theorem clip_error {μ : Measure E} [IsProbabilityMeasure μ] {B M : ℝ}
    (hi : Integrable (fun x : E => ‖x‖^2) μ)
    (hb : ∫ x, ‖x‖^2 ∂μ ≤ B) {f : E → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ ‖x‖) (hM : 0 < M) :
    |(∫ x, f x ∂μ) - ∫ x, clipped hf hf₀ hM x ∂μ| ≤ B/M := by
  have hfi : Integrable f μ := by
    apply ((integrable_const (1:ℝ)).add hi).mono' hf.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ x)]
    change f x ≤ 1 + ‖x‖^2
    nlinarith [hf₁ x,sq_nonneg (‖x‖ - 1)]
  have hc := (clipped hf hf₀ hM).integrable μ
  rw [← integral_sub hfi hc]
  apply le_trans (abs_integral_le_integral_abs)
  have he : ∀ x : E, |f x - clipped hf hf₀ hM x| ≤ ‖x‖^2/M := by
    intro x
    change |f x - min (f x) M| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), le_div_iff₀ hM]
    rcases le_total (f x) M with h|h
    · rw [min_eq_left h,sub_self,zero_mul]
      exact sq_nonneg _
    · rw [min_eq_right h]
      nlinarith [hf₁ x]
  exact (integral_mono (hfi.sub hc).abs (hi.div_const M) he).trans
    (by rw [integral_div]; exact div_le_div_of_nonneg_right hb hM.le)

theorem first_limit {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q))
    (hP : ∀ j, Integrable (fun x : E => ‖x‖^2) (P j : Measure E))
    (hQ : Integrable (fun x : E => ‖x‖^2) (Q : Measure E))
    {B : ℝ} (hb : ∀ᶠ j in atTop, ∫ x, ‖x‖^2 ∂(P j : Measure E) ≤ B)
    {f : E → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ ‖x‖) :
    Tendsto (fun j => ∫ x, f x ∂(P j : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(Q : Measure E))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := ∫ x, ‖x‖^2 ∂(Q : Measure E)
  obtain ⟨M,hM⟩ := exists_gt (max 0 (2*(B+D)/ε))
  obtain ⟨hp,hm⟩ := max_lt_iff.mp hM
  rw [div_lt_iff₀ hε] at hm
  have he : B/M + D/M < ε/2 := by
    rw [← add_div,div_lt_iff₀ hp]
    linarith
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (clipped hf hf₀ hp)
  filter_upwards [hb,Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with j hj htj
  have h1 := clip_error (hP j) hj hf hf₀ hf₁ hp
  have h2 := clip_error hQ (le_refl D) hf hf₀ hf₁ hp
  rw [Real.dist_eq,abs_lt] at htj ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith

run_cmd do
  for result in #[``clip_error, ``first_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
