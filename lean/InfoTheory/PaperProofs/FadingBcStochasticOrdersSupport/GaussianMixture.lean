import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianUniform

open MeasureTheory Set
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Finite time-sharing with only an average power constraint. -/
def gaussianMixtures (μ₁ μ₂ : Measure ℝ) (P : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ (n : ℕ) (w p : Fin n → ℝ) (q : Fin n → ℝ × ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∑ i, w i * p i) ≤ P ∧
    (∀ i, gaussianPolygon μ₁ μ₂ (p i) (q i)) ∧
    r.1 = ∑ i, w i * (q i).1 ∧ r.2 = ∑ i, w i * (q i).2}

/-- Every uniform supporting-line inequality passes to the closed region. -/
theorem gaussian_mixture_closed_bound (μ₁ μ₂ : Measure ℝ) (P C k ε A : ℝ)
    (hk : 0 ≤ k) (hA : 0 ≤ A)
    (hb : ∀ p q, gaussianPolygon μ₁ μ₂ p q → q.2 ≤ ε + A * (C+k*(p-P)-(q.1+q.2))) :
    closure (gaussianMixtures μ₁ μ₂ P) ⊆
      {r : ℝ × ℝ | 0 ≤ r.2 ∧ r.2 ≤ ε + A * (C-(r.1+r.2))} := by
  apply closure_minimal
  · rintro r ⟨n,w,p,q,hw,hs,hp,hq,h₁,h₂⟩
    let D := fun i => C+k*(p i-P)-((q i).1+(q i).2)
    have h := finite_timeSharing_deficit Finset.univ w (fun i => (q i).2) D ε A
      (fun i _ => hw i) hs (fun i _ => hb _ _ (hq i))
    have he : (∑ i, w i * D i) = C+k*((∑ i, w i*p i)-P)-(r.1+r.2) := by
      calc
        _ = ∑ i, (w i*(C-k*P) + k*(w i*p i) - (w i*(q i).1 + w i*(q i).2)) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold D
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, hs, ← Finset.mul_sum, h₁, h₂]
          ring
    have hd : (∑ i, w i * D i) ≤ C-(r.1+r.2) := by
      rw [he]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hp)]
    constructor
    · rw [h₂]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hq i).2.1
    · exact le_trans (h₂.le.trans h) (add_le_add_right (mul_le_mul_of_nonneg_left hd hA) _)
  · change IsClosed ({r : ℝ × ℝ | 0 ≤ r.2} ∩ {r | r.2 ≤ ε + A * (C-(r.1+r.2))})
    apply IsClosed.inter
    · exact isClosed_le continuous_const continuous_snd
    · exact isClosed_le continuous_snd (by fun_prop)

/-- The endpoint uses a constant cloud and equal unconditional and conditional
eigenvalues P. This is attainment within the log-ratio model. -/
theorem gaussian_mixture_endpoint (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁) (hm₂ : Integrable id μ₂)
    {P : ℝ} (hP : 0 ≤ P) :
    (gainLogCapacity μ₁ P, 0) ∈ gaussianMixtures μ₁ μ₂ P := by
  have hc : 0 ≤ gainLogCapacity μ₁ P :=
    integral_nonneg_of_ae (hs₁.mono fun s h =>
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h hP)))
  have he : gaussianCloudInfo μ₁ P P 0 0 = gainLogCapacity μ₁ P := by
    rw [gaussianCloudInfo_eq μ₁ hm₁ hs₁ hP hP le_rfl le_rfl]
    simp only [mul_zero, add_zero, Real.log_one, integral_zero, gainLogCapacity]
    ring
  have hzero₁ : gaussianCloudInfo μ₁ P P P P = 0 := by
    rw [gaussianCloudInfo_eq μ₁ hm₁ hs₁ hP hP hP hP]
    ring
  have hzero₂ : gaussianCloudInfo μ₂ P P P P = 0 := by
    rw [gaussianCloudInfo_eq μ₂ hm₂ hs₂ hP hP hP hP]
    ring
  refine ⟨1, fun _ => 1, fun _ => P, fun _ => (gainLogCapacity μ₁ P, 0),
    fun _ => zero_le_one, by simp, by simp, fun _ => ?_, by simp, by simp⟩
  exact ⟨hc,le_rfl,P,P,P,P,hP,hP,le_rfl,le_rfl,le_rfl,le_rfl,by linarith,
    hzero₂.ge, by simp [he], by simp [he,hzero₁,hzero₂]⟩

/-- Theorem 5(i) for the covariance eigenvalue log-ratio model. Identification
of arbitrary jointly Gaussian mutual information with these polygons is separate. -/
theorem gaussian_mixture_face (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁) (hmean : 0 < ∫ s, s ∂μ₁)
    (ho : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂) {P : ℝ} (hP : 0 < P) :
    closure (gaussianMixtures μ₁ μ₂ P) ∩
      {r : ℝ × ℝ | r.1+r.2 = gainLogCapacity μ₁ P} = {(gainLogCapacity μ₁ P,0)} := by
  have hm₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hs₁ hs₂ hm₁ ho).1
  have hk := gaussian_gain_slope_pos μ₁ hm₁ hs₁ hmean hP.le
  apply Set.ext
  intro r
  constructor
  · rintro ⟨hr,he⟩
    change r.1+r.2 = gainLogCapacity μ₁ P at he
    have small (ε : ℝ) (hε : 0 < ε) : 0 ≤ r.2 ∧ r.2 ≤ ε := by
      obtain ⟨A,hA,hb⟩ := gaussian_polygon_uniform μ₁ μ₂ hs₁ hs₂ hm₁ hmean ho hne hP.le hε
      obtain ⟨hn,h⟩ := gaussian_mixture_closed_bound μ₁ μ₂ P (gainLogCapacity μ₁ P) _ ε A hk.le hA hb hr
      exact ⟨hn, by simpa only [he, sub_self, mul_zero, add_zero] using h⟩
    have hz : r.2 = 0 := by
      refine le_antisymm ?_ (small 1 zero_lt_one).1
      by_contra! hp
      linarith only [(small (r.2/2) (by linarith)).2, hp]
    exact mem_singleton_iff.mpr (Prod.ext (by simpa [hz] using he) hz)
  · rw [mem_singleton_iff]
    rintro rfl
    exact ⟨subset_closure (gaussian_mixture_endpoint μ₁ μ₂ hs₁ hs₂ hm₁ hm₂ hP.le), add_zero _⟩

open Lean in
run_cmd do
  for decl in [``gaussianMixtures, ``gaussian_mixture_closed_bound, ``gaussian_mixture_endpoint,
      ``gaussian_mixture_face] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
