import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LocalGaussian
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Residual
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_integrable {g : Ω → ℝ} (hg : Measurable g)
    (h : ∀ a, g a ∈ Set.Icc (0:ℝ) 1) : Integrable g μ := by
  apply (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs,abs_of_nonneg (h a).1]
  exact (h a).2

theorem indep_weight {X : Ω → A} {Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) {v : ℝ≥0} (hl : μ.map Y = gaussianReal 0 v)
    {g d : A → ℝ} (hg : Measurable g) (hd : Measurable d)
    (hg' : ∀ p, g p ∈ Set.Icc (0:ℝ) 1)
    {c r : ℝ} (hc : 0 ≤ c) (hr : ∀ a, (∫ t, decay c (a-t) ∂gaussianReal 0 v) ≤ r) :
    (∫ p, g (X p)*decay c (d (X p)-Y p) ∂μ) ≤ (∫ p, g (X p) ∂μ)*r := by
  let f := fun p : A × ℝ => g p.1 * decay c (d p.1-p.2)
  have hm : Measurable f := by unfold f decay; fun_prop

  haveI : IsProbabilityMeasure (μ.map X) := inferInstance
  have hf : Integrable f ((μ.map X).prod (gaussianReal 0 v)) := by
    apply bounded_integrable hm
    intro p
    have hh := decay_range hc (d p.1-p.2)
    exact ⟨mul_nonneg (hg' p.1).1 hh.1.le,
      (mul_le_of_le_one_right (hg' p.1).1 hh.2).trans (hg' p.1).2⟩
  have he := integral_map (μ := μ) (hx.prodMk hy).aemeasurable hm.aestronglyMeasurable
  rw [hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,hl,integral_prod _ hf] at he
  change (∫ p, f (X p,Y p) ∂μ) ≤ _
  rw [← he,← integral_map hx.aemeasurable hg.aestronglyMeasurable,← integral_mul_const]
  apply integral_mono hf.integral_prod_left ((bounded_integrable hg hg').mul_const _)
  intro a
  simp only [f,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hr _) (hg' _).1

theorem residual_decay {m : ℕ} {s x : ℝ} (P : Cell m) (hs : 0 < s)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T)
    {k i : Fin b} (hk : u k < T) (hi : u k ≤ u i)
    (hv : 2*(7/5)*x*(1-x) ≤ 2*(u i-u k)*((T-u i)/(T-u k)))
    {g : (Fin b → ℝ) → ℝ} (hg : Measurable g) (hg' : ∀ p, g p ∈ Set.Icc (0:ℝ) 1) :
    (∫ p, g (history u k p) * decay (7/5 * intensity s P / 2) (delta i p) ∂twins T u)
      ≤ (∫ p, g (history u k p) ∂twins T u) * (1-clip s P * ScalarIntegral.psi x) := by
  have hl := (gaussian_linear_map (T := T) (u := u) (residual T u k i)).map_eq_gaussianReal
  rw [residual_mean,residual_var hT hu hk hi] at hl
  have hv' := hv.trans (Real.le_coe_toNNReal _)
  let d := fun p : Fin b → ℝ => (T-u i)/(T-u k)*p k
  have hn := (intensity_range hs P).1
  have he := indep_weight (history u k).measurable (residual T u k i).measurable
    (residual_indep hT hu hk hi).symm hl hg (show Measurable d by unfold d; fun_prop)
    hg' (show 0 ≤ 7/5*intensity s P/2 by positivity) (local_gaussian P hs hx hv')
  have h (p : Twins b) : d (history u k p) - residual T u k i p = delta i p := by
    unfold d
    rw [history_eval le_rfl]
    change _ - ((T-u i)/(T-u k) * delta k p - delta i p) = _
    ring
  simp_rw [h] at he
  exact he

run_cmd do
  for result in #[``bounded_integrable, ``indep_weight, ``residual_decay] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
