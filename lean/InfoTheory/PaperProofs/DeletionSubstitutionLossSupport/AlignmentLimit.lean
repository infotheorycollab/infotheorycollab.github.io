import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AlignmentChange
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Empirical
variable {b m : ℕ} {δ s : ℝ}

open scoped ENNReal
attribute [local instance] finiteTwo
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z V : Ω → EuclideanSpace ℝ (Fin b)}

theorem alignment_continuous (hδ : 0 ≤ δ) (hs : 0 < s)
    (hm : Measurable Z) (hz : ∀ i, Integrable (fun a => |Z a i|) μ) :
    Continuous (alignment (m := m) μ Z δ s) := by
  rw [continuous_iff_continuousAt]
  intro P
  let e := fun Q : Space b m =>
    ∑ i, 2*δ*|intensity s (P i)-intensity s (Q i)| * (∫ a, |Z a i| ∂μ)
  have hc : Continuous e := by
    apply continuous_finsetSum
    intro i _
    have hi := (intensity_continuous (m := m) s).comp (continuous_apply (A := fun _ : Fin b => Cell m) i)
    exact (continuous_const.mul ((continuous_const.sub hi).abs)).mul continuous_const
  have he : Tendsto e (𝓝 P) (𝓝 0) := by
    simpa [e] using hc.tendsto P
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ he
  intro Q
  rw [Real.dist_eq,abs_le]
  have hu := alignment_change hδ hs Q P hm hz
  simp_rw [abs_sub_comm (intensity s (Q _)) (intensity s (P _))] at hu
  unfold e
  constructor <;> linarith [alignment_change hδ hs P Q hm hz]

theorem alignment_rounding (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m)
    (hm : Measurable Z) (hz : ∀ i, Integrable (fun a => |Z a i|) μ)
    (hn : Measurable V) (hv : ∀ i, Integrable (fun a => |V a i|) μ) :
    alignment μ Z δ s P ≤ alignment μ V δ s P +
      ∑ i, 2*δ*intensity s (P i) * (∫ a, |Z a i-V a i| ∂μ) := by
  haveI : Countable (axes b) := countable_basis (basis b)
  let r := fun i => 4*δ*intensity s (P i)
  let e := fun a => ∑ i, r i * |Z a i-V a i|
  have hi (i) : Integrable (fun a => r i * |Z a i-V a i|) μ := by
    have h : Integrable (fun a => Z a i-V a i) μ := by
      apply ((hz i).add (hv i)).mono' (by fun_prop)
      filter_upwards with a
      rw [Real.norm_eq_abs]
      exact abs_sub _ _
    exact h.abs.const_mul _
  have hu := hilbert_compare (basis b) (basis b)
    ((shifts_continuous δ s P).measurable.comp hm)
    ((shifts_continuous δ s P).measurable.comp hn)
    (shifts_integrable hδ hs P hz) (shifts_integrable hδ hs P hv)
    (u := 0) (e := e) (integrable_finsetSum _ (fun i _ => hi i)) (fun a d => by
      simp only [Function.comp_apply,shifts_metric hδ hs,add_zero,e,r,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (intensity_range hs _).1)
      linarith [abs_sub_le (Z a i) (V a i) (Z d i),abs_sub_le (V a i) (V d i) (Z d i),
        abs_sub_comm (V d i) (Z d i)])
  rw [zero_div,add_zero] at hu
  refine hu.trans_eq ?_
  congr 1
  unfold e
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  unfold r
  ring

run_cmd do
  for result in #[``alignment_continuous, ``alignment_rounding] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
