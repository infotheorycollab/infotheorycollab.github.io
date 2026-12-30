import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Coupling
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coupling_cost (P Q : Measure E) [IsProbabilityMeasure P]
    (C : Measure (E × E)) (hP : C.fst = P) (hQ : C.snd = Q)
    (hi : Integrable (fun x : E => ‖x‖^2) P)
    (hj : Integrable (fun x : E => ‖x‖^2) Q)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    Integrable (fun z => dist z.1 z.2) C ∧
    ∫ z, dist z.1 z.2 ∂C ≤ δ + C.real {z | δ < dist z.1 z.2} * R +
      ((∫ x, ‖x‖^2 ∂P) + ∫ x, ‖x‖^2 ∂Q)/R := by
  haveI : IsProbabilityMeasure C := ⟨by rw [← Measure.fst_univ,hP,measure_univ]⟩
  let A := {z : E × E | δ < dist z.1 z.2}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  have hm : MeasurePreserving Prod.fst C P := ⟨measurable_fst, hP⟩
  have hn : MeasurePreserving Prod.snd C Q := ⟨measurable_snd, hQ⟩
  have hx : Integrable (fun z => ‖z.1‖^2) C := hm.integrable_comp_of_integrable hi
  have hy : Integrable (fun z => ‖z.2‖^2) C := hn.integrable_comp_of_integrable hj
  have hc : Integrable (fun z => δ + A.indicator (fun _ => R) z) C := (integrable_const (μ := C) δ).add ((integrable_const R).indicator ha)
  have ht : Integrable (fun z => (‖z.1‖^2 + ‖z.2‖^2)/R) C := (hx.add hy).div_const R
  have he (z : E × E) : dist z.1 z.2 ≤ δ + A.indicator (fun _ => R) z +
      (‖z.1‖^2 + ‖z.2‖^2)/R := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, ← sub_le_iff_le_add', le_div_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_right (dist_le_norm_add_norm z.1 z.2) hR.le,
        sq_nonneg (‖z.1‖-R/2),sq_nonneg (‖z.2‖-R/2)]
    · rw [indicator_of_notMem hz, add_zero]
      exact le_add_of_le_of_nonneg (le_of_not_gt hz) (by positivity)
  have hd : Integrable (fun z => dist z.1 z.2) C := by
    apply (hc.add ht).mono' (continuous_fst.dist continuous_snd).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact he z
  refine ⟨hd, (integral_mono hd (hc.add ht) he).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hc ht, integral_add (integrable_const _) ((integrable_const _).indicator ha),
    integral_indicator_const _ ha, integral_const, probReal_univ, one_smul, smul_eq_mul,
    integral_div, integral_add hx hy]
  have ex : ∫ z, ‖z.1‖^2 ∂C = ∫ x, ‖x‖^2 ∂P := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable (by fun_prop)]
  have ey : ∫ z, ‖z.2‖^2 ∂C = ∫ x, ‖x‖^2 ∂Q := by
    rw [← hn.map_eq, integral_map hn.measurable.aemeasurable (by fun_prop)]
  rw [ex,ey]

theorem couple_L1 {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q))
    (hP : ∀ j, Integrable (fun x : E => ‖x‖^2) (P j : Measure E))
    (hQ : Integrable (fun x : E => ‖x‖^2) (Q : Measure E))
    {B : ℝ} (hb : ∀ᶠ j in atTop, ∫ x, ‖x‖^2 ∂(P j : Measure E) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ C : Measure (E × E), C.fst = (P j : Measure E) ∧
      C.snd = (Q : Measure E) ∧ Integrable (fun z => dist z.1 z.2) C ∧
      ∫ z, dist z.1 z.2 ∂C < ε := by
  let D := ∫ x, ‖x‖^2 ∂(Q : Measure E)
  obtain ⟨R, hR⟩ := exists_gt (max 0 (2*(B+D)/ε))
  obtain ⟨hp,hm⟩ := max_lt_iff.mp hR
  rw [div_lt_iff₀ hε] at hm
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [hb, couple_weak h hδ (ENNReal.ofReal_pos.mpr (div_pos hδ hp))] with j hj hc
  obtain ⟨C,h1,h2,h3⟩ := hc
  obtain ⟨hi,hb'⟩ := coupling_cost _ _ C h1 h2 (hP j) hQ hδ hp
  refine ⟨C,h1,h2,hi,hb'.trans_lt ?_⟩
  have he : C.real {z | ε/4 < dist z.1 z.2} * R ≤ ε/4 := by
    rw [← le_div_iff₀ hp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans_eq
      (ENNReal.toReal_ofReal (div_pos hδ hp).le)
  have hu : ((∫ x, ‖x‖^2 ∂(P j : Measure E)) + D)/R < ε/2 := by
    rw [div_lt_iff₀ hp]
    linarith
  linarith


run_cmd do
  for result in #[``coupling_cost, ``couple_L1] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
