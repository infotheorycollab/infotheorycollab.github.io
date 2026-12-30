import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryNormalScale
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Probability laws of sums with the Irwin–Hall densities
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MeasureTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

/-- Measure with the indicated Irwin–Hall density. -/
noncomputable def irwinHallLaw (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (irwinHallPDF n x))

theorem irwinHallLaw_mass_one {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (irwinHallLaw n) := by
  constructor
  unfold irwinHallLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (irwinHallPDF_integrable n)
      (Eventually.of_forall (irwinHallPDF_nonneg n)), irwinHallPDF_integral_one n hn]
  simp

theorem irwinHallLaw_one :
    irwinHallLaw 1 = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hfun : (fun x : ℝ => ENNReal.ofReal (irwinHallPDF 1 x)) =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ => 1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      simp [irwinHallPDF, hx.1, hx.2]
    · rw [Set.indicator_of_notMem hx]
      simp [irwinHallPDF, show ¬ (0 ≤ x ∧ x < 1) from hx]
  rw [irwinHallLaw, hfun, withDensity_indicator measurableSet_Ico]
  exact withDensity_one

private theorem irwinHallPDF_succ_ennreal {n : ℕ} (hn : 1 ≤ n) :
    ((fun x : ℝ => ENNReal.ofReal (irwinHallPDF 1 x)) ⋆ₗ[volume]
      (fun x : ℝ => ENNReal.ofReal (irwinHallPDF n x))) =
      fun x : ℝ => ENNReal.ofReal (irwinHallPDF (n + 1) x) := by
  funext x
  rw [lconvolution_def]
  have hg : (fun y : ℝ => ENNReal.ofReal (irwinHallPDF 1 y) *
      ENNReal.ofReal (irwinHallPDF n (-y + x))) = (Set.Ico (0 : ℝ) 1).indicator
        (fun y => ENNReal.ofReal (irwinHallPDF n (x - y))) := by
    funext y
    rw [show -y + x = x - y by ring]
    by_cases hy : y ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      simp [irwinHallPDF, hy.1, hy.2]
    · rw [Set.indicator_of_notMem hy]
      simp [irwinHallPDF, show ¬ (0 ≤ y ∧ y < 1) from hy]
  rw [hg, lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal ((irwinHallPDF_integrable n).comp_sub_left x).integrableOn
      (Eventually.of_forall fun _ => irwinHallPDF_nonneg n _), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem irwinHallLaw_conv_uniform {n : ℕ} (hn : 1 ≤ n) :
    irwinHallLaw 1 ∗ irwinHallLaw n = irwinHallLaw (n + 1) := by
  unfold irwinHallLaw
  rw [conv_withDensity_eq_lconvolution
    ((irwinHallPDF_measurable 1).ennreal_ofReal)
    ((irwinHallPDF_measurable n).ennreal_ofReal), irwinHallPDF_succ_ennreal hn]

/-- The CDF of the measure with Irwin–Hall density is the integral CDF used in
the carry-window formulas. -/
theorem irwinHallLaw_Iic {n : ℕ} (x : ℝ) :
    irwinHallLaw n (Set.Iic x) = ENNReal.ofReal (irwinHallCDF n x) := by
  rw [irwinHallLaw, withDensity_apply _ measurableSet_Iic, irwinHallCDF,
    ofReal_integral_eq_lintegral_ofReal (irwinHallPDF_integrable n).integrableOn
      (Eventually.of_forall (irwinHallPDF_nonneg n))]

/-- The finite sums of an independent family of uniform variables have the
Irwin–Hall laws, with no separate distributional assumption. -/
theorem hasLaw_sum_uniform_irwinHall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hXm : ∀ j, Measurable (X j))
    (hX : ∀ j, HasLaw (X j) (volume.restrict (Set.Ico (0 : ℝ) 1)) P)
    (hindep : iIndepFun X P) (n : ℕ) (hn : 1 ≤ n) :
    HasLaw (fun ω => ∑ j ∈ Finset.range n, X j ω) (irwinHallLaw n) P := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn₀ : n = 0
    · subst n
      simpa [irwinHallLaw_one] using hX 0
    · have hn₁ : 1 ≤ n := by omega
      have : IsProbabilityMeasure (irwinHallLaw 1) := irwinHallLaw_mass_one (by norm_num)
      have : IsProbabilityMeasure (irwinHallLaw n) := irwinHallLaw_mass_one hn₁
      have hIndep := hindep.indepFun_finsetSum_of_notMem hXm
        (s := Finset.range n) (i := n) (by simp)
      have hfun : (∑ j ∈ Finset.range n, X j) = fun ω => ∑ j ∈ Finset.range n, X j ω := by
        funext ω
        simp only [Finset.sum_apply]
      rw [hfun] at hIndep
      have hu : HasLaw (X n) (irwinHallLaw 1) P := by simpa only [irwinHallLaw_one] using hX n
      have hsum := hIndep.symm.hasLaw_fun_add hu (ih hn₁)
      have heq : (fun ω => ∑ j ∈ Finset.range (n + 1), X j ω) =
          fun ω => X n ω + (∑ j ∈ Finset.range n, X j ω) := by
        funext ω
        rw [Finset.sum_range_succ, add_comm]
      rw [heq, ← irwinHallLaw_conv_uniform hn₁]
      exact hsum

run_cmd do
  for result in #[``irwinHallLaw_mass_one, ``irwinHallLaw_one, ``irwinHallLaw_conv_uniform,
      ``irwinHallLaw_Iic, ``hasLaw_sum_uniform_irwinHall] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
