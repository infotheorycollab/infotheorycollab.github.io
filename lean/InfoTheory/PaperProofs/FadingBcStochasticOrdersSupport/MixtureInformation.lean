import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureCanonical
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureEntropy

/-! A polynomial evaluator of the physical channel information at each
nonnegative gain with a uniform error bound. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

theorem finitePlaneMixture_integral (p : I → ℝ) (hp' : ∑ i, p i = 1)
    (b : I → Fin 2 → ℝ) (s : ℝ) :
    Integrable (finitePlaneMixture p b s) ∧
      (∫ y, finitePlaneMixture p b s y) = Real.pi := by
  have h (i) := fadingPlaneBump_integral zero_lt_one (Real.sqrt s • b i)
  have hi (i) := (h i).1.const_mul (p i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold finitePlaneMixture
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul, fun i => (h i).2,div_one]
  rw [← Finset.sum_mul,hp',one_mul]

private theorem plane_canonical {F : (Fin 2 → ℝ) → ℝ}
    (hm : Measurable F) (hn : ∀ y, 0 ≤ F y)
    (hi : Integrable F) (hv : (∫ y, F y) = Real.pi)
    (hh : Integrable (fun y => -(F y * Real.log (F y)))) :
    canonicalDensityEntropy volume
      (volume.withDensity (fun y => ENNReal.ofReal (Real.pi⁻¹ * F y))) =
      (∫ y, -(F y * Real.log (F y)))/Real.pi + Real.log Real.pi := by
  let H := fun y => -(F y * Real.log (F y))
  have he : canonicalDensityEntropy volume
      (volume.withDensity (fun y => ENNReal.ofReal (Real.pi⁻¹ * F y))) =
      ∫ y, Real.pi⁻¹*H y + (Real.pi⁻¹*Real.log Real.pi)*F y := by
    rw [canonicalDensityEntropy,← integral_neg]
    apply integral_congr_ae
    have hd : Measurable (fun y => ENNReal.ofReal (Real.pi⁻¹ * F y)) := by fun_prop
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (Fin 2 → ℝ)) hd] with y hy
    rw [hy,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hn y))]
    unfold H
    by_cases hz : F y = 0
    · simp [hz]
    rw [Real.log_mul (by positivity) hz,Real.log_inv]
    ring
  rw [he,integral_add (hh.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,hv]
  field_simp

theorem finiteTable_gain_information {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp' : ∑ i, p i = 1) (x : I → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    complexGainInformationReal (fadingTableLaw p x) s =
      finitePlaneEntropy p (planeParts ∘ x) s - 1 := by
  have hi := finitePlaneMixture_integral p hp' (planeParts ∘ x) s
  have hh := (finitePlaneEntropy_bound hp hp' (planeParts ∘ x) hs (N := 1) zero_lt_one).1
  have hm : Measurable (finitePlaneMixture p (planeParts ∘ x) s) := by
    unfold finitePlaneMixture fadingPlaneBump
    fun_prop
  rw [finiteTable_gain_canonical hp hp',tablePlaneJoint_density hp,
    plane_canonical hm (fun y => (finitePlaneMixture_range hp hp' _ s y).1) hi.1 hi.2 hh,
    finitePlaneEntropy]
  ring

theorem finiteTable_gain_error {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp' : ∑ i, p i = 1) (x : I → ℂ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 0 < N) :
    |complexGainInformationReal (fadingTableLaw p x) s -
      (finitePlanePolynomial p (planeParts ∘ x) (fun c => Real.exp (-s*c)) N - 1)| ≤
        4*Fintype.card I/Real.sqrt N := by
  rw [finiteTable_gain_information hp hp' x hs,sub_sub_sub_cancel_right]
  exact (finitePlaneEntropy_bound hp hp' _ hs hN).2

open Lean in
run_cmd do
  for decl in [``finitePlaneMixture_integral,``finiteTable_gain_information,``finiteTable_gain_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
