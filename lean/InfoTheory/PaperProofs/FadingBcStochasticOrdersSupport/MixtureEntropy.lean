import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixturePolynomial
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureEnvelope

/-! Uniform full-plane entropy error of the finite polynomial evaluator. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

noncomputable def finitePlaneEntropy (p : I → ℝ) (b : I → Fin 2 → ℝ) (s : ℝ) :=
  (∫ y, -(finitePlaneMixture p b s y * Real.log (finitePlaneMixture p b s y)))/Real.pi

theorem finitePlaneEntropy_bound {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (b : I → Fin 2 → ℝ) {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 0 < N) :
    Integrable (fun y => -(finitePlaneMixture p b s y * Real.log (finitePlaneMixture p b s y))) ∧
    |finitePlaneEntropy p b s - finitePlanePolynomial p b (fun c => Real.exp (-s*c)) N| ≤
      4*Fintype.card I/Real.sqrt N := by
  let F := finitePlaneMixture p b s
  let P := fun y => entropyPoly N (F y)
  let H := fun y => -(F y * Real.log (F y))
  let D := fun y => (2/Real.sqrt N) * finitePlaneEnvelope b s y
  have h₀ (y) : P y ≤ H y ∧ H y ≤ P y + D y := by
    obtain ⟨ha,hb⟩ := finitePlaneMixture_range hp hp' b s y
    obtain ⟨hl,hu⟩ := entropyPoly_bounds hN ha hb
    exact ⟨hl,hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (finitePlaneEnvelope_bound hp hp' b s y) (by positivity)) _)⟩
  have hm : Measurable F := by unfold F finitePlaneMixture fadingPlaneBump;fun_prop
  have hh : Measurable H := (hm.mul (Real.measurable_log.comp hm)).neg
  obtain ⟨hP,he⟩ := finitePlanePolynomial_integral p b hs N
  obtain ⟨hd,hv⟩ := finitePlaneEnvelope_integral b s
  have hD : Integrable D := hd.const_mul _
  have hH : Integrable H := (hP.add hD).mono' hh.aestronglyMeasurable (ae_of_all _ fun y => by
    obtain ⟨ha,hb⟩ := finitePlaneMixture_range hp hp' b s y
    rw [Real.norm_of_nonneg (show 0 ≤ H y from neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha hb)))]
    exact (h₀ y).2)
  have hl := integral_mono hP hH (fun y => (h₀ y).1)
  have hu := integral_mono hH (hP.add hD) (fun y => (h₀ y).2)
  rw [he] at hl
  simp only [Pi.add_apply] at hu
  rw [integral_add hP hD,he] at hu
  have hval : (∫ y, D y) = Real.pi * (4*Fintype.card I /Real.sqrt N) := by
    unfold D
    rw [integral_const_mul,hv]
    ring
  rw [hval] at hu
  refine ⟨hH,?_⟩
  change |(∫ y, H y)/Real.pi - _| ≤ _
  rw [abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [le_div_iff₀ Real.pi_pos]
    linarith [show 0 ≤ Real.pi * (4*Fintype.card I /Real.sqrt N) by positivity]
  · apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ Real.pi_pos]
    linarith

open Lean in
run_cmd do
  for decl in [``finitePlaneEntropy,``finitePlaneEntropy_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
