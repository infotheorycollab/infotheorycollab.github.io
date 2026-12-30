import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeakSupport.GaussianFourier
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Real wrapped densities in unit-circle coordinates. The input to the
periodization is G/L, where G has real standard Gaussian law. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
open scoped Real NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def wrapDensity (L : ℝ) (x : UnitAddCircle) : ℝ :=
  (wrappedGaussian L 0 x).re

theorem wrapDensity_continuous (L : ℝ) : Continuous (wrapDensity L) :=
  Complex.continuous_re.comp (wrappedGaussian L 0).continuous

theorem wrapDensity_hasSum {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasSum (fun n : ℤ => L * gaussianPDFReal 0 1 (L*(x+n)))
      (wrapDensity L (x : UnitAddCircle)) := by
  have h := (scaledGaussian_lattice_summable hL 0 x).hasSum
  rw [← wrappedGaussian_eq_tsum hL] at h
  refine (Complex.hasSum_re h).congr_fun ?_
  intro n
  simp only [scaledGaussian, ContinuousMap.coe_mk, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, gaussianPDFReal_def, NNReal.coe_one,
    mul_one,div_eq_mul_inv,mul_assoc]

theorem wrapDensity_pos {L : ℝ} (hL : 0 < L) (x : UnitAddCircle) :
    0 < wrapDensity L x := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    have h := wrapDensity_hasSum hL x
    rw [← h.tsum_eq]
    have hp (n : ℤ) : 0 < L * gaussianPDFReal 0 1 (L*(x+n)) :=
      mul_pos hL (gaussianPDFReal_pos _ _ _ one_ne_zero)
    exact (hp 0).trans_le (h.summable.le_tsum 0 (fun n _ => (hp n).le))

/-- The lattice sum at variance α=L⁻², with the manuscript's minus sign. -/
theorem wrapDensity_lattice {α L : ℝ} (hL : 0 < L) (hα : α = L⁻¹^2) (x : ℝ) :
    wrapDensity L (x : UnitAddCircle) =
      ∑' n : ℤ, 1/Real.sqrt (2*π*α) * Real.exp (-((x-n)^2)/(2*α)) := by
  subst α
  rw [← (wrapDensity_hasSum hL x).tsum_eq]
  refine Eq.trans ((Equiv.neg ℤ).tsum_eq _).symm ?_
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply,Int.cast_neg,gaussianPDFReal_def,NNReal.coe_one,mul_one,
    sub_zero,← sub_eq_add_neg]
  rw [Real.sqrt_mul (show 0 ≤ 2*π by positivity),Real.sqrt_sq (by positivity)]
  have hc : 1 / (Real.sqrt (2*π) * L⁻¹) = L * (Real.sqrt (2*π))⁻¹ := by
    field_simp
  have he : -((x-n)^2)/(2*L⁻¹^2) = -((L*(x-n))^2)/2 := by field_simp <;> ring
  rw [hc,mul_assoc,he]

open Lean in
run_cmd do
  for decl in [``wrapDensity, ``wrapDensity_continuous, ``wrapDensity_hasSum,
      ``wrapDensity_pos, ``wrapDensity_lattice] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
