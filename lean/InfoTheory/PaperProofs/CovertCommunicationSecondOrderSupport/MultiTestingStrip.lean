import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceTesting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Theorem 1, testing converse. The mass of a unit strip is strictly
decreasing in the size of a transverse Gaussian displacement. -/

open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

theorem multiTesting_cdf_deriv (x : ℝ) :
    HasDerivAt stdNormalCDF (gaussianPdf1D 1 x) x := by
  have hi : Integrable (gaussianPdf1D 1) volume := by
    rw [show gaussianPdf1D 1 = ProbabilityTheory.gaussianPDFReal 0 1 from
      funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))]
    exact ProbabilityTheory.integrable_gaussianPDFReal _ _
  have hc : Continuous (gaussianPdf1D 1) := by
    unfold gaussianPdf1D
    fun_prop
  have he : stdNormalCDF = fun b => (∫ y in x..b, gaussianPdf1D 1 y) + stdNormalCDF x := by
    funext b
    apply sub_eq_iff_eq_add.mp
    have h (a) : stdNormalCDF a = ∫ y in Set.Iic a, gaussianPdf1D 1 y := by
      rw [← integral_indicator measurableSet_Iic]
      rfl
    rw [h,h]
    exact intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem multiTesting_cdf_strict : StrictMono stdNormalCDF := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(multiTesting_cdf_deriv x).deriv]
  exact gaussianPdf1D_pos (by norm_num) _

def multiStrip (b : ℝ) := stdNormalCDF (1-b) - stdNormalCDF (-1-b)

theorem multiStrip_anti : StrictAntiOn multiStrip (Set.Ici 0) := by
  have hd (b : ℝ) : HasDerivAt multiStrip
      (gaussianPdf1D 1 (-1-b) - gaussianPdf1D 1 (1-b)) b := by
    have h (a : ℝ) : HasDerivAt (fun x => stdNormalCDF (a-x))
        (gaussianPdf1D 1 (a-b) * (-1)) b :=
      (multiTesting_cdf_deriv (a-b)).comp b ((hasDerivAt_id' b).const_sub a)
    convert (h 1).sub (h (-1)) using 1
    · rfl
    · ring
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun b _ => (hd b).continuousAt.continuousWithinAt
  intro b hb
  rw [interior_Ici, Set.mem_Ioi] at hb
  rw [(hd b).deriv]
  apply sub_neg.mpr
  have he (x : ℝ) : gaussianPdf1D 1 x = (√(2*π))⁻¹ * exp (-x^2/2) := by
    unfold gaussianPdf1D
    simp [one_div]
  rw [he,he]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) (by positivity)

theorem multiStrip_abs (b : ℝ) : multiStrip |b| = multiStrip b := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have he (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := normalCDF_neg x
  unfold multiStrip
  rw [show 1 - -b = -(-1-b) by ring, show -1 - -b = -(1-b) by ring,
    he, he]
  ring

theorem multiStrip_gap {δ : ℝ} (hδ : 0 < δ) :
    0 < multiStrip 0 - multiStrip δ ∧ ∀ b : ℝ,
      multiStrip b ≤ multiStrip 0 ∧ (δ ≤ |b| → multiStrip b ≤ multiStrip δ) := by
  refine ⟨sub_pos.mpr (multiStrip_anti (Set.mem_Ici.mpr (le_refl (0:ℝ))) hδ.le hδ),?_⟩
  intro b
  rw [← multiStrip_abs b]
  exact ⟨multiStrip_anti.antitoneOn (Set.mem_Ici.mpr (le_refl (0:ℝ))) (abs_nonneg b) (abs_nonneg b),
    fun h => multiStrip_anti.antitoneOn hδ.le (abs_nonneg b) h⟩

end
open Lean in
run_cmd do
  for decl in [``multiTesting_cdf_deriv,
      ``multiTesting_cdf_strict,
      ``multiStrip_anti,
      ``multiStrip_abs,
      ``multiStrip_gap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

