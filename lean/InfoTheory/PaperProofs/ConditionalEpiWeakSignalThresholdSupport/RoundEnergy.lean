import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

open Potential
variable {m c : ℝ}

theorem gradient_energy {V : E → ℝ} {A : E →L[ℝ] E} (h : Law V Q)
    (ha : Upper V A) (hh : ∀ v, quad A v = m * ‖v‖^2) :
    (∫ x, ‖gradV V x‖^2 ∂Q) ≤ finrank ℝ E * m := by
  let b := stdOrthonormalBasis ℝ E
  have hv (i) := h.directional (ha (b i)).1 (ha (b i)).2
  simp_rw [← b.sum_sq_norm_inner_right,project,Real.norm_eq_abs,sq_abs]
  rw [integral_finsetSum _ (fun i _ => (hv i).2.1)]
  refine (Finset.sum_le_sum (fun i _ => (hv i).2.2.2.2.2)).trans ?_
  change (∑ i, quad A (b i)) ≤ _
  simp [hh,b]

theorem round_energy (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    Integrable (fun x => ‖x‖^2) Q ∧ (∫ x, ‖x‖^2 ∂Q) ≤ finrank ℝ E / m := by
  have ha := gauss_upper c (round_symm (E := E) m) (fun x => by rw [round_quad]; positivity)
  have he (x : E) : gradV (gaussV (roundOp m) c) x = m • x := by
    apply ext_inner_left ℝ
    intro v
    rw [project,Potential.slope,(gauss_deriv c (round_symm m) x).fderiv,round_form,
      real_inner_smul_right,real_inner_comm v x]
  have hv : (fun x : E => ‖gradV (gaussV (roundOp m) c) x‖^2) =
      fun x => m^2 * ‖x‖^2 := by
    ext x
    rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hi := (h.score ha).finite
  have hu := gradient_energy h ha (round_quad m)
  rw [hv] at hi hu
  rw [integral_const_mul] at hu
  constructor
  · refine (hi.const_mul (m^2)⁻¹).congr (Eventually.of_forall fun x => ?_)
    change (m^2)⁻¹ * (m^2 * ‖x‖^2) = ‖x‖^2
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 hm.ne') _
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [hu]

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.gradient_energy, ``Reverse.round_energy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
