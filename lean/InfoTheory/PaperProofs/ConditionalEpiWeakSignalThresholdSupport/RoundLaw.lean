import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianSmooth
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyPower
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

def roundOp (m : ℝ) : E →L[ℝ] E := m • ContinuousLinearMap.id ℝ E

theorem round_form (m : ℝ) (x y : E) : form (roundOp m) x y = m * ⟪x,y⟫ := by
  change ⟪m • x,y⟫ = _
  rw [real_inner_smul_left]

theorem round_symm (m : ℝ) (x y : E) : form (roundOp m) x y = form (roundOp m) y x := by
  rw [round_form,round_form,real_inner_comm x y]

theorem round_quad (m : ℝ) (x : E) : quad (roundOp m) x = m * ‖x‖^2 := by
  change form (roundOp m) x x = _
  rw [round_form,real_inner_self_eq_norm_sq]

theorem round_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (hm : 0 < m) :
    ∃ (G : Measure E) (c : ℝ), IsProbabilityMeasure G ∧ Law (gaussV (roundOp m) c) G := by
  let f := fun x : E => exp (-(m/2) * ‖x‖^2)
  let Z := ∫ x, f x
  have hz : 0 < Z := by
    unfold Z f
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hm)]
    positivity
  have hi : Integrable f := .of_integral_ne_zero hz.ne'
  let G := volume.withDensity fun x => ENNReal.ofReal (f x / Z)
  refine ⟨G,log Z,⟨?_⟩,?_,?_⟩
  · unfold G
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
        (ae_of_all _ fun x => (div_pos (exp_pos _) hz).le),integral_div,div_self hz.ne',
      ENNReal.ofReal_one]
  · exact contDiff_const.add (contDiff_const.mul
      ((form (roundOp m)).contDiff.clm_apply contDiff_id))
  unfold G
  congr 1
  ext x
  rw [dens,gaussV,round_form,real_inner_self_eq_norm_sq,neg_add,exp_add,exp_neg,exp_log hz]
  unfold f
  ring_nf

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.round_form, ``Reverse.round_symm, ``Reverse.round_quad, ``Reverse.round_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
