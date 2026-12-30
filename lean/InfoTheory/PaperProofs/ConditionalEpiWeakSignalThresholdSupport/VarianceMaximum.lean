import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundNormalizer
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyCost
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

open InformationTheory

theorem standard_entropy_max (h : finiteLaw Q)
    (h₂ : (∫ x, ‖x‖^2 ∂Q) = (finrank ℝ E : ℝ)) :
    power Q ≤ 1 ∧ (power Q = 1 → ∃ c : ℝ, Law (gaussV (roundOp 1) c) Q) := by
  obtain ⟨G,c,hG,hc⟩ := round_exists E (show 0 < (1:ℝ) by norm_num)
  obtain ⟨_,ha,hr⟩ := hc.reference
  have hcost : klDiv Q G ≠ ∞ ∧ (klDiv Q G).toReal =
      -diffEntropy volume Q + (finrank ℝ E : ℝ)/2*(log (2*π)+1) := by
    have hi : Integrable (gaussV (roundOp 1) c) Q := by
      refine ((integrable_const c).add (h.2.const_mul (1/2:ℝ))).congr (Eventually.of_forall fun x => ?_)
      simp [gaussV,round_form,real_inner_self_eq_norm_sq,add_comm]
    have he := transfer h.1.1 ha hr hi h.1.2
    have hf : (∫ x, gaussV (roundOp 1) c x ∂Q) =
        (finrank ℝ E : ℝ)/2*(log (2*π)+1) := by
      have hz : (gaussV (roundOp 1) c : E → ℝ) = fun x => c + 1/2 * ‖x‖^2 := by
        funext x
        simp [gaussV,round_form,real_inner_self_eq_norm_sq]
      rw [hz,integral_add (integrable_const _) (h.2.const_mul (1/2:ℝ)),
        integral_const,integral_const_mul,h₂,round_normalizer (by norm_num) hc]
      simp
      rw [mul_comm π 2]
      ring
    rw [hf] at he
    simpa only [diffEntropy,neg_neg] using he
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hh : diffEntropy volume Q ≤ d/2*(log (2*π)+1) := by
    linarith [(show 0 ≤ (klDiv Q G).toReal from ENNReal.toReal_nonneg),hcost.2]
  have hbound : (1/(2*π*exp 1)) * exp (2/d*(d/2*(log (2*π)+1))) = 1 := by
    rw [show 2/d*(d/2*(log (2*π)+1)) = log (2*π)+1 by field_simp,
      exp_add,exp_log (by positivity)]
    field_simp
  refine ⟨(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh
    (by positivity))) (by positivity)).trans_eq hbound,fun he => ?_⟩
  have he' : diffEntropy volume Q = d/2*(log (2*π)+1) := by
    by_contra hh'
    have hlt := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (hh.lt_of_ne hh')
      (by positivity : 0 < 2/d))) (by positivity : 0 < 1/(2*π*exp 1))
    exact (hlt.trans_eq hbound).ne he
  have hs : (klDiv Q G).toReal = 0 := by linarith [hcost.2]
  have hz : klDiv Q G = 0 := by
    rw [← ENNReal.ofReal_toReal hcost.1,hs,ENNReal.ofReal_zero]
  have hg := klDiv_eq_zero_iff.mp hz
  exact ⟨c,by simpa [hg] using hc⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.standard_entropy_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
