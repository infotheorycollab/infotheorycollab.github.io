import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ProductCost
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TaylorField
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Moments
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}

variable {φ : E → E} {B D ε : ℝ}

theorem quadratic_change (C : E →L[ℝ] E) {a b : E} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ⟪a,C a⟫ - ⟪b,C b⟫ ≤ 2 * B * ‖C‖ * ‖a-b‖ := by
  have hp := (norm_nonneg _).trans ha
  have h1 := (norm_inner_le_norm (𝕜 := ℝ) (a-b) (C a)).trans
    (mul_le_mul_of_nonneg_left ((C.le_opNorm a).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (norm_nonneg _))
  have h2 := (norm_inner_le_norm (𝕜 := ℝ) b (C (a-b))).trans
    (mul_le_mul hb (C.le_opNorm _) (norm_nonneg _) hp)
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := (le_abs_self _).trans h1
  have h4 := (le_abs_self _).trans h2
  rw [inner_sub_left] at h3
  rw [map_sub,inner_sub_right] at h4
  linarith only [h3,h4]

def energy (C : E →L[ℝ] E) (φ : E → E) (z : E) := ⟪φ z,C (φ z)⟫

theorem energy_meas (C : E →L[ℝ] E) (hm : Measurable φ) :
    Measurable (energy C φ) := hm.inner (C.continuous.measurable.comp hm)

theorem energy_int (C : E →L[ℝ] E) (hm : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B) :
    Integrable (energy C φ) P :=
  (integrable_const (B^2 * ‖C‖)).mono' (energy_meas C hm).aestronglyMeasurable
    (Eventually.of_forall fun z => quadratic_bound C (hb z))

variable {P} {C : E →L[ℝ] E}

theorem energy_avg (hc : Moments P C) (h : Integrable (fun w => ‖w‖^2) P)
    (hf : Differentiable ℝ φ) (hb : ∀ z, ‖φ z‖ ≤ B)
    (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (he : 0 ≤ ε) (u : E) :
    (∫ w, energy C φ (u + ε • w) ∂P) ≤ energy C φ u +
      2 * ε * B * D * ‖C‖ * √(LinearMap.trace ℝ E C.toLinearMap) := by
  have hB := (norm_nonneg _).trans (hb u)
  have hD := (norm_nonneg _).trans (hd u)
  let k := 2 * ε * B * D * ‖C‖
  have hi : Integrable (fun w => energy C φ (u + ε • w)) P := by
    have hm : Continuous (fun w : E => u + ε • w) := by fun_prop
    exact energy_int P C (hf.continuous.measurable.comp hm.measurable)
      (fun w => hb (u + ε • w))
  have hj := (first_moment h).norm.const_mul k
  have hl : (fun w => energy C φ (u + ε • w)) ≤ (fun w => energy C φ u + k * ‖w‖) := by
    intro w
    dsimp only
    rw [add_comm (energy C φ u),← sub_le_iff_le_add]
    refine (quadratic_change C (hb _) (hb u)).trans ?_
    have hv := variation hf hd u (ε • w)
    rw [norm_smul,Real.norm_of_nonneg he] at hv
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * B * ‖C‖)).trans_eq
      (by unfold k; ring)
  have hm := integral_mono hi ((integrable_const (energy C φ u)).add hj) hl
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) hj,integral_const_mul] at hm
  have ht : (∫ _ : E, energy C φ u ∂P) = energy C φ u := by simp
  rw [ht] at hm
  exact hm.trans (add_le_add_right (mul_le_mul_of_nonneg_left (first_bound h hc)
    (by unfold k; positivity : 0 ≤ k)) _)

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.quadratic_change, ``Weak.energy_meas, ``Weak.energy_int, ``Weak.energy_avg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
