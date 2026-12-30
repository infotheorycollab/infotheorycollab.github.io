import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Cross
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerMoment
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

variable {p ε B : ℝ} {P}

theorem unit_probe (he : 0 < ε) (hb : 0 < B) :
    2 * ε * (2*ε*B)⁻¹ * B ≤ 1 := by
  exact le_of_eq (by field_simp)

theorem lost_estimate (hp : 2 < p) (he : 0 < ε) (hb : 0 < B) (w : E) :
    lost (2*ε*B)⁻¹ w ≤ ((2*B)^(p-2) * ε^(p-2)) * ‖w‖^p := by
  unfold lost
  split
  · positivity
  rename_i hw
  have ht := (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 2*ε*B)).mp (lt_of_not_ge hw)
  have ht' : 1 ≤ 2*B*ε*‖w‖ := by linarith
  have hl := Real.one_le_rpow ht' (by linarith : 0 ≤ p-2)
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.mul_rpow (by positivity) he.le] at hl
  have hi := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖w‖)
  rw [one_mul,mul_assoc _ (‖w‖ ^ (p-2)),← Real.rpow_natCast,
    ← Real.rpow_add' (norm_nonneg _) (by push_cast; linarith),
    show p-2+(↑(2:ℕ):ℝ) = p by push_cast;ring] at hi
  simpa only [Real.rpow_natCast] using hi

theorem tail_estimate (hp : 2 < p) (he : 0 < ε) (hb : 0 < B)
    (h : Integrable (fun w => ‖w‖^2) P) (hm : Integrable (fun w => ‖w‖^p) P) :
    tail P (2*ε*B)⁻¹ ≤ ((2*B)^(p-2) * ε^(p-2)) * moment P p := by
  unfold tail moment
  rw [← integral_const_mul]
  exact integral_mono (lost_int h _) (hm.const_mul _) (lost_estimate hp he hb)

theorem rate_scale (he : 0 < ε) (hb : 0 < B) (p : ℝ) :
    ε * ε^(p-1) = ε^2 * ε^(p-2) ∧
    (ε*B)^p = ε^2 * ε^(p-2) * B^p := by
  have hh : ε^2 * ε^(p-2) = ε^p := by
    rw [← Real.rpow_natCast,← Real.rpow_add he,show (↑(2:ℕ):ℝ)+(p-2) = p by push_cast;ring]
  rw [hh,Real.mul_rpow he.le hb.le]
  refine ⟨?_,rfl⟩
  nth_rw 1 [← Real.rpow_one ε]
  rw [← Real.rpow_add he,show 1+(p-1) = p by ring]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.unit_probe, ``Weak.lost_estimate, ``Weak.tail_estimate, ``Weak.rate_scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
