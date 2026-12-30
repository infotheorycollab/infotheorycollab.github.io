import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareRect
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem upper_tail {f : ℝ → ℝ} (hi : Integrable f P) (hn : ∀ x, 0 ≤ f x)
    {t r : ℝ} (hr : 0 ≤ r) (hu : ∀ x, t ≤ x → r ≤ f x) :
    r * P.real (Ici t) ≤ ∫ x, f x ∂P := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi r)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => hu x hx)

theorem tail_test (hi : Integrable (fun x : ℝ => |x|) P)
    {f : ℝ → ℝ} (hf : Integrable f Q) (hn : ∀ x, 0 ≤ f x)
    {R T ε : ℝ} (ht : 0 < T) (he : 0 < ε) (hr : ε*R = 8*T)
    (hl : 1 ≤ R) (hu : ∀ x, T ≤ x → R ≤ f x) :
    ENNReal.ofReal (P.real (Ici (R/2)) * (Q.real (Ici 0) * log R -
      ((∫ x, f x ∂Q) + 8 * ∫ x, |x| ∂P))) ≤ pairInfo (signal P Q ε) := by
  have hp := upper_tail hi abs_nonneg (t := R/8) (by linarith : 0 ≤ R/8)
    (fun x hx => hx.trans (le_abs_self x))
  have hq := upper_tail hf hn (zero_le_one.trans hl) hu
  have hb := mul_le_mul_of_nonneg_left (false_alarm (P := P) (Q := Q) he hr) (zero_le_one.trans hl)
  have hc : R * (signal P Q ε).snd.real (Ici (2*T)) ≤ (∫ x, f x ∂Q) + 8 * ∫ x, |x| ∂P := by
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (rare_test _ (R/2) (2*T) hl)
  rw [signal_fst]
  have hd := mul_le_mul_of_nonneg_right (detect (P := P) (Q := Q) ht he hr) (log_nonneg hl)
  linarith only [hd,mul_le_mul_of_nonneg_left hc (show 0 ≤ P.real (Ici (R/2)) from measureReal_nonneg)]

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.upper_tail, ``Rare.tail_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
