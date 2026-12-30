import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.OutputMoment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem norm_average (h : Integrable (fun w => ‖w‖^2) P) :
    (∫ w, ‖w‖ ∂P) ≤ √(∫ w, ‖w‖^2 ∂P) := by
  let a := ∫ w, ‖w‖ ∂P
  have hi := (first_moment h).norm
  have hm := integral_mono ((hi.const_mul (2*a)).sub (integrable_const (a^2))) h
    (show (fun w => 2*a*‖w‖ - a^2) ≤ (fun w => ‖w‖^2) from
      fun w => by dsimp; nlinarith [sq_nonneg (‖w‖-a)])
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hi.const_mul (2*a)) (integrable_const _),integral_const_mul] at hm
  have ha : (∫ _ : E, a^2 ∂P) = a^2 := by simp
  rw [ha] at hm
  exact (le_abs_self a).trans (by rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; unfold a at *; linarith)

theorem noise_moment (hq : Integrable (fun x => ‖x‖^2) Q)
    (W : ℕ → Measure E) [∀ n, IsProbabilityMeasure (W n)]
    (hs : ∀ n, Integrable (fun z => ‖z‖^2) (W n))
    (ht : Tendsto (fun n => ∫ z, ‖z‖^2 ∂W n) atTop (𝓝 0))
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ n in atTop, (∫ x, ‖x‖^2 ∂(signal (W n) Q 1).snd) < (∫ x, ‖x‖^2 ∂Q) + b := by
  have hm : Tendsto (fun n => ∫ w, ‖w‖ ∂W n) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => norm_average (hs n)) (by simpa using ht.sqrt)
  have hl := ((hm.const_mul (∫ x, ‖x‖ ∂Q)).const_mul 2).add ht
  filter_upwards [hl.eventually (gt_mem_nhds (show (2:ℝ)*((∫ x, ‖x‖ ∂Q)*0)+0 < b by simpa using hb))] with n hn
  apply lt_of_le_of_lt (output_moment hq (hs n) 1).2
  simp only [abs_one,mul_one,one_pow,one_mul,add_assoc]
  exact add_lt_add_right hn _

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.norm_average, ``Ent.noise_moment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
