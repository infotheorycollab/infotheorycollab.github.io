import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneTurn
import Mathlib.Analysis.Complex.ExponentialBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set

theorem star_interval : starRate ∈ Ioo (0.639326:ℝ) 0.639327 := by
  have hl := log_two_gt_d9
  have hu := log_two_lt_d9
  have h : 0 < log 2 := by linarith
  unfold starRate
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
    linarith
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith

theorem gap_constant (t : ℕ) (ht : 0 < t) :
    0.050719/(t:ℝ)^2 < 9/(256*(t:ℝ)^2*log 2) := by
  have hl := log_two_gt_d9
  have hu := log_two_lt_d9
  have h : 0 < log 2 := by linarith
  have hh : (0.050719:ℝ) < 9/(256*log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  rw [show 9/(256*(t:ℝ)^2*log 2) = 9/(256*log 2)/(t:ℝ)^2 by ring]
  exact div_lt_div_of_pos_right hh (by positivity)

theorem cost_interval : 1-starRate/2 ∈ Ioo (0.680336:ℝ) 0.680337 := by
  constructor <;> linarith [star_interval.1,star_interval.2]

open Lean in
run_cmd do
  for n in #[``star_interval, ``gap_constant, ``cost_interval] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
