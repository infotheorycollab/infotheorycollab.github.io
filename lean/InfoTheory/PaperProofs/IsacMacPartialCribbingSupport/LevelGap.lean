import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Affordable
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Exhaustion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

variable {I : ℕ → Set Point} {k : ℕ}

theorem level_subset (hI : I k ⊆ affordable (2*k+2)) :
    Strategy.level I k ⊆ closure (C.region (2*k+2)) :=
  closure_mono ((convexHull_min hI (affordable_convex _)).trans (realize_budget _))

theorem level_gap (hI : I k ⊆ affordable (2*k+2)) {r s : ℝ}
    (h : (r,s,0,0) ∈ Strategy.level I k) :
    r+s ≤ starRate - 9/(1024*((k:ℝ)+1)^2*log 2) ∧
    starRate - 9/(1024*((k:ℝ)+1)^2*log 2) < starRate - 0.012679/((k:ℝ)+1)^2 := by
  have g := fixed_turns (by omega : 0 < 2*k+2) (level_subset hI h)
  push_cast at g
  rw [show 256 * (2*(k:ℝ)+2)^2 = 1024*((k:ℝ)+1)^2 by ring] at g
  refine ⟨g.1,g.2.trans (sub_lt_sub_left ?_ _)⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(show 0 < ((k:ℝ)+1)^2 by positivity)]
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.level_subset, ``Xor.level_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
