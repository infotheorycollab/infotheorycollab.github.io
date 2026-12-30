import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

theorem vacuous {x : Point} (h : x ∈ closure (C.region 1)) :
    1/4 ≤ x.2.2.1 + x.2.2.2 :=
  no_single (closure_mono (process_bound 1) h)

theorem fixed_turns {t : ℕ} (ht : 0 < t) {r s : ℝ} (h : (r,s,0,0) ∈ closure (C.region t)) :
    r+s ≤ starRate - 9/(256*(t:ℝ)^2*log 2) ∧
    starRate - 9/(256*(t:ℝ)^2*log 2) < starRate - 0.050719/(t:ℝ)^2 :=
  ⟨finite_gap ht (closure_mono (process_bound t) h),sub_lt_sub_left (gap_constant t ht) _⟩

theorem unbounded_turns {r s : ℝ} (h : (r,s,0,0) ∈ closure (⋃ t, C.region t)) :
    r+s ≤ starRate :=
  any_length (closure_mono (iUnion_mono process_bound) h)

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.vacuous, ``Xor.fixed_turns, ``Xor.unbounded_turns] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
