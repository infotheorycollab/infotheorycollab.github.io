import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceCode

/-! Entropy loss in the other direction is at most the length cost,
the expected surplus, and the missing prefix penalty. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem trace_length (n : ℕ) :
    ∑ y, X.traceLaw d n y * ((wordOf y).length:ℝ) = (1-d)*n := by
  rw [X.trace_expect hd hu n (fun w => w.length)]
  have hh (x : Word n) : traces d (List.ofFn x) (fun w => w.length) = (1-d)*n := by
    simpa using affine_length (d := d) (List.ofFn x) 0 1
  simp only [hh,← sum_mul,X.total,one_mul]

theorem trace_upper (n m : ℕ) :
    X.traceH d n ≤ (X.thinned hd hu).H m + log (n+1:ℝ) +
      ((1-d)*n - m + X.shortMass d n m * m) * log 2 := by
  let Y := X.thinned hd hu
  have hp := X.prefix_expect d m n (fun z => -log (Y.prob z))
  have hb := (X.prefix_cost_bounds hd hu n m).1
  unfold prefixCost at hb
  rw [hp] at hb
  have hh := sum_le_sum (s := univ) fun y _ => X.code_atom hd hu n m y
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,X.trace_total hd hu,
    X.trace_length hd hu,refOut_total] at hh
  unfold traceH shortMass
  unfold Y at hb
  linarith

open Lean in
run_cmd do
  for nm in #[``trace_length,``trace_upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
