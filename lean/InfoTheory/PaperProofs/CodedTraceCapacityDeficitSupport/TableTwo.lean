import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.FiniteHalf
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoBitHalf
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Reachable2
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Reachable3
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Reachable4

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

/-- One line of Table II. The first three decimals are given in millionths
and the exponent is given in ten-thousandths. -/
def ComparisonAtHalf (T m N ceiling two cap u v exp : ℕ) : Prop :=
  1 - 1/(2:ℝ)^T = (ceiling:ℝ)/1000000 ∧
  (halfChannel 2 T).capacity / 2 ≤ (two:ℝ)/1000000 ∧
  CertifiedHalf m T (1+(u:ℝ)/v) ((cap:ℝ)/1000000) ((exp:ℝ)/10000) ∧
  reachableCount m T = N

theorem table_two :
    ComparisonAtHalf 2 7 9753 750000 625916 415518 8 25 493 ∧
    ComparisonAtHalf 3 5 7134 875000 756755 575443 7 25 377 ∧
    ComparisonAtHalf 4 4 5097 937500 840357 703948 27 100 277 := by
  simp only [ComparisonAtHalf,Nat.cast_ofNat]
  exact ⟨⟨by norm_num,two_bit_upper_endpoints.1,certified_half_2,reachable_2⟩,
    ⟨by norm_num,two_bit_upper_endpoints.2.1,certified_half_3,reachable_3⟩,
    ⟨by norm_num,two_bit_upper_endpoints.2.2,certified_half_4,reachable_4⟩⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  let axs ← collectAxioms ``table_two
  let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
