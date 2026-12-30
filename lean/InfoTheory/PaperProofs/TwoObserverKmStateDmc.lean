import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BinaryCoset
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FaceLimit
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HybridCapacity

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity

/-- Operational comparison at the binary Körner–Marton endpoint.
The communication capacity uses the two-observer code quantifiers. -/
theorem Binary.hybrid_gap (ν : ProbDist Binary.Alphabet)
    (hp : 0 < ν.pmf 1) (hp' : ν.pmf 1 < 1/2) (hh : binaryEntropy (ν.pmf 1) < 1/2) :
    let h := binaryEntropy (ν.pmf 1)
    twoObserverCapacity (km ν) h (1+h) = 1 ∧
    0 < gap h ∧ gap h ≤ twoObserverCapacity (km ν) h (1+h) -
      sSup (Hybrid.rates (ν.pmf 1) h (1+h)) := by
  intro h
  have hi : h ∈ Ioo (0:ℝ) 1 := entropy_interval hp hp'
  have he : twoObserverCapacity (km ν) h (1+h) = 1 := by
    apply (Binary.full ν hi.1.le (by linarith [hi.1]) hp hp').mpr
    have hx := overhead_curve hp hp' (left_mem_Icc.mpr zero_le_one)
    rw [curve_zero,sub_zero] at hx
    rw [min_eq_right hi.2.le]
    exact ⟨le_rfl,le_of_eq (congrArg (fun y => 1+y) hx)⟩
  rw [he]
  exact ⟨rfl,Hybrid.capacity_gap hp hp' hh⟩

open Lean in
run_cmd do
  for n in #[``cut_set, ``continuous_curve, ``strict_curve, ``curve_deriv, ``increasing_curve, ``decreasing_cost, ``chord, ``decreasing_overhead, ``convex_overhead, ``strict_frontier, ``Coupling.sequential, ``Coupling.conditional_information, ``Nested.primitive, ``Frontier.quantitative, ``Frontier.full_rate, ``Binary.full, ``Binary.binary_converse, ``Binary.reduced, ``Binary.strict_separation, ``Hybrid.inclusion, ``Hybrid.capacity_upper, ``Binary.hybrid_gap, ``gap_max, ``optimal_noise, ``Nested.region_one, ``Nested.region_two, ``Binary.coset_code, ``Binary.strict_gain, ``dominate, ``single_shot, ``FaceCode.Reliable.upper, ``FaceCode.rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
