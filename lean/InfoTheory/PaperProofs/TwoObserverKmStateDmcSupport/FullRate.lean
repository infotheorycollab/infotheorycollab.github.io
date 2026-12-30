import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Realize
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.TimeShare
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Quantitative

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity Known.Certificates.TwoObserverDmcCapacity
namespace Frontier
variable {G : Type} [Fintype G] [AddCommGroup G]

theorem sufficient (F : Type) [Field F] [Fintype F] [Module F G]
    (ν : ProbDist G) : hull ν ⊆ {z : ℝ × ℝ | Nested.Achieves ν z.1 z.2} := by
  refine convexHull_min ?_ (Nested.convex ν)
  rintro _ ⟨P,rfl⟩
  exact Nested.nested F ν P

lemma capacity_ge (ν : ProbDist G) {a b r : ℝ}
    (hr : IsTwoObserverAchievable (km ν) a b r) :
    r ≤ twoObserverCapacity (km ν) a b := by
  exact le_csSup (show BddAbove {x | IsTwoObserverAchievable (km ν) a b x} from
    ⟨_,fun _ h => rate_le_log_card_input (km ν) h⟩) hr

theorem full_rate (F : Type) [Field F] [Fintype F] [Module F G]
    (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoObserverCapacity (km ν) a b = log2 (Fintype.card G) ↔
    ∃ z ∈ hull ν, z.1 ≤ a ∧ log2 (Fintype.card G) + z.2 ≤ b := by
  refine ⟨necessary ν hc ha hb,?_⟩
  rintro ⟨z,hz,h₁,h₂⟩
  have hh : 0 ≤ log2 (Fintype.card G) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card G by omega)))
      (Real.log_nonneg one_le_two)
  exact le_antisymm (twoObserverCapacity_le_log_card_input (km ν) a b)
    (capacity_ge ν (Nested.realize ν hc (sufficient F ν hz) hh le_rfl h₁
      ((add_comm _ _).le.trans h₂)))
end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.sufficient, ``Frontier.capacity_ge, ``Frontier.full_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
