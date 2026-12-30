import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PushLaw
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FullCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open scoped Classical
variable {α β γ G : Type} [Fintype α] [Fintype β]

def squareMap (e : α → G) (p : α × α) := (e p.1,e p.2)

theorem push_product (P : ProbDist α) (e : α → G) :
    pushLaw (P.prod P) (squareMap e) = (pushLaw P e).prod (pushLaw P e) := by
  apply GroupPMF.ext
  rintro ⟨x,y⟩
  rw [push_mass,Fintype.sum_prod_type]
  change _ = (pushLaw P e).pmf x * (pushLaw P e).pmf y
  rw [push_mass,push_mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hx : e a = x <;> by_cases hy : e b = y <;>
    simp [squareMap,ProbDist.prod,hx,hy]

theorem push_couples [AddCommGroup G] (P : ProbDist α) (e : α → G) (U : ProbDist (α × α))
    (h₁ : U.fst = P) (h₂ : U.snd = P) :
    Couples (pushLaw P e) (pushLaw U (squareMap e)) := by
  constructor
  · rw [push_comp,← h₁,← (map_marginals U).1,push_finite_map]
    rfl
  rw [push_comp,← h₂,← (map_marginals U).2,push_finite_map]
  rfl

theorem represent_finite {P : GroupPMF ℤ} (hp : P.HasFiniteSupport) :
    ∃ A : Finset ℤ, ∃ Q : ProbDist A, pushLaw Q (fun x : A => (x:ℤ)) = P := by
  let A := (show P.support.Finite from hp).toFinset
  have h₀ (x : ℤ) (hx : x ∉ A) : P.pmf x = 0 :=
    P.pmf_eq_zero_of_not_mem_support (fun h => hx (Set.Finite.mem_toFinset _ |>.mpr h))
  have he : ∑ i : A, P.pmf i = 1 := by
    have hu := P.tsum_one
    rw [tsum_eq_sum h₀] at hu
    exact (Finset.sum_coe_sort A P.pmf).trans hu
  let Q : ProbDist A := ⟨fun x => P.pmf x,fun x => P.nonneg x,he⟩
  refine ⟨A,Q,?_⟩
  apply GroupPMF.ext
  intro z
  rw [push_mass]
  trans ∑ i : A, if (i:ℤ) = z then P.pmf i else 0
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i:ℤ) = z <;> simp [Q,hi]
  rw [Finset.sum_coe_sort A (fun i => if i = z then P.pmf i else 0)]
  by_cases hz : z ∈ A
  · simp [hz]
  simp [hz,h₀ z hz]

open Lean in
run_cmd do
  for n in #[``squareMap, ``push_product, ``push_couples, ``represent_finite] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
