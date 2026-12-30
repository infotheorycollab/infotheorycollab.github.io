import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.FiniteLaw
import InfoTheory.Known.Operational
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Conditional
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Channel

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace Frontier
variable {Ω M G Z Y : Type} [Fintype Ω] [Fintype M] [Fintype G]
  [Fintype Z] [Fintype Y]

theorem independent_encoder (P : ProbDist Ω) (m : Ω → M) (x : Ω → G) (z : Ω → Z) (y : Ω → Y)
    (h : Det x m) (hi : info P m z = 0) (hy : Det y (pair x z)) :
    info P m y ≤ info P x y := by
  have h0 : given P (pair m x) y = given P m y := by
    unfold given
    congr 1
    apply H_eq
    intro i j
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,h i j e.1⟩,e.2⟩⟩
  have h1 : given P m (pair x z) ≤ given P m (pair x y) := by
    apply given_le
    intro i j e
    exact Prod.ext (congrArg (@Prod.fst G Z) e) (hy i j e)
  have h2 : info P m (pair x z) ≤ H P x := by
    rw [info_chain,hi,zero_add,cinfo_flip]
    exact (cinfo_bound _ _ _ _).trans (given_le_H _ _ _)
  rw [info_eq] at h2
  rw [given_chain] at h0
  rw [info_eq,info_eq P x y]
  linarith

lemma sample_independent [AddCommGroup G] (P : ProbDist M) (N : ProbDist G) :
    info (sampleLaw P N) input (pair noise pad) = 0 := by
  let R := sampleLaw P N
  let T := (ProbDist.uniform : ProbDist G)
  have h : R.map (pair input (pair noise pad)) = P.prod (N.prod T) := by
    let e := Equiv.prodAssoc M G G
    change R.map e = _
    apply Known.Operational.probDist_eq_of_pmf
    intro z
    rw [ShearerGibbsStability.map_equiv_pmf]
    exact mul_assoc _ _ _
  have h₁ : R.map input = P := by
    change R.map (Prod.fst ∘ pair input (pair noise pad)) = _
    rw [← map_comp_eq,h,Known.Operational.map_fst_eq_fst]
    apply Known.Operational.probDist_eq_of_pmf
    intro x
    change (∑ y,P.pmf x * (N.prod T).pmf y) = _
    rw [← Finset.mul_sum,ProbDist.sum_one,mul_one]
  have h₂ : R.map (pair noise pad) = N.prod T := by
    change R.map (Prod.snd ∘ pair input (pair noise pad)) = _
    rw [← map_comp_eq,h,Known.Operational.map_snd_eq_snd]
    apply Known.Operational.probDist_eq_of_pmf
    intro x
    change (∑ y,P.pmf y * (N.prod T).pmf x) = _
    rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]
  change info R input (pair noise pad) = 0
  unfold info H
  rw [h₁,h₂,h,shannonEntropy_prod P,sub_self]

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.independent_encoder, ``Frontier.sample_independent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
