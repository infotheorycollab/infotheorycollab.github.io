import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Sequential
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Conditional

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Coupling
variable {G V : Type} [Fintype G] [Fintype V] [AddCommGroup G] {n : ℕ}

lemma independent_pad (X N : ProbDist G) :
    info (joint X N) Prod.fst (Prod.fst ∘ Prod.snd) = 0 := by
  let T := (ProbDist.uniform : ProbDist G)
  let P := joint X N
  let t : G × G × G → G := Prod.fst ∘ Prod.snd
  have ht : P.map (pair Prod.fst t) = N.prod T := by
    change ((N.prod (X.prod T)).map (relabel G)).map _ = _
    rw [map_comp_eq]
    refine probDist_eq_of_pmf fun z => ?_
    change (∑ x : G × G × G, @ite ℝ ((x.1,x.2.2) = z) (Classical.propDecidable _)
      (N.pmf x.1 * (X.pmf x.2.1 * T.pmf x.2.2)) 0) = N.pmf z.1 * T.pmf z.2
    rcases z with ⟨a,b⟩
    simp [Fintype.sum_prod_type,Prod.mk.injEq,ite_and,← Finset.mul_sum,
      ← Finset.sum_mul,X.sum_one]
  have hu : P.map t = T := by
    change P.map (Prod.snd ∘ pair Prod.fst t) = _
    rw [← map_comp_eq,ht,map_snd_eq_snd]
    refine probDist_eq_of_pmf fun x => ?_
    change (∑ z, N.pmf z * T.pmf x) = _
    rw [← Finset.sum_mul,N.sum_one,one_mul]
  change shannonEntropy (P.map Prod.fst) + shannonEntropy (P.map t) -
    shannonEntropy (P.map (pair Prod.fst t)) = 0
  rw [map_fst_eq_fst,noise_marginal,hu,ht,shannonEntropy_prod,sub_self]

theorem conditional_information (X : ProbDist (Fin n → G)) (ν : ProbDist G)
    (v : Side G n → V) :
    let P := joint X (iidDist ν n)
    mutualInfo P = cinfo P (state Prod.fst) (observedPair v ∘ Prod.snd)
      (Prod.fst ∘ Prod.snd) := by
  intro P
  let z := (Prod.fst : Input G (Side G n) n → Fin n → G)
  let t := (Prod.fst ∘ Prod.snd : Input G (Side G n) n → Fin n → G)
  let s := (state Prod.fst : Input G (Side G n) n → Fin n → G)
  let a := (observedPair v ∘ Prod.snd : Input G (Side G n) n → (Fin n → G) × V)
  have hm : mutualInfo P = info P z Prod.snd := by
    change _ = shannonEntropy (P.map Prod.fst) + shannonEntropy (P.map Prod.snd) -
      shannonEntropy (P.map (Equiv.refl _))
    rw [map_fst_eq_fst,map_snd_eq_snd,shannonEntropy_map_equiv]
    rfl
  have hs : given P s t = given P z t := by
    apply given_factors
    intro i j h
    change t i + z i = t j + z j ↔ _
    rw [h,add_right_inj]
  have he : given P s (pair a t) = given P z (pair a t) := by
    apply given_factors
    intro i j h
    have ht : t i = t j := congrArg Prod.snd h
    change t i + z i = t j + z j ↔ _
    rw [ht,add_right_inj]
  have ha : given P z (pair a t) = given P z Prod.snd := by
    apply le_antisymm
    · apply given_le
      intro i j e
      exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst (congrArg Prod.fst e))
    apply given_le
    intro i j e
    exact Prod.ext (congrArg (observedPair v) e) (congrArg Prod.fst e)
  have h : info P z t = 0 := independent_pad _ _
  rw [info_eq] at h
  change mutualInfo P = given P s t - given P s (pair a t)
  rw [hm,info_eq,hs,he,ha,sub_eq_zero.mp h]

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.independent_pad, ``Coupling.conditional_information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
