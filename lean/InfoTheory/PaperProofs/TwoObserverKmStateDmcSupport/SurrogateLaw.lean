import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.SurrogateCuts
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CouplingInformation

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Coupling
variable {G : Type} [Fintype G] [AddCommGroup G]

def xval (z : G × G × G) := z.2.2 - (z.2.1 + z.1)

def sval (z : G × G × G) := z.2.1 + z.1

def tval (z : G × G × G) := z.2.1

def aval (z : G × G × G) := z.2.2

lemma solve : (xval + sval : G × G × G → G) = aval := by
  funext z
  simp [xval,sval,aval]

lemma x_law (X N : ProbDist G) : (joint X N).map xval = X := by
  rw [joint,map_comp_eq]
  have e : xval ∘ relabel G = (Prod.fst ∘ Prod.snd : G × G × G → G) := by
    funext z
    simp [xval,relabel]
  rw [e,← map_comp_eq,map_snd_eq_snd,map_fst_eq_fst]
  let R := X.prod (ProbDist.uniform : ProbDist G)
  have h : (N.prod R).snd = R := by
    refine probDist_eq_of_pmf fun z => ?_
    change (∑ i, N.pmf i * R.pmf z) = _
    rw [← Finset.sum_mul,N.sum_one,one_mul]
  rw [h]
  refine probDist_eq_of_pmf fun i => ?_
  change (∑ z,X.pmf i * (ProbDist.uniform : ProbDist G).pmf z) = _
  rw [← Finset.mul_sum,ProbDist.sum_one,mul_one]

lemma t_law (X N : ProbDist G) :
    (joint X N).map tval = ProbDist.uniform := by
  rw [joint,map_comp_eq]
  let R := X.prod (ProbDist.uniform : ProbDist G)
  change (N.prod R).map (Prod.snd ∘ Prod.snd) = _
  rw [← map_comp_eq,map_snd_eq_snd,map_snd_eq_snd]
  have h : (N.prod R).snd = R := by
    refine probDist_eq_of_pmf fun z => ?_
    change (∑ i, N.pmf i * R.pmf z) = _
    rw [← Finset.sum_mul,N.sum_one,one_mul]
  rw [h]
  refine probDist_eq_of_pmf fun i => ?_
  change (∑ z,X.pmf z * (ProbDist.uniform : ProbDist G).pmf i) = _
  rw [← Finset.sum_mul,X.sum_one,one_mul]

theorem independent_input (X N : ProbDist G) :
    info (joint X N) xval (pair sval tval) = 0 := by
  let P := joint X N
  have ht := independent_pad X N
  change info P Prod.fst tval = 0 at ht
  have h1 : H P (pair sval tval) = H P (pair Prod.fst tval) := by
    apply H_eq
    intro i j
    simp only [pair,Prod.mk.injEq,sval,tval]
    by_cases h : i.2.1 = j.2.1 <;> simp [h]
  have h2 : H P (pair xval (pair sval tval)) = shannonEntropy P := by
    change shannonEntropy (P.map _) = _
    apply shannonEntropy_map_injective
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [pair,xval,sval,tval,Prod.mk.injEq] at h ⊢
    obtain ⟨h1,h2,rfl⟩ := h
    have h := add_left_cancel h2
    subst d
    exact ⟨rfl,rfl,sub_left_inj.mp h1⟩
  have h3 : H P xval = shannonEntropy X := by rw [H,x_law]
  have h4 : H P tval = shannonEntropy (ProbDist.uniform : ProbDist G) := by rw [H,t_law]
  have h5 : H P Prod.fst = shannonEntropy N := by rw [H,map_fst_eq_fst,noise_marginal]
  have h6 : shannonEntropy P = shannonEntropy N +
      (shannonEntropy X + shannonEntropy (ProbDist.uniform : ProbDist G)) := by
    rw [show P = joint X N from rfl,joint,shannonEntropy_map_equiv,
      shannonEntropy_prod,shannonEntropy_prod]
  change info P xval (pair sval tval) = 0
  unfold info at ht ⊢
  linarith

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.x_law, ``Coupling.t_law, ``Coupling.independent_input] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
