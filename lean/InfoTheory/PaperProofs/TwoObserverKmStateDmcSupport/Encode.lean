import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.DataProcessing
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.SurrogateLaw
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullSplit

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
open Coupling
variable {M G U V : Type} [Fintype M] [Fintype G] [AddCommGroup G] [Fintype U] [Fintype V]

def order (M G : Type) : Sample M G ≃ G × M × G where
  toFun z := (z.1.2,z.1.1,z.2)
  invFun z := ((z.2.1,z.1),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def push (enc : M → G) (z : Sample M G) : G × G × G :=
  (noise z,pad z,enc (input z) + (pad z + noise z))

lemma push_law (P : ProbDist M) (N : ProbDist G) (enc : M → G) :
    (sampleLaw P N).map (push enc) = joint (P.map enc) N := by
  let R := sampleLaw P N
  let T := (ProbDist.uniform : ProbDist G)
  have h : R.map (order M G) = N.prod (P.prod T) := by
    refine probDist_eq_of_pmf fun z => ?_
    rw [ShearerGibbsStability.map_equiv_pmf]
    change P.pmf z.2.1 * N.pmf z.1 * T.pmf z.2.2 = N.pmf z.1 * (P.pmf z.2.1 * T.pmf z.2.2)
    ring
  let f := fun x : M × G => (enc x.1,x.2)
  have he : (P.prod T).map f = (P.map enc).prod T := by
    apply probDist_eq_of_pmf
    rintro ⟨a,b⟩
    simp [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Prod.mk.injEq,
      f,ite_and,Finset.sum_mul,ite_mul]
  change R.map _ = (N.prod ((P.map enc).prod T)).map (relabel G)
  rw [← he,← map_right,← h,map_comp_eq,map_comp_eq]
  rfl

theorem encode (P : ProbDist M) (N : ProbDist G) (enc : M → G)
    (u : G → U) (v : G × G → V) :
    let R := sampleLaw P N
    let Y := pair (u ∘ (pad + noise)) (v ∘ pair pad ((enc ∘ input) + noise))
    let X := P.map enc
    let J := joint X N
    let V' := fun z : G × G × G => v (z.2.1,z.2.2-z.2.1)
    let e := given J xval (pair (u ∘ sval) V')
    e ≤ given R input Y ∧ info R input Y ≤ shannonEntropy X - e := by
  intro R Y X J V' e
  have he : e = given R (enc ∘ input) Y := by
    unfold e J X
    rw [← push_law,given_map]
    have h₁ : xval ∘ push enc = enc ∘ input := by
      funext z
      simp [xval,push]
    have h₂ : pair (u ∘ sval) V' ∘ push enc = Y := by
      funext z
      simp [sval,push,V',Y,pair,← add_assoc,add_right_comm]
    rw [h₁,h₂]
  have hX : H R (enc ∘ input) = shannonEntropy X := by
    have h1 : xval ∘ push enc = enc ∘ input := by
      funext z
      simp [xval,push]
    unfold H
    rw [← h1,← map_comp_eq,push_law,x_law]
  rw [he,← hX,← info_eq]
  constructor
  · unfold given
    refine sub_le_sub ?_ le_rfl
    apply H_le
    simp only [pair,Prod.mk.injEq,Function.comp_apply]
    exact fun i j h => ⟨congrArg enc h.1,h.2⟩
  refine independent_encoder R input (enc ∘ input) (pair noise pad) Y
    (fun i j h => congrArg enc h) (sample_independent _ _) ?_
  intro i j h
  simp only [Y,pair,Pi.add_apply,Function.comp_apply,Prod.mk.injEq] at h ⊢
  rw [h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl⟩

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.push_law, ``Frontier.encode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
