import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Project
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Density
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Transfer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
variable [Module.IsTorsionFree ℤ G]

theorem finite_projection {P : GroupPMF G} (hp : P.HasFiniteSupport) :
    ∃ Q : GroupPMF ℤ, Q.HasFiniteSupport ∧ plus Q = plus P ∧ minus Q = minus P := by
  let T := (show P.support.Finite from hp).toFinset
  let S := T ∪ T.image Neg.neg
  have ht : P.support ⊆ (T : Set G) := fun _ h => Set.Finite.mem_toFinset _ |>.mpr h
  have hs : P.support ⊆ (S : Set G) := fun _ h => Finset.mem_union_left _ (ht h)
  have hn : (reflect P).support ⊆ (S : Set G) := fun x h =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x,ht h,neg_neg _⟩)
  obtain ⟨f,hadd,_,hent⟩ := freeAbelian_projection_preserves_entropy S 2
  have hcl (x) (hx : x ∈ S) := AddSubgroup.subset_closure (Finset.mem_coe.mpr hx)
  have ha (x) (hx : x ∈ S) (y) (hy : y ∈ S) := hadd x y (hcl x hx) (hcl y hy)
  have hz : f 0 = 0 := by
    have h := hadd 0 0 (zero_mem _) (zero_mem _)
    rw [zero_add] at h
    linarith
  have hneg (x) (hx : x ∈ S) : f (-x) = -f x := by
    have h := hadd x (-x) (hcl x hx) (neg_mem (hcl x hx))
    rw [add_neg_cancel,hz] at h
    linarith
  have h₁ := hent 1 le_rfl (by decide) P (by rw [fold_one]; exact hs)
  have h₂ := hent 2 (by decide) le_rfl _ (fold_two hs hs)
  have h₃ := hent 2 (by decide) le_rfl _ (fold_two hs hn)
  refine ⟨P.map f,map_finite hs f,?_,?_⟩
  · unfold plus
    rw [push_conv hs hs f ha,h₂,h₁]
  unfold minus
  rw [push_reflect hs f hneg,push_conv hs hn f ha,h₃,h₁]

theorem cmax_le_int : cmax G ≤ cmax ℤ := by
  apply csSup_le (show (ratios G).Nonempty from ⟨1,Set.mem_insert _ _⟩)
  rintro r (rfl|⟨P,hp,hd,rfl⟩)
  · exact cmax_one
  obtain ⟨E⟩ := exhaustion P
  apply le_of_tendsto (E.rho_limit hp hd)
  filter_upwards [(E.minus_limit hp).eventually (lt_mem_nhds hd)] with n hn
  obtain ⟨Q,hq,h₁,h₂⟩ := finite_projection (E.finite n)
  refine le_csSup (show BddAbove (ratios ℤ) from ⟨2,fun x h => ratio_bound x h⟩) ?_
  refine Or.inr ⟨Q,Q.hasFiniteEntropy_of_finite_support hq,?_,?_⟩
  · rw [h₂]; exact hn
  rw [rho,rho,h₁,h₂]

open Lean in
run_cmd do
  for n in #[``finite_projection, ``cmax_le_int] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
