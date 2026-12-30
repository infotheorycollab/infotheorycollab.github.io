import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiniteConv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {P : GroupPMF G} {S : Finset G}
    (hp : P.support ⊆ (S : Set G))
include hp

theorem push_reflect (f : G → ℤ) (hf : ∀ x ∈ S, f (-x) = -f x) :
    reflect (P.map f) = (reflect P).map f := by
  apply GroupPMF.ext
  intro z
  have hr : (reflect P).support ⊆ (S.image Neg.neg : Set G) :=
    fun x hx => Finset.mem_image.mpr ⟨-x,hp hx,neg_neg _⟩
  change (P.map f).pmf (-z) = _
  rw [map_mass hp,map_mass hr,Finset.sum_image (fun a _ b _ e => neg_injective e)]
  apply Finset.sum_congr rfl
  intro x hx
  simp [reflect,hf _ hx,neg_eq_iff_eq_neg]

omit hp in
theorem fold_one (S : Finset G) : kFoldSumset S 1 = S := by
  ext x
  simp [kFoldSumset]

theorem fold_two {Q : GroupPMF G} (hq : Q.support ⊆ (S : Set G)) :
    (P.conv Q).support ⊆ (kFoldSumset S 2 : Set G) := by
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp
    (map_supp (prod_supp hp hq) (fun p => p.1+p.2) hz)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  rw [show 2 = Nat.succ 1 by rfl,kFoldSumset,fold_one]
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩

open Lean in
run_cmd do
  for n in #[``push_reflect, ``fold_one, ``fold_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
