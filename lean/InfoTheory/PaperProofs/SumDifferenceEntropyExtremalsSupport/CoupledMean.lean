import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Geometric
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FullCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

local instance (priority := high) : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)

theorem sum_mean {P : GroupPMF ℤ} {W : GroupPMF (ℤ × ℤ)} (hc : Couples P W)
    {A : Finset ℤ} (ha : P.support ⊆ (A : Set ℤ)) :
    ∑ z ∈ (A ×ˢ A).image (label true), (W.map (label true)).pmf z * (z:ℝ) =
      2 * ∑ i ∈ A, P.pmf i * (i:ℝ) := by
  have h := couple_support hc ha
  have h₁ : (A ×ˢ A).image Prod.fst = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_product.mp hx).1
    exact fun hi => Finset.mem_image.mpr ⟨(i,i),Finset.mem_product.mpr ⟨hi,hi⟩,rfl⟩
  have h₂ : (A ×ˢ A).image Prod.snd = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_product.mp hx).2
    exact fun hi => Finset.mem_image.mpr ⟨(i,i),Finset.mem_product.mpr ⟨hi,hi⟩,rfl⟩
  have hx := map_expect h Prod.fst (fun i => (i:ℝ))
  have hy := map_expect h Prod.snd (fun i => (i:ℝ))
  rw [h₁,hc.1] at hx
  rw [h₂,hc.2] at hy
  rw [map_expect h (label true) (fun i => (i:ℝ)),two_mul]
  simp only [label,ite_true,Int.cast_add,mul_add,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) hx.symm hy.symm

theorem full_geometric {P : GroupPMF ℤ} {A : Finset ℤ} (ha : P.support ⊆ (A : Set ℤ))
    (hn : ∀ x ∈ A, 0 ≤ x) {μ : ℝ} (hμ : 0 < μ)
    (he : 2 * ∑ i ∈ A, P.pmf i * (i:ℝ) = μ) :
    fullCost P false ≤ geomEntropy μ - P.entropy := by
  apply csSup_le (full_nonempty P false)
  rintro r ⟨W,hW,rfl⟩
  refine sub_le_sub ?_ le_rfl
  refine geom_bound hμ ?_ (map_supp (couple_support hW ha) (label true)) ((sum_mean hW ha).trans he)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
  exact add_nonneg (hn _ hx) (hn _ hy)

open Lean in
run_cmd do
  for n in #[``sum_mean, ``full_geometric] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
