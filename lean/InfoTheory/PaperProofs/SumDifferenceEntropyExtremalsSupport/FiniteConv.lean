import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiniteMap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {P Q : GroupPMF G} {S T : Finset G}
    (hp : P.support ⊆ (S : Set G)) (hq : Q.support ⊆ (T : Set G))
include hp hq

theorem prod_supp : (P.prod Q).support ⊆ ((S ×ˢ T : Finset (G × G)) : Set (G × G)) := by
  rintro ⟨x,y⟩ h
  change 0 < P.pmf x * Q.pmf y at h
  exact Finset.mem_product.mpr ⟨hp (pos_of_mul_pos_left h (Q.nonneg y)),
    hq (pos_of_mul_pos_right h (P.nonneg x))⟩

theorem conv_expect (g : G → ℝ) :
    (∑ z ∈ (S ×ˢ T).image (fun p => p.1 + p.2), (P.conv Q).pmf z * g z) =
    ∑ x ∈ S, P.pmf x * ∑ y ∈ T, Q.pmf y * g (x+y) := by
  unfold conv
  rw [map_expect (prod_supp hp hq),Finset.sum_product]
  simp only [prod,Finset.mul_sum,mul_assoc]

theorem push_conv {H : Type} [AddCommGroup H] (f : G → H)
    (hf : ∀ x ∈ S, ∀ y ∈ T, f (x+y) = f x + f y) :
    (P.map f).conv (Q.map f) = (P.conv Q).map f := by
  apply GroupPMF.ext
  intro z
  let g := fun w : H => if w = z then (1:ℝ) else 0
  have hl := conv_expect (map_supp hp f) (map_supp hq f) g
  have hr := conv_expect hp hq (fun w => g (f w))
  have he : ∀ w : H, ∑ y ∈ T.image f, (Q.map f).pmf y * g (w+y) =
      ∑ y ∈ T, Q.pmf y * g (w+f y) := fun w => map_expect hq f (fun y => g (w+y))
  simp_rw [he] at hl
  rw [map_expect hp f (fun w => ∑ y ∈ T, Q.pmf y * g (w+f y))] at hl
  have ht := map_supp (prod_supp hp hq) (fun p => p.1+p.2)
  rw [map_mass (P := P.conv Q) ht]
  have hs := map_supp (prod_supp (map_supp hp f) (map_supp hq f)) (fun p => p.1+p.2)
  have hv : ∀ (U : GroupPMF H) (F : Finset H), U.support ⊆ (F : Set H) →
      (∑ w ∈ F, U.pmf w * g w) = U.pmf z := by
    intro U F hu
    by_cases hz : z ∈ F
    · simp [g,hz]
    simp [g,hz,U.pmf_eq_zero_of_not_mem_support (fun h => hz (hu h))]
  rw [hv ((P.map f).conv (Q.map f)) _ hs] at hl
  rw [hl]
  convert hr.symm using 1
  · apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [hf x hx y hy]
  · simp [g]

open Lean in
run_cmd do
  for n in #[``prod_supp, ``conv_expect, ``push_conv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
