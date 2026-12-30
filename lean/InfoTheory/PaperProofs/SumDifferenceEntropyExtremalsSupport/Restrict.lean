import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Clean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {s : Bool} {p : ℕ} {r : ℝ}

theorem restrict_filter {A B : Finset ℤ} (h : A ⊆ B) (f g : ℤ → Prop)
    [DecidablePred f] [DecidablePred g] (hu : ∀ x ∈ A, f x → g x) :
    A.filter f ⊆ B.filter g := by
  intro x hx
  obtain ⟨hx,hf⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h hx,hu x hx hf⟩

theorem restrict_clean (C : Clean s p r) (N : ℕ) (hn : 0 < N) (hh : N ≤ C.A.card) :
    ∃ R : Clean s p r, R.A.card = N ∧ R.B.card ≤ C.B.card ∧
      (oppositeSet R.A s).card ≤ (oppositeSet C.A s).card := by
  obtain ⟨A,hA,hN⟩ := Finset.exists_subset_card_eq hh
  have h₀ : (0:ℝ) < C.A.card := by exact_mod_cast (hn.trans_le hh)
  have hs := Finset.product_subset_product hA hA
  have hrow (bad : ℤ × ℤ → Prop) (h : Rare C.A (r/C.A.card) bad) (x : ℤ) (hx : x ∈ A) :
      ((C.A.filter fun y => bad (x,y)).card:ℝ) ≤ r := by
    simpa only [div_mul_cancel₀ _ h₀.ne'] using h x (hA hx)
  refine ⟨⟨A,C.B ∩ oppositeSet A s,fun x hx => C.interval x (hA hx),
    Finset.inter_subset_right,?_,?_⟩,hN,Finset.card_le_card Finset.inter_subset_left,
    Finset.card_le_card (Finset.image_subset_image hs)⟩
  · intro ε he x hx
    refine le_trans ?_ ((hrow _ (C.unique _ (div_mul_cancel₀ _ h₀.ne').ge) x hx).trans he)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy,u,hu,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hA hy,u,hs hu,h⟩
  intro ε he x hx
  refine le_trans ?_ ((hrow _ (C.typical _ (div_mul_cancel₀ _ h₀.ne').ge) x hx).trans he)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  refine @restrict_filter A C.A hA _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) ?_
  intro y hy h hb
  exact h (Finset.mem_inter.mpr
    ⟨hb,Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩)

open Lean in
run_cmd do
  for n in #[``restrict_filter, ``restrict_clean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
