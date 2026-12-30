import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Collision
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Select
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

variable {α : Type}

def clashes (S : Finset α) (f : α → ι → ℤ) (v : ι → ZMod q) :=
  ∑ x ∈ S, ∑ y ∈ S,
    if f x ≠ f y ∧ linearHash (f x) v = linearHash (f y) v then (1:ℝ) else 0

theorem clashes_nonneg (S : Finset α) (f : α → ι → ℤ) (v : ι → ZMod q) :
    0 ≤ clashes S f v := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem clashes_lt {S : Finset (ι → ℤ)} {v : ι → ZMod q}
    (h : clashes S id v < 1) : Set.InjOn (compress v) (S : Set (ι → ℤ)) := by
  intro x hx y hy he
  by_contra hn
  have h₀ : linearHash x v = linearHash y v := by
    rw [← compress_mod,← compress_mod,he]
  let f := fun a b => if a ≠ b ∧ linearHash a v = linearHash b v then (1:ℝ) else 0
  have hf (a b) : 0 ≤ f a b := by unfold f; split <;> norm_num
  have h₁ : f x y ≤ ∑ b ∈ S, f x b := Finset.single_le_sum (fun b _ => hf x b) hy
  have h₂ : (∑ b ∈ S, f x b) ≤ clashes S id v :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ S, f a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hf a b)) hx
  exact h.not_ge (by simpa [f,hn,h₀] using h₁.trans h₂)

theorem choose_projection {S : Finset (ι → ℤ)} (hs : S.Nonempty) (s : Bool)
    (hq : 4*(S.card:ℝ)^2 < (q:ℝ))
    (hx : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i-y i| < (q:ℤ))
    (hy : ∀ x ∈ S ×ˢ S, ∀ y ∈ S ×ˢ S, ∀ i, |label s x i-label s y i| < (q:ℤ)) :
    ∃ v : ι → ZMod q, Set.InjOn (compress v) (S : Set (ι → ℤ)) ∧
      clashes (S ×ˢ S) (label s) v ≤ 4*((S.card:ℝ)^4/q) := by
  have hn := hs.card_pos
  have hp := (hs.product hs).card_pos
  have hq' : (0:ℝ) < q := by linarith [sq_nonneg (S.card:ℝ)]
  obtain ⟨v,hv,hw,_⟩ := choose_four (clashes S id) (clashes (S ×ˢ S) (label s))
    (fun _ => 0) (fun _ => 0) _ _ 1 1 (by positivity) (by positivity) zero_lt_one zero_lt_one
    (clashes_nonneg S id) (clashes_nonneg _ _) (fun _ => le_rfl) (fun _ => le_rfl)
    (collision_mean S id hx) (collision_mean _ _ hy) (by simp [avg_const]) (by simp [avg_const])
  refine ⟨v,clashes_lt (hv.trans_lt ?_),?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hq',one_mul]
    exact hq
  rw [Finset.card_product,Nat.cast_mul,show ((S.card:ℝ)*S.card)^2 = (S.card:ℝ)^4 by ring] at hw
  exact hw

open Lean in
run_cmd do
  for n in #[``clashes, ``clashes_nonneg, ``clashes_lt, ``choose_projection] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
