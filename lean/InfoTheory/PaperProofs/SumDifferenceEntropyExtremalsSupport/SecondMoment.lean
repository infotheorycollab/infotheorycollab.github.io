import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Average
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {Ω α : Type} [Fintype Ω] [Nonempty Ω]

theorem avg_sub (f g : Ω → ℝ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib,sub_div]

theorem avg_card (S : Finset α) (p : Ω → α → Prop) [∀ a, DecidablePred (p a)] :
    avg (fun a => ((S.filter (p a)).card : ℝ)) =
      ∑ x ∈ S, avg (fun a => if p a x then (1:ℝ) else 0) := by
  rw [← avg_sum S (fun a x => if p a x then (1:ℝ) else 0)]
  simp [← Finset.sum_filter]

theorem avg_sq (S : Finset α) (f : Ω → α → ℝ) :
    avg (fun a => (∑ x ∈ S, f a x)^2) =
    ∑ x ∈ S, ∑ y ∈ S, avg (fun a => f a x * f a y) := by
  have h (a : Ω) : (∑ x ∈ S, f a x)^2 = ∑ x ∈ S, ∑ y ∈ S, f a x*f a y := by
    rw [sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [h,avg_sum]

theorem moment_bound (S : Finset α) (f : Ω → α → ℝ) (u : ℝ)
    (hm : ∀ x ∈ S, avg (fun a => f a x) = u)
    (hd : ∀ x ∈ S, ∀ a, f a x * f a x = f a x)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → avg (fun a => f a x * f a y) = u^2) :
    avg (fun a => (∑ x ∈ S, f a x)^2) ≤ (S.card*u)^2 + S.card*u := by
  rw [avg_sq]
  have he (x : α) (hx : x ∈ S) : ∑ y ∈ S, avg (fun a => f a x * f a y) ≤ S.card*u^2 + u := by
    have h (y : α) (hy : y ∈ S) :
        avg (fun a => f a x * f a y) ≤ u^2 + (if x = y then u else 0) := by
      by_cases hxy : x = y
      · subst y
        simp_rw [hd x hx,hm x hx]
        simp [sq_nonneg]
      rw [hp x hx y hy hxy,if_neg hxy,add_zero]
    apply (Finset.sum_le_sum h).trans
    simp [Finset.sum_add_distrib,hx]
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``avg_sub, ``avg_card, ``avg_sq, ``moment_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
