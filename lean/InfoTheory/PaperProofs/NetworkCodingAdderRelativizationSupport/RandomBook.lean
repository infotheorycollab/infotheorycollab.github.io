import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.BookMeans
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Unique
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]
variable {t : ℕ} {γ : ℝ}

def estimate (t P Q : ℕ) (γ : ℝ) : ℝ :=
  exp (-2*γ^2)^t + P*(1/2)^t + Q*(1/2)^t + P*(Q*((2:ℝ)^(γ-3/2))^t)

theorem average_score (p : α × β) :
    avg (fun w : Book t α β => score γ w p) ≤
      estimate t (Fintype.card α) (Fintype.card β) γ := by
  obtain ⟨x,y⟩ := p
  simp only [score,estimate,avg_add]
  apply add_le_add
  · apply add_le_add
    · apply add_le_add (mean_tail (t := t) x y γ)
      rw [avg_sum]
      exact erase_bound x _ (by positivity) fun _ h => (mean_A (β := β) (t := t) h).le
    rw [avg_sum]
    exact erase_bound y _ (by positivity) fun _ h => (mean_B (α := α) (t := t) h).le
  rw [avg_sum]
  apply erase_bound x _ (by positivity)
  intro u hu
  rw [avg_sum]
  exact erase_bound y _ (by positivity) fun _ hv => (mean_AB (t := t) hu hv γ).le

theorem random_book (α β : Type) [Fintype α] [Fintype β] (t : ℕ) (hγ : 0 ≤ γ) :
    ∃ (f : α → Bits t) (g : β → Bits t) (S : Finset (α × β)), Resolves f g S ∧
      (Sᶜ.card : ℝ) ≤ Fintype.card (α × β) * estimate t (Fintype.card α) (Fintype.card β) γ := by
  obtain ⟨w,hw⟩ := some_le_avg (fun w : Book t α β => ∑ p, score γ w p)
  refine ⟨_,_,_,unique_sum hγ w,(fail_score γ w).trans (hw.trans ?_)⟩
  rw [avg_sum]
  apply le_trans (sum_le_sum (fun p _ => average_score (γ := γ) (t := t) p))
  rw [sum_const,card_univ,nsmul_eq_mul]

open Lean in
run_cmd do
  for n in #[``estimate, ``average_score, ``random_book] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
