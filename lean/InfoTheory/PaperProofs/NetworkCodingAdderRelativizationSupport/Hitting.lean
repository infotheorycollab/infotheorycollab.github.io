import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Miss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Equiv
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {q : ℝ}

theorem mean_miss (s b : Finset α) (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hb : (b.card : ℝ) ≤ q*Fintype.card α) : avg (miss s b) ≤ q^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have h : miss (∅ : Finset α) b = fun _ => 1 := by funext p; simp [miss]
    rw [h,avg_const,card_empty,pow_zero]
  | @insert i s hi ih =>
    have h := avg_mono (fun p => miss_step hi p h₁ hb)
    rw [avg_sum,avg_mul] at h
    have he (j : α) : avg (fun p => miss (insert i s) b (p * swap i j)) =
        avg (miss (insert i s) b) :=
      avg_equiv (Equiv.mulRight (swap i j)) _
    simp only [he,sum_const,nsmul_eq_mul,mul_assoc] at h
    have hp : 0 < (sᶜ.card : ℝ) := by
      exact_mod_cast card_pos.mpr (show sᶜ.Nonempty from ⟨i,mem_compl.mpr hi⟩)
    rw [card_insert_of_notMem hi,pow_succ']
    exact (le_of_mul_le_mul_left h hp).trans (mul_le_mul_of_nonneg_left ih h₀)

theorem hit_all (s b : β → Finset α) {L : ℕ} (hs : ∀ j, (s j).card = L)
    (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (hb : ∀ j, ((b j).card : ℝ) ≤ q*Fintype.card α)
    (hu : (Fintype.card β : ℝ)*q^L < 1) :
    ∃ p : Perm α, ∀ j, ∃ x ∈ s j, p x ∉ b j := by
  obtain ⟨p,hp⟩ := some_le_avg (fun p => ∑ j, miss (s j) (b j) p)
  rw [avg_sum] at hp
  have ht : (∑ j, miss (s j) (b j) p) < 1 := by
    refine lt_of_le_of_lt (hp.trans (sum_le_sum (g := fun _ => q^L) ?_)) ?_
    · intro j _
      simpa only [hs] using mean_miss (s j) (b j) h₀ h₁ (hb j)
    rwa [sum_const,card_univ,nsmul_eq_mul]
  refine ⟨p,fun j => ?_⟩
  by_contra! h
  have he : miss (s j) (b j) p = 1 := if_pos h
  exact ht.not_ge (he ▸ single_le_sum (fun k _ => miss_nonneg (s k) (b k) p) (mem_univ j))

open Lean in
run_cmd do
  for n in #[``mean_miss, ``hit_all] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
