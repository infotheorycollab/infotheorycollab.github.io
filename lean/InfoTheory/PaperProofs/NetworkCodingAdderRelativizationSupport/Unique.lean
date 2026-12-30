import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.TiltBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]
variable {t : ℕ} {γ : ℝ}

def lowScore (γ : ℝ) (w : Book t α β) := univ.filter fun p => score γ w p < 1

theorem unique_sum (hγ : 0 ≤ γ) (w : Book t α β) :
    Resolves (first w) (second w) (lowScore γ w) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ _ he
  have hs := (mem_filter.mp hx).2
  obtain ⟨ht,h₁,h₂,h₃⟩ := score_lower γ w x y
  by_cases hu : u = x
  · subst u
    by_cases hv : v = y
    · subst v; rfl
    have hc : costB w y v = 1 := by
      apply prod_eq_one
      intro i _
      have hi : ((w i).1 x).val + ((w i).2 y).val =
          ((w i).1 x).val + ((w i).2 v).val := congrFun he i
      exact if_pos (Fin.ext (Nat.add_left_cancel hi))
    exact (hs.not_ge (hc ▸ h₂ v hv)).elim
  by_cases hv : v = y
  · subst v
    have hc : costA w x u = 1 := by
      apply prod_eq_one
      intro i _
      have hi : ((w i).1 x).val + ((w i).2 y).val =
          ((w i).1 u).val + ((w i).2 y).val := congrFun he i
      exact if_pos (Fin.ext (Nat.add_right_cancel hi))
    exact (hs.not_ge (hc ▸ h₁ u hu)).elim
  rcases collision_cost hγ w x u y v he with h|h
  · exact (hs.not_ge (h.trans ht)).elim
  exact (hs.not_ge (h.trans (h₃ u v hu hv))).elim

theorem fail_score (γ : ℝ) (w : Book t α β) :
    ((lowScore γ w)ᶜ.card : ℝ) ≤ ∑ p, score γ w p := by
  have hc : ((lowScore γ w)ᶜ.card : ℝ) =
      ∑ p : α × β, if 1 ≤ score γ w p then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext p
    simp [lowScore]
  rw [hc]
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  split
  · assumption
  exact (tail_nonneg γ w x y).trans (score_lower γ w x y).1

open Lean in
run_cmd do
  for n in #[``lowScore, ``unique_sum, ``fail_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
