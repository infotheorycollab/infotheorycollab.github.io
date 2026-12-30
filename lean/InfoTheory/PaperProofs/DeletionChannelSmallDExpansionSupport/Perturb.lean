import Mathlib.Tactic.Abel
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Resolvent

/-! A direct telescoping alternative to the insertion series in Lemma 2.
Take the alphabet matrices to be twice the original stochastic transfers.
Prefixing an unperturbed word keeps all contiguous products bounded. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {A : Type*} [NormedRing A]

def transfer (Q : Bool → A) (w : List Bool) := (w.map Q).prod

theorem prefix_perturbation {Q : Bool → A} {M : ℕ} {C : A} {ε : ℝ}
    (hq : ∀ w : List Bool, w.length ≤ M → ‖transfer Q w‖ ≤ 2)
    (hc : ‖C-1‖ ≤ ε) (hs : 6 * M * ε ≤ 1)
    (u w : List Bool) (hw : u.length + w.length ≤ M) :
    ‖transfer Q u * (transfer (fun a => C * Q a) w - transfer Q w)‖ ≤ 6 * w.length * ε := by
  have he := le_trans (norm_nonneg _) hc
  induction w generalizing u with
  | nil => simp [transfer]
  | cons a w ih =>
    simp only [List.length_cons] at hw ⊢
    have h₁ := ih [a] (by simp; omega)
    have h₂ := ih (u ++ [a]) (by simp; omega)
    have h₃ := hq (a :: w) (by simp; omega)
    have h₄ := hq u (by omega)
    let T := transfer (fun a => C * Q a) w
    let U := transfer Q u
    let V := transfer Q w
    have he' : 6 * (w.length : ℝ) * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (w.length : ℝ) ≤ M by exact_mod_cast (show w.length ≤ M by omega))
        (by norm_num : (0:ℝ) ≤ 6)) he).trans hs
    have hqa : transfer Q [a] = Q a := by simp [transfer]
    have hqu : transfer Q (u ++ [a]) = U * Q a := by simp [U, transfer]
    rw [hqa] at h₁
    rw [hqu] at h₂
    change ‖Q a * V‖ ≤ 2 at h₃
    have ht : ‖Q a * T‖ ≤ 3 := by
      have h := norm_add_le (Q a * (T - V)) (Q a * V)
      rw [mul_sub, sub_add_cancel] at h
      change ‖Q a * (T - V)‖ ≤ _ at h₁
      rw [mul_sub] at h₁
      linarith
    have hp : ‖U * (C-1) * (Q a * T)‖ ≤ 2 * ε * 3 := by
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul h₄ hc (norm_nonneg _) (by norm_num)))
        ht (norm_nonneg _) (by positivity))
    change ‖U * (C * Q a * T - Q a * V)‖ ≤ _
    have hid : U * (C * Q a * T - Q a * V) =
        U * (C-1) * (Q a * T) + U * Q a * (T-V) := by
      simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      abel
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    push_cast
    change ‖U * Q a * (T-V)‖ ≤ _ at h₂
    linarith

open Lean in
run_cmd do
  for nm in #[``prefix_perturbation] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
