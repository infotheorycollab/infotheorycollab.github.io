import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.OrbitBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeBounds
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem fiber_size {γ : Type} (hn : 0 < n) (S : Finset γ) (f : γ → Fin n → β)
    (h : ∀ σ : Equiv.Perm (Fin n), ∃ g : γ → γ, Function.Injective g ∧
      ∀ x ∈ S, g x ∈ S ∧ f (g x) = f x ∘ σ) (z : Fin n → β)
    {u : ℝ} (hu : u ≤ nats (empiricalType hn z)) :
    ((S.filter fun x => f x = z).card:ℝ) ≤ S.card * (poly β n / exp (n*u)) := by
  have hl := type_lower hn (show empiricalType hn z ∈ typesSet β hn from
    Finset.mem_image_of_mem _ (Finset.mem_univ z))
  have h₁ : exp (n*u) / poly β n ≤ ((typeClass hn (empiricalType hn z)).card:ℝ) :=
    le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu
      (by positivity))) (poly_pos β n).le) hl
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (S.filter fun x => f x = z).card)
  have h₃ := h₂.trans (show _ ≤ (S.card:ℝ) by exact_mod_cast orbit_bound hn S f h z)
  rw [div_mul_eq_mul_div,div_le_iff₀ (poly_pos β n),mul_comm] at h₃
  rwa [← mul_div_assoc,le_div_iff₀ (exp_pos _)]

open Lean in
run_cmd do
  for n in #[``fiber_size] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
