import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeOrbit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem orbit_bound {γ : Type} (hn : 0 < n) (S : Finset γ) (f : γ → Fin n → β)
    (h : ∀ σ : Equiv.Perm (Fin n), ∃ g : γ → γ, Function.Injective g ∧
      ∀ x ∈ S, g x ∈ S ∧ f (g x) = f x ∘ σ) (z : Fin n → β) :
    (typeClass hn (empiricalType hn z)).card * (S.filter fun x => f x = z).card ≤ S.card := by
  let T := typeClass hn (empiricalType hn z)
  have hc (y : Fin n → β) (hy : y ∈ T) :
      (S.filter fun x => f x = z).card ≤ (S.filter fun x => f x = y).card := by
    have he : empiricalType hn y = empiricalType hn z := (Finset.mem_filter.mp hy).2
    obtain ⟨σ,hσ⟩ := type_orbit hn he
    obtain ⟨g,hg,hu⟩ := h σ
    refine Finset.card_le_card_of_injOn g ?_ hg.injOn
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hg,he⟩ := hu x hx
    exact Finset.mem_filter.mpr ⟨hg,by rw [he,hx']; exact funext hσ⟩
  have h₁ := Finset.sum_le_sum hc
  rw [Finset.sum_const,smul_eq_mul] at h₁
  apply h₁.trans
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact le_trans (Finset.sum_le_sum (s := S) (g := fun _ => 1) (fun x _ => by
    simp [Finset.sum_ite_eq]; split <;> simp)) (by simp)

open Lean in
run_cmd do
  for n in #[``orbit_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
