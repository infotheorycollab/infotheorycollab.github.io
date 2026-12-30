import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Survival
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Mixture
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def avg (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω

theorem avg_const (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [avg,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem avg_sum {α : Type} (S : Finset α) (f : Ω → α → ℝ) :
    avg (fun a => ∑ x ∈ S, f a x) = ∑ x ∈ S, avg (fun a => f a x) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem avg_le {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

theorem avg_add (f g : Ω → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib,add_div]

theorem avg_mul (c : ℝ) (f : Ω → ℝ) :
    avg (fun a => c*f a) = c*avg f := by
  unfold avg
  rw [← Finset.mul_sum,mul_div_assoc]

theorem avg_indicator (p : Ω → Prop) [DecidablePred p] (k : ℕ)
    (h : (∑ a, if p a then (1:ℕ) else 0) * k = Fintype.card Ω) :
    avg (fun a => if p a then (1:ℝ) else 0) = 1/k := by
  have h₁ : ((∑ a, if p a then (1:ℝ) else 0) * k : ℝ) = Fintype.card Ω := by
    exact_mod_cast h
  have hk : k ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact Fintype.card_ne_zero h.symm
  unfold avg
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by rw [one_mul,h₁])

open Lean in
run_cmd do
  for n in #[``avg, ``avg_const, ``avg_sum, ``avg_le, ``avg_add, ``avg_mul, ``avg_indicator] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
