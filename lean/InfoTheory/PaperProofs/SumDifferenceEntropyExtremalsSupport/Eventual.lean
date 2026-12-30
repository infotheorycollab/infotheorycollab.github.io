import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Dominate
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tuning
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open Filter

def Window (r : ℝ) (n N : ℕ) := exp (n*r) ≤ N ∧ (N:ℝ) ≤ exp (n*r)*exp r

theorem eventually_tuned (D : ℤ) (hd : 0 ≤ D) (α β : Type) [Fintype α] [Fintype β]
    {r l u δ : ℝ} (hr : 0 < r) (hl : r < l) (hu : r < u) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, Window r n N →
      Tuned D n N l u δ (poly α n) (poly β n) (poly (α × α) n) (n+1) := by
  have hD : 0 ≤ thresholdD D := by
    unfold thresholdD
    positivity
  filter_upwards [eventually_ge_atTop 7, eventually_exp hr 4 0,
    eventually_exp hr (2*D) 0, eventually_exp hr 12 5,
    eventually_compare hl (thresholdD D*8*exp r) (Fintype.card α),
    eventually_exp hδ 12 (5+Fintype.card (α × α)+Fintype.card α*2),
    eventually_compare hu (96*exp r) (5+Fintype.card β)] with n hn h₁ h₂ h₃ h₄ h₅ h₆
  intro N hN
  obtain ⟨hL,hU⟩ := hN
  simp only [pow_zero,mul_one] at h₁ h₂
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨poly_pos _ _,poly_pos _ _,by linarith,h₁.trans hL,by linarith,?_,by linarith,?_,?_⟩
  · apply le_trans _ h₄
    unfold poly
    have h := mul_le_mul_of_nonneg_left hU
      (by positivity : 0 ≤ thresholdD D*8*((n:ℝ)+1)^Fintype.card α)
    linarith only [h]
  · unfold poly
    rw [pow_add,pow_add,pow_mul] at h₅
    linarith only [h₅]
  apply le_trans _ h₆
  unfold poly
  rw [pow_add]
  have h := mul_le_mul_of_nonneg_left hU
    (by positivity : 0 ≤ 96*((n:ℝ)+1)^5*((n:ℝ)+1)^Fintype.card β)
  linarith only [h]

open Lean in
run_cmd do
  for n in #[``Window, ``eventually_tuned] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
