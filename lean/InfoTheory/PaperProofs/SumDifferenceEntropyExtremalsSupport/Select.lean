import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SecondMoment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem exists_avg_le (f : Ω → ℝ) : ∃ x, f x ≤ avg f := by
  by_contra! h
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => h x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,avg,
    mul_div_cancel₀ _ (by positivity : (Fintype.card Ω:ℝ) ≠ 0)] at ht
  exact lt_irrefl _ ht

theorem choose_four (f g h r : Ω → ℝ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hr : ∀ x, 0 ≤ r x)
    (h₁ : avg f ≤ a) (h₂ : avg g ≤ b) (h₃ : avg h ≤ c) (h₄ : avg r ≤ d) :
    ∃ x, f x ≤ 4*a ∧ g x ≤ 4*b ∧ h x ≤ 4*c ∧ r x ≤ 4*d := by
  obtain ⟨x,hx⟩ := exists_avg_le (fun x => a⁻¹*f x + b⁻¹*g x + c⁻¹*h x + d⁻¹*r x)
  simp only [avg_add,avg_mul] at hx
  have hu (y z : ℝ) (hz : 0 < z) (hy : y ≤ z) : z⁻¹*y ≤ 1 := by
    rw [inv_mul_le_iff₀ hz,mul_one]
    exact hy
  have hv (y z : ℝ) (hz : 0 < z) (hy : z⁻¹*y ≤ 4) : y ≤ 4*z := by
    rwa [inv_mul_le_iff₀ hz,mul_comm] at hy
  have ha' := mul_nonneg (inv_nonneg.mpr ha.le) (hf x)
  have hb' := mul_nonneg (inv_nonneg.mpr hb.le) (hg x)
  have hc' := mul_nonneg (inv_nonneg.mpr hc.le) (hh x)
  have hd' := mul_nonneg (inv_nonneg.mpr hd.le) (hr x)
  refine ⟨x,hv _ _ ha ?_,hv _ _ hb ?_,hv _ _ hc ?_,hv _ _ hd ?_⟩ <;>
    linarith only [ha',hb',hc',hd',hx,hu _ _ ha h₁,hu _ _ hb h₂,hu _ _ hc h₃,hu _ _ hd h₄]

open Lean in
run_cmd do
  for n in #[``exists_avg_le, ``choose_four] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
