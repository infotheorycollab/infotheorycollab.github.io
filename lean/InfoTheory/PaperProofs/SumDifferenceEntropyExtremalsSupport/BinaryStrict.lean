import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Improvement
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Transfer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology


theorem binary_ratio (q : Weight) (P : GroupPMF ℤ) (a b : ℤ) (hab : b ≠ a)
    (ha : P.pmf a = 1-q.val) (hb : P.pmf b = q.val)
    (hz : ∀ x, x ≠ a → x ≠ b → P.pmf x = 0) : rho P = rho (P₂ q) := by
  let f : ℤ →+ ℤ := ⟨⟨fun x => (b-a)*x,mul_zero _⟩,mul_add _⟩
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (sub_ne_zero.mpr hab) h
  have he : shift a P = (P₂ q).map f := by
    apply GroupPMF.ext
    intro x
    change P.pmf (x+a) = _
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hx
      rw [embed_at hf]
      by_cases h : y = 0
      · subst y
        norm_num [map_zero,ha,P₂,spike,mix,dirac]
      by_cases k : y = 1
      · subst y
        norm_num [f,hb,P₂,spike,mix,dirac]
      have h₁ : f y + a ≠ a := by simpa using hf.ne h
      have h₂ : f y + a ≠ b := by
        have ht := hf.ne k
        rw [show f 1 = b-a from mul_one _] at ht
        exact fun e => ht (eq_sub_of_add_eq e)
      simp [hz _ h₁ h₂,P₂,spike,mix,dirac,h,k]
    rw [embed_off (f := f) _ hx]
    apply hz
    · exact fun e => hx ⟨0, by rw [map_zero]; exact (add_right_cancel (e.trans (zero_add a).symm)).symm⟩
    · exact fun e => hx ⟨1, (mul_one _).trans (eq_sub_of_add_eq e).symm⟩
  rw [← shift_ratio a P,he,rho,rho,embed_plus hf,embed_minus hf]

theorem binary_suboptimal : ∀ᶠ q in near, AtMass q (P₃ q) ∧
    ∀ (P : GroupPMF ℤ) (a b : ℤ), b ≠ a → P.pmf a = 1-q.val → P.pmf b = q.val →
      (∀ x, x ≠ a → x ≠ b → P.pmf x = 0) → rho (P₃ q) < rho P := by
  filter_upwards [eventually_tiny,strictly_improves] with q H h
  refine ⟨quarter_max q H.quarter (three_finite q) (three_zero q),?_⟩
  intro P a b hab ha hb hz
  rwa [binary_ratio q P a b hab ha hb hz]

open Lean in
run_cmd do
  for n in #[``binary_ratio, ``binary_suboptimal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
