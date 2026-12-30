import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Common
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Denominator
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem numerator (t : Weight) {B A : GroupPMF G} (hs : reflect B = B)
    (hb : B.HasFiniteEntropy) (ha : A.HasFiniteEntropy)
    (a : ℝ) (hpen : a*t.val^2 ≤ J ((mix t B A).conv (mix t B A))) :
    plus (mix t B A) - minus (mix t B A) ≤
      t.val^2*(plus A - minus A) + 2*exp (-a) := by
  have hm : (common t B A).HasFiniteEntropy :=
    mix_finite _ (hasFiniteEntropy_conv _ _ hb hb)
      (hasFiniteEntropy_conv _ _ hb (mix_finite half ha (reflect_finite ha)))
  have h₁ := hasFiniteEntropy_conv A A ha ha
  have h₂ := hasFiniteEntropy_conv A (reflect A) ha (reflect_finite ha)
  have h₃ := entropy_mix_le (both t) hm (mix_finite half h₁ (reflect_finite h₁))
  have h₄ := entropy_mix_ge (both t) hm h₂
  rw [← sum_mix t A hs] at h₃
  rw [← difference_mix t A hs] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (J_bounds h₁).2 (sq_nonneg t.val)
  have h₆ := bin_gain (both t) a
  unfold plus minus
  unfold J at h₅ hpen
  simp only [both] at h₃ h₄ h₆
  linarith only [h₃,h₄,h₅,h₆,hpen]

open Lean in
run_cmd do
  for n in #[``numerator] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
