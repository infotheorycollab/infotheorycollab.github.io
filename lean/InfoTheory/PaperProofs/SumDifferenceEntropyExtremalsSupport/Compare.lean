import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem compare_gap (q d : Weight) {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    (1-q.val*K G) * ((q.val*d.val)^2*(plus P-minus P)) ≤
    q.val*K G * (q.val*(1-q.val)*d.val*P.entropy + (q.val*d.val)^2*minus P) := by
  have h₀ := (K_bounds (G := G)).1
  have h₁ := mul_le_mul_of_nonneg_left (excess hp) (sq_nonneg (q.val*d.val))
  have h₂ := mul_le_mul_of_nonneg_left (plus_le hp)
    (mul_nonneg (mul_nonneg (sq_nonneg (q.val*d.val)) h₀) (sub_nonneg.mpr q.property.2))
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg q.val) d.property.1) (sub_nonneg.mpr d.property.2))
    (sub_nonneg.mpr q.property.2)) h₀) P.entropy_nonneg
  linarith only [h₁,h₂,h₃]

theorem strict_ratio {P : GroupPMF G} (hp : P.HasFiniteEntropy) {u : ℝ}
    (hu : 0 < u) (h : u*(plus P-minus P) < (1-u)*minus P) : rho P < 1/u := by
  have h₀ : 0 < minus P := by
    rcases (minus_nonneg hp).eq_or_lt with he|he
    · have ha : 0 ≤ plus P := sub_nonneg.mpr (entropy_conv_ge_left _ _ hp hp)
      rw [← he,mul_zero,sub_zero] at h
      exact False.elim (h.not_ge (mul_nonneg hu.le ha))
    exact he
  unfold rho
  rw [div_lt_div_iff₀ h₀ hu]
  linarith

open Lean in
run_cmd do
  for n in #[``compare_gap, ``strict_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
