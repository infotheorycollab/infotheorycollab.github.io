import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SpikeVariation
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ConditionalGap
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Components
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def rate (q : Weight) := 2*(1-2*q.val)^2/(q.val*(2-q.val))

theorem penalty (q : Weight) (hq : 0 < q.val) (hhalf : q.val < 1/2)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) :
    rate q * (q.val*(asym R).val)^2 ≤ J ((spike q R).conv (spike q R)) := by
  let S := (spike q R).conv (spike q R)
  let d := (asym R).val
  let u := 2*(1-2*q.val)*d/(2-q.val)
  have h₁ : 0 < 2-q.val := by linarith
  have h₂ : 0 ≤ u :=
    div_nonneg (mul_nonneg (by linarith) (asym R).property.1) h₁.le
  have h₃ : 2*q.val*(1-2*q.val)*d ≤ S.tvDist (reflect S) := by
    have ht : (R.conv R).tvDist (reflect (R.conv R)) ≤ 2*d := by
      obtain ⟨B,A,hs,h⟩ := split_law R
      have hh := tv_sums (asym R) A hs
      rw [← h] at hh
      exact hh
    have hm := tv_spike q R
    change 2*q.val*(1-q.val)*d ≤ S.tvDist (reflect S) + _ at hm
    linarith only [hm,mul_le_mul_of_nonneg_left ht (sq_nonneg q.val)]
  have hf : (spike q R).HasFiniteEntropy := mix_finite q origin_finite hr
  have hg := conditional_gap (P := S) (hasFiniteEntropy_conv _ _ hf hf) u
  have ho : 1-S.pmf 0 ≤ q.val*(2-q.val) := spike_outside _ _
  have he : rate q * (q.val*d)^2 =
      u*(2*q.val*(1-2*q.val)*d) - u^2/2*(q.val*(2-q.val)) := by
    unfold rate u
    field_simp
    ring
  exact he.le.trans ((sub_le_sub (mul_le_mul_of_nonneg_left h₃ h₂)
    (mul_le_mul_of_nonneg_left ho (by positivity))).trans hg)

open Lean in
run_cmd do
  for n in #[``rate, ``penalty] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
