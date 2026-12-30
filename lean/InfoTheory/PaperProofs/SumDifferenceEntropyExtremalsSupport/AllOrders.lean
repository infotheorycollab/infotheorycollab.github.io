import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FirstError
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Denominator
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Quasi
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def lead (L m j : ℝ) := 2*j/(L+m+1-2*log 2+2*j)

theorem all_orders (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) :
    0 < minus (spike q R) ∧
    |(1-rho (spike q R)) - lead (-log q.val) R.entropy (J R)| ≤ 108*q.val := by
  obtain ⟨hd,hn,hx,hy⟩ := tail_decomposition q hr hz
  have ha : minus R ∈ Set.Icc 0 R.entropy := ⟨minus_nonneg hr,increment_top false hr⟩
  have hb : plus R ∈ Set.Icc 0 R.entropy :=
    ⟨sub_nonneg.mpr (entropy_conv_ge_left _ _ hr hr),plus_le hr⟩
  obtain ⟨hp,he⟩ := fraction_error h k (quarter_log h k) R.entropy_nonneg (J_bounds hr)
    ha hb (show errorTerm q R (reflect R) ∈ _ from ⟨hx.1,hx.2.trans (bin_square h k)⟩)
    (show errorTerm q R R ∈ _ from ⟨hy.1,hy.2.trans (bin_square h k)⟩)
    (quarter_F q h k) (F_range q h k) hd hn
  rw [sub_div,div_self hp.ne'] at he
  exact ⟨hp,he⟩

theorem lead_le {L m j : ℝ} (hl : 2*log 2 ≤ L) (hm : 0 ≤ m)
    (hj : j ∈ Set.Icc 0 (log 2)) : lead L m j ≤ 2*log 2/(L+1) := by
  have h₁ : 0 < L+m+1-2*log 2+2*j := by linarith [hj.1]
  have h₂ : 0 < L+1 := by linarith [log_two_gt_d9]
  rw [lead,div_le_div_iff₀ h₁ h₂]
  linarith only [mul_le_mul_of_nonneg_right hj.2 (by linarith : 0 ≤ L+1-2*log 2),
    mul_nonneg hm (by linarith [log_two_gt_d9] : 0 ≤ log 2)]

open Lean in
run_cmd do
  for n in #[``lead, ``all_orders, ``lead_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
