import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Price
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ScaleD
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

theorem uniform_gain {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in near, ∀ R : GroupPMF ℤ, R.HasFiniteEntropy → R.pmf 0 = 0 →
      gain q R ≤ q.val^2*(log 2 + ε) := by
  obtain ⟨u,v,hu,hv,h,h₁,h₂⟩ := prices (half_pos he)
  filter_upwards [eventually_tiny,mass_zero.eventually (gt_mem_nhds zero_lt_one),
    price_limit.eventually (lt_mem_nhds h₁),cost_zero.eventually (gt_mem_nhds (half_pos he))]
    with q H hm ht hc
  intro R hr hz
  by_cases hg : 0 ≤ gain q R
  · exact (upper_gain H hr hz hg hm hu hv h ht.le).trans
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  exact (le_of_not_ge hg).trans (mul_nonneg (sq_nonneg _)
    (add_nonneg (log_nonneg (by norm_num)) he.le))

theorem uniform_ratio {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in near, ∀ r ∈ spectrum ℤ q,
      (1-r-slope q)*ell q/q.val ≤ log 2 + ε := by
  have hb : 0 < log 2 + ε := by linarith [log_two_gt_d9]
  filter_upwards [eventually_tiny,uniform_gain (half_pos he),
    ell_top.eventually (eventually_ge_atTop (4*(log 2+ε)/(ε/2)))] with q H h hL
  rintro r ⟨P,hp,rfl⟩
  obtain ⟨R,hr,hz,heq⟩ := centered_ratio q H.pos hp
  rw [heq,div_le_iff₀ H.pos]
  have hd := (all_orders q H.pos H.quarter hr hz).1
  apply le_of_mul_le_mul_right _ hd
  have hu := h R hr hz
  unfold gain at hu
  have hl := (div_le_iff₀ (half_pos he)).mp hL
  linarith only [mul_le_mul_of_nonneg_right hu H.lp.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg q.val),
    mul_le_mul_of_nonneg_left (scale_D H hr hz).1 (mul_nonneg hb.le H.pos.le)]

open Lean in
run_cmd do
  for n in #[``uniform_gain, ``uniform_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
