import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.UpperGain
import Mathlib.Analysis.SpecialFunctions.Exp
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

/-- Positive atom deficits tending to zero. -/
def near : Filter Weight := comap (fun q : Weight => q.val) (𝓝[>] (0:ℝ))

theorem near_val : Tendsto (fun q : Weight => q.val) near (𝓝[>] (0:ℝ)) :=
  tendsto_comap

theorem near_zero : Tendsto (fun q : Weight => q.val) near (𝓝 0) :=
  near_val.mono_right nhdsWithin_le_nhds

theorem near_pos : ∀ᶠ q in near, 0 < q.val :=
  near_val.eventually self_mem_nhdsWithin

theorem ell_top : Tendsto ell near atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp near_val)

theorem decay (n : ℕ) : Tendsto (fun q : Weight => q.val*(ell q)^n) near (𝓝 0) := by
  apply Tendsto.congr' _ ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ell_top)
  filter_upwards [near_pos] with q hq
  simp only [Function.comp_apply,ell,neg_neg,exp_log hq,mul_comm]

theorem eventually_tiny : ∀ᶠ q in near, Tiny q := by
  filter_upwards [near_pos,near_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    ell_top.eventually (eventually_ge_atTop 100),(decay 2).eventually (gt_mem_nhds zero_lt_one)]
      with q hp hk hl hs
  exact ⟨hp,hk.le,hl,hs.le⟩

theorem mass_zero : Tendsto massLimit near (𝓝 0) := by
  unfold massLimit
  simpa only [massLimit,← mul_assoc,mul_zero] using (decay 2).const_mul 20

theorem cost_zero : Tendsto costError near (𝓝 0) := by
  have h := ((near_zero.const_mul 8).add ((decay 3).const_mul 200)).add (mass_zero.const_mul 3)
  simp only [mul_zero,zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by simp only [costError,massLimit]; ring

theorem relative_log : Tendsto (fun q => log (ell q) / ell q) near (𝓝 0) := by
  apply Tendsto.congr' _ ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_log_atTop.comp ell_top))
  filter_upwards [eventually_tiny] with q h
  simp [exp_neg,exp_log h.lp,div_eq_mul_inv]

open Lean in
run_cmd do
  for n in #[``near, ``near_val, ``near_zero, ``near_pos, ``ell_top, ``decay, ``eventually_tiny, ``mass_zero, ``cost_zero, ``relative_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
