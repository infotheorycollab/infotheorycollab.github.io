import Mathlib.Analysis.Calculus.Deriv.Slope
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

/-! For a positive integer-valued law of finite mean the left derivative of the probability generating function at unity is the mean. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology

theorem RunLaw.endpoint_deriv {p : RunLaw} {μ : ℝ} (h : HasSum p.moment μ) :
    HasDerivWithinAt p.pgf μ (Set.Iio 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hw : ∀ᶠ s in 𝓝[<] (1:ℝ), 0 ≤ s ∧ s ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with s hs hs'
    exact ⟨le_of_lt hs',le_of_lt hs⟩
  have ht := at_one_limit p.tail_unit (p.tail_sum h)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hw
  refine ht.congr' ?_
  filter_upwards [hw,self_mem_nhdsWithin] with s hs hu
  change s < 1 at hu
  rw [id_eq,slope_def_field,p.at_one,eq_div_iff (sub_ne_zero.mpr hu.ne)]
  linarith [p.tail_transform hs.1 hu]

open Lean in
run_cmd do
  for nm in #[``RunLaw.endpoint_deriv] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
