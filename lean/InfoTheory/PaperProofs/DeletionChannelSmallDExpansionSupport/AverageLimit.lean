import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Empirical

/-! A coordinatewise limit of empirical averages is stationary, even
when the input varies with the length of the average. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

theorem advance_one (p : Law) (w : List Bool) :
    advance p 1 w = p (false::w) + p (true::w) := by
  unfold advance
  rw [sum_cons 0 (fun z => p (z ++ w))]
  simp [Word]

theorem empirical_difference (p : Law) (w : List Bool) (N : ℕ) :
    empirical p N (false::w) + empirical p N (true::w) - empirical p N w =
      (N:ℝ)⁻¹ * (advance p N w - p w) := by
  simp only [empirical,← sum_add_distrib,← sum_sub_distrib,← mul_add,← mul_sub,
    ← advance_one,← advance_add,← mul_sum]
  rw [sum_range_sub (fun i => advance p i w),advance_zero]

theorem empirical_stationary {p : ℕ → Law} {q : Law} {N : ℕ → ℕ}
    (hp : ∀ i, Process (p i)) (hn : Tendsto N atTop atTop)
    (hq : Tendsto (fun i => empirical (p i) (N i)) atTop (𝓝 q)) (w : List Bool) :
    q (false::w) + q (true::w) = q w := by
  have ht := tendsto_pi_nhds.mp hq
  have hf := ((ht (false::w)).add (ht (true::w))).sub (ht w)
  have hg : Tendsto (fun i => empirical (p i) (N i) (false::w) +
      empirical (p i) (N i) (true::w) - empirical (p i) (N i) w) atTop (𝓝 0) := by
    have hu := (tendsto_natCast_atTop_atTop.comp hn :
      Tendsto (fun i => (N i:ℝ)) atTop atTop).inv_tendsto_atTop
    have hl := hu.neg
    rw [neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro i
      simp only [empirical_difference,Pi.inv_apply,Function.comp_apply]
      have hh : -1 ≤ advance (p i) (N i) w - p i w := by
        linarith [(hp i).le_one w,((hp i).move (N i)).nn w]
      simpa using mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (N i:ℝ)⁻¹)
    · intro i
      simp only [empirical_difference,Pi.inv_apply,Function.comp_apply]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [(hp i).nn w,((hp i).move (N i)).le_one w])
  exact sub_eq_zero.mp (tendsto_nhds_unique hf hg)

open Lean in
run_cmd do
  for nm in #[``advance_one,``empirical_difference,``empirical_stationary] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
