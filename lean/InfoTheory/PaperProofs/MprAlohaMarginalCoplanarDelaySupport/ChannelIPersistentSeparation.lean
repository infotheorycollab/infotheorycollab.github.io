import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIActualRegion
import Lean.Util.CollectAxioms

/-! Channel I separates persistent optimality from the three convexity conditions. -/

open Set Finset unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem channelI_positive_marginals (q ε : I) (hq : 0 < (q : ℝ)) (hε : 0 < (ε : ℝ)) :
    (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2).StrictlyPositiveMarginals := by
  intro S i hi
  rw [channelI_actual_marginals, if_pos hi]
  split_ifs <;> positivity

theorem channelI_pair_parameters (q ε : I) (hq : 0 < (q : ℝ)) (hε : 0 < (ε : ℝ)) :
    let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let P := MarginalProfile.ofChannel C (channelI_positive_marginals q ε hq hε)
      (C.fullStochDom_imp_interferenceMonotone (channelI_full_stoch_dom q ε))
    ∀ i j : Fin 3, i ≠ j → P.D_pair i j = if i = 0 ∨ j = 0 then 1 + (ε : ℝ) else 2 := by
  intro C P i j hij
  have hq' : (q : ℝ) ≠ 0 := hq.ne'
  fin_cases i <;> fin_cases j <;>
    simp [P, C, MarginalProfile.D_pair, MarginalProfile.ofChannel, channelI_actual_marginals,
      hq', Finset.card_pair] at hij ⊢ <;> ring

private theorem channelI_pair_parameters_gt_one (q ε : I) (hq : 0 < (q : ℝ)) (hε : 0 < (ε : ℝ)) :
    let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let P := MarginalProfile.ofChannel C (channelI_positive_marginals q ε hq hε)
      (C.fullStochDom_imp_interferenceMonotone (channelI_full_stoch_dom q ε))
    ∀ i j : Fin 3, i ≠ j → 1 < P.D_pair i j := by
  intro C P i j hij
  rw [channelI_pair_parameters q ε hq hε i j hij]
  split <;> linarith only [hε]

/-- Theorem 3(2) for the actual PMF dynamics and closed operational regions. -/
theorem theorem3_part2_channelI_actual (q ε : I)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hε₀ : 0 < (ε : ℝ)) (hε₁ : (ε : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput) :
    let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
    let R := mprUnionRegion C mprBernoulliRateFamily
    let P := MarginalProfile.ofChannel C (channelI_positive_marginals q ε hq₀ hε₀)
      (C.fullStochDom_imp_interferenceMonotone (channelI_full_stoch_dom q ε))
    C.StrictlyPositiveMarginals ∧ (∀ i j : Fin 3, i ≠ j → 1 < P.D_pair i j) ∧
      R = mprFixedRegion C mprBernoulliRateFamily (fun _ => 1) ∧
      ¬ Convex ℝ R ∧ ¬ IsPolyhedron R ∧ R ≠ C.capacityRegion := by
  intro C R P
  obtain ⟨hF,hR⟩ := channelI_actual_regions q ε hq₀ hq₁ hε₁ hLoynes
  have hNC : ¬ Convex ℝ R := by
    change ¬ Convex ℝ (mprUnionRegion C mprBernoulliRateFamily)
    rw [hR]
    exact theorem3_part2_channelI_nonconvex hq₀ hq₁ hε₀ hε₁
  exact ⟨channelI_positive_marginals q ε hq₀ hε₀, channelI_pair_parameters_gt_one q ε hq₀ hε₀,
    hR.trans hF.symm, hNC, fun h => hNC (isPolyhedron_convex h),
    fun h => hNC (h.symm ▸ convex_capacityRegion C)⟩

open Lean Elab Command in
run_cmd do
  for n in [``channelI_pair_parameters, ``theorem3_part2_channelI_actual] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
