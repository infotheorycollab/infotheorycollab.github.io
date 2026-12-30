import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CapacityDifferentiability
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.SecantSeriesSummability

/-! The printed differentiability and strict monotonicity theorem for the
timing capacity, with its exact secant-jump derivative. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Theorem 2. The timing capacity in nats is continuously differentiable
on the open arrival-parameter interval. For every optimizing flow the
derivative is the stated secant-jump series divided by its mean, with
the printed strict lower bound. In bits, the derivative is also positive. -/
theorem theorem2_capacity_regularity :
    ContDiffOn ℝ 1 capNats (Set.Ioo 0 1) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ F : DAGFlow q, F.FiniteMean → F.rate = capNats q →
        let V := bellmanV q (zPotential (capNats q) F.outP)
        deriv capNats q * F.mean = secantJumpDerivSum q F V ∧
        aParam q * (∑' j, survivalDerivativeMagnitude q j * F.rho j) ≤ secantJumpDerivSum q F V ∧
        0 < aParam q * (∑' j, survivalDerivativeMagnitude q j * F.rho j) ∧
        0 < deriv capBits q := by
  refine ⟨fun q hq => (capNats_contDiffAt_and_hasDerivAt hq.1 hq.2).1.contDiffWithinAt, ?_⟩
  intro q hq F hF hOpt V
  have hMean : 0 < F.mean := zero_lt_one.trans_le ((F.toDistN hq.1 hq.2).mean_ge_one hF)
  have hLag : lagrangian q F = 0 := sub_eq_zero.mpr ((div_eq_iff hMean.ne').mp hOpt)
  obtain ⟨P, _, _, hUnique, hPos, _, _, _, _, _, _, _, _, hTight, _, _, hJump, _⟩ :=
    lemma1_optimal_bellman_potential hq.1 hq.2
  have hp : F.outP = P.outP := funext (hUnique F hF hLag)
  have hTightF : ∀ i j, i < j → 0 < F.pi i j →
      edgeSlack q V (zPotential (capNats q) F.outP) i j = 0 := by
    simpa only [V, hp] using hTight F hF hLag
  have hJumpF : ∀ i j k, i < j → j < k → aParam q ≤ secantSlope q V i j - secantSlope q V j k := by
    simpa only [V, hp] using hJump
  have hP1 : 0 < F.outP 1 := by rw [hp]; exact hPos 1 le_rfl
  obtain ⟨a, b, K, B, d, _, haq, hqb, _, hK, _, hd, hUniform⟩ :=
    exists_optimalFlow_local_output_bounds hq.1 hq.2
  have hBounds (j : ℕ) (hj : 1 ≤ j) :
      K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ F.outP j ∧ F.outP j ≤ K * Real.exp (-d * (j : ℝ)) :=
    hUniform ⟨haq.le, hqb.le⟩ ⟨haq.le, hqb.le⟩ F hF hOpt j hj
  obtain ⟨hIn, hOut⟩ := F.optimal_secantSeries_summable hq.1 hq.2 V hTightF hK hd hBounds
  obtain ⟨hEq, hLower, hStrict⟩ :=
    F.tsum_optimal_lagrangianColumnSlope_eq_secantJump hq.1 hq.2 V hTightF hIn hOut hP1 hJumpF
  have hD := (capNats_contDiffAt_and_hasDerivAt hq.1 hq.2).2 F hF hOpt
  have hIdentity : deriv capNats q * F.mean = secantJumpDerivSum q F V := by
    rw [hD.deriv]
    change ((∑' j, F.lagrangianColumnSlope F.rate q j) / F.mean) * F.mean = _
    rw [hOpt, div_mul_cancel₀ _ hMean.ne', hEq]
  have hPositive : 0 < deriv capNats q := by
    by_contra! h
    have hProd := mul_nonpos_of_nonpos_of_nonneg h hMean.le
    rw [hIdentity] at hProd
    exact (not_lt_of_ge hProd) (hStrict.trans_le hLower)
  have hDBits := hD.div_const (Real.log 2)
  have hBits : HasDerivAt capBits (F.rateSlope q / Real.log 2) q := hDBits
  refine ⟨hIdentity, hLower, hStrict, ?_⟩
  rw [hBits.deriv, ← hD.deriv]
  exact div_pos hPositive (Real.log_pos (by norm_num))

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``theorem2_capacity_regularity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "theorem2_capacity_regularity depends on disallowed axioms: {extra}"
