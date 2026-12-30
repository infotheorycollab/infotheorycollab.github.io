import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OptimalFlowSecants
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Regularity

/-! Absolute convergence allows the derivative column sums to be
rearranged into the incoming-minus-outgoing secant jumps. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The magnitude of the derivative of the survival probability at a slot. -/
def survivalDerivativeMagnitude (q : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * (1 - q) ^ (j - 1)

set_option maxHeartbeats 1000000 in
/-- Regroup the optimal Lagrangian derivative by destinations and sources.
Absolute summability is required for each of the two edge series. -/
theorem DAGFlow.tsum_optimal_lagrangianColumnSlope_eq_secantJump {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (V : ℕ → ℝ)
    (hTight : ∀ i j, i < j → 0 < F.pi i j →
      edgeSlack q V (zPotential (capNats q) F.outP) i j = 0)
    (hIncoming : Summable (fun p : ℕ × ℕ => F.pi p.2 p.1 *
      survivalDerivativeMagnitude q p.1 * secantSlope q V p.2 p.1))
    (hOutgoing : Summable (fun p : ℕ × ℕ => F.pi p.2 p.1 *
      survivalDerivativeMagnitude q p.2 * secantSlope q V p.2 p.1))
    (hP : 0 < F.outP 1)
    (hJump : ∀ i j k, i < j → j < k → aParam q ≤ secantSlope q V i j - secantSlope q V j k) :
    (∑' j, F.lagrangianColumnSlope (capNats q) q j) = secantJumpDerivSum q F V ∧
    aParam q * (∑' j, survivalDerivativeMagnitude q j * F.rho j) ≤ secantJumpDerivSum q F V ∧
    0 < aParam q * ∑' j, survivalDerivativeMagnitude q j * F.rho j := by
  let A (j i : ℕ) := F.pi i j * survivalDerivativeMagnitude q j * secantSlope q V i j
  let B (j i : ℕ) := F.pi i j * survivalDerivativeMagnitude q i * secantSlope q V i j
  have hA (j : ℕ) : (∑' i, A j i) = ∑ i ∈ Finset.range j, A j i :=
    tsum_eq_sum (fun i hi => by simp only [A, F.upper i j (by simpa using hi), zero_mul])
  have hB (j : ℕ) : (∑' i, B j i) = ∑ i ∈ Finset.range j, B j i :=
    tsum_eq_sum (fun i hi => by simp only [B, F.upper i j (by simpa using hi), zero_mul])
  have hColumn (j : ℕ) :
      F.lagrangianColumnSlope (capNats q) q j = (∑' i, A j i) - ∑' i, B j i := by
    rw [F.optimal_lagrangianColumnSlope hq0 hq1 V hTight, hA, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold A B survivalDerivativeMagnitude
    ring
  have hIncomingFactor (j : ℕ) :
      (∑' i, A j i) = survivalDerivativeMagnitude q j *
        ∑ i ∈ Finset.range j, F.pi i j * secantSlope q V i j := by
    rw [hA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A
    ring
  have hOutgoingFactor (j : ℕ) :
      (∑' k, B k j) = survivalDerivativeMagnitude q j *
        ∑' k, F.pi j k * secantSlope q V j k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold B
    ring
  have hRow (j : ℕ) (hj : 1 ≤ j) : Summable (fun k : ℕ => F.pi j k * secantSlope q V j k) := by
    have hd : survivalDerivativeMagnitude q j ≠ 0 :=
      (mul_pos (by exact_mod_cast (show 0 < j by omega))
        (pow_pos (sub_pos.mpr hq1) _)).ne'
    refine ((hOutgoing.prod_symm.prod_factor j).mul_left (survivalDerivativeMagnitude q j)⁻¹).congr ?_
    intro k
    change (survivalDerivativeMagnitude q j)⁻¹ * B k j = _
    unfold B
    field_simp [hd] <;> ring
  have hTerms : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ (j - 1) *
      ((∑ i ∈ Finset.range j, F.pi i j * secantSlope q V i j) -
        ∑' k, F.pi j k * secantSlope q V j k)) := by
    refine (hIncoming.prod.sub hOutgoing.prod_symm.prod).congr ?_
    intro j
    change (∑' i, A j i) - (∑' k, B k j) = _
    simp only [hIncomingFactor, hOutgoingFactor, ← mul_sub, survivalDerivativeMagnitude]
  refine ⟨?_, theorem2_secant_jump_inequality hq0 hq1 F V hP hJump hRow hTerms⟩
  calc
    _ = ∑' j, ((∑' i, A j i) - (∑' i, B j i)) := tsum_congr hColumn
    _ = (∑' j, ∑' i, A j i) - ∑' j, ∑' i, B j i :=
      hIncoming.prod.tsum_sub hOutgoing.prod
    _ = (∑' j, ∑' i, A j i) - ∑' j, ∑' k, B k j :=
      congrArg (fun y : ℝ => (∑' j, ∑' i, A j i) - y) (hOutgoing.tsum_comm (f := B)).symm
    _ = ∑' j, ((∑' i, A j i) - (∑' k, B k j)) :=
      (hIncoming.prod.tsum_sub hOutgoing.prod_symm.prod).symm
    _ = secantJumpDerivSum q F V := by
      unfold secantJumpDerivSum
      apply tsum_congr
      intro j
      simp only [hIncomingFactor, hOutgoingFactor, ← mul_sub, survivalDerivativeMagnitude]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.tsum_optimal_lagrangianColumnSlope_eq_secantJump
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.tsum_optimal_lagrangianColumnSlope_eq_secantJump depends on disallowed axioms: {extra}"
