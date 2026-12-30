import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OptimalSecantSeries
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowLagrangianDomination
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowParameterLimits

/-! Each endpoint contribution to the secant derivative is absolutely
summable by the same local exponential output estimates. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private theorem survivalDerivativeMagnitude_le_edgeWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {i n j : ℕ} (hij : i < j) (hin : i ≤ n) (hnj : n ≤ j) :
    survivalDerivativeMagnitude q n ≤ (1 / (q * (1 - q))) * (j : ℝ) * edgeWeight q i j := by
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have hScale := mul_pos hq0 hr
  have hw : q * (1 - q) ^ i ≤ edgeWeight q i j := by
    calc
      _ = xGrid q i - xGrid q (i + 1) := by unfold xGrid; rw [pow_succ]; ring
      _ ≤ _ := sub_le_sub_left ((xGrid_strictAnti hq0 hq1).antitone (by omega)) _
  have hEdge : q * (1 - q) ^ n ≤ edgeWeight q i j :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le (by linarith) hin) hq0.le).trans hw
  have hWeight : survivalDerivativeMagnitude q n * (q * (1 - q)) =
      (n : ℝ) * (q * (1 - q) ^ n) := by
    cases n with
    | zero => simp [survivalDerivativeMagnitude]
    | succ k => simp only [survivalDerivativeMagnitude, Nat.succ_sub_one, pow_succ]; ring
  have hFactor : (1 / (q * (1 - q))) * (j : ℝ) * edgeWeight q i j * (q * (1 - q)) =
      (j : ℝ) * edgeWeight q i j := by
    field_simp [hScale.ne', hq0.ne', hr.ne'] <;> ring
  have hMul : survivalDerivativeMagnitude q n * (q * (1 - q)) ≤
      ((1 / (q * (1 - q))) * (j : ℝ) * edgeWeight q i j) * (q * (1 - q)) := by
    rw [hWeight, hFactor]
    exact mul_le_mul (by exact_mod_cast hnj) hEdge (mul_nonneg hq0.le (pow_nonneg hr.le _))
      (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right hMul hScale

private theorem summable_weighted_secants {q K B d : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (V : ℕ → ℝ)
    (hTight : ∀ i j, i < j → 0 < F.pi i j →
      edgeSlack q V (zPotential (capNats q) F.outP) i j = 0)
    (hK : 0 < K) (hd : 0 < d)
    (hLocal : ∀ j : ℕ, 1 ≤ j → K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ F.outP j ∧
      F.outP j ≤ K * Real.exp (-d * (j : ℝ)))
    (index : ℕ → ℕ → ℕ) (hIndex : ∀ i j, i < j → i ≤ index i j ∧ index i j ≤ j) :
    Summable (fun p : ℕ × ℕ => F.pi p.2 p.1 *
      survivalDerivativeMagnitude q (index p.2 p.1) * secantSlope q V p.2 p.1) := by
  let C := 1 / (q * (1 - q))
  let U := |Real.log q| + |Real.log (1 - q)| + |Real.log K| + |B| + |capNats q|
  let f (j i : ℕ) := F.pi i j * survivalDerivativeMagnitude q (index i j) * secantSlope q V i j
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hTerm (j i : ℕ) (hij : i < j) :
      |f j i| ≤ C * U * (j : ℝ) ^ 2 * (F.pi i j * edgeWeight q i j) := by
    rcases (F.nonneg i j).eq_or_lt with h0 | hpos
    · simp only [f, ← h0, zero_mul, abs_zero, mul_zero, le_refl]
    have hw := (edgeWeight_pos hq0 hq1 hij).le
    have hWeight := survivalDerivativeMagnitude_le_edgeWeight hq0 hq1 hij
      (hIndex i j hij).1 (hIndex i j hij).2
    have hScore : |secantSlope q V i j| ≤ U * (j : ℝ) := by
      rw [secantSlope_eq_logRatio_of_tight hq0 hq1 V F.outP hij (hTight i j hij hpos)]
      exact abs_logRatio_sub_cost_le hq0 le_rfl le_rfl hq1 hij hK
        ((F.toDistN hq0 hq1).le_one j) (hLocal j (by omega)).1
    have hSN : 0 ≤ survivalDerivativeMagnitude q (index i j) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq1.le) _)
    simp only [f, abs_mul, abs_of_nonneg hpos.le, abs_of_nonneg hSN]
    calc
      _ ≤ F.pi i j * (C * (j : ℝ) * edgeWeight q i j * (U * (j : ℝ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hWeight hScore (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hw)) hpos.le
      _ = _ := by ring
  have hRow (j : ℕ) : Summable (fun i => |f j i|) :=
    summable_of_ne_finset_zero (s := Finset.range j)
      (fun i hi => by simp only [f, F.upper i j (by simpa using hi), zero_mul, abs_zero])
  have hCol (j : ℕ) : (∑' i, |f j i|) ≤ C * U * (j : ℝ) ^ 2 * F.outP j := by
    rw [tsum_eq_sum (s := Finset.range j)
      (fun i hi => by simp only [f, F.upper i j (by simpa using hi), zero_mul, abs_zero])]
    simp only [DAGFlow.outP, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => hTerm j i (Finset.mem_range.mp hi))
  have hSum := (summable_nat_pow_mul_exp_neg hd 2).mul_left (C * U * K)
  have hUpper (j : ℕ) : (∑' i, |f j i|) ≤ (C * U * K) * ((j : ℝ) ^ 2 * Real.exp (-d * j)) := by
    have hP : F.outP j ≤ K * Real.exp (-d * j) := by
      cases j with
      | zero =>
        simp only [DAGFlow.outP_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        exact hK.le
      | succ j => exact (hLocal _ (Nat.succ_pos j)).2
    calc
      _ ≤ C * U * (j : ℝ) ^ 2 * F.outP j := hCol j
      _ ≤ C * U * (j : ℝ) ^ 2 * (K * Real.exp (-d * j)) :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg hC hU) (sq_nonneg _))
      _ = _ := by ring
  have hTotal : Summable (fun j => ∑' i, |f j i|) :=
    hSum.of_nonneg_of_le (fun j => tsum_nonneg (fun i => abs_nonneg _)) hUpper
  have hNorm : Summable (fun p : ℕ × ℕ => ‖f p.1 p.2‖) := by
    simp only [Real.norm_eq_abs]
    exact (summable_prod_of_nonneg (fun p => abs_nonneg (f p.1 p.2))).mpr ⟨hRow, hTotal⟩
  exact hNorm.of_norm

/-- The compact-interval output estimates justify both endpoint sums
in the printed secant identity at an optimal flow. -/
theorem DAGFlow.optimal_secantSeries_summable {q K B d : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (F : DAGFlow q) (V : ℕ → ℝ)
    (hTight : ∀ i j, i < j → 0 < F.pi i j →
      edgeSlack q V (zPotential (capNats q) F.outP) i j = 0)
    (hK : 0 < K) (hd : 0 < d)
    (hLocal : ∀ j : ℕ, 1 ≤ j → K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ F.outP j ∧
      F.outP j ≤ K * Real.exp (-d * (j : ℝ))) :
    Summable (fun p : ℕ × ℕ => F.pi p.2 p.1 *
      survivalDerivativeMagnitude q p.1 * secantSlope q V p.2 p.1) ∧
    Summable (fun p : ℕ × ℕ => F.pi p.2 p.1 *
      survivalDerivativeMagnitude q p.2 * secantSlope q V p.2 p.1) :=
  ⟨summable_weighted_secants hq0 hq1 F V hTight hK hd hLocal (fun _ j => j)
      (fun _ _ hij => ⟨hij.le, le_rfl⟩),
    summable_weighted_secants hq0 hq1 F V hTight hK hd hLocal (fun i _ => i)
      (fun _ _ hij => ⟨le_rfl, hij.le⟩)⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.optimal_secantSeries_summable
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.optimal_secantSeries_summable depends on disallowed axioms: {extra}"
