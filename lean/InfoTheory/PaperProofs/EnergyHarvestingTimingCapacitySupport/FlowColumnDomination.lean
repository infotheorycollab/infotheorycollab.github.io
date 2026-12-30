import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowColumnDerivatives

/-! Bounds for the destination columns used to differentiate the timing rate. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The magnitude of a logarithmic edge weight grows at most linearly in
its destination index on a compact interval of arrival parameters. -/
theorem abs_log_edgeWeight_le {q₁ q₂ q : ℝ} (hq₁ : 0 < q₁) (hql : q₁ ≤ q)
    (hqu : q ≤ q₂) (hq₂ : q₂ < 1) {i j : ℕ} (hij : i < j) :
    |Real.log (edgeWeight q i j)| ≤ -Real.log q₁ - (j : ℝ) * Real.log (1 - q₂) := by
  have hq0 := hq₁.trans_le hql
  have hq1 := hqu.trans_lt hq₂
  have hr₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have hw : q * (1 - q) ^ i ≤ edgeWeight q i j := by
    calc
      _ = xGrid q i - xGrid q (i + 1) := by unfold xGrid; rw [pow_succ]; ring
      _ ≤ _ := sub_le_sub_left ((xGrid_strictAnti hq0 hq1).antitone (by omega)) _
  have hpow : (1 - q₂) ^ j ≤ (1 - q) ^ i := by
    calc
      _ ≤ (1 - q) ^ j := pow_le_pow_left₀ hr₂.le (sub_le_sub_left hqu 1) _
      _ ≤ _ := pow_le_pow_of_le_one hr.le (by linarith) hij.le
  have hW := (mul_le_mul hql hpow (pow_nonneg hr₂.le _) hq0.le).trans hw
  have h := Real.log_le_log (mul_pos hq₁ (pow_pos hr₂ _)) hW
  rw [Real.log_mul hq₁.ne' (pow_ne_zero _ hr₂.ne'), Real.log_pow] at h
  rw [abs_of_nonpos (Real.log_nonpos (edgeWeight_pos hq0 hq1 hij).le
    (edgeWeight_lt_one hq0 hq1 hij).le)]
  linarith

/-- An exponential lower bound on a probability bounds the magnitude
of its logarithm. -/
theorem abs_log_probability_le {p K b : ℝ} (hK : 0 < K) (hp : p ≤ 1)
    (hLower : K⁻¹ * Real.exp (-b) ≤ p) : |Real.log p| ≤ Real.log K + b := by
  have h0 := mul_pos (inv_pos.mpr hK) (Real.exp_pos (-b))
  have h := Real.log_le_log h0 hLower
  rw [Real.log_mul (inv_pos.mpr hK).ne' (Real.exp_ne_zero _), Real.log_inv, Real.log_exp] at h
  rw [abs_of_nonpos (Real.log_nonpos (h0.trans_le hLower).le hp)]
  linarith

/-- The edge slope bound of Lemma 2 controls the derivative of each
output probability by that probability times its destination index. -/
theorem DAGFlow.abs_deriv_outP_atParameter_le {q₁ q₂ q₀ q : ℝ}
    (hq₁ : 0 < q₁) (hql : q₁ ≤ q) (hqu : q ≤ q₂) (hq₂ : q₂ < 1)
    (F : DAGFlow q₀) (j : ℕ) :
    |deriv (fun s => (F.atParameter s).outP j) q| ≤
      (1 / ((1 - q₂) * q₁)) * (j : ℝ) * (F.atParameter q).outP j := by
  rw [(F.hasDerivAt_outP_atParameter q j).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [DAGFlow.outP, DAGFlow.atParameter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (F.nonneg i j), (hasDerivAt_edgeWeight i j q).deriv]
  calc
    _ ≤ F.pi i j * ((1 / ((1 - q₂) * q₁)) * (j : ℝ) * edgeWeight q i j) :=
      mul_le_mul_of_nonneg_left
        (abs_deriv_edgeWeight_le hq₁ hql hqu hq₂ (Finset.mem_range.mp hi)) (F.nonneg i j)
    _ = _ := by ring

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``abs_log_edgeWeight_le, ``abs_log_probability_le, ``DAGFlow.abs_deriv_outP_atParameter_le] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
