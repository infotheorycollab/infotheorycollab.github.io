import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs

/-! Geometric perturbations of the optimal output are small enough to preserve
the ratio estimates for the retained visit-mass induction. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A strict limiting ratio between the geometric output and tail envelopes
survives perturbations whose scale is geometric survival at the arrival rate. -/
theorem exists_retained_ratio_caps {q β k A D C : ℝ} (hq1 : q < 1) (hβ : 1 - q < β)
    (hk : 0 < k) (hA : 0 < A) (hD : 0 < D) (hC : 0 ≤ C) (hRatio : A < k * D)
    (p tail : ℕ → ℝ) (N₀ : ℕ)
    (hEnvelope : ∀ j : ℕ, N₀ ≤ j → p j ≤ A * β ^ j ∧ D * β ^ j ≤ tail j) :
    ∃ N₁ : ℕ, ∃ c₃ C₂ : ℝ, 0 < c₃ ∧ 0 < C₂ ∧
      ∀ (j : ℕ), N₁ ≤ j → ∀ (pBar PBar ρBar : ℝ), ρBar ≤ 1 →
        |pBar - p j| ≤ C * xGrid q j → |PBar - tail j| ≤ C * xGrid q j →
        pBar + xGrid q j * ρBar ≤ k * PBar ∧ c₃ * β ^ j ≤ PBar ∧
          pBar + xGrid q j * ρBar ≤ C₂ * β ^ j := by
  let δ := (k * D - A) / (2 * (1 + k))
  let c₃ := D - δ
  let C₂ := A + δ
  have hDen : 0 < 2 * (1 + k) := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hRatio) hDen
  have hδD : δ < D := by
    apply (div_lt_iff₀ hDen).mpr
    nlinarith only [hA, hD, mul_pos hk hD]
  have hc₃ : 0 < c₃ := sub_pos.mpr hδD
  have hC₂ : 0 < C₂ := add_pos hA hδ
  have hK : C₂ ≤ k * c₃ := by
    have hId : δ * (2 * (1 + k)) = k * D - A := div_mul_cancel₀ _ hDen.ne'
    dsimp only [c₃, C₂]
    nlinarith only [hId, hδ, mul_pos hδ hk]
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have hβ0 : 0 < β := hr.trans hβ
  have hPow : Tendsto (fun j : ℕ => ((1 - q) / β) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hβ0.le) ((div_lt_one hβ0).mpr hβ)
  have hT : Tendsto (fun j : ℕ => (C + 1) * ((1 - q) / β) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (C + 1)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hT.eventually (gt_mem_nhds hδ))
  refine ⟨max N₀ J, c₃, C₂, hc₃, hC₂, fun j hj pBar PBar ρBar hρ hp hTail => ?_⟩
  have hβj : 0 < β ^ j := pow_pos hβ0 j
  have hBound := hJ j ((le_max_right _ _).trans hj)
  have hNoise : (C + 1) * xGrid q j ≤ δ * β ^ j := by
    have hEq : xGrid q j = ((1 - q) / β) ^ j * β ^ j := by
      unfold xGrid
      rw [div_pow, div_mul_cancel₀ _ hβj.ne']
    rw [hEq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBound.le hβj.le
  have hPupp : pBar + xGrid q j * ρBar ≤ C₂ * β ^ j := by
    have h1 := (le_abs_self (pBar - p j)).trans hp
    have h2 := (hEnvelope j ((le_max_left _ _).trans hj)).1
    have h3 := mul_le_of_le_one_right (xGrid_pos hq1 j).le hρ
    unfold C₂
    linarith only [h1, h2, h3, hNoise]
  have hPlow : c₃ * β ^ j ≤ PBar := by
    have h1 := (neg_le_of_abs_le hTail)
    have h2 := (hEnvelope j ((le_max_left _ _).trans hj)).2
    unfold c₃
    linarith only [h1, h2, hNoise, (xGrid_pos hq1 j).le]
  exact ⟨hPupp.trans ((mul_le_mul_of_nonneg_right hK hβj.le).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPlow hk.le)), hPlow, hPupp⟩

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_retained_ratio_caps
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_retained_ratio_caps depends on disallowed axioms: {extra}"
