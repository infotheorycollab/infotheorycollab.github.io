import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails

/-! The output law at a nearby arrival parameter, keeping the same attempt
probabilities. This is the comparison in Eq. (18) of Lemma 2. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Keep the edge and visit probabilities while evaluating at a different arrival parameter. -/
def DAGFlow.atParameter {q₀ : ℝ} (F : DAGFlow q₀) (q : ℝ) : DAGFlow q where
  pi := F.pi
  rho := F.rho
  nonneg := F.nonneg
  upper := F.upper
  rho_zero := F.rho_zero
  out_sum := F.out_sum
  in_sum := F.in_sum

/-- The entrywise edge-weight ratios pass to every output coordinate. -/
theorem DAGFlow.outP_atParameter_bounds {q₁ q₂ q₀ q η : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : q₂ < 1) (hq₀l : q₁ ≤ q₀) (hq₀u : q₀ ≤ q₂) (hql : q₁ ≤ q) (hqu : q ≤ q₂)
    (hη : |Real.log (1 - q) - Real.log (1 - q₀)| ≤ η) (F : DAGFlow q₀) (j : ℕ) :
    q₁ * Real.exp (-η * (j : ℝ)) * F.outP j ≤ (F.atParameter q).outP j ∧
      (F.atParameter q).outP j ≤ (1 / q₁) * Real.exp (η * (j : ℝ)) * F.outP j := by
  unfold DAGFlow.outP
  simp only [DAGFlow.atParameter, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have he := (edgeWeight_ratio_bounds hq₁ hq₀l hq₀u hql hqu hq₂ hη (Finset.mem_range.mp hi)).1
    calc
      _ = F.pi i j * (q₁ * Real.exp (-η * (j : ℝ)) * edgeWeight q₀ i j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (F.nonneg i j)
  · apply Finset.sum_le_sum
    intro i hi
    have he := (edgeWeight_ratio_bounds hq₁ hq₀l hq₀u hql hqu hq₂ hη (Finset.mem_range.mp hi)).2
    calc
      _ ≤ F.pi i j * ((1 / q₁) * Real.exp (η * (j : ℝ)) * edgeWeight q₀ i j) :=
        mul_le_mul_of_nonneg_left he (F.nonneg i j)
      _ = _ := by ring

/-- Both output inequalities in Eq. (18), uniformly over pairs of parameters
whose logarithms of the one-slot survival probabilities differ by at most `η`. -/
theorem reweighted_output_exponential_bounds {q₁ q₂ η K b : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : q₂ < 1) (hK : 0 < K) (hηb : η < b / 2) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ {q₀ q : ℝ},
      q₁ ≤ q₀ → q₀ ≤ q₂ → q₁ ≤ q → q ≤ q₂ →
      |Real.log (1 - q) - Real.log (1 - q₀)| ≤ η →
      ∀ F : DAGFlow q₀, (∀ j : ℕ, 1 ≤ j →
        K⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ F.outP j ∧ F.outP j ≤ K * Real.exp (-b * (j : ℝ))) →
      (∀ j : ℕ, 1 ≤ j →
        (K')⁻¹ * Real.exp (-(Real.log 2 + η) * (j : ℝ)) ≤ (F.atParameter q).outP j ∧
        (F.atParameter q).outP j ≤ K' * Real.exp (-(b / 2) * (j : ℝ))) ∧
      (∀ i j : ℕ, i < j →
        |deriv (fun s => edgeWeight s i j) q| ≤ K' * (j : ℝ) * edgeWeight q i j) := by
  let K₁ := K / q₁
  let K₂ := 1 / ((1 - q₂) * q₁)
  let K' := max K₁ K₂
  have hK₁ : 0 < K₁ := div_pos hK hq₁
  have hK' : 0 < K' := hK₁.trans_le (le_max_left _ _)
  refine ⟨K', hK', ?_⟩
  intro q₀ q hq₀l hq₀u hql hqu hη F hF
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨hlo, hhi⟩ := F.outP_atParameter_bounds hq₁ hq₂ hq₀l hq₀u hql hqu hη j
    obtain ⟨hFlo, hFhi⟩ := hF j hj
    have hpow : (2 : ℝ)⁻¹ ^ j = Real.exp (-Real.log 2 * (j : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    constructor
    · calc
        _ ≤ K₁⁻¹ * Real.exp (-(Real.log 2 + η) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hK₁ (le_max_left _ _)) (Real.exp_pos _).le
        _ = q₁ * Real.exp (-η * (j : ℝ)) * (K⁻¹ * (2 : ℝ)⁻¹ ^ j) := by
          rw [hpow, show -(Real.log 2 + η) * (j : ℝ) =
            -η * (j : ℝ) + -Real.log 2 * (j : ℝ) by ring, Real.exp_add]
          dsimp [K₁]
          field_simp [hq₁.ne', hK.ne'] <;> ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hFlo (by positivity)).trans hlo
    · calc
        _ ≤ (1 / q₁) * Real.exp (η * (j : ℝ)) * (K * Real.exp (-b * (j : ℝ))) :=
          hhi.trans (mul_le_mul_of_nonneg_left hFhi (by positivity))
        _ = K₁ * Real.exp ((η - b) * (j : ℝ)) := by
          rw [show (η - b) * (j : ℝ) = η * (j : ℝ) + -b * (j : ℝ) by ring, Real.exp_add]
          dsimp [K₁]
          ring
        _ ≤ K₁ * Real.exp (-(b / 2) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg j))) hK₁.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · intro i j hij
    rw [(hasDerivAt_edgeWeight i j q).deriv]
    exact (abs_deriv_edgeWeight_le hq₁ hql hqu hq₂ hij).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg j))
        (edgeWeight_pos (hq₁.trans_le hql) (hqu.trans_lt hq₂) hij).le)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.outP_atParameter_bounds, ``reweighted_output_exponential_bounds] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
