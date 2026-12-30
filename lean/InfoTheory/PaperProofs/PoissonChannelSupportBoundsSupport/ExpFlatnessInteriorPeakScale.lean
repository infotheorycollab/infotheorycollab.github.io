import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! Simultaneous peak-size bounds for the arbitrary fractional interior. -/

open Filter

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_poisson_peak_scale {a p α ε Δ lam₀ B₀ : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hα : 0 < α) (hε : 0 < ε) (hΔ : 0 < Δ) :
    ∃ T ≥ 1, ∀ t : ℝ, T ≤ t →
      let B := t ^ 3
      let k := Nat.floor (α * t)
      B₀ ≤ B ∧ 4 * lam₀ ≤ a * B ∧ 25 ≤ a * B ∧ 2 ≤ α * t ∧ 2 ≤ ε * (α * t) ∧
        (ε * α / 2) * t ≤ 2 * Δ * B ∧
        Real.exp (p / a) * (2 * (k : ℝ) / (p * B)) ≤ 1 ∧
        B ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt a * Real.sqrt B ∧
        B ^ (1 / 4 : ℝ) ≤ (2 / 5 : ℝ) * Real.sqrt B ∧
        9 * (k : ℝ) ≤ a * Real.sqrt B := by
  let x₁ := max (4 / Real.sqrt a) (5 / 2)
  let x₂ := 9 * α / a
  let x₃ := max (max B₀ (4 * lam₀ / a)) (max (25 / a) (2 / α))
  let x₄ := max (2 / (ε * α)) (max (ε * α / (4 * Δ)) (Real.exp (p / a) * (2 * α) / p))
  have e₁ : ∀ᶠ t : ℝ in atTop, x₁ ≤ t ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (eventually_ge_atTop x₁)
  have e₂ : ∀ᶠ t : ℝ in atTop, x₂ ≤ t ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (eventually_ge_atTop x₂)
  have e : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ x₁ ≤ t ^ (1 / 4 : ℝ) ∧
      x₂ ≤ t ^ (1 / 2 : ℝ) ∧ x₃ ≤ t ∧ x₄ ≤ t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), e₁, e₂, eventually_ge_atTop x₃,
      eventually_ge_atTop x₄] with t h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀, h₁, h₂, h₃, h₄⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 e
  refine ⟨max 1 T, le_max_left _ _, fun t ht => ?_⟩
  intro B k
  obtain ⟨ht₁, ht₄, ht₂, ht₃, ht₅⟩ := hT t ((le_max_right _ _).trans ht)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hB : 0 < B := by unfold B; positivity
  have htB : t ≤ B := by
    change t ≤ t ^ 3
    have hh := one_le_pow₀ (n := 2) ht₁
    nlinarith only [mul_le_mul_of_nonneg_right hh ht₀.le]
  have htt : t ≤ t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ ht₀.le]
  have hBq : t ^ (1 / 4 : ℝ) ≤ B ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow ht₀.le htB (by norm_num)
  have hBq_sq : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, Real.sqrt_eq_rpow]
    norm_num
  have hBq₀ : 0 < B ^ (1 / 4 : ℝ) := by positivity
  have hSa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h₁ : 4 / Real.sqrt a ≤ B ^ (1 / 4 : ℝ) := (le_max_left _ _).trans (ht₄.trans hBq)
  have h₂ : (5 / 2 : ℝ) ≤ B ^ (1 / 4 : ℝ) := (le_max_right _ _).trans (ht₄.trans hBq)
  have h₃ : B₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht₃
  have h₄ : 4 * lam₀ / a ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht₃
  have h₅ : 25 / a ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₃
  have h₆ : 2 / α ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht₃
  have h₇ : 2 / (ε * α) ≤ t := (le_max_left _ _).trans ht₅
  have h₈ : ε * α / (4 * Δ) ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₅
  have h₉ : Real.exp (p / a) * (2 * α) / p ≤ t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ht₅
  have hk : (k : ℝ) ≤ α * t := Nat.floor_le (by positivity)
  refine ⟨h₃.trans htB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [(div_le_iff₀ ha).mp (h₄.trans htB)]
  · linarith only [(div_le_iff₀ ha).mp (h₅.trans htB)]
  · linarith only [(div_le_iff₀ hα).mp h₆]
  · linarith only [(div_le_iff₀ (mul_pos hε hα)).mp h₇]
  · have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 4 * Δ)).mp
      (h₈.trans htt)) ht₀.le
    change _ ≤ 2 * Δ * t ^ 3
    nlinarith only [hh]
  · rw [← mul_div_assoc, div_le_iff₀ (mul_pos hp hB)]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp (h₉.trans htt)) ht₀.le
    have hk' := mul_le_mul_of_nonneg_left hk (Real.exp_nonneg (p / a))
    change Real.exp (p / a) * (2 * (k : ℝ)) ≤ 1 * (p * t ^ 3)
    nlinarith only [hh, hk']
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hSa).mp h₁) hBq₀.le
    rw [← hBq_sq]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_right h₂ hBq₀.le
    rw [← hBq_sq]
    nlinarith only [h]
  · have h := (div_le_iff₀ ha).mp ht₂
    rw [← Real.sqrt_eq_rpow] at h
    have h' := mul_le_mul_of_nonneg_right h ht₀.le
    have hroot : Real.sqrt B = Real.sqrt t * t := by
      dsimp only [B]
      rw [show t ^ 3 = t * t ^ 2 by ring, Real.sqrt_mul ht₀.le, Real.sqrt_sq ht₀.le]
    rw [hroot]
    nlinarith only [h', hk]

run_cmd do
  let result := ``fractional_poisson_peak_scale
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
