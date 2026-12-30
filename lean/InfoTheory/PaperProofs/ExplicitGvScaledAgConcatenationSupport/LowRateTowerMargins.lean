import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateScales
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateParameters
import Lean.Util.CollectAxioms

/-! The actual low-rate parameters eventually satisfy both tower degree margins. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The low-rate alphabet, rounded rates and rational tilt satisfy all degree
conditions needed to place the outer code and the multiplier code on one level. -/
theorem lowRate_exists_towerMargins {p c : ℝ}
    (hp : 2 < p) (hc : Real.sqrt (2 / Real.log 2) < c) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x b s : ℝ}, 0 < x → x ≤ x₀ →
      0 < b → b ≤ 1 / 2 → balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) →
      0 ≤ s → s ≤ b →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      let γ := (Real.sqrt ((2 : ℝ) ^ k) - 1)⁻¹
      let τ := thetaUpper s * ((s + x ^ 4) * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
      γ < u ∧ u + γ < b / 2 ∧ u + γ + τ + 2 * γ < 1 := by
  let a := Real.sqrt (2 * Real.log 2)
  let H := (2 * Real.log 2 + (32 / 9 : ℝ) * Real.log 2 ^ 2) / a
  let A := a + H
  let ρ := a / 2 - 1 / c
  let B := 3 * A * (A + 1 + A / 2) / 2
  let ε := min (ρ / 4) (min (1 / (2 * c)) (1 / (4 * B)))
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hA : 0 < A := add_pos_of_pos_of_nonneg ha hH
  have hB : 0 < B := by dsimp only [B]; positivity
  have hρ : 0 < ρ := lowRate_halfBalance_margin hc
  have hc0 : 0 < c := (Real.sqrt_pos.mpr (by positivity)).trans hc
  have hε : 0 < ε := by
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨x₁, hx₁, hcutoff⟩ := lowRate_exists_scale_cutoff hp hc0 hε 2
  let x₀ := min x₁ (min (1 : ℝ) (min (ρ / 4) (ρ / (2 * (H + 1)))))
  have hx₀ : 0 < x₀ :=
    lt_min hx₁ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  refine ⟨x₀, hx₀, ?_⟩
  intro x b s hx0 hx hb0 hb1 hb hs0 hsb k m u γ τ
  have hx1 : x ≤ x₁ := hx.trans (min_le_left _ _)
  have hxRest : x ≤ min (1 : ℝ) (min (ρ / 4) (ρ / (2 * (H + 1)))) :=
    hx.trans (min_le_right _ _)
  have hxUnit : x ≤ 1 := hxRest.trans (min_le_left _ _)
  have hxρ : x ≤ ρ / 4 := (hxRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hxH : x ≤ ρ / (2 * (H + 1)) := (hxRest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have ⟨hk, hmx, hγ, _⟩ := hcutoff hx0 hx1
  have hk0 : 0 < k := by omega
  have hQ4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hγ0 : 0 ≤ γ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hQ4])))
  have ⟨huLower, huUpper⟩ : x / c ≤ u ∧ u < x / c + x ^ 2 / (k : ℝ) :=
    lowRateOuterRate_bounds hc0 hx0 hk0
  have hu0 : 0 < u := (div_pos hx0 hc0).trans_le huLower
  have hεc : ε ≤ 1 / (2 * c) := (min_le_right _ _).trans (min_le_left _ _)
  have hΓu : γ < u := by
    refine (hγ.trans_le (mul_le_mul_of_nonneg_right hεc hx0.le)).trans_le ?_
    have hxC : x / (2 * c) ≤ x / c :=
      div_le_div_of_nonneg_left hx0.le hc0 (by linarith only [hc0])
    rw [one_div, inv_mul_eq_div]
    exact hxC.trans huLower
  have hBScale : |b - a * x| ≤ H * x ^ 3 := balanceDeficit_cubic_scale hx0 hxUnit hb0.le hb1 hb
  have hHsmall : H * x ^ 2 ≤ ρ / 2 := by
    have hXsq : x ^ 2 ≤ x := by simpa only [pow_two] using mul_le_of_le_one_right hx0.le hxUnit
    have hX := (le_div_iff₀ (show 0 < 2 * (H + 1) by positivity)).mp hxH
    nlinarith only [mul_le_mul_of_nonneg_left hXsq hH, hX, hx0]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have huCeil : u ≤ x / c + x ^ 2 :=
    huUpper.le.trans (add_le_add le_rfl (div_le_self (sq_nonneg x) hkR))
  have hγsmall : γ ≤ ρ * x / 4 := by
    calc
      γ ≤ (ρ / 4) * x := hγ.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le)
      _ = _ := by ring
  have hv : u + γ < b / 2 :=
    lowRate_degree_lt_half_balance hx0 hρ huCeil hBScale hxρ hγsmall hHsmall
  have hCube : x ^ 3 ≤ x := by
    have hxSq : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hxUnit
    rw [pow_succ _ 2]
    exact mul_le_of_le_one_left hx0.le hxSq
  have hFourth : x ^ 4 ≤ x := by
    have hxCu : x ^ 3 ≤ 1 := pow_le_one₀ hx0.le hxUnit
    rw [pow_succ _ 3]
    exact mul_le_of_le_one_left hx0.le hxCu
  have hBlinear : b ≤ A * x := by
    have h := (abs_le.mp hBScale).2
    dsimp only [A]
    nlinarith only [h, mul_le_mul_of_nonneg_left hCube hH]
  have hPlus : s + x ^ 4 ≤ (A + 1) * x := by
    nlinarith only [hsb, hBlinear, hFourth]
  have hvLinear : u + γ ≤ (A / 2) * x := by nlinarith only [hv, hBlinear]
  have ht := lowRate_multiplier_limit_le m hs0 (hsb.trans hb1) (hsb.trans hBlinear)
    (add_nonneg hs0 (pow_nonneg hx0.le 4)) hPlus (add_nonneg hu0.le hγ0) hvLinear
  have htSmall : τ < 1 / 4 := by
    have hθ : τ ≤ B * (m : ℝ) * x ^ 2 := ht
    have hεB : ε ≤ 1 / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have hMul := mul_lt_mul_of_pos_left (hmx.trans_le hεB) hB
    have heq : B * (1 / (4 * B)) = 1 / 4 := by
      field_simp [hB.ne']
    rw [heq] at hMul
    exact hθ.trans_lt (by simpa only [mul_assoc] using hMul)
  exact ⟨hΓu, hv, by linarith only [hv, hb1, htSmall, hu0]⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``lowRate_exists_towerMargins] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
