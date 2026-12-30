import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.PairedFanoSqueeze

/-!
# Single-Letter and Fixed-Block Outer-Bound Barrier (Theorem 3) and Prior-Art Positioning (Proposition 1)

Proves:
- Appendix B series inequalities: `F(s) ≥ (x₀ + c* r²) H(r)` and `G(s) ≥ (x₀ + c* r²) K(r)`
  on `r ∈ (0, 1/5]` for `s = x₀ r - r²/16`.
- Faithful definitions of non-interactive simulation `IsNIS`, combined single-letter and
  `m`-letter outer bounds `rhoSL`, `rhoSLm`, LSW17 bound `rhoLSW`, separation `rhoSep`,
  and Kang–Ulukus bound `rhoKU`.
- **Theorem 3 (`thm:barrier`)**: `single_letter_barrier` (Parts 1, 2, 3).
- **Proposition 1 (`prop:prior`)**: `prior_bounds_asymp` (Parts 1, 2, 3, including exact
  equality `rhoKU r = F(r) / H(r)` on `[0, 1/3]`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Appendix B: Witness Series Inequalities on `r ∈ (0, 1/5]` -/

/-- Exact rational identity (37) for the optimal single-letter witness `s = x₀(r) r - r²/16`. -/
lemma witness_exact_identity {r : ℝ} (hr : r ≠ 4) :
    let s := x0 r * r - r ^ 2 / 16
    x0 r * r ^ 2 - s ^ 2 - (3 / 16) * r ^ 2 =
      -r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256) := by
  dsimp only
  unfold x0
  have hne : 4 - r ≠ 0 := by intro h; apply hr; linarith
  field_simp [hne]
  ring

lemma witness_s_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    let s := x0 r * r - r ^ 2 / 16
    0 < s ∧ s / r ≤ 4 / 5 ∧ s < 1 / 6 ∧ s < r := by
  dsimp only
  set s := x0 r * r - r ^ 2 / 16
  obtain ⟨hx0_lo, hx0_hi⟩ := x0_bounds_small (le_of_lt hr0) hr1
  have hsr : s / r = x0 r - r / 16 := by
    unfold s; field_simp [ne_of_gt hr0]
  have hsr_hi : s / r ≤ 4 / 5 := by rw [hsr]; linarith
  have hsr_pos : 0 < s / r := by rw [hsr]; linarith
  have hs_pos : 0 < s := by
    have := mul_pos hsr_pos hr0
    rwa [div_mul_cancel₀ _ (ne_of_gt hr0)] at this
  have hs_le : s ≤ (4 / 5) * r := by
    have := mul_le_mul_of_nonneg_right hsr_hi (le_of_lt hr0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hr0)] at this
  exact ⟨hs_pos, hsr_hi, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Appendix B: `F(s) - (x₀ + c* r²) H(r) ≥ 0.04 r⁴ > 0` for all `r ∈ (0, 1/5]`. -/
lemma witness_F_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    let s := x0 r * r - r ^ 2 / 16
    let ρ := x0 r + cStar * r ^ 2
    0.04 * r ^ 4 ≤ F_env s - ρ * H_dsbs r := by
  dsimp only
  set s := x0 r * r - r ^ 2 / 16
  set ρ := x0 r + cStar * r ^ 2
  obtain ⟨hs0, hsr_hi, hs_lt, _⟩ := witness_s_bounds hr0 hr1
  change 0 < s at hs0; change s / r ≤ 4 / 5 at hsr_hi; change s < 1 / 6 at hs_lt
  obtain ⟨hx0_lo, _⟩ := x0_bounds_small (le_of_lt hr0) hr1
  have hb_s := bEnt_ge_sextic_tail (le_of_lt hs0) (by linarith)
  have hb_r := bEnt_le_quartic (by linarith : -1 ≤ r) (by linarith)
  have hρ_pos : 0 < ρ := by unfold ρ; have := cStar_pos; positivity
  -- Expand `F(s) - ρ H(r)`:
  have hF_lo : 3 / 2 + s / 2 - (L_const / 2) * s ^ 2 - (L_const / 12) * s ^ 4 -
      (L_const / (30 * (1 - s ^ 2))) * s ^ 6 ≤ F_env s := by
    unfold F_env
    have hne : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith only [hs0, hs_lt]
    have hdiv : L_const / (30 * (1 - s ^ 2)) * s ^ 6 = L_const / 30 * (s ^ 6 / (1 - s ^ 2)) := by
      field_simp [hne]
    linarith only [hb_s, hdiv]
  have hH_hi : H_dsbs r ≤ 2 - (L_const / 2) * r ^ 2 - (L_const / 12) * r ^ 4 := by
    unfold H_dsbs; linarith
  have hstep1 : (3 / 2 + s / 2 - (L_const / 2) * s ^ 2 - (L_const / 12) * s ^ 4 -
      (L_const / (30 * (1 - s ^ 2))) * s ^ 6) -
      ρ * (2 - (L_const / 2) * r ^ 2 - (L_const / 12) * r ^ 4) ≤ F_env s - ρ * H_dsbs r := by
    nlinarith
  have hx0_id : 2 * x0 r - 3 / 2 = x0 r * r / 2 := by
    have := x0_identity r (by linarith); linarith
  have hcstar_id : -(1 / 32 : ℝ) - 2 * cStar = -(3 * L_const / 32) := by
    unfold cStar; ring
  have halg : (3 / 2 + s / 2 - (L_const / 2) * s ^ 2 - (L_const / 12) * s ^ 4 -
      (L_const / (30 * (1 - s ^ 2))) * s ^ 6) -
      ρ * (2 - (L_const / 2) * r ^ 2 - (L_const / 12) * r ^ 4) =
      (L_const / 2) * (x0 r * r ^ 2 - s ^ 2 - (3 / 16) * r ^ 2) +
      (L_const / 2) * cStar * r ^ 4 +
      (L_const / 12) * (x0 r * r ^ 4 - s ^ 4) +
      (L_const / 12) * cStar * r ^ 6 -
      (L_const / (30 * (1 - s ^ 2))) * s ^ 6 := by
    have hs_def : s = x0 r * r - r ^ 2 / 16 := rfl
    have hρ_def : ρ = x0 r + cStar * r ^ 2 := rfl
    have hlin : 3 / 2 + s / 2 - 2 * ρ = -(3 * L_const / 32) * r ^ 2 := by
      rw [hs_def, hρ_def]; nlinarith [hx0_id, hcstar_id]
    calc _ = (3 / 2 + s / 2 - 2 * ρ) + (L_const / 2) * (ρ * r ^ 2 - s ^ 2) +
          (L_const / 12) * (ρ * r ^ 4 - s ^ 4) - (L_const / (30 * (1 - s ^ 2))) * s ^ 6 := by ring
      _ = -(3 * L_const / 32) * r ^ 2 + (L_const / 2) * ((x0 r + cStar * r ^ 2) * r ^ 2 - s ^ 2) +
          (L_const / 12) * ((x0 r + cStar * r ^ 2) * r ^ 4 - s ^ 4) -
          (L_const / (30 * (1 - s ^ 2))) * s ^ 6 := by rw [hlin, hρ_def]
      _ = _ := by ring
  rw [halg, witness_exact_identity (by linarith)] at hstep1
  -- Bound each coefficient of `r⁴`:
  set β : ℝ := 9 / (16 * (19 / 5 : ℝ) ^ 2) + 1 / 256
  have hβ_ge : 9 / (16 * (4 - r) ^ 2) + 1 / 256 ≤ β := by
    unfold β
    have h1 : (19 / 5 : ℝ) ^ 2 ≤ (4 - r) ^ 2 := by nlinarith
    have h2 : 9 / (16 * (4 - r) ^ 2) ≤ 9 / (16 * (19 / 5 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hs_le_45r : s ≤ (4 / 5) * r := by
    have := mul_le_mul_of_nonneg_right hsr_hi (le_of_lt hr0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hr0)] at this
  have hs4_le : s ^ 4 ≤ (4 / 5 : ℝ) ^ 4 * r ^ 4 := by
    have := pow_le_pow_left₀ (le_of_lt hs0) hs_le_45r 4
    rwa [mul_pow] at this
  have hs6_le : s ^ 6 ≤ (4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2 * r ^ 4 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hs0) hs_le_45r 6
    rw [mul_pow] at h1
    have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
    have hnn : 0 ≤ (4 / 5 : ℝ) ^ 6 * r ^ 4 := by positivity
    calc s ^ 6 ≤ (4 / 5 : ℝ) ^ 6 * r ^ 6 := h1
      _ = ((4 / 5 : ℝ) ^ 6 * r ^ 4) * r ^ 2 := by ring
      _ ≤ ((4 / 5 : ℝ) ^ 6 * r ^ 4) * (1 / 5 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hr2 hnn
      _ = (4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2 * r ^ 4 := by ring
  have hden_s : 1 - (1 / 6 : ℝ) ^ 2 ≤ 1 - s ^ 2 := by
    have : s ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [hs0, hs_lt]
    linarith only [this]
  have htail_le : (L_const / (30 * (1 - s ^ 2))) * s ^ 6 ≤
      (L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2) * r ^ 4 := by
    have h1 : L_const / (30 * (1 - s ^ 2)) ≤ L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) (by linarith)
    have h2 : 0 ≤ s ^ 6 := by positivity
    have h3 : 0 ≤ L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2)) := by
      exact div_nonneg (le_of_lt L_const_pos) (by norm_num)
    calc _ ≤ (L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * s ^ 6 :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs6_le h3
          linarith
  have h6_nn : 0 ≤ (L_const / 12) * cStar * r ^ 6 := by
    have := L_const_pos; have := cStar_pos; positivity
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hbracket : (0.04 : ℝ) ≤ -(L_const / 2) * β + (L_const / 2) * cStar +
      (L_const / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) -
      (L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2) := by
    unfold β
    obtain ⟨hL_lo, hL_hi⟩ := L_const_bounds
    obtain ⟨hc_lo, _⟩ := cStar_bounds
    have hcoeff : -(L_const / 2) * (9 / (16 * (19 / 5 : ℝ) ^ 2) + 1 / 256) +
        (L_const / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) -
        (L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2) =
        L_const * (-(1 / 2) * (9 / (16 * (19 / 5 : ℝ) ^ 2) + 1 / 256) +
          (1 / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) -
          (1 / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2)) := by ring
    have hval : (0.0065 : ℝ) ≤ -(1 / 2) * (9 / (16 * (19 / 5 : ℝ) ^ 2) + 1 / 256) +
        (1 / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) -
        (1 / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2) := by norm_num
    nlinarith only [hcoeff, hval, hL_lo, hL_hi, hc_lo]
  have h1 : -(L_const / 2) * β * r ^ 4 ≤ (L_const / 2) * (-(r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256))) := by
    have hprod : r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256) ≤ β * r ^ 4 := by
      have := mul_le_mul_of_nonneg_left hβ_ge hr4
      linarith only [this, show r ^ 4 * β = β * r ^ 4 by ring]
    nlinarith only [hprod, L_const_pos]
  have h2 : (L_const / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) * r ^ 4 ≤ (L_const / 12) * (x0 r * r ^ 4 - s ^ 4) := by
    have hdiff : (3 / 4 - (4 / 5 : ℝ) ^ 4) * r ^ 4 ≤ x0 r * r ^ 4 - s ^ 4 := by
      have := mul_le_mul_of_nonneg_right hx0_lo hr4
      linarith only [this, hs4_le]
    nlinarith only [hdiff, L_const_pos]
  have hstep2 : (-(L_const / 2) * β + (L_const / 2) * cStar + (L_const / 12) * (3 / 4 - (4 / 5 : ℝ) ^ 4) -
      (L_const / (30 * (1 - (1 / 6 : ℝ) ^ 2))) * ((4 / 5 : ℝ) ^ 6 * (1 / 5 : ℝ) ^ 2)) * r ^ 4 ≤
      F_env s - ρ * H_dsbs r := by
    linarith only [hstep1, h1, h2, htail_le, h6_nn]
  have hstep3 := mul_le_mul_of_nonneg_right hbracket hr4
  linarith only [hstep2, hstep3]

set_option maxHeartbeats 800000 in
/-- Appendix B: `G(s) - (x₀ + c* r²) K(r) ≥ 0.05 r³ > 0` for all `r ∈ (0, 1/5]`. -/
lemma witness_G_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    let s := x0 r * r - r ^ 2 / 16
    let ρ := x0 r + cStar * r ^ 2
    0.05 * r ^ 3 ≤ G_env s - ρ * K_dsbs r := by
  dsimp only
  set s := x0 r * r - r ^ 2 / 16
  set ρ := x0 r + cStar * r ^ 2
  obtain ⟨hs0, hsr_hi, hs_lt, _⟩ := witness_s_bounds hr0 hr1
  change 0 < s at hs0; change s / r ≤ 4 / 5 at hsr_hi; change s < 1 / 6 at hs_lt
  obtain ⟨hx0_lo, _⟩ := x0_bounds_small (le_of_lt hr0) hr1
  have hsq_s_lt1 : Real.sqrt s < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (le_of_lt hs0) (by linarith only [hs_lt])
  have hsq_s := bEnt_ge_sextic_tail (Real.sqrt_nonneg s) hsq_s_lt1
  have hs2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs0)
  have hs4 : (Real.sqrt s) ^ 4 = s ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]
  have hs6 : (Real.sqrt s) ^ 6 = s ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hs2]
  rw [hs2, hs4, hs6] at hsq_s
  have hG_lo : 3 / 2 + (1 / 2 - L_const) * s - (L_const / 6) * s ^ 2 -
      (L_const / (15 * (1 - s))) * s ^ 3 ≤ G_env s := by
    unfold G_env
    have hne : (1 : ℝ) - s ≠ 0 := by linarith only [hs_lt]
    have hdiv : L_const / (15 * (1 - s)) * s ^ 3 = 2 * (L_const / (30 * (1 - s)) * s ^ 3) := by
      field_simp [hne]; ring
    linarith only [hsq_s, hdiv]
  have hsqr0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hsqr1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq_r := bEnt_le_sextic (by linarith) hsqr1
  have hr2 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt (le_of_lt hr0)
  have hr4' : (Real.sqrt r) ^ 4 = r ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
  have hr6' : (Real.sqrt r) ^ 6 = r ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hr2]
  rw [hr2, hr4', hr6'] at hsq_r
  have hK_hi : K_dsbs r ≤ 2 - L_const * r - (L_const / 6) * r ^ 2 - (L_const / 15) * r ^ 3 := by
    unfold K_dsbs; linarith
  have hρ_pos : 0 < ρ := by unfold ρ; have := cStar_pos; positivity
  have hstep1 : (3 / 2 + (1 / 2 - L_const) * s - (L_const / 6) * s ^ 2 -
      (L_const / (15 * (1 - s))) * s ^ 3) -
      ρ * (2 - L_const * r - (L_const / 6) * r ^ 2 - (L_const / 15) * r ^ 3) ≤
      G_env s - ρ * K_dsbs r := by nlinarith
  have hx0_id : 2 * x0 r - 3 / 2 = x0 r * r / 2 := by
    have := x0_identity r (by linarith); linarith
  have hcstar_id : (1 / 2 - L_const) * (-(1 / 16 : ℝ)) - 2 * cStar = -(L_const / 32) := by
    unfold cStar; ring
  have halg : (3 / 2 + (1 / 2 - L_const) * s - (L_const / 6) * s ^ 2 -
      (L_const / (15 * (1 - s))) * s ^ 3) -
      ρ * (2 - L_const * r - (L_const / 6) * r ^ 2 - (L_const / 15) * r ^ 3) =
      (L_const / 6) * (x0 r * r ^ 2 - s ^ 2 - (3 / 16) * r ^ 2) +
      cStar * L_const * r ^ 3 +
      (L_const / 15) * (x0 r * r ^ 3 - s ^ 3 / (1 - s)) +
      (L_const / 6) * cStar * r ^ 4 + (L_const / 15) * cStar * r ^ 5 := by
    have hs_def : s = x0 r * r - r ^ 2 / 16 := rfl
    have hρ_def : ρ = x0 r + cStar * r ^ 2 := rfl
    have hlin : 3 / 2 + (1 / 2 - L_const) * s - 2 * ρ + L_const * x0 r * r = -(L_const / 32) * r ^ 2 := by
      rw [hs_def, hρ_def]
      calc 3 / 2 + (1 / 2 - L_const) * (x0 r * r - r ^ 2 / 16) - 2 * (x0 r + cStar * r ^ 2) + L_const * x0 r * r
          = -(2 * x0 r - 3 / 2 - x0 r * r / 2) + ((1 / 2 - L_const) * (-(1 / 16 : ℝ)) - 2 * cStar) * r ^ 2 := by ring
        _ = -(0) + (-(L_const / 32)) * r ^ 2 := by rw [hx0_id, sub_self, hcstar_id]
        _ = -(L_const / 32) * r ^ 2 := by ring
    have hdiv : L_const / (15 * (1 - s)) * s ^ 3 = (L_const / 15) * (s ^ 3 / (1 - s)) := by
      have hne : (1 : ℝ) - s ≠ 0 := by linarith only [hs_lt]
      field_simp [hne]
    rw [hdiv]
    calc _ = (3 / 2 + (1 / 2 - L_const) * s - 2 * ρ + L_const * x0 r * r) +
          cStar * L_const * r ^ 3 + (L_const / 6) * (ρ * r ^ 2 - s ^ 2) +
          (L_const / 15) * (ρ * r ^ 3 - s ^ 3 / (1 - s)) := by rw [hρ_def]; ring
      _ = -(L_const / 32) * r ^ 2 + cStar * L_const * r ^ 3 +
          (L_const / 6) * ((x0 r + cStar * r ^ 2) * r ^ 2 - s ^ 2) +
          (L_const / 15) * ((x0 r + cStar * r ^ 2) * r ^ 3 - s ^ 3 / (1 - s)) := by rw [hlin, hρ_def]
      _ = _ := by ring
  rw [halg, witness_exact_identity (by linarith)] at hstep1
  set β : ℝ := 9 / (16 * (19 / 5 : ℝ) ^ 2) + 1 / 256
  have hβ_ge : 9 / (16 * (4 - r) ^ 2) + 1 / 256 ≤ β := by
    unfold β
    have h1 : (19 / 5 : ℝ) ^ 2 ≤ (4 - r) ^ 2 := by nlinarith
    have h2 : 9 / (16 * (4 - r) ^ 2) ≤ 9 / (16 * (19 / 5 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hs_le_45r : s ≤ (4 / 5) * r := by
    have := mul_le_mul_of_nonneg_right hsr_hi (le_of_lt hr0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hr0)] at this
  have hs3_le : s ^ 3 / (1 - s) ≤ ((4 / 5 : ℝ) ^ 3 / (1 - 1 / 6)) * r ^ 3 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hs0) hs_le_45r 3
    rw [mul_pow] at h1
    have hden : 1 - (1 / 6 : ℝ) ≤ 1 - s := by linarith
    have hdiv : s ^ 3 / (1 - s) ≤ ((4 / 5 : ℝ) ^ 3 * r ^ 3) / (1 - 1 / 6) :=
      div_le_div₀ (by positivity) h1 (by norm_num) hden
    linarith [show ((4 / 5 : ℝ) ^ 3 * r ^ 3) / (1 - 1 / 6) = ((4 / 5 : ℝ) ^ 3 / (1 - 1 / 6)) * r ^ 3 by ring]
  have hrem_nn : 0 ≤ (L_const / 6) * cStar * r ^ 4 + (L_const / 15) * cStar * r ^ 5 := by
    have := L_const_pos; have := cStar_pos; positivity
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have hr4_le : r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256) ≤ (β / 5) * r ^ 3 := by
    have h1 : r ^ 4 ≤ (1 / 5) * r ^ 3 := by
      have : r ^ 4 = r * r ^ 3 := by ring
      nlinarith only [this, hr1, hr3]
    have h2 : 0 ≤ 9 / (16 * (4 - r) ^ 2) + 1 / 256 := by positivity
    calc r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256)
        ≤ ((1 / 5) * r ^ 3) * β := mul_le_mul h1 hβ_ge h2 (by positivity)
      _ = (β / 5) * r ^ 3 := by ring
  have hbracket : (0.05 : ℝ) ≤ -(L_const / 6) * (β / 5) + cStar * L_const +
      (L_const / 15) * (3 / 4 - (4 / 5 : ℝ) ^ 3 / (1 - 1 / 6)) := by
    unfold β
    obtain ⟨hL_lo, hL_hi⟩ := L_const_bounds
    obtain ⟨hc_lo, _⟩ := cStar_bounds
    nlinarith only [hL_lo, hL_hi, hc_lo]
  have h1 : -(L_const / 6) * (β / 5) * r ^ 3 ≤ (L_const / 6) * (-(r ^ 4 * (9 / (16 * (4 - r) ^ 2) + 1 / 256))) := by
    nlinarith only [hr4_le, L_const_pos]
  have h2 : (L_const / 15) * (3 / 4 - (4 / 5 : ℝ) ^ 3 / (1 - 1 / 6)) * r ^ 3 ≤
      (L_const / 15) * (x0 r * r ^ 3 - s ^ 3 / (1 - s)) := by
    have hdiff : (3 / 4 - (4 / 5 : ℝ) ^ 3 / (1 - 1 / 6)) * r ^ 3 ≤ x0 r * r ^ 3 - s ^ 3 / (1 - s) := by
      have := mul_le_mul_of_nonneg_right hx0_lo hr3
      linarith only [this, hs3_le]
    nlinarith only [hdiff, L_const_pos]
  have hstep2 : (-(L_const / 6) * (β / 5) + cStar * L_const +
      (L_const / 15) * (3 / 4 - (4 / 5 : ℝ) ^ 3 / (1 - 1 / 6))) * r ^ 3 ≤ G_env s - ρ * K_dsbs r := by
    linarith only [hstep1, h1, h2, hrem_nn]
  have hstep3 := mul_le_mul_of_nonneg_right hbracket hr3
  linarith only [hstep2, hstep3]

/-! ### 2. Formal Definitions of `IsNIS`, `rhoSL`, `rhoSLm`, `rhoLSW`, `rhoSep`, `rhoKU` -/

/-- Non-interactive simulation `P_{X₁^m X₂^m} ∈ N_m(r)` from finitely many i.i.d. copies of
    `DSBS((1-r)/2)`. -/
def IsNIS (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (P : ProbDist ((Fin m → Bool) × (Fin m → Bool))) : Prop :=
  ∃ (ℓ : ℕ) (K₁ : DMC (Fin ℓ → Bool) (Fin m → Bool)) (K₂ : DMC (Fin ℓ → Bool) (Fin m → Bool)),
    ∀ x₁ x₂, P.pmf (x₁, x₂) =
      ∑ uv : Fin ℓ → Bool × Bool,
        (iidDist (dsbs r (by linarith) (le_of_lt hr1)) ℓ).pmf uv *
        K₁.trans (fun j => (uv j).1) x₁ * K₂.trans (fun j => (uv j).2) x₂

/-- Feasibility of rate ratio `ρ` under the `m`-letter fixed-output-block outer bound
    intersecting all conditional-independence auxiliaries `U^m — T — V^m` with exact
    non-interactive simulation `N_m(r)` (Definition 2). -/
def IsSLmFeasible (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧
  ∀ (T_card : ℕ) [NeZero T_card]
    (J : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin T_card)),
    J.fst = (iidDist (dsbs r (by linarith) (le_of_lt hr1)) m).map
      (fun uv => (fun j => (uv j).1, fun j => (uv j).2)) →
    IsMarkovChain (J.map (fun z => (z.1.1, z.2, z.1.2))) →
    ∃ (Q_card S_card : ℕ) (_ : NeZero Q_card) (_ : NeZero S_card)
      (P : ProbDist (Fin Q_card × Fin S_card × (Fin m → Bool) × (Fin m → Bool))),
      -- Conditional independence `X₁^m ⊥ X₂^m | (S, Q)`:
      condMutualInfo (P.map (fun z => (z.2.2.1, z.2.2.2, (z.2.1, z.1)))) = 0 ∧
      -- Every conditional law `P_{X₁^m X₂^m | Q = q}` lies in `N_m(r)`:
      (∀ q : Fin Q_card, (h : 0 < (P.map Prod.fst).pmf q) →
        IsNIS m hr0 hr1
          ⟨fun x => (P.map (fun z => (z.1, z.2.2))).pmf (q, x) / (P.map Prod.fst).pmf q,
           fun x => div_nonneg ((P.map (fun z => (z.1, z.2.2))).nonneg (q, x)) (le_of_lt h),
           by
             rw [← Finset.sum_div]
             have hsum : ∑ x : (Fin m → Bool) × (Fin m → Bool),
                 (P.map (fun z => (z.1, z.2.2))).pmf (q, x) = (P.map Prod.fst).pmf q := by
               unfold ProbDist.map; dsimp only; rw [Finset.sum_comm]
               refine Finset.sum_congr rfl fun z _ => ?_
               rw [Finset.sum_eq_single z.2.2]
               · simp
               · intro x _ hne; simp [Ne.symm hne]
               · intro hc; exact absurd (Finset.mem_univ _) hc
             rw [hsum, div_self (ne_of_gt h)]⟩) ∧
      -- The six `m`-letter mutual information inequalities (11)–(16):
      let Y : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Fin 3) :=
        fun x j => addFin3 (x.1 j) (x.2 j)
      -- (11) `ρ H(U^m, V^m) ≤ I(X₁^m, X₂^m; Y^m | Q) = H(Y^m | Q)` (noiseless channel):
      ρ * (m : ℝ) * H_dsbs r ≤ condEntropy (P.map (fun z => (Y z.2.2, z.1))) ∧
      -- (12) `ρ H(U^m, V^m | T) ≤ I(X₁^m, X₂^m; Y^m | S, Q) = H(Y^m | S, Q)`:
      ρ * condEntropy J ≤ condEntropy (P.map (fun z => (Y z.2.2, (z.2.1, z.1)))) ∧
      -- (13) `ρ H(U^m | V^m) ≤ I(X₁^m; Y^m | X₂^m, Q) = H(X₁^m | X₂^m, Q)`:
      ρ * (m : ℝ) * bEnt r ≤ condEntropy (P.map (fun z => (z.2.2.1, (z.2.2.2, z.1)))) ∧
      -- (14) `ρ H(V^m | U^m) ≤ I(X₂^m; Y^m | X₁^m, Q) = H(X₂^m | X₁^m, Q)`:
      ρ * (m : ℝ) * bEnt r ≤ condEntropy (P.map (fun z => (z.2.2.2, (z.2.2.1, z.1)))) ∧
      -- (15) `ρ H(U^m | T) ≤ I(X₁^m; Y^m | X₂^m, S, Q) = H(X₁^m | X₂^m, S, Q)`:
      ρ * condEntropy (J.map (fun z => (z.1.1, z.2))) ≤
        condEntropy (P.map (fun z => (z.2.2.1, (z.2.2.2, z.2.1, z.1)))) ∧
      -- (16) `ρ H(V^m | T) ≤ I(X₂^m; Y^m | X₁^m, S, Q) = H(X₂^m | X₁^m, S, Q)`:
      ρ * condEntropy (J.map (fun z => (z.1.2, z.2))) ≤
        condEntropy (P.map (fun z => (z.2.2.2, (z.2.2.1, z.2.1, z.1))))

/-- `m`-letter fixed-output-block outer bound `ρ_SL^{(m)}(r)`. -/
noncomputable def rhoSLm (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ℝ :=
  sSup { ρ : ℝ | IsSLmFeasible m hr0 hr1 ρ }

/-- Combined single-letter outer bound `ρ_SL(r) := ρ_SL^{(1)}(r)`. -/
noncomputable def rhoSL {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ℝ :=
  rhoSLm 1 hr0 hr1

/-- Binary-adder dependence-balance bound `ρ_LSW(r)` of Lapidoth–Saeedi Bidokhti–Wigger (2017, Thm. 4). -/
def IsLSWFeasible {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧
  let qStar := max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r))))
  ρ * H_dsbs r ≤ 1 + binaryEntropy qStar - qStar

noncomputable def rhoLSW {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ℝ :=
  sSup { ρ : ℝ | IsLSWFeasible hr0 hr1 ρ }

/-- Separate Slepian–Wolf + MAC coding rate `ρ_sep(r) = 3 / (2 H(r))`. -/
noncomputable def rhoSep (r : ℝ) : ℝ := 3 / (2 * H_dsbs r)

/-- Kang–Ulukus (2011) maximal-correlation outer bound `ρ_KU(r)` on `W_BAC`. -/
def IsKUFeasible {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧
  ∃ (Q_card : ℕ) (_ : NeZero Q_card) (P : ProbDist (Fin Q_card × (Bool × Bool))),
    -- Every conditional law `P_{X₁ X₂ | Q = q}` has maximal correlation `≤ r`:
    (∀ q : Fin Q_card, (h : 0 < P.fst.pmf q) →
      let Pq : ProbDist (Bool × Bool) :=
        ⟨fun x => P.pmf (q, x) / P.fst.pmf q,
         fun x => div_nonneg (P.nonneg (q, x)) (le_of_lt h),
         by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
      let a := expect Pq (fun x => sign x.1)
      let b' := expect Pq (fun x => sign x.2)
      let s := expect Pq (fun x => sign x.1 * sign x.2)
      |s - a * b'| ≤ r * Real.sqrt ((1 - a ^ 2) * (1 - b' ^ 2))) ∧
    ρ * H_dsbs r ≤ condEntropy (P.map (fun z => (addFin3 z.2.1 z.2.2, z.1))) ∧
    ρ * bEnt r ≤ condEntropy (P.map (fun z => (z.2.1, (z.2.2, z.1)))) ∧
    ρ * bEnt r ≤ condEntropy (P.map (fun z => (z.2.2, (z.2.1, z.1))))

noncomputable def rhoKU {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ℝ :=
  sSup { ρ : ℝ | IsKUFeasible hr0 hr1 ρ }

/-! ### 3. Helper Lemmas for `invBinaryEntropy`, `F_env`, `G_env`, and Witness Construction -/

lemma F_env_monoOn : MonotoneOn F_env (Set.Icc (-1 : ℝ) (1 / 3)) := by
  have hcont : ContinuousOn F_env (Set.Icc (-1 : ℝ) (1 / 3)) := by
    show ContinuousOn (fun x => bEnt x + (1 + x) / 2) (Set.Icc (-1 : ℝ) (1 / 3))
    exact (continuousOn_bEnt.mono (Set.Icc_subset_Icc_right (by norm_num))).add
      ((continuous_const.add continuous_id).div_const 2).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) (1 / 3),
      HasDerivAt F_env (-(L_const / 2) * (Real.log (1 + x) - Real.log (1 - x)) + 1 / 2) x := by
    intro x hx
    have hg := hasDerivAt_gEnt hx.1 (by linarith [hx.2])
    have hb : HasDerivAt (fun z => 1 - L_const * gEnt z)
        (-(L_const / 2) * (Real.log (1 + x) - Real.log (1 - x))) x := by
      have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub (hg.const_mul L_const)
      convert h1 using 1; ring
    have hlin : HasDerivAt (fun z : ℝ => (1 + z) / 2) (1 / 2) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).div_const 2
      convert h1 using 1; norm_num
    have hsum := hb.fun_add hlin
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 (by linarith [hx.2] : x < 1)] with z hz
    unfold F_env
    rw [bEnt_eq_one_sub_L_gEnt (le_of_lt hz.1) (le_of_lt hz.2)]
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) (1 / 3)) hcont
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(hderiv x hx).deriv]
  -- Need `-(L/2) (log(1+x) - log(1-x)) + 1/2 ≥ 0`, i.e., `log((1+x)/(1-x)) ≤ log 2`, i.e., `(1+x)/(1-x) ≤ 2` ⇔ `x ≤ 1/3`!
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have hrat : (1 + x) / (1 - x) ≤ 2 := by rw [div_le_iff₀ h1m]; linarith [hx.2]
  have hlog : Real.log (1 + x) - Real.log (1 - x) ≤ Real.log 2 := by
    rw [← Real.log_div (ne_of_gt h1p) (ne_of_gt h1m)]
    exact Real.log_le_log (div_pos h1p h1m) hrat
  unfold L_const
  have hlog2 : 0 < Real.log 2 := log2_pos
  have hmul : 1 / Real.log 2 / 2 * (Real.log (1 + x) - Real.log (1 - x)) ≤ 1 / 2 := by
    have : 1 / Real.log 2 / 2 * (Real.log (1 + x) - Real.log (1 - x)) =
        (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2) := by ring
    rw [this, div_le_iff₀ (by linarith)]
    linarith
  linarith

lemma binaryEntropy_eq_bEnt (q : ℝ) : binaryEntropy q = bEnt (1 - 2 * q) := by
  unfold bEnt; congr 1; ring

lemma binaryEntropy_monoOn : MonotoneOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  rw [binaryEntropy_eq_bEnt x, binaryEntropy_eq_bEnt y]
  exact bEnt_antiOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

lemma invBinaryEntropy_mono {y₁ y₂ : ℝ} (hy1 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) :
    invBinaryEntropy y₁ ≤ invBinaryEntropy y₂ := by
  unfold invBinaryEntropy
  refine csSup_le_csSup ⟨1 / 2, fun p hp => hp.2.1⟩ ⟨0, le_rfl, by norm_num, ?_⟩ ?_
  · rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]; exact hy1
  · intro p hp; exact ⟨hp.1, hp.2.1, le_trans hp.2.2 hy12⟩

set_option maxHeartbeats 800000 in
lemma invBinaryEntropy_binaryEntropy_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    invBinaryEntropy (binaryEntropy q) ≤ q := by
  unfold invBinaryEntropy
  refine csSup_le ⟨0, le_rfl, by norm_num, by
    rw [binaryEntropy_eq_bEnt 0, binaryEntropy_eq_bEnt q]; simp [bEnt_one]
    exact bEnt_nonneg (by linarith) (by linarith)⟩ ?_
  intro p hp
  by_contra hgt; push_neg at hgt
  -- `q < p ≤ 1/2` ⇒ `1 - 2 p < 1 - 2 q` in `[0, 1]`, and `gEnt` is strictly increasing on `[0, 1]`!
  have h1 : 1 - 2 * p < 1 - 2 * q := by linarith
  have hlt : gEnt (1 - 2 * p) < gEnt (1 - 2 * q) := by
    -- Strict monotonicity of `gEnt` on `[0, 1]`: `gEnt'` is `> 0` on `(0, 1)`:
    have hstrict : StrictMonoOn gEnt (Set.Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (continuousOn_gEnt.mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩))
        (fun z hz => by
          rw [interior_Icc] at hz
          rw [(hasDerivAt_gEnt (by linarith [hz.1]) hz.2).deriv]
          have h1m : 0 < 1 - z := by linarith [hz.2]
          have hlog : Real.log (1 - z) < Real.log (1 + z) := Real.log_lt_log h1m (by linarith [hz.1])
          linarith)
    exact hstrict ⟨by linarith [hp.2.1], by linarith [hp.1]⟩ ⟨by linarith [hq1], by linarith [hq0]⟩ h1
  have hb_lt : binaryEntropy q < binaryEntropy p := by
    rw [binaryEntropy_eq_bEnt q, binaryEntropy_eq_bEnt p,
      bEnt_eq_one_sub_L_gEnt (by linarith) (by linarith),
      bEnt_eq_one_sub_L_gEnt (by linarith [hp.2.1]) (by linarith [hp.1])]
    nlinarith [L_const_pos]
  linarith [hp.2.2]

lemma binaryEntropy_invBinaryEntropy {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binaryEntropy (invBinaryEntropy y) = y := by
  have hcont : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
    have h1 : ContinuousOn (fun q : ℝ => bEnt (1 - 2 * q)) (Set.Icc 0 (1 / 2)) :=
      continuousOn_bEnt.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        (fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    exact h1.congr (fun q _ => binaryEntropy_eq_bEnt q)
  have h0 : binaryEntropy 0 = 0 := by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]
  have hhalf : binaryEntropy (1 / 2) = 1 := by rw [binaryEntropy_eq_bEnt]; simp [bEnt_zero]
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
  have hmem : y ∈ Set.Icc (binaryEntropy 0) (binaryEntropy (1 / 2)) := by rw [h0, hhalf]; exact ⟨hy0, hy1⟩
  obtain ⟨q, hq, hqy⟩ := hivt hmem
  have hinv_eq : invBinaryEntropy y = q := by
    refine le_antisymm ?_ ?_
    · rw [← hqy]; exact invBinaryEntropy_binaryEntropy_le hq.1 hq.2
    · unfold invBinaryEntropy
      exact le_csSup ⟨1 / 2, fun p hp => hp.2.1⟩ ⟨hq.1, hq.2, le_of_eq hqy⟩
  rw [hinv_eq, hqy]

lemma one_add_h2_sub_antiOn : AntitoneOn (fun q => 1 + binaryEntropy q - q) (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ h12
  have h1 : 1 + binaryEntropy q₁ - q₁ = F_env (1 - 2 * q₁) := by
    unfold F_env; rw [binaryEntropy_eq_bEnt]; ring
  have h2 : 1 + binaryEntropy q₂ - q₂ = F_env (1 - 2 * q₂) := by
    unfold F_env; rw [binaryEntropy_eq_bEnt]; ring
  dsimp only
  rw [h1, h2]
  exact F_env_monoOn ⟨by linarith [hq₂.2], by linarith [hq₂.1]⟩
    ⟨by linarith [hq₁.2], by linarith [hq₁.1]⟩ (by linarith)

private lemma shannonEntropy_fin1 (P : ProbDist (Fin 1)) : shannonEntropy P = 0 := by
  unfold shannonEntropy negPLogP log2
  rw [Fin.sum_univ_one]
  have h1 : P.pmf 0 = 1 := by simpa [Fin.sum_univ_one] using P.sum_one
  rw [h1]; simp

private lemma wyner_condEntropy_subadd {m : ℕ} {T_card : ℕ} [NeZero T_card]
    (J : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin T_card)) :
    condEntropy J ≤ ∑ j : Fin m, condEntropy (J.map (fun z => ((z.1.1 j, z.1.2 j), z.2))) := by
  classical
  rw [condEntropy_eq_sum_cond]
  have hterm : ∀ j : Fin m, condEntropy (J.map (fun z => ((z.1.1 j, z.1.2 j), z.2))) =
      ∑ t : Fin T_card, if h : 0 < J.snd.pmf t then
        J.snd.pmf t * shannonEntropy
          ((⟨fun x => J.pmf (x, t) / J.snd.pmf t,
             fun x => div_nonneg (J.nonneg (x, t)) (le_of_lt h),
             by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩ :
            ProbDist ((Fin m → Bool) × (Fin m → Bool))).map (fun x => (x.1 j, x.2 j)))
      else 0 := by
    intro j
    rw [condEntropy_eq_sum_cond]
    have hsnd : (J.map (fun z => ((z.1.1 j, z.1.2 j), z.2))).snd = J.snd := by
      rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd J
    simp_rw [hsnd]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · congr 2; congr 1; funext ⟨u, v⟩; dsimp only [ProbDist.map]
      rw [Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single t]
      · by_cases h : (x.1 j, x.2 j) = (u, v) <;> simp [h]
      · intro t' _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with ht
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (J.snd.nonneg t)
    let Qt : ProbDist ((Fin m → Bool) × (Fin m → Bool)) :=
      ⟨fun x => J.pmf (x, t) / J.snd.pmf t,
       fun x => div_nonneg (J.nonneg (x, t)) (le_of_lt ht),
       by rw [← Finset.sum_div]; exact div_self (ne_of_gt ht)⟩
    let e : ((Fin m → Bool) × (Fin m → Bool)) ≃ (Fin m → Bool × Bool) :=
      { toFun := fun x j => (x.1 j, x.2 j), invFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e Qt]
    refine le_trans (shannonEntropy_tuple_le_sum m (Qt.map e)) (Finset.sum_le_sum fun j _ => ?_)
    rw [map_comp_eq]; rfl
  · simp

private lemma wyner_coord_marginal {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr_lt1 : r < 1)
    {T_card : ℕ} [NeZero T_card]
    (J : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin T_card))
    (hJ_fst : J.fst = (iidDist (dsbs r (by linarith) (le_of_lt hr_lt1)) m).map
      (fun uv => (fun j => (uv j).1, fun j => (uv j).2)))
    (j : Fin m) :
    (J.map (fun z => ((z.1.1 j, z.1.2 j), z.2))).fst = dsbs r (by linarith) (le_of_lt hr_lt1) := by
  classical
  rw [← probDist_map_fst, map_comp_eq]; simp only [Function.comp_def]
  have h1 : J.map (fun z => (z.1.1 j, z.1.2 j)) = J.fst.map (fun x => (x.1 j, x.2 j)) := by
    rw [← probDist_map_fst, map_comp_eq]; rfl
  rw [h1, hJ_fst, map_comp_eq]
  unfold ProbDist.map iidDist; congr; funext uv; simp only [Function.comp_def]
  trans (∑ x : Fin m → Bool × Bool, ∏ i : Fin m, (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (x i) *
      (if i = j then (if x i = uv then (1 : ℝ) else 0) else 1))
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    by_cases h : x j = uv
    · rw [if_pos (by simpa using h)]; simp [h]
    · rw [if_neg (by simpa using h)]; simp [h]
  rw [← Fintype.prod_sum (fun i a =>
    (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf a * (if i = j then (if a = uv then (1 : ℝ) else 0) else 1))]
  rw [Finset.prod_eq_single j]
  · simp [dsbs]
  · intro i _ hne; simp [hne, (dsbs r (by linarith) (le_of_lt hr_lt1)).sum_one]
  · intro hc; exact absurd (Finset.mem_univ _) hc

private lemma wyner_coord_markov {m : ℕ} {T_card : ℕ} [NeZero T_card]
    (J : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin T_card))
    (hJ_markov : IsMarkovChain (J.map (fun z => (z.1.1, z.2, z.1.2))))
    (j : Fin m) :
    IsMarkovChain ((J.map (fun z => ((z.1.1 j, z.1.2 j), z.2))).map (fun z => (z.1.1, z.2, z.1.2))) := by
  classical
  unfold IsMarkovChain at hJ_markov ⊢
  simp only [map_comp_eq, Function.comp_def] at hJ_markov ⊢
  set Q := J.map (fun z => (z.1.1, z.1.2, z.2))
  set Qj := J.map (fun z => (z.1.1 j, z.1.2 j, z.2))
  have hQj_map : Qj = Q.map (fun t => (t.1 j, t.2.1 j, t.2.2)) := by
    unfold Qj Q; rw [map_comp_eq]; rfl
  have hCI_map : condIndepDist Qj = (condIndepDist Q).map (fun t => (t.1 j, t.2.1 j, t.2.2)) := by
    have hpmf : (condIndepDist Qj).pmf = ((condIndepDist Q).map (fun t => (t.1 j, t.2.1 j, t.2.2))).pmf := by
      funext ⟨u, v, t⟩
      have hQz : (Qj.map (fun x => x.2.2)).pmf t = (Q.map (fun x => x.2.2)).pmf t := by
        rw [hQj_map, map_comp_eq]; rfl
      by_cases hz : (Q.map (fun x => x.2.2)).pmf t = 0
      · have hzj : (Qj.map (fun x => x.2.2)).pmf t = 0 := by rwa [hQz]
        have hlhs : (condIndepDist Qj).pmf (u, v, t) = 0 := by
          unfold condIndepDist; dsimp only; rw [if_pos hzj]
        rw [hlhs]; symm; unfold ProbDist.map; dsimp only
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · have hxt : x.2.2 = t := (Prod.mk.inj (Prod.mk.inj hx).2).2
          unfold condIndepDist; dsimp only; rw [hxt, if_pos hz]
        · rfl
      · have hzj : (Qj.map (fun x => x.2.2)).pmf t ≠ 0 := by rwa [hQz]
        have hlhs : (condIndepDist Qj).pmf (u, v, t) =
            (Qj.map (fun x => (x.1, x.2.2))).pmf (u, t) * (Qj.map (fun x => (x.2.1, x.2.2))).pmf (v, t) /
              (Q.map (fun x => x.2.2)).pmf t := by
          unfold condIndepDist; dsimp only; rw [if_neg hzj, hQz]
        rw [hlhs]
        have hsum_x : (Qj.map (fun x => (x.1, x.2.2))).pmf (u, t) =
            ∑ x₁ : Fin m → Bool, if x₁ j = u then (Q.map (fun x => (x.1, x.2.2))).pmf (x₁, t) else 0 := by
          rw [hQj_map, map_comp_eq]; unfold ProbDist.map; simp only [Function.comp_def]
          symm
          trans (∑ x₁ : Fin m → Bool, ∑ a, if x₁ j = u then if (a.1, a.2.2) = (x₁, t) then Q.pmf a else 0 else 0)
          · refine Finset.sum_congr rfl fun x₁ _ => by split_ifs <;> simp
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x.1]
          · by_cases h1 : x.1 j = u <;> by_cases h2 : x.2.2 = t <;> simp [h1, h2]
          · intro x₁ _ hne; split_ifs with h1 h2
            · exact absurd (Prod.mk.inj h2).1.symm hne
            · rfl
            · rfl
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have hsum_y : (Qj.map (fun x => (x.2.1, x.2.2))).pmf (v, t) =
            ∑ x₂ : Fin m → Bool, if x₂ j = v then (Q.map (fun x => (x.2.1, x.2.2))).pmf (x₂, t) else 0 := by
          rw [hQj_map, map_comp_eq]; unfold ProbDist.map; simp only [Function.comp_def]
          symm
          trans (∑ x₂ : Fin m → Bool, ∑ a, if x₂ j = v then if (a.2.1, a.2.2) = (x₂, t) then Q.pmf a else 0 else 0)
          · refine Finset.sum_congr rfl fun x₂ _ => by split_ifs <;> simp
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x.2.1]
          · by_cases h1 : x.2.1 j = v <;> by_cases h2 : x.2.2 = t
            · simp [h1, h2]
            · simp [h1, h2]
              intro h; exact absurd (congr_arg Prod.snd h) h2
            · simp [h1, h2]
            · simp [h1, h2]
          · intro x₂ _ hne; split_ifs with h1 h2
            · exact absurd (Prod.mk.inj h2).1.symm hne
            · rfl
            · rfl
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hsum_x, hsum_y, Finset.sum_mul_sum, Finset.sum_div]
        have hrhs : ((condIndepDist Q).map (fun t => (t.1 j, t.2.1 j, t.2.2))).pmf (u, v, t) =
            ∑ x₁ : Fin m → Bool, ∑ x₂ : Fin m → Bool, ∑ t' : Fin T_card,
              if (x₁ j, x₂ j, t') = (u, v, t) then (condIndepDist Q).pmf (x₁, x₂, t') else 0 := by
          unfold ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun t' _ => ?_
          by_cases h : (x₁ j, x₂ j, t') = (u, v, t) <;> simp [h]
        rw [hrhs]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single t]
        · by_cases h1 : x₁ j = u <;> by_cases h2 : x₂ j = v
          · rw [if_pos h1, if_pos h2, if_pos (by simp [h1, h2])]
            unfold condIndepDist; dsimp only; rw [if_neg hz]
          · rw [if_pos h1, if_neg h2, if_neg (by simp [h1, h2])]; simp
          · rw [if_neg h1, if_pos h2, if_neg (by simp [h1, h2])]; simp
          · rw [if_neg h1, if_neg h2, if_neg (by simp [h1, h2])]; simp
        · intro t' _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
    cases h1 : condIndepDist Qj; cases h2 : (condIndepDist Q).map (fun t => (t.1 j, t.2.1 j, t.2.2))
    rw [h1, h2] at hpmf; dsimp only at hpmf; subst hpmf; rfl
  have hQ_eq : Q = condIndepDist Q := by
    have hpd_ext : ∀ (A B : ProbDist ((Fin m → Bool) × (Fin m → Bool) × Fin T_card)),
        A.pmf = B.pmf → A = B := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl
    exact hpd_ext Q (condIndepDist Q)
      (funext fun ⟨a, b, c⟩ => pmf_eq_condIndep_of_cmi_zero Q hJ_markov a b c)
  have hQj_eq : Qj = condIndepDist Qj := by rw [hCI_map, ← hQ_eq]; exact hQj_map
  rw [condMutualInfo_eq_klDivergence Qj, ← hQj_eq]
  unfold klDivergence log2
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : Qj.pmf x = 0
  · simp [hx]
  · simp [hx, div_self hx]

private lemma wyner_condEntropy_le_mul_K {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr_lt1 : r < 1)
    {T_card : ℕ} [NeZero T_card]
    (J : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin T_card))
    (hJ_fst : J.fst = (iidDist (dsbs r (by linarith) (le_of_lt hr_lt1)) m).map
      (fun uv => (fun j => (uv j).1, fun j => (uv j).2)))
    (hJ_markov : IsMarkovChain (J.map (fun z => (z.1.1, z.2, z.1.2)))) :
    condEntropy J ≤ (m : ℝ) * K_dsbs r := by
  refine le_trans (wyner_condEntropy_subadd J) ?_
  calc ∑ j : Fin m, condEntropy (J.map (fun z => ((z.1.1 j, z.1.2 j), z.2)))
      ≤ ∑ _j : Fin m, K_dsbs r :=
        Finset.sum_le_sum fun j _ =>
          wyner_aux_max hr0 hr_lt1 _ (wyner_coord_marginal hr0 hr_lt1 J hJ_fst j) (wyner_coord_markov J hJ_markov j)
    _ = (m : ℝ) * K_dsbs r := by simp

/-! ### 4. Theorem 3 (`thm:barrier`): Exact Second-Order Expansion & Fixed-Block Barrier -/

set_option maxHeartbeats 1600000 in
/-- Part 2 & Part 1 lower bound: for every `m ≥ 1` and `r ∈ (0, 1/5]`,
    `rhoSLm m r ≥ x0 r + cStar * r²`. -/
theorem rhoSLm_ge_barrier {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    x0 r + cStar * r ^ 2 ≤ rhoSLm m (le_of_lt hr0) (by linarith) := by
  classical
  have hr_lt1 : r < 1 := by linarith
  -- First show `BddAbove`: for any feasible `ρ`, `ρ * m * H(r) ≤ H(Y^m | Q) ≤ H(Y^m) ≤ 2 m`, so `ρ ≤ 2 / H(r)`.
  have hbdd : BddAbove { ρ : ℝ | IsSLmFeasible m (le_of_lt hr0) hr_lt1 ρ } := by
    refine ⟨2 / H_dsbs r, fun ρ hρ => ?_⟩
    have hHr_pos : 0 < H_dsbs r := by
      unfold H_dsbs; linarith [bEnt_nonneg (by linarith : -1 ≤ r) (le_of_lt hr_lt1)]
    -- Use the Wyner coupling `T = Fin (2^m)` (`Fin m → Bool`)!
    let eT : (Fin m → Bool) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
    haveI : NeZero (2 ^ m) := ⟨by positivity⟩
    let P_W := iidDist (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)) m
    let JW : ProbDist (((Fin m → Bool) × (Fin m → Bool)) × Fin (2 ^ m)) :=
      P_W.map (fun z => ((fun j => (z j).1.1, fun j => (z j).1.2), eT (fun j => (z j).2)))
    have hJW_fst : JW.fst = (iidDist (dsbs r (by linarith) (le_of_lt hr_lt1)) m).map
        (fun uv => (fun j => (uv j).1, fun j => (uv j).2)) := by
      rw [← probDist_map_fst, map_comp_eq]
      have hPW_fst : P_W.map (fun z j => (z j).1) = iidDist (dsbs r (by linarith) (le_of_lt hr_lt1)) m := by
        unfold ProbDist.map P_W iidDist; congr; funext uv; dsimp only
        let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
          { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun z => by ext j <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
        rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single uv]
        · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
          rw [← Fintype.prod_sum (fun j t => (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).pmf (uv j, t))]
          exact Finset.prod_congr rfl fun j _ =>
            congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hr0) (le_of_lt hr_lt1))) (uv j)
        · intro uv' _ hne; simp [eW, hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      calc P_W.map (fun z => (fun j => (z j).1.1, fun j => (z j).1.2))
          = (P_W.map (fun z j => (z j).1)).map (fun uv => (fun j => (uv j).1, fun j => (uv j).2)) := by
              rw [map_comp_eq]; rfl
        _ = _ := by rw [hPW_fst]
    have hJW_markov : IsMarkovChain (JW.map (fun z => (z.1.1, z.2, z.1.2))) := by
      -- `condMutualInfo = H(U^m, T^m) + H(V^m, T^m) - H(U^m, V^m, T^m) - H(T^m) = 0`:
      unfold IsMarkovChain condMutualInfo
      dsimp only
      rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
      -- Push through `eT.symm` (all entropies are invariant under bijection `eT`):
      have hT : shannonEntropy (P_W.map (fun z => eT (fun j => (z j).2))) = (m : ℝ) * 1 := by
        have h1 : P_W.map (fun z => eT (fun j => (z j).2)) = (P_W.map (fun z j => (z j).2)).map eT := by
          rw [map_comp_eq]; rfl
        rw [h1, shannonEntropy_map_equiv eT]
        have h2 : P_W.map (fun z j => (z j).2) = iidDist (ProbDist.uniform : ProbDist Bool) m := by
          unfold ProbDist.map P_W iidDist; congr; funext τ; dsimp only
          let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
            { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
              invFun := fun p j => (p.1 j, p.2 j)
              left_inv := fun z => by ext j <;> rfl
              right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
          rw [sum_equiv_symm eW, Fintype.sum_prod_type_right, Finset.sum_eq_single τ]
          · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
            rw [← Fintype.prod_sum (fun j uv => (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).pmf (uv, τ j))]
            exact Finset.prod_congr rfl fun j _ =>
              congr_fun (congr_arg ProbDist.pmf (wynerJoint_snd (r := r) (le_of_lt hr0) (le_of_lt hr_lt1))) (τ j)
          · intro τ' _ hne; simp [eW, hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [h2, shannonEntropy_iidDist]
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1]
      have hUVT : shannonEntropy (P_W.map (fun z => ((fun j => (z j).1.1), (fun j => (z j).1.2), eT (fun j => (z j).2)))) =
          (m : ℝ) * (1 + K_dsbs r) := by
        let e1 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) × Fin (2 ^ m) :=
          { toFun := fun z => (fun j => (z j).1.1, fun j => (z j).1.2, eT (fun j => (z j).2))
            invFun := fun p j => ((p.1 j, p.2.1 j), eT.symm p.2.2 j)
            left_inv := fun z => by ext j <;> simp
            right_inv := fun ⟨a, b, c⟩ => by ext j <;> simp }
        rw [show P_W.map (fun z => (fun j => (z j).1.1, fun j => (z j).1.2, eT (fun j => (z j).2))) = P_W.map e1 from rfl,
          shannonEntropy_map_equiv e1 P_W, shannonEntropy_iidDist]
        have hc := condEntropy_wynerJoint (le_of_lt hr0) (le_of_lt hr_lt1)
        unfold condEntropy at hc
        rw [wynerJoint_snd] at hc
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1] at hc
        have hW : shannonEntropy (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)) = 1 + K_dsbs r := by linarith
        rw [hW]
      have hUT : shannonEntropy (P_W.map (fun z => (fun j => (z j).1.1, eT (fun j => (z j).2)))) =
          (m : ℝ) * (1 + bEnt (Real.sqrt r)) := by
        let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × Fin (2 ^ m) :=
          { toFun := fun ut => (fun j => (ut j).1, eT (fun j => (ut j).2))
            invFun := fun p j => (p.1 j, eT.symm p.2 j)
            left_inv := fun ut => by ext j <;> simp
            right_inv := fun ⟨a, b⟩ => by ext j <;> simp }
        let W_ut : ProbDist (Bool × Bool) := (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.1, z.2))
        have hmap : P_W.map (fun z => (fun j => (z j).1.1, eT (fun j => (z j).2))) = (iidDist W_ut m).map e2 := by
          have h1 : P_W.map (fun z j => ((z j).1.1, (z j).2)) = iidDist W_ut m := by
            unfold ProbDist.map P_W W_ut iidDist; congr; funext ut; dsimp only
            let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
              { toFun := fun z => (fun j => ((z j).1.1, (z j).2), fun j => (z j).1.2)
                invFun := fun p j => (((p.1 j).1, p.2 j), (p.1 j).2)
                left_inv := fun z => by ext j <;> rfl
                right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single ut]
            · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j b => (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).pmf (((ut j).1, b), (ut j).2))]
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp only [ProbDist.map]
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, Prod.mk.injEq]
              rcases h : ut j with ⟨u, t⟩
              cases u <;> cases t <;> simp [wynerJoint, sign] <;> ring
            · intro ut' _ hne; simp [e3, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h1, map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        -- `W_ut` is `DSBS((1 - √r)/2)`!
        have hWut : W_ut = dsbs (Real.sqrt r) (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.mpr (le_of_lt hr_lt1)) := by
          unfold W_ut ProbDist.map wynerJoint dsbs; congr; funext ⟨u, t⟩; dsimp only
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          cases u <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
        rw [hWut, shannonEntropy_dsbs]; unfold H_dsbs; rfl
      have hVT : shannonEntropy (P_W.map (fun z => (fun j => (z j).1.2, eT (fun j => (z j).2)))) =
          (m : ℝ) * (1 + bEnt (Real.sqrt r)) := by
        let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × Fin (2 ^ m) :=
          { toFun := fun vt => (fun j => (vt j).1, eT (fun j => (vt j).2))
            invFun := fun p j => (p.1 j, eT.symm p.2 j)
            left_inv := fun vt => by ext j <;> simp
            right_inv := fun ⟨a, b⟩ => by ext j <;> simp }
        let W_vt : ProbDist (Bool × Bool) := (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.2, z.2))
        have hmap : P_W.map (fun z => (fun j => (z j).1.2, eT (fun j => (z j).2))) = (iidDist W_vt m).map e2 := by
          have h1 : P_W.map (fun z j => ((z j).1.2, (z j).2)) = iidDist W_vt m := by
            unfold ProbDist.map P_W W_vt iidDist; congr; funext vt; dsimp only
            let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
              { toFun := fun z => (fun j => ((z j).1.2, (z j).2), fun j => (z j).1.1)
                invFun := fun p j => ((p.2 j, (p.1 j).1), (p.1 j).2)
                left_inv := fun z => by ext j <;> rfl
                right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single vt]
            · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j b => (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).pmf ((b, (vt j).1), (vt j).2))]
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp only [ProbDist.map]
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, Prod.mk.injEq]
              rcases h : vt j with ⟨v, t⟩
              cases v <;> cases t <;> simp [wynerJoint, sign] <;> ring
            · intro vt' _ hne; simp [e3, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h1, map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        have hWvt : W_vt = dsbs (Real.sqrt r) (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.mpr (le_of_lt hr_lt1)) := by
          unfold W_vt ProbDist.map wynerJoint dsbs; congr; funext ⟨v, t⟩; dsimp only
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          cases v <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
        rw [hWvt, shannonEntropy_dsbs]; unfold H_dsbs; rfl
      simp only [JW, map_comp_eq, Function.comp_def]
      rw [hUT, hVT, hUVT, hT]; unfold K_dsbs; ring
    obtain ⟨Q_card, S_card, _, _, P, _, _, h11, _, _, _, _, _⟩ := hρ.2 (2 ^ m) JW hJW_fst hJW_markov
    -- `condEntropy ≤ shannonEntropy (P.map Y) ≤ 2 * m`:
    have hY_le : condEntropy (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1))) ≤ 2 * (m : ℝ) := by
      have h1 : condEntropy (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1))) ≤
          shannonEntropy (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)))) := by
        have hmi := mutualInfo_nonneg (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1)))
        dsimp only [mutualInfo, condEntropy] at hmi ⊢
        have hfst : (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1))).fst =
            P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j))) := by
          rw [← probDist_map_fst, map_comp_eq]; rfl
        rw [hfst] at hmi; linarith
      refine le_trans h1 (le_trans (shannonEntropy_tuple_le_sum m _) ?_)
      calc ∑ j : Fin m, shannonEntropy ((P.map (fun z => (fun l => addFin3 (z.2.2.1 l) (z.2.2.2 l)))).map (fun y => y j))
          ≤ ∑ _j : Fin m, (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            let Pj := P.map (fun z => (z.2.2.1 j, z.2.2.2 j))
            have hmap : (P.map (fun z => (fun l => addFin3 (z.2.2.1 l) (z.2.2.2 l)))).map (fun y => y j) =
                Pj.map (fun ab => addFin3 ab.1 ab.2) := by rw [map_comp_eq, map_comp_eq]; rfl
            rw [hmap]
            have hq := quad_entropy_uncond Pj
            dsimp only at hq
            set sj := expect Pj (fun ab => sign ab.1 * sign ab.2)
            have hsj1 : sj ≤ 1 := by
              calc sj ≤ expect Pj (fun _ => 1) := expect_mono Pj (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
                _ = 1 := expect_const Pj 1
            nlinarith [hq.1, hq.2, L_const_pos, sq_nonneg sj, hsj1]
        _ = 2 * (m : ℝ) := by simp; ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hHr_pos]
    nlinarith
  -- Now construct the `m`-fold tensor witness at `s = x0 r * r - r² / 16` and `ρ = x0 r + cStar * r²`:
  refine le_csSup hbdd ?_
  set s := x0 r * r - r ^ 2 / 16
  set ρ := x0 r + cStar * r ^ 2
  obtain ⟨hs0, hsr_hi, hs_lt, hs_lt_r⟩ := witness_s_bounds hr0 hr1
  change 0 < s at hs0; change s / r ≤ 4 / 5 at hsr_hi; change s < 1 / 6 at hs_lt; change s < r at hs_lt_r
  have hs_m1 : -1 ≤ s := by linarith only [hs0]
  have hs_le1 : s ≤ 1 := by linarith only [hs_lt]
  have hρ_pos : 0 < ρ := by unfold ρ; have := cStar_pos; have := (x0_bounds_small (le_of_lt hr0) hr1).1; positivity
  refine ⟨le_of_lt hρ_pos, fun T_card _ J hJ_fst hJ_markov => ?_⟩
  -- Take `Q_card = 1`, `S_card = 2^m` (representing `S^m : Fin m → Bool`), and `P` = `m`-fold i.i.d. `wynerJoint s`!
  let eS : (Fin m → Bool) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  haveI : NeZero (2 ^ m) := ⟨by positivity⟩
  let P_Ws := iidDist (wynerJoint s (le_of_lt hs0) hs_le1) m
  let P : ProbDist (Fin 1 × Fin (2 ^ m) × (Fin m → Bool) × (Fin m → Bool)) :=
    P_Ws.map (fun z => (0, eS (fun j => (z j).2), fun j => (z j).1.1, fun j => (z j).1.2))
  refine ⟨1, 2 ^ m, inferInstance, inferInstance, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Conditional independence `X₁^m ⊥ X₂^m | (S^m, Q)`:
    -- Same calculation as `hJW_markov` above (with `s` in place of `r` and trivial `Q = 0`):
    unfold condMutualInfo P; dsimp only
    rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
    have hT : shannonEntropy (P_Ws.map (fun z => (eS (fun j => (z j).2), (0 : Fin 1)))) = (m : ℝ) * 1 := by
      let e0 : (Fin m → Bool) ≃ Fin (2 ^ m) × Fin 1 :=
        { toFun := fun τ => (eS τ, 0), invFun := fun p => eS.symm p.1,
          left_inv := fun τ => by simp, right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (Subsingleton.elim _ _) }
      have h1 : P_Ws.map (fun z => (eS (fun j => (z j).2), (0 : Fin 1))) =
          (P_Ws.map (fun z j => (z j).2)).map e0 := by rw [map_comp_eq]; rfl
      rw [h1, shannonEntropy_map_equiv e0]
      have h2 : P_Ws.map (fun z j => (z j).2) = iidDist (ProbDist.uniform : ProbDist Bool) m := by
        unfold ProbDist.map P_Ws iidDist; congr; funext τ; dsimp only
        let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
          { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun z => by ext j <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
        rw [sum_equiv_symm eW, Fintype.sum_prod_type_right, Finset.sum_eq_single τ]
        · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
          rw [← Fintype.prod_sum (fun j uv => (wynerJoint s (le_of_lt hs0) hs_le1).pmf (uv, τ j))]
          exact Finset.prod_congr rfl fun j _ =>
            congr_fun (congr_arg ProbDist.pmf (wynerJoint_snd (r := s) (le_of_lt hs0) hs_le1)) (τ j)
        · intro τ' _ hne; simp [eW, hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [h2, shannonEntropy_iidDist]
      have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
        unfold shannonEntropy ProbDist.uniform negPLogP log2
        rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
        have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
        rw [one_div, Real.log_inv]; field_simp [hlog]; ring
      rw [hU1]
    have hUVT : shannonEntropy (P_Ws.map (fun z => ((fun j => (z j).1.1), (fun j => (z j).1.2), (eS (fun j => (z j).2), (0 : Fin 1))))) =
        (m : ℝ) * (1 + K_dsbs s) := by
      let e1 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) × (Fin (2 ^ m) × Fin 1) :=
        { toFun := fun z => (fun j => (z j).1.1, fun j => (z j).1.2, (eS (fun j => (z j).2), 0))
          invFun := fun p j => ((p.1 j, p.2.1 j), eS.symm p.2.2.1 j)
          left_inv := fun z => by ext j <;> simp
          right_inv := fun ⟨a, b, c, d⟩ => by
            refine Prod.ext (funext fun j => rfl) (Prod.ext (funext fun j => rfl) (Prod.ext ?_ (Subsingleton.elim _ _)))
            simp }
      rw [show P_Ws.map (fun z => ((fun j => (z j).1.1), (fun j => (z j).1.2), (eS (fun j => (z j).2), (0 : Fin 1)))) = P_Ws.map e1 from rfl,
        shannonEntropy_map_equiv e1 P_Ws, shannonEntropy_iidDist]
      have hc := condEntropy_wynerJoint (le_of_lt hs0) hs_le1
      unfold condEntropy at hc; rw [wynerJoint_snd] at hc
      have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
        unfold shannonEntropy ProbDist.uniform negPLogP log2
        rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
        have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
        rw [one_div, Real.log_inv]; field_simp [hlog]; ring
      rw [hU1] at hc
      have hW : shannonEntropy (wynerJoint s (le_of_lt hs0) hs_le1) = 1 + K_dsbs s := by linarith
      rw [hW]
    have hUT : shannonEntropy (P_Ws.map (fun z => (fun j => (z j).1.1, (eS (fun j => (z j).2), (0 : Fin 1))))) =
        (m : ℝ) * (1 + bEnt (Real.sqrt s)) := by
      let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin (2 ^ m) × Fin 1) :=
        { toFun := fun ut => (fun j => (ut j).1, (eS (fun j => (ut j).2), 0))
          invFun := fun p j => (p.1 j, eS.symm p.2.1 j)
          left_inv := fun ut => by ext j <;> simp
          right_inv := fun ⟨a, b, c⟩ => by
            refine Prod.ext (funext fun j => rfl) (Prod.ext ?_ (Subsingleton.elim _ _))
            simp }
      let W_ut := (wynerJoint s (le_of_lt hs0) hs_le1).map (fun z => (z.1.1, z.2))
      have hmap : P_Ws.map (fun z => (fun j => (z j).1.1, (eS (fun j => (z j).2), (0 : Fin 1)))) = (iidDist W_ut m).map e2 := by
        have h1 : P_Ws.map (fun z j => ((z j).1.1, (z j).2)) = iidDist W_ut m := by
          unfold ProbDist.map P_Ws W_ut iidDist; congr; funext ut; dsimp only
          let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
            { toFun := fun z => (fun j => ((z j).1.1, (z j).2), fun j => (z j).1.2)
              invFun := fun p j => (((p.1 j).1, p.2 j), (p.1 j).2)
              left_inv := fun z => by ext j <;> rfl
              right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
          rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single ut]
          · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
            rw [← Fintype.prod_sum (fun j b => (wynerJoint s (le_of_lt hs0) hs_le1).pmf (((ut j).1, b), (ut j).2))]
            refine Finset.prod_congr rfl fun j _ => ?_
            dsimp only [ProbDist.map]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, Prod.mk.injEq]
            rcases h : ut j with ⟨u, t⟩
            cases u <;> cases t <;> simp [wynerJoint, sign] <;> ring
          · intro ut' _ hne; simp [e3, hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [← h1, map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
      have hWut : W_ut = dsbs (Real.sqrt s) (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs_le1) := by
        unfold W_ut ProbDist.map wynerJoint dsbs; congr; funext ⟨u, t⟩; dsimp only
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        cases u <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
      rw [hWut, shannonEntropy_dsbs]; unfold H_dsbs; rfl
    have hVT : shannonEntropy (P_Ws.map (fun z => (fun j => (z j).1.2, (eS (fun j => (z j).2), (0 : Fin 1))))) =
        (m : ℝ) * (1 + bEnt (Real.sqrt s)) := by
      let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin (2 ^ m) × Fin 1) :=
        { toFun := fun vt => (fun j => (vt j).1, (eS (fun j => (vt j).2), 0))
          invFun := fun p j => (p.1 j, eS.symm p.2.1 j)
          left_inv := fun vt => by ext j <;> simp
          right_inv := fun ⟨a, b, c⟩ => by
            refine Prod.ext (funext fun j => rfl) (Prod.ext ?_ (Subsingleton.elim _ _))
            simp }
      let W_vt := (wynerJoint s (le_of_lt hs0) hs_le1).map (fun z => (z.1.2, z.2))
      have hmap : P_Ws.map (fun z => (fun j => (z j).1.2, (eS (fun j => (z j).2), (0 : Fin 1)))) = (iidDist W_vt m).map e2 := by
        have h1 : P_Ws.map (fun z j => ((z j).1.2, (z j).2)) = iidDist W_vt m := by
          unfold ProbDist.map P_Ws W_vt iidDist; congr; funext vt; dsimp only
          let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
            { toFun := fun z => (fun j => ((z j).1.2, (z j).2), fun j => (z j).1.1)
              invFun := fun p j => ((p.2 j, (p.1 j).1), (p.1 j).2)
              left_inv := fun z => by ext j <;> rfl
              right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
          rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single vt]
          · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
            rw [← Fintype.prod_sum (fun j b => (wynerJoint s (le_of_lt hs0) hs_le1).pmf ((b, (vt j).1), (vt j).2))]
            refine Finset.prod_congr rfl fun j _ => ?_
            dsimp only [ProbDist.map]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, Prod.mk.injEq]
            rcases h : vt j with ⟨v, t⟩
            cases v <;> cases t <;> simp [wynerJoint, sign] <;> ring
          · intro vt' _ hne; simp [e3, hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [← h1, map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
      have hWvt : W_vt = dsbs (Real.sqrt s) (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs_le1) := by
        unfold W_vt ProbDist.map wynerJoint dsbs; congr; funext ⟨v, t⟩; dsimp only
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        cases v <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
      rw [hWvt, shannonEntropy_dsbs]; unfold H_dsbs; rfl
    simp only [P, map_comp_eq, Function.comp_def]
    rw [hUT, hVT, hUVT, hT]; unfold K_dsbs; ring
  · -- Non-interactive simulation `IsNIS m hr0 hr_lt1`: use `ℓ = m`, `K₁ = id`, `K₂ = BSC((1 - s/r)/2)^⊗m`!
    intro q hq
    have hq0 : q = 0 := Subsingleton.elim q 0
    subst hq0
    let K₁ : DMC (Fin m → Bool) (Fin m → Bool) :=
      { trans := fun u x => if x = u then 1 else 0
        nonneg := fun _ _ => by split_ifs <;> norm_num
        sum_one := fun _ => by simp }
    let α : ℝ := (1 - s / r) / 2
    have hsr_le1 : s / r ≤ 1 := le_trans hsr_hi (by norm_num)
    have hα0 : 0 ≤ α := by unfold α; linarith
    have hα1 : α ≤ 1 := by unfold α; have : 0 ≤ s / r := div_nonneg (le_of_lt hs0) (le_of_lt hr0); linarith
    let K₂ : DMC (Fin m → Bool) (Fin m → Bool) := (bsc α hα0 hα1).power m
    refine ⟨m, K₁, K₂, fun x₁ x₂ => ?_⟩
    -- Both sides equal `∏ j, (dsbs s).pmf (x₁ j, x₂ j)`!
    have hlhs : (P.map (fun z => (z.1, z.2.2))).pmf (0, (x₁, x₂)) / (P.map Prod.fst).pmf 0 =
        ∏ j : Fin m, (dsbs s hs_m1 hs_le1).pmf (x₁ j, x₂ j) := by
      have hP0 : (P.map Prod.fst).pmf 0 = 1 := by
        unfold P; rw [map_comp_eq]; unfold ProbDist.map; dsimp only; simp [P_Ws.sum_one]
      rw [hP0, div_one]
      have hPmap : P.map (fun z => (z.1, z.2.2)) = P_Ws.map (fun z => ((0 : Fin 1), (fun j => (z j).1.1, fun j => (z j).1.2))) := by
        unfold P; rw [map_comp_eq]; rfl
      rw [hPmap]
      unfold ProbDist.map P_Ws iidDist; dsimp only
      let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
        { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun z => by ext j <;> rfl
          right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
      rw [sum_equiv_symm eW, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun j => (x₁ j, x₂ j))]
      · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
        rw [← Fintype.prod_sum (fun j t => (wynerJoint s (le_of_lt hs0) hs_le1).pmf ((x₁ j, x₂ j), t))]
        exact Finset.prod_congr rfl fun j _ =>
          congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hs0) hs_le1)) (x₁ j, x₂ j)
      · intro uv _ hne
        have : ¬ ((0 : Fin 1), (fun j => (uv j).1, fun j => (uv j).2)) = (0, (x₁, x₂)) := by
          intro h; apply hne; ext j
          · exact congr_fun (Prod.mk.inj (Prod.mk.inj h).2).1 j
          · exact congr_fun (Prod.mk.inj (Prod.mk.inj h).2).2 j
        simp [eW, this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    dsimp only; rw [hlhs]
    -- Compute RHS: `K₁` forces `u = x₁`, and `BSC(α)` on `v` scales correlation `r` by `1 - 2α = s/r` to `s`!
    unfold K₁ K₂ DMC.power bsc iidDist
    dsimp only
    let e : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
      { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun uv => by ext j <;> rfl
        right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
    rw [sum_equiv_symm e, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
    · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, mul_one]
      have hfac : ∀ v : Fin m → Bool,
          (∏ j : Fin m, (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (x₁ j, v j)) *
            (∏ j : Fin m, if v j = x₂ j then 1 - α else α) =
          ∏ j : Fin m, (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (x₁ j, v j) *
            (if v j = x₂ j then 1 - α else α) := fun v => (Finset.prod_mul_distrib).symm
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun j b => (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (x₁ j, b) *
        (if b = x₂ j then 1 - α else α))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      have hsr_mul : r * (1 - 2 * α) = s := by unfold α; field_simp [ne_of_gt hr0]; ring
      cases x₁ j <;> cases x₂ j <;> simp [dsbs, sign] <;> nlinarith [hsr_mul]
    · intro u _ hne; refine Finset.sum_eq_zero fun v _ => by simp [e, Ne.symm hne]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · -- (11) `ρ m H(r) ≤ H(Y^m | Q) = m F(s)`:
    have hY : condEntropy (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1))) =
        (m : ℝ) * F_env s := by
      have h1 : P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), z.1)) =
          (iidDist ((dsbs s hs_m1 hs_le1).map (fun uv => addFin3 uv.1 uv.2)) m).map (fun y => (y, (0 : Fin 1))) := by
        unfold P; rw [map_comp_eq]
        have hPW_fst : P_Ws.map (fun z j => (z j).1) = iidDist (dsbs s hs_m1 hs_le1) m := by
          unfold ProbDist.map P_Ws iidDist; congr; funext uv; dsimp only
          let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
            { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
              invFun := fun p j => (p.1 j, p.2 j)
              left_inv := fun z => by ext j <;> rfl
              right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
          rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single uv]
          · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
            rw [← Fintype.prod_sum (fun j t => (wynerJoint s (le_of_lt hs0) hs_le1).pmf (uv j, t))]
            exact Finset.prod_congr rfl fun j _ =>
              congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hs0) hs_le1)) (uv j)
          · intro uv' _ hne; simp [eW, hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have hiid_map : (iidDist (dsbs s hs_m1 hs_le1) m).map (fun uv j => addFin3 (uv j).1 (uv j).2) =
            iidDist ((dsbs s hs_m1 hs_le1).map (fun uv => addFin3 uv.1 uv.2)) m := by
          unfold ProbDist.map iidDist; congr; funext y; dsimp only
          symm
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun uv _ => ?_
          by_cases hy : (fun j => addFin3 (uv j).1 (uv j).2) = y
          · subst hy; simp
          · rw [if_neg hy]
            have hex : ∃ j, addFin3 (uv j).1 (uv j).2 ≠ y j := by
              by_contra hall; push_neg at hall; exact hy (funext hall)
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        calc P_Ws.map (fun z => (fun j => addFin3 (z j).1.1 (z j).1.2, (0 : Fin 1)))
            = ((P_Ws.map (fun z j => (z j).1)).map (fun uv j => addFin3 (uv j).1 (uv j).2)).map (fun y => (y, (0 : Fin 1))) := by
                rw [map_comp_eq, map_comp_eq]; rfl
          _ = _ := by rw [hPW_fst, hiid_map]
      rw [h1]
      unfold condEntropy
      have hsnd0 : shannonEntropy (((iidDist ((dsbs s hs_m1 hs_le1).map (fun uv => addFin3 uv.1 uv.2)) m).map
          (fun y => (y, (0 : Fin 1)))).snd) = 0 := shannonEntropy_fin1 _
      rw [hsnd0, sub_zero]
      let e0 : (Fin m → Fin 3) ≃ (Fin m → Fin 3) × Fin 1 :=
        { toFun := fun y => (y, 0), invFun := Prod.fst, left_inv := fun _ => rfl,
          right_inv := fun ⟨_, b⟩ => Prod.ext rfl (Subsingleton.elim _ _) }
      rw [show (iidDist ((dsbs s hs_m1 hs_le1).map (fun uv => addFin3 uv.1 uv.2)) m).map (fun y => (y, (0 : Fin 1))) =
          (iidDist ((dsbs s hs_m1 hs_le1).map (fun uv => addFin3 uv.1 uv.2)) m).map e0 from rfl,
        shannonEntropy_map_equiv e0, shannonEntropy_iidDist]
      congr 1
      -- `shannonEntropy ((dsbs s).map addFin3) = F_env s`:
      have hch := entropy_addFin3_chain (dsbs s hs_m1 hs_le1)
      have hs_eq : expect (dsbs s hs_m1 hs_le1) (fun x => sign x.1 * sign x.2) = s := by
        unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]; ring
      have hpp : (dsbs s hs_m1 hs_le1).pmf (true, true) = (1 + s) / 4 := by
        simp [dsbs, sign]
      have hmm : (dsbs s hs_m1 hs_le1).pmf (false, false) = (1 + s) / 4 := by
        simp [dsbs, sign]
      simp only [hs_eq, hpp, hmm] at hch
      have hne : (1 + s) / 4 + (1 + s) / 4 ≠ 0 := by linarith only [hs0]
      simp only [hne, sub_self, zero_div, bEnt_zero, mul_one, ↓reduceIte] at hch
      rw [hch]; unfold F_env; rfl
    rw [hY]
    have hF := witness_F_ge hr0 hr1
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · -- (12) `ρ H(U^m, V^m | T) ≤ H(Y^m | S^m, Q) = m G(s)`:
    -- First, by subadditivity + Lemma 7 (`wyner_aux_max`), `condEntropy J ≤ m * K_dsbs r`:
    have hJ_le : condEntropy J ≤ (m : ℝ) * K_dsbs r :=
      wyner_condEntropy_le_mul_K (le_of_lt hr0) hr_lt1 J hJ_fst hJ_markov
    -- Compute `H(Y^m | S^m, Q) = m * G_env s`:
    have hYS : condEntropy (P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), (z.2.1, z.1)))) =
        (m : ℝ) * G_env s := by
      -- For the `m`-fold i.i.d. Wyner coupling, `H(Y^m, S^m) - H(S^m) = m * (H(Y, S) - H(S)) = m * G_env s`:
      let e0 : (Fin m → Fin 3 × Bool) ≃ (Fin m → Fin 3) × (Fin (2 ^ m) × Fin 1) :=
        { toFun := fun ys => (fun j => (ys j).1, (eS (fun j => (ys j).2), 0))
          invFun := fun p j => (p.1 j, eS.symm p.2.1 j)
          left_inv := fun ys => by ext j <;> simp
          right_inv := fun ⟨a, b, c⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext (by simp) (Subsingleton.elim _ _)) }
      let W_ys := (wynerJoint s (le_of_lt hs0) (by linarith)).map (fun z => (addFin3 z.1.1 z.1.2, z.2))
      have hmap : P.map (fun z => ((fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j)), (z.2.1, z.1))) = (iidDist W_ys m).map e0 := by
        unfold P; rw [map_comp_eq]
        have h1 : P_Ws.map (fun z j => (addFin3 (z j).1.1 (z j).1.2, (z j).2)) = iidDist W_ys m := by
          unfold ProbDist.map P_Ws W_ys iidDist; congr; funext ys; dsimp only [ProbDist.map]
          symm
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h : (fun j => (addFin3 (z j).1.1 (z j).1.2, (z j).2)) = ys
          · subst h; simp
          · rw [if_neg h]
            have hex : ∃ j, (addFin3 (z j).1.1 (z j).1.2, (z j).2) ≠ ys j := by
              by_contra hall; push_neg at hall; exact h (funext hall)
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        rw [← h1, map_comp_eq]; rfl
      unfold condEntropy
      rw [hmap, shannonEntropy_map_equiv e0, shannonEntropy_iidDist]
      have hsnd : shannonEntropy (((iidDist W_ys m).map e0).snd) = (m : ℝ) * shannonEntropy W_ys.snd := by
        let e1 : (Fin m → Bool) ≃ Fin (2 ^ m) × Fin 1 :=
          { toFun := fun τ => (eS τ, 0), invFun := fun p => eS.symm p.1,
            left_inv := fun _ => by simp, right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (Subsingleton.elim _ _) }
        have h2 : ((iidDist W_ys m).map e0).snd = (iidDist W_ys.snd m).map e1 := by
          rw [← probDist_map_snd, map_comp_eq]
          have h3 : (iidDist W_ys m).map (fun ys j => (ys j).2) = iidDist W_ys.snd m := by
            unfold ProbDist.map ProbDist.snd iidDist; congr; funext τ; dsimp only
            let eW : (Fin m → Fin 3 × Bool) ≃ (Fin m → Fin 3) × (Fin m → Bool) :=
              { toFun := fun z => (fun j => (z j).1, fun j => (z j).2),
                invFun := fun p j => (p.1 j, p.2 j),
                left_inv := fun z => by ext j <;> rfl, right_inv := fun ⟨_, _⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm eW, Fintype.sum_prod_type_right, Finset.sum_eq_single τ]
            · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j a => W_ys.pmf (a, τ j))]
            · intro τ' _ hne; simp [eW, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h3, map_comp_eq]; rfl
        rw [h2, shannonEntropy_map_equiv e1, shannonEntropy_iidDist]
      rw [hsnd, ← mul_sub]
      congr 1
      -- `condEntropy W_ys = G_env s`:
      change condEntropy W_ys = G_env s
      rw [condEntropy_eq_sum_cond]
      have hW_snd : W_ys.snd = ProbDist.uniform := by
        rw [← probDist_map_snd, show W_ys.map Prod.snd = (wynerJoint s (le_of_lt hs0) (by linarith)).snd from by
          unfold W_ys; rw [map_comp_eq]; exact probDist_map_snd _, wynerJoint_snd]
      simp_rw [hW_snd]
      rw [Fintype.sum_bool]
      have hpos : ∀ t : Bool, 0 < (ProbDist.uniform : ProbDist Bool).pmf t := fun _ => by simp [ProbDist.uniform]
      have hcond : ∀ t : Bool,
          shannonEntropy
            ⟨fun y => W_ys.pmf (y, t) / (ProbDist.uniform : ProbDist Bool).pmf t,
             fun y => div_nonneg (W_ys.nonneg (y, t)) (le_of_lt (hpos t)),
             by rw [← Finset.sum_div]
                have hsum : ∑ y, W_ys.pmf (y, t) = (ProbDist.uniform : ProbDist Bool).pmf t :=
                  congr_fun (congr_arg ProbDist.pmf hW_snd) t
                rw [hsum, div_self (ne_of_gt (hpos t))]⟩ =
          G_env s := by
        intro t
        let Q : ProbDist Bool := ProbDist.bernoulli ((1 + Real.sqrt s * sign t) / 2)
          (by have := Real.sqrt_nonneg s; have := Real.sqrt_le_one.mpr (show s ≤ 1 by linarith); cases t <;> simp [sign] <;> linarith)
          (by have := Real.sqrt_nonneg s; have := Real.sqrt_le_one.mpr (show s ≤ 1 by linarith); cases t <;> simp [sign] <;> linarith)
        have heq : (⟨fun y => W_ys.pmf (y, t) / (ProbDist.uniform : ProbDist Bool).pmf t,
            fun y => div_nonneg (W_ys.nonneg (y, t)) (le_of_lt (hpos t)),
            by rw [← Finset.sum_div]
               have hsum : ∑ y, W_ys.pmf (y, t) = (ProbDist.uniform : ProbDist Bool).pmf t :=
                 congr_fun (congr_arg ProbDist.pmf hW_snd) t
               rw [hsum, div_self (ne_of_gt (hpos t))]⟩ : ProbDist (Fin 3)) =
            (Q.prod Q).map (fun ab => addFin3 ab.1 ab.2) := by
          congr; funext y; dsimp only [W_ys, ProbDist.map, ProbDist.prod, ProbDist.uniform, Q, ProbDist.bernoulli, wynerJoint]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          fin_cases y <;> cases t <;> simp [Fintype.sum_bool, addFin3, sign] <;> ring
        rw [heq]
        have hch := entropy_addFin3_chain (Q.prod Q)
        have hmean : expect Q sign = Real.sqrt s * sign t := by
          unfold expect Q ProbDist.bernoulli; rw [Fintype.sum_bool]; simp [sign]; ring
        have hs_eq : expect (Q.prod Q) (fun ab => sign ab.1 * sign ab.2) = s := by
          unfold expect ProbDist.prod; rw [Fintype.sum_prod_type]
          have : (∑ a : Bool, ∑ b : Bool, Q.pmf a * Q.pmf b * (sign a * sign b)) = (expect Q sign) ^ 2 := by
            unfold expect; rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [this, hmean, mul_pow, Real.sq_sqrt (le_of_lt hs0), sign_sq, mul_one]
        have hpp : (Q.prod Q).pmf (true, true) = ((1 + Real.sqrt s * sign t) / 2) ^ 2 := by
          simp [ProbDist.prod, Q, ProbDist.bernoulli]; ring
        have hmm : (Q.prod Q).pmf (false, false) = ((1 - Real.sqrt s * sign t) / 2) ^ 2 := by
          simp [ProbDist.prod, Q, ProbDist.bernoulli]; ring
        have hsum_pm : (Q.prod Q).pmf (true, true) + (Q.prod Q).pmf (false, false) = (1 + s) / 2 := by
          rw [hpp, hmm]
          have h1 : (Real.sqrt s * sign t) ^ 2 = s := by rw [mul_pow, Real.sq_sqrt (le_of_lt hs0), sign_sq, mul_one]
          linarith [show ((1 + Real.sqrt s * sign t) / 2) ^ 2 + ((1 - Real.sqrt s * sign t) / 2) ^ 2 =
            (1 + (Real.sqrt s * sign t) ^ 2) / 2 by ring]
        have hdiff_pm : (Q.prod Q).pmf (true, true) - (Q.prod Q).pmf (false, false) = Real.sqrt s * sign t := by
          rw [hpp, hmm]; ring
        simp only [hs_eq, hsum_pm, hdiff_pm] at hch
        have hne : (1 + s) / 2 ≠ 0 := by linarith
        simp only [hne, ↓reduceIte] at hch
        have hrat : Real.sqrt s * sign t / ((1 + s) / 2) = sign t * (2 * Real.sqrt s / (1 + s)) := by
          field_simp [show 1 + s ≠ 0 by linarith]
        rw [hrat] at hch
        have hb_sign : bEnt (sign t * (2 * Real.sqrt s / (1 + s))) = bEnt (2 * Real.sqrt s / (1 + s)) := by
          cases t <;> simp [sign, bEnt_even]
        rw [hb_sign] at hch
        have hGeq := G_env_eq_chain (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr (by linarith))
        rw [Real.sq_sqrt (le_of_lt hs0)] at hGeq
        unfold G_env; linarith
      simp only [hpos, ↓reduceDIte, hcond]
      simp [ProbDist.uniform]; ring
    rw [hYS]
    have hG := witness_G_ge hr0 hr1
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · -- (13) `ρ m b(r) ≤ H(X₁^m | X₂^m, Q) = m b(s)`:
    have h13 : condEntropy (P.map (fun z => (z.2.2.1, (z.2.2.2, z.1)))) = (m : ℝ) * bEnt s := by
      have hPW_fst : P_Ws.map (fun z j => (z j).1) = iidDist (dsbs s (by linarith) (by linarith)) m := by
        unfold ProbDist.map P_Ws iidDist; congr; funext uv; dsimp only
        let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
          { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun z => by ext j <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
        rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single uv]
        · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
          rw [← Fintype.prod_sum (fun j t => (wynerJoint s (le_of_lt hs0) (by linarith)).pmf (uv j, t))]
          exact Finset.prod_congr rfl fun j _ =>
            congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hs0) (by linarith))) (uv j)
        · intro uv' _ hne; simp [eW, hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      let e1 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × ((Fin m → Bool) × Fin 1) :=
        { toFun := fun uv => (fun j => (uv j).1, (fun j => (uv j).2, 0)),
          invFun := fun p j => (p.1 j, p.2.1 j),
          left_inv := fun _ => by ext j <;> rfl,
          right_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext (funext fun _ => rfl) (Subsingleton.elim _ _)) }
      have hmap : P.map (fun z => (z.2.2.1, (z.2.2.2, z.1))) = (iidDist (dsbs s (by linarith) (by linarith)) m).map e1 := by
        unfold P; rw [map_comp_eq, ← hPW_fst, map_comp_eq]; rfl
      unfold condEntropy
      rw [hmap, shannonEntropy_map_equiv e1, shannonEntropy_iidDist, shannonEntropy_dsbs]
      have hsnd : shannonEntropy (((iidDist (dsbs s (by linarith) (by linarith)) m).map e1).snd) = (m : ℝ) * 1 := by
        let e2 : (Fin m → Bool) ≃ (Fin m → Bool) × Fin 1 :=
          { toFun := fun v => (v, 0), invFun := Prod.fst, left_inv := fun _ => rfl,
            right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _) }
        have h2 : ((iidDist (dsbs s (by linarith) (by linarith)) m).map e1).snd =
            (iidDist (ProbDist.uniform : ProbDist Bool) m).map e2 := by
          rw [← probDist_map_snd, map_comp_eq]
          have h3 : (iidDist (dsbs s (by linarith) (by linarith)) m).map (fun uv j => (uv j).2) =
              iidDist (ProbDist.uniform : ProbDist Bool) m := by
            unfold ProbDist.map iidDist ProbDist.uniform; congr; funext v; dsimp only
            let eW : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
              { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2),
                invFun := fun p j => (p.1 j, p.2 j),
                left_inv := fun _ => by ext j <;> rfl, right_inv := fun ⟨_, _⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm eW, Fintype.sum_prod_type_right, Finset.sum_eq_single v]
            · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j a => (dsbs s (by linarith) (by linarith)).pmf (a, v j))]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [Fintype.sum_bool]; cases v j <;> simp [dsbs, sign] <;> ring
            · intro v' _ hne; simp [eW, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h3, map_comp_eq]; rfl
        rw [h2, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1]
      rw [hsnd]; unfold H_dsbs; ring
    rw [h13]
    have hρ_le1 : ρ ≤ 1 := by
      unfold ρ
      have := (x0_bounds_small (le_of_lt hr0) hr1).2
      have := cStar_bounds.2
      nlinarith
    have hbs_ge : bEnt r ≤ bEnt s := bEnt_antiOn ⟨le_of_lt hs0, by linarith⟩ ⟨le_of_lt hr0, by linarith⟩ (le_of_lt hs_lt_r)
    have hbr_nn : 0 ≤ bEnt r := bEnt_nonneg (by linarith) (by linarith)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : ρ * bEnt r ≤ bEnt s := by nlinarith only [hρ_le1, hbs_ge, hbr_nn]
    nlinarith only [h1, hm_nn]
  · -- (14) `ρ m b(r) ≤ H(X₂^m | X₁^m, Q) = m b(s)`: symmetric to (13)!
    have h14 : condEntropy (P.map (fun z => (z.2.2.2, (z.2.2.1, z.1)))) = (m : ℝ) * bEnt s := by
      have hPW_fst : P_Ws.map (fun z j => (z j).1) = iidDist (dsbs s (by linarith) (by linarith)) m := by
        unfold ProbDist.map P_Ws iidDist; congr; funext uv; dsimp only
        let eW : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
          { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
            invFun := fun p j => (p.1 j, p.2 j)
            left_inv := fun z => by ext j <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
        rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single uv]
        · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
          rw [← Fintype.prod_sum (fun j t => (wynerJoint s (le_of_lt hs0) (by linarith)).pmf (uv j, t))]
          exact Finset.prod_congr rfl fun j _ =>
            congr_fun (congr_arg ProbDist.pmf (wynerJoint_fst (le_of_lt hs0) (by linarith))) (uv j)
        · intro uv' _ hne; simp [eW, hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      let e1 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × ((Fin m → Bool) × Fin 1) :=
        { toFun := fun uv => (fun j => (uv j).2, (fun j => (uv j).1, 0)),
          invFun := fun p j => (p.2.1 j, p.1 j),
          left_inv := fun _ => by ext j <;> rfl,
          right_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext (funext fun _ => rfl) (Subsingleton.elim _ _)) }
      have hmap : P.map (fun z => (z.2.2.2, (z.2.2.1, z.1))) = (iidDist (dsbs s (by linarith) (by linarith)) m).map e1 := by
        unfold P; rw [map_comp_eq, ← hPW_fst, map_comp_eq]; rfl
      unfold condEntropy
      rw [hmap, shannonEntropy_map_equiv e1, shannonEntropy_iidDist, shannonEntropy_dsbs]
      have hsnd : shannonEntropy (((iidDist (dsbs s (by linarith) (by linarith)) m).map e1).snd) = (m : ℝ) * 1 := by
        let e2 : (Fin m → Bool) ≃ (Fin m → Bool) × Fin 1 :=
          { toFun := fun u => (u, 0), invFun := Prod.fst, left_inv := fun _ => rfl,
            right_inv := fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _) }
        have h2 : ((iidDist (dsbs s (by linarith) (by linarith)) m).map e1).snd =
            (iidDist (ProbDist.uniform : ProbDist Bool) m).map e2 := by
          rw [← probDist_map_snd, map_comp_eq]
          have h3 : (iidDist (dsbs s (by linarith) (by linarith)) m).map (fun uv j => (uv j).1) =
              iidDist (ProbDist.uniform : ProbDist Bool) m := by
            unfold ProbDist.map iidDist ProbDist.uniform; congr; funext u; dsimp only
            let eW : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
              { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2),
                invFun := fun p j => (p.1 j, p.2 j),
                left_inv := fun _ => by ext j <;> rfl, right_inv := fun ⟨_, _⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm eW, Fintype.sum_prod_type, Finset.sum_eq_single u]
            · simp only [eW, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j b => (dsbs s (by linarith) (by linarith)).pmf (u j, b))]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [Fintype.sum_bool]; cases u j <;> simp [dsbs, sign] <;> ring
            · intro u' _ hne; simp [eW, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h3, map_comp_eq]; rfl
        rw [h2, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1]
      rw [hsnd]; unfold H_dsbs; ring
    rw [h14]
    have hρ_le1 : ρ ≤ 1 := by
      unfold ρ
      have := (x0_bounds_small (le_of_lt hr0) hr1).2
      have := cStar_bounds.2
      nlinarith
    have hbs_ge : bEnt r ≤ bEnt s := bEnt_antiOn ⟨le_of_lt hs0, by linarith⟩ ⟨le_of_lt hr0, by linarith⟩ (le_of_lt hs_lt_r)
    have hbr_nn : 0 ≤ bEnt r := bEnt_nonneg (by linarith) (by linarith)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : ρ * bEnt r ≤ bEnt s := by nlinarith only [hρ_le1, hbs_ge, hbr_nn]
    nlinarith only [h1, hm_nn]
  · -- (15) `ρ H(U^m | T) ≤ H(X₁^m | X₂^m, S^m, Q) = m b(√s)`:
    -- Since `H(U^m | T) ≤ H(U^m) ≤ m` and `ρ ≤ 4/5 < 0.875 ≤ b(√s)`:
    have hUT_le : condEntropy (J.map (fun z => (z.1.1, z.2))) ≤ (m : ℝ) := by
      have h1 : condEntropy (J.map (fun z => (z.1.1, z.2))) ≤ log2 (Fintype.card (Fin m → Bool) : ℝ) :=
        condEntropy_le_log2_card _
      have hcard : log2 (Fintype.card (Fin m → Bool) : ℝ) = (m : ℝ) := by
        simp [Fintype.card_fun, Fintype.card_bool, log2, Real.log_pow]
        have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
        field_simp [hlog]
      linarith
    have hRHS : condEntropy (P.map (fun z => (z.2.2.1, (z.2.2.2, z.2.1, z.1)))) = (m : ℝ) * bEnt (Real.sqrt s) := by
      -- `H(X₁^m, X₂^m, S^m, Q) - H(X₂^m, S^m, Q) = m(1 + 2 b(√s)) - m(1 + b(√s)) = m b(√s)`:
      unfold condEntropy P; rw [map_comp_eq]
      let e1 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool) × ((Fin m → Bool) × Fin (2 ^ m) × Fin 1) :=
        { toFun := fun z => (fun j => (z j).1.1, (fun j => (z j).1.2, eS (fun j => (z j).2), 0)),
          invFun := fun p j => ((p.1 j, p.2.1 j), eS.symm p.2.2.1 j),
          left_inv := fun _ => by ext j <;> simp,
          right_inv := fun ⟨_, _, _, _⟩ => Prod.ext (funext fun _ => rfl)
            (Prod.ext (funext fun _ => rfl) (Prod.ext (by simp) (Subsingleton.elim _ _))) }
      have hH1 : shannonEntropy (P_Ws.map e1) = (m : ℝ) * (1 + 2 * bEnt (Real.sqrt s)) := by
        rw [shannonEntropy_map_equiv e1, shannonEntropy_iidDist]
        have hc := condEntropy_wynerJoint (le_of_lt hs0) (by linarith : s ≤ 1)
        unfold condEntropy K_dsbs at hc; rw [wynerJoint_snd] at hc
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1] at hc
        have hW : shannonEntropy (wynerJoint s (le_of_lt hs0) (by linarith : s ≤ 1)) = 1 + 2 * bEnt (Real.sqrt s) := by linarith
        rw [hW]
      have hH2 : shannonEntropy ((P_Ws.map e1).snd) = (m : ℝ) * (1 + bEnt (Real.sqrt s)) := by
        rw [← probDist_map_snd, map_comp_eq]
        let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × Fin (2 ^ m) × Fin 1 :=
          { toFun := fun vt => (fun j => (vt j).1, eS (fun j => (vt j).2), 0),
            invFun := fun p j => (p.1 j, eS.symm p.2.1 j),
            left_inv := fun _ => by ext j <;> simp,
            right_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext (by simp) (Subsingleton.elim _ _)) }
        let W_vt := (wynerJoint s (le_of_lt hs0) (by linarith)).map (fun z => (z.1.2, z.2))
        have hmap : P_Ws.map (Prod.snd ∘ e1) = (iidDist W_vt m).map e2 := by
          have h1 : P_Ws.map (fun z j => ((z j).1.2, (z j).2)) = iidDist W_vt m := by
            unfold ProbDist.map P_Ws W_vt iidDist; congr; funext vt; dsimp only
            let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
              { toFun := fun z => (fun j => ((z j).1.2, (z j).2), fun j => (z j).1.1)
                invFun := fun p j => ((p.2 j, (p.1 j).1), (p.1 j).2)
                left_inv := fun z => by ext j <;> rfl
                right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single vt]
            · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j a => (wynerJoint s (le_of_lt hs0) hs_le1).pmf ((a, (vt j).1), (vt j).2))]
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp only [ProbDist.map]
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, Prod.mk.injEq]
              rcases h : vt j with ⟨v, t⟩
              cases v <;> cases t <;> simp [wynerJoint, sign] <;> ring
            · intro vt' _ hne; simp [e3, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h1, map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        have hWvt : W_vt = dsbs (Real.sqrt s) (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr (by linarith)) := by
          unfold W_vt ProbDist.map wynerJoint dsbs; congr; funext ⟨v, t⟩; dsimp only
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          cases v <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
        rw [hWvt, shannonEntropy_dsbs]; unfold H_dsbs; rfl
      change shannonEntropy (P_Ws.map e1) - shannonEntropy ((P_Ws.map e1).snd) = _
      rw [hH1, hH2]; ring
    rw [hRHS]
    have hρ_le : ρ ≤ 4 / 5 := by
      unfold ρ; have := (x0_bounds_small (le_of_lt hr0) hr1).2; have := cStar_bounds.2; nlinarith
    have hbsq_ge : 4 / 5 ≤ bEnt (Real.sqrt s) := by
      have hb := bEnt_ge_quartic_tail (Real.sqrt_nonneg s) ((Real.sqrt_lt' one_pos).mpr (by linarith))
      rw [Real.sq_sqrt (le_of_lt hs0), show (Real.sqrt s) ^ 4 = s ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (le_of_lt hs0)]] at hb
      have hden : (5 / 6 : ℝ) ≤ 1 - s := by linarith
      have hdiv : L_const / (12 * (1 - s)) ≤ L_const / 10 :=
        div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) (by linarith)
      have hs2 : s ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [hs0, hs_lt]
      have htail : L_const / (12 * (1 - s)) * s ^ 2 ≤ (L_const / 10) * (1 / 6 : ℝ) ^ 2 := by
        have h1 : L_const / (12 * (1 - s)) * s ^ 2 ≤ (L_const / 10) * s ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg s)
        nlinarith only [h1, hs2, L_const_pos]
      nlinarith only [hb, htail, hs_lt, L_const_bounds.2, L_const_pos]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · -- (16) `ρ H(V^m | T) ≤ H(X₂^m | X₁^m, S^m, Q) = m b(√s)`: symmetric to (15)!
    have hVT_le : condEntropy (J.map (fun z => (z.1.2, z.2))) ≤ (m : ℝ) := by
      have h1 : condEntropy (J.map (fun z => (z.1.2, z.2))) ≤ log2 (Fintype.card (Fin m → Bool) : ℝ) :=
        condEntropy_le_log2_card _
      have hcard : log2 (Fintype.card (Fin m → Bool) : ℝ) = (m : ℝ) := by
        simp [Fintype.card_fun, Fintype.card_bool, log2, Real.log_pow]
        have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
        field_simp [hlog]
      linarith
    have hRHS : condEntropy (P.map (fun z => (z.2.2.2, (z.2.2.1, z.2.1, z.1)))) = (m : ℝ) * bEnt (Real.sqrt s) := by
      unfold condEntropy P; rw [map_comp_eq]
      let e1 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool) × ((Fin m → Bool) × Fin (2 ^ m) × Fin 1) :=
        { toFun := fun z => (fun j => (z j).1.2, (fun j => (z j).1.1, eS (fun j => (z j).2), 0)),
          invFun := fun p j => ((p.2.1 j, p.1 j), eS.symm p.2.2.1 j),
          left_inv := fun _ => by ext j <;> simp,
          right_inv := fun ⟨_, _, _, _⟩ => Prod.ext (funext fun _ => rfl)
            (Prod.ext (funext fun _ => rfl) (Prod.ext (by simp) (Subsingleton.elim _ _))) }
      have hH1 : shannonEntropy (P_Ws.map e1) = (m : ℝ) * (1 + 2 * bEnt (Real.sqrt s)) := by
        rw [shannonEntropy_map_equiv e1, shannonEntropy_iidDist]
        have hc := condEntropy_wynerJoint (le_of_lt hs0) (by linarith : s ≤ 1)
        unfold condEntropy K_dsbs at hc; rw [wynerJoint_snd] at hc
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hU1] at hc
        have hW : shannonEntropy (wynerJoint s (le_of_lt hs0) (by linarith : s ≤ 1)) = 1 + 2 * bEnt (Real.sqrt s) := by linarith
        rw [hW]
      have hH2 : shannonEntropy ((P_Ws.map e1).snd) = (m : ℝ) * (1 + bEnt (Real.sqrt s)) := by
        rw [← probDist_map_snd, map_comp_eq]
        let e2 : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × Fin (2 ^ m) × Fin 1 :=
          { toFun := fun ut => (fun j => (ut j).1, eS (fun j => (ut j).2), 0),
            invFun := fun p j => (p.1 j, eS.symm p.2.1 j),
            left_inv := fun _ => by ext j <;> simp,
            right_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext (by simp) (Subsingleton.elim _ _)) }
        let W_ut := (wynerJoint s (le_of_lt hs0) (by linarith)).map (fun z => (z.1.1, z.2))
        have hmap : P_Ws.map (Prod.snd ∘ e1) = (iidDist W_ut m).map e2 := by
          have h1 : P_Ws.map (fun z j => ((z j).1.1, (z j).2)) = iidDist W_ut m := by
            unfold ProbDist.map P_Ws W_ut iidDist; congr; funext ut; dsimp only
            let e3 : (Fin m → (Bool × Bool) × Bool) ≃ (Fin m → Bool × Bool) × (Fin m → Bool) :=
              { toFun := fun z => (fun j => ((z j).1.1, (z j).2), fun j => (z j).1.2)
                invFun := fun p j => (((p.1 j).1, p.2 j), (p.1 j).2)
                left_inv := fun z => by ext j <;> rfl
                right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
            rw [sum_equiv_symm e3, Fintype.sum_prod_type, Finset.sum_eq_single ut]
            · simp only [e3, Equiv.coe_fn_symm_mk, ↓reduceIte]
              rw [← Fintype.prod_sum (fun j b => (wynerJoint s (le_of_lt hs0) hs_le1).pmf (((ut j).1, b), (ut j).2))]
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp only [ProbDist.map]
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, Prod.mk.injEq]
              rcases h : ut j with ⟨u, t⟩
              cases u <;> cases t <;> simp [wynerJoint, sign] <;> ring
            · intro ut' _ hne; simp [e3, hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [← h1, map_comp_eq]; rfl
        rw [hmap, shannonEntropy_map_equiv e2, shannonEntropy_iidDist]
        have hWut : W_ut = dsbs (Real.sqrt s) (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr (by linarith)) := by
          unfold W_ut ProbDist.map wynerJoint dsbs; congr; funext ⟨u, t⟩; dsimp only
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          cases u <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
        rw [hWut, shannonEntropy_dsbs]; unfold H_dsbs; rfl
      change shannonEntropy (P_Ws.map e1) - shannonEntropy ((P_Ws.map e1).snd) = _
      rw [hH1, hH2]; ring
    rw [hRHS]
    have hρ_le : ρ ≤ 4 / 5 := by
      unfold ρ; have := (x0_bounds_small (le_of_lt hr0) hr1).2; have := cStar_bounds.2; nlinarith
    have hbsq_ge : 4 / 5 ≤ bEnt (Real.sqrt s) := by
      have hb := bEnt_ge_quartic_tail (Real.sqrt_nonneg s) ((Real.sqrt_lt' one_pos).mpr (by linarith))
      rw [Real.sq_sqrt (le_of_lt hs0), show (Real.sqrt s) ^ 4 = s ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (le_of_lt hs0)]] at hb
      have hdiv : L_const / (12 * (1 - s)) ≤ L_const / 10 :=
        div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) (by linarith)
      have hs2 : s ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [hs0, hs_lt]
      have htail : L_const / (12 * (1 - s)) * s ^ 2 ≤ (L_const / 10) * (1 / 6 : ℝ) ^ 2 := by
        have h1 : L_const / (12 * (1 - s)) * s ^ 2 ≤ (L_const / 10) * s ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg s)
        nlinarith only [h1, hs2, L_const_pos]
      nlinarith only [hb, htail, hs_lt, L_const_bounds.2, L_const_pos]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

set_option maxHeartbeats 800000 in
/-- Part 1 matching upper bound on `rhoSL r`: for `r ∈ (0, 1/20]`,
    `rhoSL r ≤ x0 r + cStar * r² + 2 * r³`. -/
theorem rhoSL_le_upper {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) :
    rhoSL (le_of_lt hr0) (by linarith) ≤ x0 r + cStar * r ^ 2 + 2 * r ^ 3 := by
  classical
  have hr_lt1 : r < 1 := by linarith
  refine csSup_le ?_ fun ρ hρ => ?_
  · refine ⟨0, le_rfl, fun T_card _ J _ _ => ?_⟩
    let P0 : ProbDist (Fin 1 × Fin 1 × (Fin 1 → Bool) × (Fin 1 → Bool)) :=
      { pmf := fun z => if z = (0, 0, fun _ => false, fun _ => false) then 1 else 0
        nonneg := fun _ => by split_ifs <;> norm_num
        sum_one := by simp }
    refine ⟨1, 1, inferInstance, inferInstance, P0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `condMutualInfo` of point mass is `0`:
      have hH0 : ∀ {α : Type} [Fintype α] (a₀ : α),
          shannonEntropy (P0.map (fun _ => a₀)) = 0 := fun a₀ => by
        unfold shannonEntropy ProbDist.map P0 negPLogP log2
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ hne; simp [Ne.symm hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      unfold condMutualInfo
      have h1 : (P0.map (fun z => (z.2.2.1, z.2.2.2, (z.2.1, z.1)))) =
          P0.map (fun _ => (fun _ => false, fun _ => false, ((0 : Fin 1), (0 : Fin 1)))) := by
        unfold ProbDist.map P0; congr; funext x; dsimp only
        trans (if (fun _ => false, fun _ => false, ((0 : Fin 1), (0 : Fin 1))) = x then (1 : ℝ) else 0)
        · rw [Finset.sum_eq_single (0, 0, fun _ => false, fun _ => false)]
          · simp
          · intro z _ hne; rw [if_neg hne]; simp
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · symm
          rw [Finset.sum_eq_single (0, 0, fun _ => false, fun _ => false)]
          · simp
          · intro z _ hne; rw [if_neg hne]; simp
          · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [h1]
      simp only [map_comp_eq, Function.comp_def]
      rw [hH0, hH0, hH0]
      ring
    · intro q hq
      have hq0 : q = 0 := Subsingleton.elim q 0; subst hq0
      let K : DMC (Fin 1 → Bool) (Fin 1 → Bool) :=
        { trans := fun _ x => if x = fun _ => false then 1 else 0
          nonneg := fun _ _ => by split_ifs <;> norm_num
          sum_one := fun _ => by simp }
      refine ⟨1, K, K, fun x₁ x₂ => ?_⟩
      have hP0_1 : (P0.map Prod.fst).pmf 0 = 1 := by
        unfold P0 ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (0, 0, fun _ => false, fun _ => false)]
        · simp
        · intro z _ hne; rw [if_neg hne]; simp
        · intro hc; exact absurd (Finset.mem_univ _) hc
      dsimp only
      rw [hP0_1, div_one]
      unfold P0 ProbDist.map K; dsimp only
      rw [Finset.sum_eq_single (0, 0, fun _ => false, fun _ => false)]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [← Finset.sum_mul, ← Finset.sum_mul, (iidDist _ 1).sum_one, one_mul]
        by_cases h1 : x₁ = fun _ => false <;> by_cases h2 : x₂ = fun _ => false <;> simp [h1, h2, eq_comm]
      · intro z _ hne; rw [if_neg hne]; simp
      · intro hc; exact absurd (Finset.mem_univ _) hc
    all_goals
      simp only [zero_mul]
      exact condEntropy_nonneg _
  · by_cases hle : ρ ≤ x0 r
    · have hc0 := cStar_pos
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      have hr3 : 0 ≤ r ^ 3 := by positivity
      nlinarith
    · push_neg at hle
      -- Apply `hρ.2` to the single-letter symmetric Wyner auxiliary `T = Fin 2`:
      let eT : Bool ≃ Fin 2 := ⟨fun b => if b then 1 else 0, fun i => i = 1,
        fun b => by cases b <;> rfl, fun i => by fin_cases i <;> rfl⟩
      let JW : ProbDist (((Fin 1 → Bool) × (Fin 1 → Bool)) × Fin 2) :=
        (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
          (fun z => ((fun _ => z.1.1, fun _ => z.1.2), eT z.2))
      have hJW_fst : JW.fst = (iidDist (dsbs r (by linarith) (le_of_lt hr_lt1)) 1).map
          (fun uv => (fun j => (uv j).1, fun j => (uv j).2)) := by
        rw [← probDist_map_fst]; unfold JW; simp only [map_comp_eq, Function.comp_def]
        have h1 : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (fun _ : Fin 1 => z.1.1, fun _ : Fin 1 => z.1.2)) =
            (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).fst.map (fun uv => (fun _ : Fin 1 => uv.1, fun _ : Fin 1 => uv.2)) := by
          rw [← probDist_map_fst, map_comp_eq]; rfl
        rw [h1, wynerJoint_fst (le_of_lt hr0) (le_of_lt hr_lt1)]
        unfold ProbDist.map iidDist; congr; funext x; dsimp only
        let e1 : (Fin 1 → Bool × Bool) ≃ Bool × Bool := ⟨fun f => f 0, fun uv _ => uv,
          fun f => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
        rw [sum_equiv_symm e1]
        refine Finset.sum_congr rfl fun uv _ => by simp [e1]
      have hJW_markov : IsMarkovChain (JW.map (fun z => (z.1.1, z.2, z.1.2))) := by
        -- Same as `m = 1` case of `wynerJoint` conditional independence:
        unfold IsMarkovChain condMutualInfo JW; dsimp only
        rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]
        have hU1 : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        have hT : shannonEntropy ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => eT z.2)) = 1 := by
          have h1 : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => eT z.2) =
              (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).snd.map eT := by rw [← probDist_map_snd, map_comp_eq]; rfl
          rw [h1, shannonEntropy_map_equiv eT, wynerJoint_snd, hU1]
        have hUVT : shannonEntropy ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
            (fun z => (fun _ : Fin 1 => z.1.1, fun _ : Fin 1 => z.1.2, eT z.2))) = 1 + K_dsbs r := by
          let e1 : ((Bool × Bool) × Bool) ≃ (Fin 1 → Bool) × (Fin 1 → Bool) × Fin 2 :=
            { toFun := fun z => (fun _ => z.1.1, fun _ => z.1.2, eT z.2),
              invFun := fun p => ((p.1 0, p.2.1 0), eT.symm p.2.2),
              left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp,
              right_inv := fun ⟨a, b, c⟩ => Prod.ext (funext fun i => by fin_cases i; rfl)
                (Prod.ext (funext fun i => by fin_cases i; rfl) (by simp)) }
          rw [show (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
            (fun z => (fun _ : Fin 1 => z.1.1, fun _ : Fin 1 => z.1.2, eT z.2)) =
            (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map e1 from rfl, shannonEntropy_map_equiv e1]
          have hc := condEntropy_wynerJoint (le_of_lt hr0) (le_of_lt hr_lt1)
          unfold condEntropy at hc; rw [wynerJoint_snd, hU1] at hc; linarith
        have hUT : shannonEntropy ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
            (fun z => (fun _ : Fin 1 => z.1.1, eT z.2))) = 1 + bEnt (Real.sqrt r) := by
          let e2 : Bool × Bool ≃ (Fin 1 → Bool) × Fin 2 :=
            { toFun := fun ut => (fun _ => ut.1, eT ut.2), invFun := fun p => (p.1 0, eT.symm p.2),
              left_inv := fun ⟨_, _⟩ => by simp,
              right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by fin_cases i; rfl) (by simp) }
          have hWut : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.1, z.2)) =
              dsbs (Real.sqrt r) (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.mpr (le_of_lt hr_lt1)) := by
            unfold ProbDist.map wynerJoint dsbs; congr; funext ⟨u, t⟩; dsimp only
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            cases u <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
          have hmap : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (fun _ : Fin 1 => z.1.1, eT z.2)) =
              ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.1, z.2))).map e2 := by
            rw [map_comp_eq]; rfl
          rw [hmap, shannonEntropy_map_equiv e2, hWut, shannonEntropy_dsbs]; unfold H_dsbs; rfl
        have hVT : shannonEntropy ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
            (fun z => (fun _ : Fin 1 => z.1.2, eT z.2))) = 1 + bEnt (Real.sqrt r) := by
          let e2 : Bool × Bool ≃ (Fin 1 → Bool) × Fin 2 :=
            { toFun := fun vt => (fun _ => vt.1, eT vt.2), invFun := fun p => (p.1 0, eT.symm p.2),
              left_inv := fun ⟨_, _⟩ => by simp,
              right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by fin_cases i; rfl) (by simp) }
          have hWvt : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.2, z.2)) =
              dsbs (Real.sqrt r) (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.mpr (le_of_lt hr_lt1)) := by
            unfold ProbDist.map wynerJoint dsbs; congr; funext ⟨v, t⟩; dsimp only
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            cases v <;> cases t <;> simp [Fintype.sum_bool, sign] <;> ring
          have hmap : (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (fun _ : Fin 1 => z.1.2, eT z.2)) =
              ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map (fun z => (z.1.2, z.2))).map e2 := by
            rw [map_comp_eq]; rfl
          rw [hmap, shannonEntropy_map_equiv e2, hWvt, shannonEntropy_dsbs]; unfold H_dsbs; rfl
        simp only [JW, map_comp_eq, Function.comp_def]
        rw [hUT, hVT, hUVT, hT]; unfold K_dsbs; ring
      obtain ⟨Q_card, S_card, _, _, P, hci, _, h11, h12, _, _, _, _⟩ := hρ.2 2 JW hJW_fst hJW_markov
      have hJW_cond : condEntropy JW = K_dsbs r := by
        let e1 : ((Bool × Bool) × Bool) ≃ ((Fin 1 → Bool) × (Fin 1 → Bool)) × Fin 2 :=
          { toFun := fun z => ((fun _ => z.1.1, fun _ => z.1.2), eT z.2),
            invFun := fun p => ((p.1.1 0, p.1.2 0), eT.symm p.2),
            left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp,
            right_inv := fun ⟨⟨a, b⟩, c⟩ => Prod.ext (Prod.ext (funext fun i => by fin_cases i; rfl)
              (funext fun i => by fin_cases i; rfl)) (by simp) }
        unfold condEntropy JW
        rw [show (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map
          (fun z => ((fun _ : Fin 1 => z.1.1, fun _ : Fin 1 => z.1.2), eT z.2)) =
          (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map e1 from rfl, shannonEntropy_map_equiv e1]
        have hsnd : ((wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).map e1).snd =
            (wynerJoint r (le_of_lt hr0) (le_of_lt hr_lt1)).snd.map eT := by
          rw [← probDist_map_snd, ← probDist_map_snd, map_comp_eq, map_comp_eq]; rfl
        rw [hsnd, shannonEntropy_map_equiv eT]
        exact condEntropy_wynerJoint (le_of_lt hr0) (le_of_lt hr_lt1)
      rw [hJW_cond] at h12
      simp only [Nat.cast_one, mul_one] at h11
      -- Define `s_q = E[X₁ X₂ | Q = q]`, `sbar = E[s_Q]`, `s2bar = E[s_Q²]`:
      set P_Q := P.map Prod.fst
      let s_q : Fin Q_card → ℝ := fun q =>
        if h : 0 < P_Q.pmf q then
          expect ⟨fun x => (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) / P_Q.pmf q,
            fun x => div_nonneg ((P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).nonneg (q, x)) (le_of_lt h),
            by rw [← Finset.sum_div]; have : ∑ x : Bool × Bool, (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) = P_Q.pmf q := by
                 unfold P_Q ProbDist.map; dsimp only; rw [Finset.sum_comm]
                 refine Finset.sum_congr rfl fun z _ => ?_
                 rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                 · simp
                 · intro b _ hne; simp [Ne.symm hne]
                 · intro hc; exact absurd (Finset.mem_univ _) hc
               rw [this, div_self (ne_of_gt h)]⟩ (fun x => sign x.1 * sign x.2)
        else 0
      set sbar := expect P_Q s_q
      set s2bar := expect P_Q (fun q => (s_q q) ^ 2)
      -- From (11) + Lemma 1(1): `ρ H(r) ≤ 3/2 + sbar/2 - (L/2) s2bar`:
      have hbound1 : ρ * H_dsbs r ≤ 3 / 2 + sbar / 2 - (L_const / 2) * s2bar := by
        refine le_trans h11 ?_
        rw [condEntropy_eq_sum_cond]
        have h1 : (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), z.1))).snd = P_Q := by
          rw [← probDist_map_snd, map_comp_eq]; rfl
        simp_rw [h1]
        have hslot : ∀ q : Fin Q_card,
            (if h : 0 < P_Q.pmf q then
              P_Q.pmf q * shannonEntropy
                ⟨fun y => (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), z.1))).pmf (y, q) / P_Q.pmf q,
                 fun y => div_nonneg ((P.map _).nonneg (y, q)) (le_of_lt h),
                 by rw [← Finset.sum_div]
                    have hsum : ∑ y, (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), z.1))).pmf (y, q) = P_Q.pmf q :=
                      congr_fun (congr_arg ProbDist.pmf h1) q
                    rw [hsum, div_self (ne_of_gt h)]⟩
            else 0) ≤ P_Q.pmf q * (3 / 2 + s_q q / 2 - (L_const / 2) * (s_q q) ^ 2) := by
          intro q
          split_ifs with hq
          · refine mul_le_mul_of_nonneg_left ?_ (P_Q.nonneg q)
            let Pq : ProbDist (Bool × Bool) :=
              ⟨fun x => (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) / P_Q.pmf q,
               fun x => div_nonneg ((P.map _).nonneg (q, x)) (le_of_lt hq),
               by rw [← Finset.sum_div]; have : ∑ x : Bool × Bool, (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) = P_Q.pmf q := by
                    unfold P_Q ProbDist.map; dsimp only; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                    · simp
                    · intro b _ hne; simp [Ne.symm hne]
                    · intro hc; exact absurd (Finset.mem_univ _) hc
                  rw [this, div_self (ne_of_gt hq)]⟩
            let eY : Fin 3 ≃ (Fin 1 → Fin 3) := ⟨fun y _ => y, fun f => f 0,
              fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
            have hmap : (⟨fun y => (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), z.1))).pmf (y, q) / P_Q.pmf q,
                fun y => div_nonneg ((P.map _).nonneg (y, q)) (le_of_lt hq),
                by rw [← Finset.sum_div]
                   have hsum : ∑ y, (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), z.1))).pmf (y, q) = P_Q.pmf q :=
                     congr_fun (congr_arg ProbDist.pmf h1) q
                   rw [hsum, div_self (ne_of_gt hq)]⟩ :
                ProbDist (Fin 1 → Fin 3)) = (Pq.map (fun x => addFin3 x.1 x.2)).map eY := by
              congr; funext y; dsimp only [Pq, ProbDist.map, eY]
              rw [Finset.sum_eq_single (y 0)]
              · rw [if_pos (funext fun i => by fin_cases i; rfl)]
                trans ((∑ x : Bool × Bool, if addFin3 x.1 x.2 = y 0 then
                    ∑ z, if (z.1, (z.2.2.1 0, z.2.2.2 0)) = (q, x) then P.pmf z else 0 else 0) / P_Q.pmf q)
                · congr 1
                  symm
                  trans (∑ x : Bool × Bool, ∑ z, if addFin3 x.1 x.2 = y 0 then
                      if (z.1, (z.2.2.1 0, z.2.2.2 0)) = (q, x) then P.pmf z else 0 else 0)
                  · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                  · have hiff : (fun j : Fin 1 => addFin3 (z.2.2.1 j) (z.2.2.2 j)) = y ↔ addFin3 (z.2.2.1 0) (z.2.2.2 0) = y 0 := by
                      constructor
                      · intro h; exact congr_fun h 0
                      · intro h; funext i; fin_cases i; exact h
                    by_cases h1 : z.1 = q <;> by_cases h2 : addFin3 (z.2.2.1 0) (z.2.2.2 0) = y 0 <;> simp [h1, h2, hiff]
                  · intro x _ hne; split_ifs with h1 h2
                    · exact absurd (Prod.mk.inj h2).2.symm hne
                    · rfl
                    · rfl
                  · intro hc; exact absurd (Finset.mem_univ _) hc
                · rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
              · intro a _ hne
                have : eY a ≠ y := fun h => hne (by simpa [eY] using congr_fun h 0)
                rw [if_neg this]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [hmap, shannonEntropy_map_equiv eY]
            have hq_b := quad_entropy_uncond Pq
            have hsq_eq : s_q q = expect Pq (fun x => sign x.1 * sign x.2) := by
              unfold s_q; rw [dif_pos hq]
            rw [hsq_eq]
            exact le_trans hq_b.1 hq_b.2
          · have hq0 : P_Q.pmf q = 0 := le_antisymm (le_of_not_gt hq) (P_Q.nonneg q)
            simp [hq0]
        refine le_trans (Finset.sum_le_sum fun q _ => hslot q) ?_
        have hexp : ∑ q : Fin Q_card, P_Q.pmf q * (3 / 2 + s_q q / 2 - (L_const / 2) * (s_q q) ^ 2) =
            3 / 2 + sbar / 2 - (L_const / 2) * s2bar := by
          unfold sbar s2bar expect
          have h1 : ∀ q, P_Q.pmf q * (3 / 2 + s_q q / 2 - (L_const / 2) * (s_q q) ^ 2) =
              P_Q.pmf q * (3 / 2) + (1 / 2) * (P_Q.pmf q * s_q q) - (L_const / 2) * (P_Q.pmf q * (s_q q) ^ 2) := fun _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            P_Q.sum_one, one_mul]; ring
        rw [hexp]
      -- From (12) + conditional independence `X₁ ⊥ X₂ | (S, Q)` + Lemma 1(2) + Jensen:
      have hbound2 : ρ * K_dsbs r ≤ 3 / 2 + (1 / 2 - L_const) * sbar - (L_const / 6) * s2bar := by
        refine le_trans h12 ?_
        rw [condEntropy_eq_sum_cond]
        set P_SQ := P.map (fun z => (z.2.1, z.1))
        have hsnd : (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), (z.2.1, z.1)))).snd = P_SQ := by
          rw [← probDist_map_snd, map_comp_eq]; rfl
        simp_rw [hsnd]
        -- Conditional independence from `hci`: for every `(s, q)` with `P_SQ(s, q) > 0`, `(X₁(0), X₂(0)) | (S=s, Q=q)` is a product!
        have hind := pmf_eq_condIndep_of_cmi_zero _ hci
        let t_sq : Fin S_card × Fin Q_card → ℝ := fun sq =>
          if h : 0 < P_SQ.pmf sq then
            expect ⟨fun x => (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) / P_SQ.pmf sq,
              fun x => div_nonneg ((P.map _).nonneg (sq, x)) (le_of_lt h),
              by rw [← Finset.sum_div]; have : ∑ x : Bool × Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) = P_SQ.pmf sq := by
                   unfold P_SQ ProbDist.map; dsimp only; rw [Finset.sum_comm]
                   refine Finset.sum_congr rfl fun z _ => ?_
                   rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                   · simp
                   · intro b _ hne; simp [Ne.symm hne]
                   · intro hc; exact absurd (Finset.mem_univ _) hc
                 rw [this, div_self (ne_of_gt h)]⟩ (fun x => sign x.1 * sign x.2)
          else 0
        have hslot : ∀ sq : Fin S_card × Fin Q_card,
            (if h : 0 < P_SQ.pmf sq then
              P_SQ.pmf sq * shannonEntropy
                ⟨fun y => (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), (z.2.1, z.1)))).pmf (y, sq) / P_SQ.pmf sq,
                 fun y => div_nonneg ((P.map _).nonneg (y, sq)) (le_of_lt h),
                 by rw [← Finset.sum_div]
                    have hsum : ∑ y, (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), (z.2.1, z.1)))).pmf (y, sq) = P_SQ.pmf sq :=
                      congr_fun (congr_arg ProbDist.pmf hsnd) sq
                    rw [hsum, div_self (ne_of_gt h)]⟩
            else 0) ≤ P_SQ.pmf sq * (3 / 2 + (1 / 2 - L_const) * t_sq sq - (L_const / 6) * (t_sq sq) ^ 2) := by
          intro sq
          split_ifs with hsq
          · refine mul_le_mul_of_nonneg_left ?_ (P_SQ.nonneg sq)
            let Psq : ProbDist (Bool × Bool) :=
              ⟨fun x => (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) / P_SQ.pmf sq,
               fun x => div_nonneg ((P.map _).nonneg (sq, x)) (le_of_lt hsq),
               by rw [← Finset.sum_div]; have : ∑ x : Bool × Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) = P_SQ.pmf sq := by
                    unfold P_SQ ProbDist.map; dsimp only; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                    · simp
                    · intro b _ hne; simp [Ne.symm hne]
                    · intro hc; exact absurd (Finset.mem_univ _) hc
                  rw [this, div_self (ne_of_gt hsq)]⟩
            -- `Psq = Psq.fst.prod Psq.snd` from `hind`:
            have hprod : Psq = Psq.fst.prod Psq.snd := by
              dsimp only [Psq, ProbDist.prod]; congr 1; funext ⟨u, v⟩; dsimp only [ProbDist.fst, ProbDist.snd]
              have hi := hind (fun _ => u) (fun _ => v) sq
              set Q3 := P.map (fun z => (z.2.2.1, z.2.2.2, (z.2.1, z.1)))
              have h1 : (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, (u, v)) =
                  Q3.pmf (fun _ => u, fun _ => v, sq) := by
                unfold Q3 ProbDist.map; dsimp only
                refine Finset.sum_congr rfl fun z _ => ?_
                have hiff : ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, (u, v)) ↔
                    (z.2.2.1, z.2.2.2, (z.2.1, z.1)) = (fun _ => u, fun _ => v, sq) := by
                  constructor <;> intro h
                  · refine Prod.ext (funext fun i => by fin_cases i; exact (Prod.mk.inj (Prod.mk.inj h).2).1)
                      (Prod.ext (funext fun i => by fin_cases i; exact (Prod.mk.inj (Prod.mk.inj h).2).2) (Prod.mk.inj h).1)
                  · refine Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2
                      (Prod.ext (congr_fun (Prod.mk.inj h).1 0) (congr_fun (Prod.mk.inj (Prod.mk.inj h).2).1 0))
                by_cases h : ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, (u, v))
                · rw [if_pos h, if_pos (hiff.mp h)]
                · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
              have h2 : (Q3.map (fun t => t.2.2)).pmf sq = P_SQ.pmf sq := by
                unfold Q3 P_SQ; rw [map_comp_eq]; rfl
              have h3 : (Q3.map (fun t => (t.1, t.2.2))).pmf (fun _ => u, sq) =
                  ∑ b : Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, (u, b)) := by
                unfold Q3; rw [map_comp_eq]; unfold ProbDist.map; simp only [Function.comp_def]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.sum_eq_single (z.2.2.2 0)]
                · have hiff : (z.2.2.1, (z.2.1, z.1)) = (fun _ => u, sq) ↔
                      ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, (u, z.2.2.2 0)) := by
                    constructor <;> intro h
                    · exact Prod.ext (Prod.mk.inj h).2 (Prod.ext (congr_fun (Prod.mk.inj h).1 0) rfl)
                    · exact Prod.ext (funext fun i => by fin_cases i; exact (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj h).1
                  by_cases h : (z.2.2.1, (z.2.1, z.1)) = (fun _ => u, sq)
                  · rw [if_pos h, if_pos (hiff.mp h)]
                  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
                · intro b _ hne; exact if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
                · intro hc; exact absurd (Finset.mem_univ _) hc
              have h4 : (Q3.map (fun t => (t.2.1, t.2.2))).pmf (fun _ => v, sq) =
                  ∑ a : Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, (a, v)) := by
                unfold Q3; rw [map_comp_eq]; unfold ProbDist.map; simp only [Function.comp_def]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.sum_eq_single (z.2.2.1 0)]
                · have hiff : (z.2.2.2, (z.2.1, z.1)) = (fun _ => v, sq) ↔
                      ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, (z.2.2.1 0, v)) := by
                    constructor <;> intro h
                    · exact Prod.ext (Prod.mk.inj h).2 (Prod.ext rfl (congr_fun (Prod.mk.inj h).1 0))
                    · exact Prod.ext (funext fun i => by fin_cases i; exact (Prod.mk.inj (Prod.mk.inj h).2).2) (Prod.mk.inj h).1
                  by_cases h : (z.2.2.2, (z.2.1, z.1)) = (fun _ => v, sq)
                  · rw [if_pos h, if_pos (hiff.mp h)]
                  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
                · intro a _ hne; exact if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
                · intro hc; exact absurd (Finset.mem_univ _) hc
              rw [h1, hi]
              unfold condIndepDist; dsimp only
              rw [h2, h3, h4, if_neg (ne_of_gt hsq), ← Finset.sum_div, ← Finset.sum_div]
              field_simp [ne_of_gt hsq]
            let eY : Fin 3 ≃ (Fin 1 → Fin 3) := ⟨fun y _ => y, fun f => f 0,
              fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
            have hmap : (⟨fun y => (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), (z.2.1, z.1)))).pmf (y, sq) / P_SQ.pmf sq,
                fun y => div_nonneg ((P.map _).nonneg (y, sq)) (le_of_lt hsq),
                by rw [← Finset.sum_div]
                   have hsum : ∑ y, (P.map (fun z => (fun j => addFin3 (z.2.2.1 j) (z.2.2.2 j), (z.2.1, z.1)))).pmf (y, sq) = P_SQ.pmf sq :=
                     congr_fun (congr_arg ProbDist.pmf hsnd) sq
                   rw [hsum, div_self (ne_of_gt hsq)]⟩ :
                ProbDist (Fin 1 → Fin 3)) = (Psq.map (fun x => addFin3 x.1 x.2)).map eY := by
              congr; funext y; dsimp only [Psq, ProbDist.map, eY]
              rw [Finset.sum_eq_single (y 0)]
              · rw [if_pos (funext fun i => by fin_cases i; rfl)]
                trans ((∑ x : Bool × Bool, if addFin3 x.1 x.2 = y 0 then
                    ∑ z, if ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, x) then P.pmf z else 0 else 0) / P_SQ.pmf sq)
                · congr 1
                  symm
                  trans (∑ x : Bool × Bool, ∑ z, if addFin3 x.1 x.2 = y 0 then
                      if ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)) = (sq, x) then P.pmf z else 0 else 0)
                  · refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  rw [Finset.sum_eq_single (z.2.2.1 0, z.2.2.2 0)]
                  · have hiff : (fun j : Fin 1 => addFin3 (z.2.2.1 j) (z.2.2.2 j)) = y ↔ addFin3 (z.2.2.1 0) (z.2.2.2 0) = y 0 := by
                      constructor
                      · intro h; exact congr_fun h 0
                      · intro h; funext i; fin_cases i; exact h
                    by_cases h1 : (z.2.1, z.1) = sq <;> by_cases h2 : addFin3 (z.2.2.1 0) (z.2.2.2 0) = y 0 <;> simp [h1, h2, hiff]
                  · intro x _ hne; split_ifs with h1 h2
                    · exact absurd (Prod.mk.inj h2).2.symm hne
                    · rfl
                    · rfl
                  · intro hc; exact absurd (Finset.mem_univ _) hc
                · rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
              · intro a _ hne
                have : eY a ≠ y := fun h => hne (by simpa [eY] using congr_fun h 0)
                rw [if_neg this]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [hmap, shannonEntropy_map_equiv eY, hprod]
            have hq_b := (quad_entropy_indep Psq.fst Psq.snd).1
            have ht_eq : expect Psq.fst sign * expect Psq.snd sign = t_sq sq := by
              have h1 : expect (Psq.fst.prod Psq.snd) (fun x => sign x.1 * sign x.2) =
                  expect Psq.fst sign * expect Psq.snd sign := by
                unfold expect ProbDist.prod; rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
              rw [← h1, ← hprod]; unfold t_sq; rw [dif_pos hsq]
            rwa [ht_eq] at hq_b
          · have hsq0 : P_SQ.pmf sq = 0 := le_antisymm (le_of_not_gt hsq) (P_SQ.nonneg sq)
            simp [hsq0]
        refine le_trans (Finset.sum_le_sum fun sq _ => hslot sq) ?_
        -- Average over `S` given `Q` using Jensen: `E[t_{S, Q} | Q = q] = s_q` and `E[t_{S, Q}² | Q = q] ≥ s_q²`:
        have havg_t : expect P_SQ t_sq = sbar := by
          have h1 : expect P_SQ t_sq = expect P (fun z => sign (z.2.2.1 0) * sign (z.2.2.2 0)) := by
            have hterm : ∀ sq : Fin S_card × Fin Q_card,
                P_SQ.pmf sq * t_sq sq =
                ∑ x : Bool × Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) *
                  (sign x.1 * sign x.2) := by
              intro sq
              dsimp only [t_sq]
              split_ifs with hsq
              · unfold expect; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by field_simp [ne_of_gt hsq]
              · have hsq0 : P_SQ.pmf sq = 0 := le_antisymm (le_of_not_gt hsq) (P_SQ.nonneg sq)
                simp only [hsq0, zero_mul]
                symm; refine Finset.sum_eq_zero fun x _ => ?_
                have hle : (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) ≤ P_SQ.pmf sq := by
                  unfold P_SQ ProbDist.map; dsimp only
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases h1 : (z.2.1, z.1) = sq <;> by_cases h2 : (z.2.2.1 0, z.2.2.2 0) = x <;>
                    simp [h1, h2, P.nonneg z]
                have h0 : (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf (sq, x) = 0 :=
                  le_antisymm (by linarith) ((P.map _).nonneg _)
                simp [h0]
            unfold expect; simp_rw [hterm]
            rw [← Fintype.sum_prod_type (fun p : (Fin S_card × Fin Q_card) × (Bool × Bool) =>
              (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf p * (sign p.2.1 * sign p.2.2))]
            exact expect_map P (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0))) (fun p => sign p.2.1 * sign p.2.2)
          have h2 : sbar = expect P (fun z => sign (z.2.2.1 0) * sign (z.2.2.2 0)) := by
            have hterm : ∀ q : Fin Q_card,
                P_Q.pmf q * s_q q =
                ∑ x : Bool × Bool, (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) *
                  (sign x.1 * sign x.2) := by
              intro q
              dsimp only [s_q]
              split_ifs with hq
              · unfold expect; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by field_simp [ne_of_gt hq]
              · have hq0 : P_Q.pmf q = 0 := le_antisymm (le_of_not_gt hq) (P_Q.nonneg q)
                simp only [hq0, zero_mul]
                symm; refine Finset.sum_eq_zero fun x _ => ?_
                have hle : (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) ≤ P_Q.pmf q := by
                  unfold P_Q ProbDist.map; dsimp only
                  refine Finset.sum_le_sum fun z _ => ?_
                  by_cases h1 : z.1 = q <;> by_cases h2 : (z.2.2.1 0, z.2.2.2 0) = x <;>
                    simp [h1, h2, P.nonneg z]
                have h0 : (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf (q, x) = 0 :=
                  le_antisymm (by linarith) ((P.map _).nonneg _)
                simp [h0]
            unfold sbar expect; simp_rw [hterm]
            rw [← Fintype.sum_prod_type (fun p : Fin Q_card × (Bool × Bool) =>
              (P.map (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0)))).pmf p * (sign p.2.1 * sign p.2.2))]
            exact expect_map P (fun z => (z.1, (z.2.2.1 0, z.2.2.2 0))) (fun p => sign p.2.1 * sign p.2.2)
          rw [h1, h2]
        have hsq_ge : s2bar ≤ expect P_SQ (fun sq => (t_sq sq) ^ 2) := by
          -- Even simpler: we only need `sbar^2 ≤ E[t_sq^2]`! Wait: `algebraic_squeeze_of_paired_bounds`
          -- uses `s2bar` in BOTH `hbound1` and `hbound2`, and `s2bar ≥ sbar^2` by Jensen anyway!
          -- So let's just show `s2bar ≤ expect P_SQ (fun sq => (t_sq sq)^2)` by Jensen on `S | Q = q`:
          unfold s2bar expect
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hq : 0 < P_Q.pmf q
          · let P_S_q : ProbDist (Fin S_card) :=
              ⟨fun s => P_SQ.pmf (s, q) / P_Q.pmf q,
               fun s => div_nonneg (P_SQ.nonneg (s, q)) (le_of_lt hq),
               by rw [← Finset.sum_div]
                  have : ∑ s : Fin S_card, P_SQ.pmf (s, q) = P_Q.pmf q := by
                    unfold P_SQ P_Q ProbDist.map; dsimp only; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [Finset.sum_eq_single z.2.1]
                    · simp
                    · intro b _ hne; simp [Ne.symm hne]
                    · intro hc; exact absurd (Finset.mem_univ _) hc
                  rw [this, div_self (ne_of_gt hq)]⟩
            have hmean_q : expect P_S_q (fun s => t_sq (s, q)) = s_q q := by
              have hterm : ∀ s : Fin S_card,
                  P_SQ.pmf (s, q) / P_Q.pmf q * t_sq (s, q) =
                  (∑ x : Bool × Bool, (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf ((s, q), x) *
                    (sign x.1 * sign x.2)) / P_Q.pmf q := by
                intro s
                dsimp only [t_sq]
                split_ifs with hsq
                · unfold expect; dsimp only; rw [Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => by field_simp [ne_of_gt hsq, ne_of_gt hq]
                · have hsq0 : P_SQ.pmf (s, q) = 0 := le_antisymm (le_of_not_gt hsq) (P_SQ.nonneg _)
                  simp only [hsq0, zero_div, zero_mul]
                  symm; rw [div_eq_zero_iff]; left
                  refine Finset.sum_eq_zero fun x _ => ?_
                  have hle : (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf ((s, q), x) ≤ P_SQ.pmf (s, q) := by
                    unfold P_SQ ProbDist.map; dsimp only
                    refine Finset.sum_le_sum fun z _ => ?_
                    by_cases h1 : (z.2.1, z.1) = (s, q) <;> by_cases h2 : (z.2.2.1 0, z.2.2.2 0) = x <;>
                      simp [h1, h2, P.nonneg z]
                  have h0 : (P.map (fun z => ((z.2.1, z.1), (z.2.2.1 0, z.2.2.2 0)))).pmf ((s, q), x) = 0 :=
                    le_antisymm (by linarith) ((P.map _).nonneg _)
                  simp [h0]
              unfold expect P_S_q s_q; rw [dif_pos hq]
              simp_rw [hterm]
              rw [← Finset.sum_div, Finset.sum_comm]
              unfold expect; dsimp only
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_mul, div_mul_eq_mul_div]
              congr 1; congr 1
              unfold ProbDist.map; dsimp only; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single z.2.1]
              · simp
              · intro b _ hne; simp [Ne.symm hne]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            have hjens := expect_sq_ge_sq_expect P_S_q (fun s => t_sq (s, q))
            rw [hmean_q] at hjens
            have hmul := mul_le_mul_of_nonneg_left hjens (le_of_lt hq)
            unfold expect P_S_q at hmul; dsimp only at hmul
            rw [Finset.mul_sum] at hmul
            have hsimp : ∀ s : Fin S_card, P_Q.pmf q * (P_SQ.pmf (s, q) / P_Q.pmf q * (t_sq (s, q)) ^ 2) =
                P_SQ.pmf (s, q) * (t_sq (s, q)) ^ 2 := fun s => by field_simp [ne_of_gt hq]
            simp_rw [hsimp] at hmul
            exact hmul
          · have hq0 : P_Q.pmf q = 0 := le_antisymm (le_of_not_gt hq) (P_Q.nonneg q)
            rw [hq0, zero_mul]
            exact Finset.sum_nonneg fun s _ => mul_nonneg (P_SQ.nonneg (s, q)) (sq_nonneg _)
        have hexp : ∑ sq : Fin S_card × Fin Q_card,
            P_SQ.pmf sq * (3 / 2 + (1 / 2 - L_const) * t_sq sq - (L_const / 6) * (t_sq sq) ^ 2) =
            3 / 2 + (1 / 2 - L_const) * expect P_SQ t_sq - (L_const / 6) * expect P_SQ (fun sq => (t_sq sq) ^ 2) := by
          unfold expect
          have h1 : ∀ sq, P_SQ.pmf sq * (3 / 2 + (1 / 2 - L_const) * t_sq sq - (L_const / 6) * (t_sq sq) ^ 2) =
              P_SQ.pmf sq * (3 / 2) + (1 / 2 - L_const) * (P_SQ.pmf sq * t_sq sq) -
              (L_const / 6) * (P_SQ.pmf sq * (t_sq sq) ^ 2) := fun _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            P_SQ.sum_one, one_mul]
        rw [hexp, havg_t]
        nlinarith [L_const_pos, hsq_ge]
      -- Now apply `algebraic_squeeze_of_paired_bounds` at `eps = 0`!
      have hs2_nn : 0 ≤ s2bar := expect_nonneg P_Q (fun _ => sq_nonneg _)
      obtain ⟨hρ_cap, hexcess, hρ_abs, _, hsbar_abs, _⟩ :=
        algebraic_squeeze_of_paired_bounds (x := ρ) (eps := 0) (sbar := sbar) hr0 hr1
          (by linarith [hle, show 0 ≤ r ^ 3 by positivity])
          le_rfl (by positivity) hs2_nn (by linarith only [hbound1]) (by linarith only [hbound2])
      -- By Jensen `s2bar ≥ sbar²`, and `sbar = ρ r + O(r²) = x0 r * r + O(r²)`:
      have hs2_ge : sbar ^ 2 ≤ s2bar := expect_sq_ge_sq_expect P_Q s_q
      have hx0_prod : x0 r * (1 - x0 r) ≤ 3 / 16 := by
        unfold x0
        have h4mr : 0 < 4 - r := by linarith
        have h1 : 3 / (4 - r) * (1 - 3 / (4 - r)) - 3 / 16 = -(r * (24 + 3 * r) / (16 * (4 - r) ^ 2)) := by
          field_simp [ne_of_gt h4mr]; ring
        have h2 : 0 ≤ r * (24 + 3 * r) / (16 * (4 - r) ^ 2) := by positivity
        linarith only [h1, h2]
      have hρ_le_x0_Kx : ρ ≤ x0 r + K_x_const * r ^ 2 := by linarith [(abs_le.mp hρ_abs).2]
      have hsbar_lo : x0 r * r - K_s_const * r ^ 2 ≤ sbar := by
        have h1 := (abs_le.mp hsbar_abs).1
        nlinarith [hle]
      have hsbar2_lo : (x0 r) ^ 2 * r ^ 2 - 2 * x0 r * K_s_const * r ^ 3 ≤ sbar ^ 2 := by
        have h1 : (x0 r * r - K_s_const * r ^ 2) ^ 2 = (x0 r) ^ 2 * r ^ 2 - 2 * x0 r * K_s_const * r ^ 3 + K_s_const ^ 2 * r ^ 4 := by ring
        have h2 : 0 ≤ x0 r * r - K_s_const * r ^ 2 := by
          have hx0 := (x0_bounds_small (le_of_lt hr0) (by linarith)).1
          have hKs := K_s_le
          nlinarith
        have h3 := pow_le_pow_left₀ h2 hsbar_lo 2
        nlinarith [sq_nonneg (K_s_const * r ^ 2)]
      have hnum : (ρ - x0 r) * (2 - r / 2) ≤
          (3 * A_mix / 16) * r ^ 2 + (A_mix * (K_x_const * r0_const + 2 * xCap_const * K_s_const) + 1 + xCap_const / 10) * r ^ 3 := by
        have hKx_r : K_x_const * r ≤ K_x_const * r0_const := by
          have hKx_nn : 0 ≤ K_x_const := by
            unfold K_x_const K_mix_const xCap_const r0_const; exact div_nonneg (by nlinarith [A_mix_pos]) (by norm_num)
          unfold r0_const; nlinarith
        have hx0_cap : x0 r ≤ xCap_const := by
          unfold xCap_const; linarith [(x0_bounds_small (le_of_lt hr0) (by linarith)).2]
        have hKs_nn : 0 ≤ K_s_const := le_trans (by unfold K_s_lo_const xCap_const r0_const; linarith [L_const_bounds.1]) (le_max_left _ _)
        have hr3 : 0 ≤ r ^ 3 := by positivity
        have hstep1 : ρ * r ^ 2 - sbar ^ 2 ≤ x0 r * (1 - x0 r) * r ^ 2 +
            (K_x_const * r0_const + 2 * xCap_const * K_s_const) * r ^ 3 := by
          have h1 : ρ * r ^ 2 ≤ x0 r * r ^ 2 + K_x_const * r0_const * r ^ 3 := by
            have hr4 : r ^ 4 ≤ r0_const * r ^ 3 := by
              have : r ^ 4 = r * r ^ 3 := by ring
              unfold r0_const; nlinarith only [this, hr1, hr3]
            have hKx_nn : 0 ≤ K_x_const := by
              unfold K_x_const K_mix_const xCap_const r0_const; exact div_nonneg (by nlinarith [A_mix_pos]) (by norm_num)
            have hm1 := mul_le_mul_of_nonneg_right hρ_le_x0_Kx (sq_nonneg r)
            have hm2 := mul_le_mul_of_nonneg_left hr4 hKx_nn
            linarith only [hm1, hm2, show (x0 r + K_x_const * r ^ 2) * r ^ 2 = x0 r * r ^ 2 + K_x_const * r ^ 4 by ring]
          have h2 : 2 * x0 r * K_s_const * r ^ 3 ≤ 2 * xCap_const * K_s_const * r ^ 3 := by
            have hKs_r3 : 0 ≤ K_s_const * r ^ 3 := mul_nonneg hKs_nn hr3
            nlinarith only [hx0_cap, hKs_r3]
          linarith only [h1, h2, hsbar2_lo, show x0 r * (1 - x0 r) * r ^ 2 = x0 r * r ^ 2 - (x0 r) ^ 2 * r ^ 2 by ring]
        have hstep2 : A_mix * (ρ * r ^ 2 - s2bar) ≤ (3 * A_mix / 16) * r ^ 2 +
            A_mix * (K_x_const * r0_const + 2 * xCap_const * K_s_const) * r ^ 3 := by
          have h1 : ρ * r ^ 2 - s2bar ≤ (3 / 16) * r ^ 2 + (K_x_const * r0_const + 2 * xCap_const * K_s_const) * r ^ 3 := by
            have hm := mul_le_mul_of_nonneg_right hx0_prod (sq_nonneg r)
            linarith only [hstep1, hs2_ge, hm]
          have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt A_mix_pos)
          linarith only [hm]
        have hstep3 : (1 + ρ / 10) * r ^ 3 ≤ (1 + xCap_const / 10) * r ^ 3 := by
          nlinarith only [hρ_cap, hr3]
        linarith only [hexcess, hstep2, hstep3]
      have h3A16 : 3 * A_mix / 16 = 2 * cStar := by unfold A_mix cStar; ring
      rw [h3A16] at hnum
      -- Subtract `cStar * r² * (2 - r/2) = 2 cStar r² - (cStar / 2) r³`:
      have hsub : (ρ - x0 r - cStar * r ^ 2) * (2 - r / 2) ≤
          (cStar / 2 + A_mix * (K_x_const * r0_const + 2 * xCap_const * K_s_const) + 1 + xCap_const / 10) * r ^ 3 := by
        linarith
      have hconst_le : cStar / 2 + A_mix * (K_x_const * r0_const + 2 * xCap_const * K_s_const) + 1 + xCap_const / 10 ≤
          2 * (2 - r0_const / 2) := by
        have hKx_le : K_x_const ≤ 0.26 := by
          unfold K_x_const r0_const; rw [div_le_iff₀ (by norm_num)]; linarith [K_mix_le]
        unfold r0_const xCap_const
        nlinarith [cStar_bounds.2, A_mix_bounds.2, A_mix_pos, K_s_le]
      have h2mr_ge : 2 - r0_const / 2 ≤ 2 - r / 2 := by unfold r0_const; linarith
      have h2mr_pos : 0 < 2 - r / 2 := by linarith
      have hr3 : 0 ≤ r ^ 3 := by positivity
      by_cases hpos : 0 ≤ ρ - x0 r - cStar * r ^ 2
      · nlinarith
      · linarith

/-- Part 3 of **Theorem 3 (`thm:barrier`)**: `rhoLSW r ≥ x0 r + cStar * r²` on `(0, 1/5]`. -/
theorem rhoLSW_ge_barrier {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    x0 r + cStar * r ^ 2 ≤ rhoLSW (le_of_lt hr0) (by linarith) := by
  have hr_lt1 : r < 1 := by linarith
  have hbdd : BddAbove { ρ : ℝ | IsLSWFeasible (le_of_lt hr0) hr_lt1 ρ } := by
    refine ⟨2 / H_dsbs r, fun ρ hρ => ?_⟩
    have hHr_pos : 0 < H_dsbs r := by
      unfold H_dsbs; linarith [bEnt_nonneg (by linarith : -1 ≤ r) (le_of_lt hr_lt1)]
    have hq_ge : 1 / 3 ≤ max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) := le_max_left _ _
    have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) ≤ 1 / 2 := by
      refine max_le (by norm_num) ?_
      unfold invBinaryEntropy
      refine csSup_le ⟨0, le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]⟩ (fun p hp => hp.2.1)
    have hmax_le : 1 + binaryEntropy (max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r))))) -
        max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) ≤ 2 := by
      have h1 := one_add_h2_sub_antiOn ⟨le_rfl, by norm_num⟩ ⟨hq_ge, hq_le⟩ hq_ge
      have hb13 : binaryEntropy (1 / 3) ≤ 1 := by
        rw [binaryEntropy_eq_bEnt]; exact bEnt_le_one (by norm_num) (by norm_num)
      linarith
    rw [le_div_iff₀ hHr_pos]; linarith [hρ.2]
  refine le_csSup hbdd ?_
  set s := x0 r * r - r ^ 2 / 16
  set ρ := x0 r + cStar * r ^ 2
  obtain ⟨hs0, _, hs_lt, hs_lt_r⟩ := witness_s_bounds hr0 hr1
  have hρ_pos : 0 < ρ := by unfold ρ; have := cStar_pos; have := (x0_bounds_small (le_of_lt hr0) hr1).1; positivity
  refine ⟨le_of_lt hρ_pos, ?_⟩
  -- Convexity of `z ↦ 1 - b(z) = L * gEnt z` on `[0, 1]` with `gEnt 0 = 0`:
  -- `1 - b(s) ≤ (s / r) (1 - b(r)) ≤ x0 r (1 - b(r)) ≤ ρ (1 - b(r))`:
  have hconv_g : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) gEnt := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (continuousOn_gEnt.mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩))
      (fun z hz => by rw [interior_Icc] at hz; exact (hasDerivAt_gEnt (by linarith [hz.1]) hz.2).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_gEnt (by linarith [hx.1]) hx.2).deriv, (hasDerivAt_gEnt (by linarith [hy.1]) hy.2).deriv]
    have hmono : MonotoneOn (fun z => (Real.log (1 + z) - Real.log (1 - z)) / 2) (Set.Ioo 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        (fun z hz => (hasDerivAt_gEnt' (by linarith [hz.1]) hz.2).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Ioo] at hz; exact (hasDerivAt_gEnt' (by linarith [hz.1]) hz.2).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Ioo] at hz; rw [(hasDerivAt_gEnt' (by linarith [hz.1]) hz.2).deriv]
          have : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
          positivity)
    exact hmono hx hy hxy
  have hsr_le_ρ : s / r ≤ ρ := by
    have : s / r = x0 r - r / 16 := by unfold s; field_simp [ne_of_gt hr0]
    unfold ρ; have := cStar_pos; nlinarith
  have hgs_le : gEnt s ≤ ρ * gEnt r := by
    have hsr0 : 0 ≤ s / r := div_nonneg (le_of_lt hs0) (le_of_lt hr0)
    have hsr1 : s / r ≤ 1 := (div_le_one hr0).mpr (le_of_lt hs_lt_r)
    have hc := hconv_g.2 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hr0, by linarith⟩
      (show 0 ≤ 1 - s / r by linarith) hsr0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, gEnt_zero] at hc
    rw [div_mul_cancel₀ _ (ne_of_gt hr0)] at hc
    have hgr0 : 0 ≤ gEnt r := by linarith [gEnt_ge_quad (by linarith : -1 ≤ r) (by linarith), sq_nonneg r]
    nlinarith
  have hs_m1 : -1 ≤ s := by change 0 < s at hs0; linarith only [hs0]
  have hs_le1 : s ≤ 1 := by change s < 1 / 6 at hs_lt; linarith only [hs_lt]
  have h1mb : 1 - ρ * (1 - bEnt r) ≤ bEnt s := by
    rw [bEnt_eq_one_sub_L_gEnt (by linarith) (by linarith), bEnt_eq_one_sub_L_gEnt hs_m1 hs_le1]
    nlinarith [L_const_pos]
  have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) ≤ (1 - s) / 2 := by
    refine max_le (by unfold s; linarith [hs_lt]) ?_
    have h1 : invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r))) ≤ invBinaryEntropy (bEnt s) :=
      invBinaryEntropy_mono (le_max_left _ _) (max_le (bEnt_nonneg hs_m1 hs_le1) h1mb)
    have h2 : invBinaryEntropy (bEnt s) ≤ (1 - s) / 2 := by
      unfold bEnt; exact invBinaryEntropy_binaryEntropy_le (by unfold s; linarith [hs_lt]) (by unfold s; linarith [hs0])
    exact le_trans h1 h2
  have hanti := one_add_h2_sub_antiOn ⟨le_max_left _ _, le_trans hq_le (by unfold s; linarith [hs0])⟩
    ⟨by unfold s; linarith [hs_lt], by unfold s; linarith [hs0]⟩ hq_le
  dsimp only at hanti
  have hF_eq : 1 + binaryEntropy ((1 - s) / 2) - (1 - s) / 2 = F_env s := by
    unfold F_env bEnt; ring
  rw [hF_eq] at hanti
  have hF_ge := witness_F_ge hr0 hr1
  have hr4 : 0 ≤ r ^ 4 := by positivity
  dsimp only
  linarith

/-- **Theorem 3 (`thm:barrier`)**: Strict `Θ(r²)` barrier for single-letter and fixed-block outer bounds. -/
theorem single_letter_barrier :
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 5),
      x0 r + cStar * r ^ 2 ≤ rhoSL (le_of_lt hr0) (by linarith)) ∧
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 20),
      x0 r + cStar * r ^ 2 ≤ rhoSL (le_of_lt hr0) (by linarith) ∧
      rhoSL (le_of_lt hr0) (by linarith) ≤ x0 r + cStar * r ^ 2 + 2 * r ^ 3 ∧
      |rhoSL (le_of_lt hr0) (by linarith) -
        (3 / 4 + (3 / 16) * r + (1 / 32 + 3 / (64 * Real.log 2)) * r ^ 2)| ≤ 3 * r ^ 3) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 5),
      x0 r + cStar * r ^ 2 ≤ rhoSLm m (le_of_lt hr0) (by linarith)) ∧
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 5),
      x0 r + cStar * r ^ 2 ≤ rhoLSW (le_of_lt hr0) (by linarith)) := by
  refine ⟨fun r hr0 hr1 => rhoSLm_ge_barrier le_rfl hr0 hr1, ?_,
    fun m hm r hr0 hr1 => rhoSLm_ge_barrier hm hr0 hr1,
    fun r hr0 hr1 => rhoLSW_ge_barrier hr0 hr1⟩
  intro r hr0 hr1
  have hlo := rhoSLm_ge_barrier (m := 1) le_rfl hr0 (by linarith)
  have hhi := rhoSL_le_upper hr0 hr1
  refine ⟨hlo, hhi, ?_⟩
  have hquad : 3 / 64 + cStar = 1 / 32 + 3 / (64 * Real.log 2) := by
    rw [cStar_eq_alt]; have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos; field_simp [hlog]; ring
  have hx0_rem : x0 r - (3 / 4 + (3 / 16) * r + (3 / 64) * r ^ 2) = 3 * r ^ 3 / (64 * (4 - r)) := by
    unfold x0
    have hne : 4 - r ≠ 0 := by linarith
    field_simp [hne]; ring
  have hrem0 : 0 ≤ 3 * r ^ 3 / (64 * (4 - r)) := by
    have : 0 < 64 * (4 - r) := by linarith
    positivity
  have hrem1 : 3 * r ^ 3 / (64 * (4 - r)) ≤ r ^ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 64 * (4 - r))]; nlinarith [show 0 ≤ r ^ 3 by positivity]
  have hquad_r2 : (3 / 64) * r ^ 2 + cStar * r ^ 2 = (1 / 32 + 3 / (64 * Real.log 2)) * r ^ 2 := by
    nlinarith [hquad]
  unfold rhoSL at hhi ⊢
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi, hx0_rem, hrem0, hrem1, hquad_r2]

/-! ### 5. Proposition 1 (`prop:prior`): Exact Prior-Art Positioning -/

/-- Exact Kang–Ulukus equality `rhoKU r = F(r) / H(r)` for all `r ∈ [0, 1/3]`. -/
theorem rhoKU_eq_exact {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) :
    rhoKU hr0 (by linarith) = F_env r / H_dsbs r := by
  have hr_lt1 : r < 1 := by linarith
  have hHr_pos : 0 < H_dsbs r := by
    unfold H_dsbs; linarith [bEnt_nonneg (by linarith : -1 ≤ r) (le_of_lt hr_lt1)]
  -- Upper bound: for any `P` with maximal correlation `≤ r`, `H(Y) ≤ F_env r`!
  have hslot_le : ∀ P : ProbDist (Bool × Bool),
      let a := expect P (fun x => sign x.1)
      let b' := expect P (fun x => sign x.2)
      let s := expect P (fun x => sign x.1 * sign x.2)
      |s - a * b'| ≤ r * Real.sqrt ((1 - a ^ 2) * (1 - b' ^ 2)) →
      shannonEntropy (P.map (fun x => addFin3 x.1 x.2)) ≤ F_env r := by
    intro P a b' s hmc
    have ha_abs : -1 ≤ a ∧ a ≤ 1 := by
      constructor
      · calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
          _ ≤ a := expect_mono P (fun x => by cases x.1 <;> norm_num [sign])
      · calc a ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x.1 <;> norm_num [sign])
          _ = 1 := expect_const P 1
    have hb_abs : -1 ≤ b' ∧ b' ≤ 1 := by
      constructor
      · calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
          _ ≤ b' := expect_mono P (fun x => by cases x.2 <;> norm_num [sign])
      · calc b' ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x.2 <;> norm_num [sign])
          _ = 1 := expect_const P 1
    have hs_abs : -1 ≤ s ∧ s ≤ 1 := by
      constructor
      · calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
          _ ≤ s := expect_mono P (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
      · calc s ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
          _ = 1 := expect_const P 1
    set m := (a + b') / 2
    set d := (a - b') / 2
    have hamgm : Real.sqrt ((1 - a ^ 2) * (1 - b' ^ 2)) ≤ 1 - m ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by unfold m; nlinarith [ha_abs.1, ha_abs.2, hb_abs.1, hb_abs.2], ?_⟩
      have h1 : (1 - a ^ 2) + (1 - b' ^ 2) = 2 * (1 - m ^ 2 - d ^ 2) := by unfold m d; ring
      have h2 : 4 * ((1 - a ^ 2) * (1 - b' ^ 2)) ≤ ((1 - a ^ 2) + (1 - b' ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg ((1 - a ^ 2) - (1 - b' ^ 2))]
      have h3 : 1 - m ^ 2 - d ^ 2 ≤ 1 - m ^ 2 := by nlinarith [sq_nonneg d]
      have h4 : 0 ≤ 1 - m ^ 2 - d ^ 2 := by nlinarith [ha_abs.1, ha_abs.2, hb_abs.1, hb_abs.2, h1]
      nlinarith
    have hs_upper : s ≤ r + (1 - r) * m ^ 2 := by
      have hab : a * b' = m ^ 2 - d ^ 2 := by unfold m d; ring
      have h1 := (abs_le.mp hmc).2
      nlinarith [sq_nonneg d]
    by_cases hsr : s ≤ r
    · exact le_trans (quad_entropy_uncond P).1 (F_env_monoOn ⟨hs_abs.1, le_trans hsr hr1⟩ ⟨by linarith, hr1⟩ hsr)
    · push_neg at hsr
      -- `s > r ≥ 0`, so `1 + s > 0`, `b(s) ≤ b(r)`, and `b(2m/(1+s)) ≤ 1 - (L/2) (2m/(1+s))²`:
      have hch := entropy_addFin3_chain P
      have hsum_pm : P.pmf (true, true) + P.pmf (false, false) = (1 + s) / 2 := by
        have h1 := P.sum_one; rw [Fintype.sum_prod_type] at h1; simp only [Fintype.sum_bool] at h1
        have h2 : s = P.pmf (true, true) + P.pmf (false, false) - P.pmf (true, false) - P.pmf (false, true) := by
          unfold s expect; rw [Fintype.sum_prod_type]; simp [sign]; ring
        linarith
      have hdiff_pm : P.pmf (true, true) - P.pmf (false, false) = m := by
        have ha_e : a = P.pmf (true, true) + P.pmf (true, false) - P.pmf (false, true) - P.pmf (false, false) := by
          unfold a expect; rw [Fintype.sum_prod_type]; simp [sign]; ring
        have hb_e : b' = P.pmf (true, true) + P.pmf (false, true) - P.pmf (true, false) - P.pmf (false, false) := by
          unfold b' expect; rw [Fintype.sum_prod_type]; simp [sign]; ring
        unfold m; linarith
      have hne : P.pmf (true, true) + P.pmf (false, false) ≠ 0 := by linarith
      simp only [hne, ↓reduceIte] at hch
      rw [hsum_pm, hdiff_pm] at hch
      have hrat : m / ((1 + s) / 2) = 2 * m / (1 + s) := by field_simp [show 1 + s ≠ 0 by linarith]
      rw [hrat] at hch
      have hm_le : -1 ≤ 2 * m / (1 + s) ∧ 2 * m / (1 + s) ≤ 1 := by
        have h1s : 0 < 1 + s := by linarith
        rw [le_div_iff₀ h1s, div_le_iff₀ h1s]
        constructor <;> linarith [P.nonneg (true, true), P.nonneg (false, false)]
      have hbs_le : bEnt s ≤ bEnt r := bEnt_antiOn ⟨hr0, by linarith⟩ ⟨by linarith, hs_abs.2⟩ (le_of_lt hsr)
      have hb2m : bEnt (2 * m / (1 + s)) ≤ 1 - (L_const / 2) * (2 * m / (1 + s)) ^ 2 := bEnt_le_quad hm_le.1 hm_le.2
      have h1s_pos : 0 < 1 + s := by linarith
      have hterm_eq : ((1 + s) / 2) * (1 - (L_const / 2) * (2 * m / (1 + s)) ^ 2) =
          (1 + s) / 2 - L_const * m ^ 2 / (1 + s) := by
        field_simp [ne_of_gt h1s_pos]
      have h1s_le2 : 1 + s ≤ 2 := by linarith [hs_abs.2]
      have hdiv_ge : (L_const / 2) * m ^ 2 ≤ L_const * m ^ 2 / (1 + s) := by
        rw [le_div_iff₀ h1s_pos]
        have : 0 ≤ L_const * m ^ 2 := mul_nonneg (le_of_lt L_const_pos) (sq_nonneg m)
        nlinarith
      have hL_gt1 : 1 < L_const := by linarith [L_const_bounds.1]
      unfold F_env
      nlinarith [sq_nonneg m]
  -- Now prove `rhoKU = F(r) / H(r)` via `le_antisymm`:
  have hub : ∀ ρ, IsKUFeasible hr0 hr_lt1 ρ → ρ ≤ F_env r / H_dsbs r := by
    intro ρ hρ
    obtain ⟨Q_card, _, P, hmc, hsum, _, _⟩ := hρ.2
    have hY_le : condEntropy (P.map (fun z => (addFin3 z.2.1 z.2.2, z.1))) ≤ F_env r := by
      rw [condEntropy_eq_sum_cond]
      have hsnd : (P.map (fun z => (addFin3 z.2.1 z.2.2, z.1))).snd = P.fst := by
        rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_fst P
      simp_rw [hsnd]
      calc ∑ q : Fin Q_card, (if h : 0 < P.fst.pmf q then
              P.fst.pmf q * shannonEntropy
                ⟨fun y => (P.map (fun z => (addFin3 z.2.1 z.2.2, z.1))).pmf (y, q) / P.fst.pmf q,
                 fun y => div_nonneg ((P.map _).nonneg (y, q)) (le_of_lt h),
                 by rw [← Finset.sum_div]
                    have hsum_q : ∑ y, (P.map (fun z => (addFin3 z.2.1 z.2.2, z.1))).pmf (y, q) = P.fst.pmf q :=
                      congr_fun (congr_arg ProbDist.pmf hsnd) q
                    rw [hsum_q, div_self (ne_of_gt h)]⟩
            else 0)
          ≤ ∑ q : Fin Q_card, P.fst.pmf q * F_env r := by
            refine Finset.sum_le_sum fun q _ => ?_
            split_ifs with hq
            · refine mul_le_mul_of_nonneg_left ?_ (P.fst.nonneg q)
              let Pq : ProbDist (Bool × Bool) :=
                ⟨fun x => P.pmf (q, x) / P.fst.pmf q,
                 fun x => div_nonneg (P.nonneg (q, x)) (le_of_lt hq),
                 by rw [← Finset.sum_div]; exact div_self (ne_of_gt hq)⟩
              refine le_trans (le_of_eq ?_) (hslot_le Pq (hmc q hq))
              congr 1; congr 1; funext y; dsimp only [Pq, ProbDist.map]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_div]
              · refine Finset.sum_congr rfl fun x _ => by
                  by_cases h : addFin3 x.1 x.2 = y <;> simp [h]
              · intro q' _ hne; refine Finset.sum_eq_zero fun x _ => by simp [hne]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · have hq0 : P.fst.pmf q = 0 := le_antisymm (le_of_not_gt hq) (P.fst.nonneg q)
              simp [hq0]
        _ = F_env r := by rw [← Finset.sum_mul, P.fst.sum_one, one_mul]
    rw [le_div_iff₀ hHr_pos]; linarith
  have hfeas : IsKUFeasible hr0 hr_lt1 (F_env r / H_dsbs r) := by
    have hFr_nn : 0 ≤ F_env r := by unfold F_env; linarith [bEnt_nonneg (by linarith : -1 ≤ r) (by linarith)]
    refine ⟨div_nonneg hFr_nn (le_of_lt hHr_pos), 1, inferInstance,
      (dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv)), ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hq0 : q = 0 := Subsingleton.elim q 0; subst hq0
      dsimp only
      have hPq : (⟨fun x => ((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).pmf (0, x) /
          ((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).fst.pmf 0,
          fun x => div_nonneg (((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).nonneg (0, x)) (le_of_lt hq),
          by rw [← Finset.sum_div]; exact div_self (ne_of_gt hq)⟩ :
          ProbDist (Bool × Bool)) = dsbs r (by linarith) (le_of_lt hr_lt1) := by
        have h1 : ((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).fst.pmf 0 = 1 := by
          rw [← probDist_map_fst, map_comp_eq]; unfold ProbDist.map; dsimp only; simp [(dsbs _ _ _).sum_one]
        congr 1; funext x
        rw [h1, div_one]; unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single x]
        · simp [dsbs]
        · intro a _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [hPq]
      have ha : expect (dsbs r (by linarith) (le_of_lt hr_lt1)) (fun x => sign x.1) = 0 := by
        unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]; ring
      have hb : expect (dsbs r (by linarith) (le_of_lt hr_lt1)) (fun x => sign x.2) = 0 := by
        unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]
      have hs : expect (dsbs r (by linarith) (le_of_lt hr_lt1)) (fun x => sign x.1 * sign x.2) = r := by
        unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]; ring
      rw [ha, hb, hs]; simp [abs_of_nonneg hr0]
    · rw [div_mul_cancel₀ _ (ne_of_gt hHr_pos), map_comp_eq]
      simp only [Function.comp_def]
      -- `condEntropy ((dsbs r).map (addFin3, 0)) = F_env r`:
      unfold condEntropy
      have hsnd0 : shannonEntropy (((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => (addFin3 uv.1 uv.2, (0 : Fin 1)))).snd) = 0 :=
        shannonEntropy_fin1 _
      rw [hsnd0, sub_zero]
      let e0 : Fin 3 ≃ Fin 3 × Fin 1 := ⟨fun y => (y, 0), Prod.fst, fun _ => rfl,
        fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)⟩
      have hmap : (dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => (addFin3 uv.1 uv.2, (0 : Fin 1))) =
          ((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => addFin3 uv.1 uv.2)).map e0 := by
        rw [map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_equiv e0]
      have hch := entropy_addFin3_chain (dsbs r (by linarith) (le_of_lt hr_lt1))
      have hs_eq : expect (dsbs r (by linarith) (le_of_lt hr_lt1)) (fun x => sign x.1 * sign x.2) = r := by
        unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]; ring
      have hpp : (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (true, true) = (1 + r) / 4 := by simp [dsbs, sign]
      have hmm : (dsbs r (by linarith) (le_of_lt hr_lt1)).pmf (false, false) = (1 + r) / 4 := by simp [dsbs, sign]
      simp only [hs_eq, hpp, hmm] at hch
      have hne : (1 + r) / 4 + (1 + r) / 4 ≠ 0 := by linarith
      simp only [hne, sub_self, zero_div, bEnt_zero, mul_one, ↓reduceIte] at hch
      rw [hch]; unfold F_env; exact le_rfl
    · -- `F(r)/H(r) * b(r) ≤ H(U | V, 0) = b(r)` since `F(r) ≤ H(r)`:
      have hcond : condEntropy (((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).map
          (fun z => (z.2.1, (z.2.2, z.1)))) = bEnt r := by
        rw [map_comp_eq]; unfold condEntropy
        let e1 : Bool × Bool ≃ Bool × (Bool × Fin 1) :=
          ⟨fun uv => (uv.1, (uv.2, 0)), fun p => (p.1, p.2.1), fun ⟨_, _⟩ => rfl,
           fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
        have hmap1 : (dsbs r (by linarith) (le_of_lt hr_lt1)).map ((fun z : Fin 1 × Bool × Bool => (z.2.1, (z.2.2, z.1))) ∘
            (fun uv => ((0 : Fin 1), uv))) = (dsbs r (by linarith) (le_of_lt hr_lt1)).map e1 := rfl
        rw [hmap1, shannonEntropy_map_equiv e1, shannonEntropy_dsbs]
        have hsnd : shannonEntropy (((dsbs r (by linarith) (le_of_lt hr_lt1)).map e1).snd) = 1 := by
          rw [← probDist_map_snd, map_comp_eq]
          let e2 : Bool ≃ Bool × Fin 1 := ⟨fun v => (v, 0), Prod.fst, fun _ => rfl,
            fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)⟩
          have h1 : (dsbs r (by linarith) (le_of_lt hr_lt1)).map (Prod.snd ∘ e1) =
              (ProbDist.uniform : ProbDist Bool).map e2 := by
            unfold ProbDist.map dsbs ProbDist.uniform; congr; funext ⟨v, q⟩; dsimp only
            have hq0 : q = 0 := Subsingleton.elim q 0; subst hq0
            rw [Fintype.sum_prod_type]
            cases v <;> simp [Fintype.sum_bool, e1, e2, sign] <;> ring
          rw [h1, shannonEntropy_map_equiv e2]
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hsnd]; unfold H_dsbs; ring
      rw [hcond]
      have hF_le_H : F_env r ≤ H_dsbs r := by unfold F_env H_dsbs; linarith
      have hbr_nn : 0 ≤ bEnt r := bEnt_nonneg (by linarith) (by linarith)
      have hdiv1 : F_env r / H_dsbs r ≤ 1 := (div_le_one hHr_pos).mpr hF_le_H
      nlinarith
    · -- Symmetric for `V | U`:
      have hcond : condEntropy (((dsbs r (by linarith) (le_of_lt hr_lt1)).map (fun uv => ((0 : Fin 1), uv))).map
          (fun z => (z.2.2, (z.2.1, z.1)))) = bEnt r := by
        rw [map_comp_eq]; unfold condEntropy
        let e1 : Bool × Bool ≃ Bool × (Bool × Fin 1) :=
          ⟨fun uv => (uv.2, (uv.1, 0)), fun p => (p.2.1, p.1), fun ⟨_, _⟩ => rfl,
           fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
        have hmap1 : (dsbs r (by linarith) (le_of_lt hr_lt1)).map ((fun z : Fin 1 × Bool × Bool => (z.2.2, (z.2.1, z.1))) ∘
            (fun uv => ((0 : Fin 1), uv))) = (dsbs r (by linarith) (le_of_lt hr_lt1)).map e1 := rfl
        rw [hmap1, shannonEntropy_map_equiv e1, shannonEntropy_dsbs]
        have hsnd : shannonEntropy (((dsbs r (by linarith) (le_of_lt hr_lt1)).map e1).snd) = 1 := by
          rw [← probDist_map_snd, map_comp_eq]
          let e2 : Bool ≃ Bool × Fin 1 := ⟨fun u => (u, 0), Prod.fst, fun _ => rfl,
            fun ⟨_, _⟩ => Prod.ext rfl (Subsingleton.elim _ _)⟩
          have h1 : (dsbs r (by linarith) (le_of_lt hr_lt1)).map (Prod.snd ∘ e1) =
              (ProbDist.uniform : ProbDist Bool).map e2 := by
            unfold ProbDist.map dsbs ProbDist.uniform; congr; funext ⟨u, q⟩; dsimp only
            have hq0 : q = 0 := Subsingleton.elim q 0; subst hq0
            rw [Fintype.sum_prod_type]
            cases u <;> simp [Fintype.sum_bool, e1, e2, sign] <;> ring
          rw [h1, shannonEntropy_map_equiv e2]
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          rw [Fintype.sum_bool]; simp only [Fintype.card_bool, Nat.cast_ofNat]; norm_num
          have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
          rw [one_div, Real.log_inv]; field_simp [hlog]; ring
        rw [hsnd]; unfold H_dsbs; ring
      rw [hcond]
      have hF_le_H : F_env r ≤ H_dsbs r := by unfold F_env H_dsbs; linarith
      have hbr_nn : 0 ≤ bEnt r := bEnt_nonneg (by linarith) (by linarith)
      have hdiv1 : F_env r / H_dsbs r ≤ 1 := (div_le_one hHr_pos).mpr hF_le_H
      nlinarith
  exact le_antisymm (csSup_le ⟨_, hfeas⟩ hub) (le_csSup ⟨_, hub⟩ hfeas)

set_option maxHeartbeats 800000 in
/-- **Proposition 1 (`prop:prior`)**: First-order gaps of separation, Kang–Ulukus, and LSW17. -/
theorem prior_bounds_asymp :
    -- 1. Separation: `ρ_sep(r) = 3/4 + (3L/16) r² + O(r⁴)`
    (∀ (r : ℝ) (_ : 0 < r) (_ : r ≤ 1 / 5),
      |rhoSep r - (3 / 4 + (3 * L_const / 16) * r ^ 2)| ≤ 1 * r ^ 4) ∧
    -- 2. Kang–Ulukus: exact equality on `[0, 1/3]` and `3/4 + r/4 - (L/16) r² + O(r³)`
    (∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3),
      rhoKU hr0 (by linarith) = F_env r / H_dsbs r) ∧
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 5),
      |rhoKU (le_of_lt hr0) (by linarith) - (3 / 4 + r / 4 - (L_const / 16) * r ^ 2)| ≤ 1 * r ^ 3) ∧
    -- 3. LSW17: `ρ_LSW(r) = 3/4 + (√3 / 8) r + O(r²)`
    (∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 5),
      |rhoLSW (le_of_lt hr0) (by linarith) - (3 / 4 + (Real.sqrt 3 / 8) * r)| ≤ 2 * r ^ 2) := by
  refine ⟨?_, fun r hr0 hr1 => rhoKU_eq_exact hr0 hr1, ?_, ?_⟩
  · -- Part 1: Separation `3 / (2 H(r))`
    intro r hr0 hr1
    have hH_lo := H_dsbs_lower hr0 (by linarith)
    have hH_hi : H_dsbs r ≤ 2 - (L_const / 2) * r ^ 2 := by
      unfold H_dsbs; linarith [bEnt_le_quad (by linarith : -1 ≤ r) (by linarith)]
    have hH_pos : (1.9 : ℝ) ≤ H_dsbs r := by
      have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
      have hr4 : r ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hr0) hr1 4
      nlinarith [L_const_bounds.2, L_const_pos]
    unfold rhoSep
    have hdiff : 3 / (2 * H_dsbs r) - (3 / 4 + (3 * L_const / 16) * r ^ 2) =
        (3 * (2 - H_dsbs r - (L_const / 2) * r ^ 2) + (3 * L_const / 4) * r ^ 2 * (2 - H_dsbs r)) /
        (4 * H_dsbs r) := by
      have hne : H_dsbs r ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < 4 * H_dsbs r), div_le_iff₀ (by linarith : 0 < 4 * H_dsbs r)]
    have h2mH_lo : (L_const / 2) * r ^ 2 ≤ 2 - H_dsbs r := by linarith
    have h2mH_hi : 2 - H_dsbs r ≤ (L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4 := by linarith
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hnum_lo : 0 ≤ 3 * (2 - H_dsbs r - (L_const / 2) * r ^ 2) + (3 * L_const / 4) * r ^ 2 * (2 - H_dsbs r) := by
      have h2mH_nn : 0 ≤ 2 - H_dsbs r := by nlinarith only [h2mH_lo, L_const_pos, sq_nonneg r]
      have hprod_nn : 0 ≤ (3 * L_const / 4) * r ^ 2 * (2 - H_dsbs r) := by
        have := L_const_pos; positivity
      linarith only [h2mH_lo, hprod_nn]
    have hnum_hi : 3 * (2 - H_dsbs r - (L_const / 2) * r ^ 2) + (3 * L_const / 4) * r ^ 2 * (2 - H_dsbs r) ≤
        1 * r ^ 4 * (4 * H_dsbs r) := by
      have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
      have hr4_eq : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      have h1 : (3 * L_const / 4) * r ^ 2 * (2 - H_dsbs r) ≤
          (3 * L_const / 4) * (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 4 := by
        have hstep : 2 - H_dsbs r ≤ (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 2 := by
          have hr4_le : r ^ 4 ≤ (1 / 5 : ℝ) ^ 2 * r ^ 2 := by nlinarith only [hr4_eq, hr2, sq_nonneg r]
          nlinarith only [h2mH_hi, hr4_le, L_const_pos]
        have hfac : 0 ≤ (3 * L_const / 4) * r ^ 2 := by have := L_const_pos; positivity
        have hmul := mul_le_mul_of_nonneg_left hstep hfac
        linarith only [hmul, show (3 * L_const / 4) * r ^ 2 * ((L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 2) =
          (3 * L_const / 4) * (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 4 by ring]
      have hcoeff : 3 * (L_const / 9) + (3 * L_const / 4) * (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) ≤ 4 * 1.9 := by
        nlinarith only [L_const_bounds.1, L_const_bounds.2]
      have hterm1 : 3 * (2 - H_dsbs r - (L_const / 2) * r ^ 2) ≤ 3 * (L_const / 9) * r ^ 4 := by
        linarith only [h2mH_hi]
      have htot := mul_le_mul_of_nonneg_right hcoeff hr4
      nlinarith only [h1, hterm1, htot, hH_pos, hr4]
    rw [abs_of_nonneg hnum_lo]; exact hnum_hi
  · -- Part 2: Kang–Ulukus expansion
    intro r hr0 hr1
    rw [rhoKU_eq_exact (le_of_lt hr0) (by linarith)]
    have hH_lo := H_dsbs_lower hr0 (by linarith)
    have hH_hi : H_dsbs r ≤ 2 - (L_const / 2) * r ^ 2 := by
      unfold H_dsbs; linarith [bEnt_le_quad (by linarith : -1 ≤ r) (by linarith)]
    have hH_pos : (1.9 : ℝ) ≤ H_dsbs r := by
      have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
      have hr4 : r ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hr0) hr1 4
      nlinarith [L_const_bounds.2, L_const_pos]
    have hF_eq : F_env r = H_dsbs r - 1 / 2 + r / 2 := by unfold F_env H_dsbs; ring
    have hdiff : F_env r / H_dsbs r - (3 / 4 + r / 4 - (L_const / 16) * r ^ 2) =
        ((1 / 4 - r / 4) * (H_dsbs r - 2) + (L_const / 16) * r ^ 2 * H_dsbs r) / H_dsbs r := by
      rw [hF_eq]
      have hne : H_dsbs r ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < H_dsbs r), div_le_iff₀ (by linarith : 0 < H_dsbs r)]
    have h1 : (1 / 4 - r / 4) * (H_dsbs r - 2) + (L_const / 16) * r ^ 2 * H_dsbs r =
        (1 / 4) * (H_dsbs r - (2 - (L_const / 2) * r ^ 2)) - (r / 4) * (H_dsbs r - 2) +
        (L_const / 16) * r ^ 2 * (H_dsbs r - 2) := by ring
    rw [h1, abs_le]
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have hr4 : r ^ 4 ≤ (1 / 5) * r ^ 3 := by
      have : r ^ 4 = r * r ^ 3 := by ring
      nlinarith only [this, hr1, hr3]
    have hH2_le : H_dsbs r - 2 ≤ -(L_const / 2) * r ^ 2 := by linarith
    have hH2_ge : -(L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4 ≤ H_dsbs r - 2 := by linarith
    have hr5 : r ^ 2 * r ^ 4 ≤ (1 / 5) ^ 3 * r ^ 3 := by
      have : r ^ 2 * r ^ 4 = r ^ 3 * r ^ 3 := by ring
      have hr3_le : r ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hr0) hr1 3
      nlinarith only [this, hr3, hr3_le]
    have hterm1 : -(L_const / 36) * r ^ 4 ≤ (1 / 4) * (H_dsbs r - (2 - (L_const / 2) * r ^ 2)) ∧
        (1 / 4) * (H_dsbs r - (2 - (L_const / 2) * r ^ 2)) ≤ 0 := by
      constructor <;> linarith only [hH_lo, hH_hi]
    have hterm2 : (L_const / 8) * r ^ 3 ≤ -(r / 4) * (H_dsbs r - 2) ∧
        -(r / 4) * (H_dsbs r - 2) ≤ (L_const / 8) * r ^ 3 + (L_const / 36) * (r * r ^ 4) := by
      have hr3_eq : r * r ^ 2 = r ^ 3 := by ring
      constructor <;> nlinarith only [hH2_le, hH2_ge, hr0, hr3_eq]
    have hterm3 : -(L_const / 16) * ((L_const / 2) * r ^ 4 + (L_const / 9) * (r ^ 2 * r ^ 4)) ≤
        (L_const / 16) * r ^ 2 * (H_dsbs r - 2) ∧
        (L_const / 16) * r ^ 2 * (H_dsbs r - 2) ≤ 0 := by
      have hfac : 0 ≤ (L_const / 16) * r ^ 2 := by have := L_const_pos; positivity
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hH2_ge hfac
        linarith only [h1, show (L_const / 16) * r ^ 2 * (-(L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) =
          -(L_const / 16) * ((L_const / 2) * r ^ 4 + (L_const / 9) * (r ^ 2 * r ^ 4)) by ring]
      · have hneg : H_dsbs r - 2 ≤ 0 := by nlinarith only [hH2_le, L_const_pos, sq_nonneg r]
        exact mul_nonpos_of_nonneg_of_nonpos hfac hneg
    have hr5' : r * r ^ 4 ≤ (1 / 5) ^ 2 * r ^ 3 := by
      have : r * r ^ 4 = r ^ 2 * r ^ 3 := by ring
      have hr2_le : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
      nlinarith only [this, hr3, hr2_le]
    have hlo_c : -(1.9 : ℝ) ≤ -(L_const / 36) * (1 / 5) + L_const / 8 -
        (L_const / 16) * ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) := by
      nlinarith only [L_const_bounds.1, L_const_bounds.2]
    have hhi_c : L_const / 8 + (L_const / 36) * (1 / 5) ^ 2 ≤ 1.9 := by
      nlinarith only [L_const_bounds.1, L_const_bounds.2]
    have hlo_s : -(L_const / 36) * r ^ 4 ≥ -(L_const / 36) * (1 / 5) * r ^ 3 := by
      nlinarith only [hr4, L_const_pos]
    have h3_lo : -(L_const / 16) * ((L_const / 2) * r ^ 4 + (L_const / 9) * (r ^ 2 * r ^ 4)) ≥
        -(L_const / 16) * ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r ^ 3 := by
      have h1' : (L_const / 2) * r ^ 4 + (L_const / 9) * (r ^ 2 * r ^ 4) ≤
          ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r ^ 3 := by
        nlinarith only [hr4, hr5, L_const_pos]
      nlinarith only [h1', L_const_pos]
    have h2_hi : (L_const / 36) * (r * r ^ 4) ≤ (L_const / 36) * (1 / 5) ^ 2 * r ^ 3 := by
      nlinarith only [hr5', L_const_pos]
    constructor
    · nlinarith only [hterm1.1, hterm2.1, hterm3.1, hlo_s, h3_lo, hlo_c, hH_pos, hr3]
    · nlinarith only [hterm1.2, hterm2.2, hterm3.2, h2_hi, hhi_c, hH_pos, hr3]
  · -- Part 3: LSW17 expansion `3/4 + (√3 / 8) r + O(r²)` on `(0, 1/5]`
    intro r hr0 hr1
    have hr_lt1 : r < 1 := by linarith
    have hH_lo := H_dsbs_lower hr0 (by linarith)
    have hH_hi : H_dsbs r ≤ 2 - (L_const / 2) * r ^ 2 := by
      unfold H_dsbs; linarith [bEnt_le_quad (by linarith : -1 ≤ r) (by linarith)]
    have hH_pos : (1.9 : ℝ) ≤ H_dsbs r := by
      have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
      have hr4 : r ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hr0) hr1 4
      nlinarith [L_const_bounds.2, L_const_pos]
    have h1mb_lo : (L_const / 2) * r ^ 2 ≤ 1 - bEnt r := by
      linarith [bEnt_le_quad (by linarith : -1 ≤ r) (by linarith)]
    have h1mb_hi : 1 - bEnt r ≤ (L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4 := by
      unfold H_dsbs at hH_lo; linarith
    have hbdd : BddAbove { ρ : ℝ | IsLSWFeasible (le_of_lt hr0) hr_lt1 ρ } := by
      refine ⟨2 / H_dsbs r, fun ρ hρ => ?_⟩
      have hq_ge : 1 / 3 ≤ max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) := le_max_left _ _
      have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) ≤ 1 / 2 :=
        max_le (by norm_num) (csSup_le ⟨0, le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]⟩ (fun p hp => hp.2.1))
      have h1 := one_add_h2_sub_antiOn ⟨le_rfl, by norm_num⟩ ⟨hq_ge, hq_le⟩ hq_ge
      have hb13 : binaryEntropy (1 / 3) ≤ 1 := by rw [binaryEntropy_eq_bEnt]; exact bEnt_le_one (by norm_num) (by norm_num)
      rw [le_div_iff₀ (by linarith)]; linarith [hρ.2]
    -- Show BOTH:
    -- (a) Lower bound: `ρ_lo := 3/4 + (√3 / 8) r - 2 r²` is `IsLSWFeasible` (or `max 0 ρ_lo`),
    -- (b) Upper bound: every `IsLSWFeasible` `ρ` satisfies `ρ ≤ 3/4 + (√3 / 8) r + 2 r²`!
    -- Wait: let's prove (b) first for any `ρ` with `IsLSWFeasible hr0 hr_lt1 ρ`:
    have hupper : ∀ ρ, IsLSWFeasible (le_of_lt hr0) hr_lt1 ρ → ρ ≤ 3 / 4 + (Real.sqrt 3 / 8) * r + 2 * r ^ 2 := by
      intro ρ hρ
      by_cases hρ_le : ρ ≤ 3 / 4
      · have : 0 ≤ (Real.sqrt 3 / 8) * r + 2 * r ^ 2 := by positivity
        linarith
      · push_neg at hρ_le
        -- Step 1: `ρ < 1` (since `1 + h₂(q*) - q* ≤ 1 + h₂(1/3) - 1/3 = F(1/3) < 1.65 < 1.9 ≤ H(r)`):
        have hq_ge : 1 / 3 ≤ max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) := le_max_left _ _
        have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ * (1 - bEnt r)))) ≤ 1 / 2 :=
          max_le (by norm_num) (csSup_le ⟨0, le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]⟩ (fun p hp => hp.2.1))
        have hF13 : 1 + binaryEntropy (1 / 3) - 1 / 3 = F_env (1 / 3) := by
          unfold F_env; rw [binaryEntropy_eq_bEnt]; ring
        have hF13_le : F_env (1 / 3) ≤ 1.6 := by
          have := (quad_entropy_uncond (dsbs (1 / 3) (by norm_num) (by norm_num))).2
          have hs : expect (dsbs (1 / 3) (by norm_num) (by norm_num)) (fun x => sign x.1 * sign x.2) = 1 / 3 := by
            unfold expect dsbs; rw [Fintype.sum_prod_type]; simp [sign]; ring
          rw [hs] at this
          linarith [L_const_bounds.1]
        have hρ_lt_085 : ρ < 0.85 := by
          have h1 := one_add_h2_sub_antiOn ⟨le_rfl, by norm_num⟩ ⟨hq_ge, hq_le⟩ hq_ge
          dsimp only at h1; rw [hF13] at h1
          have h2 : ρ * H_dsbs r ≤ 1.6 := le_trans hρ.2 (le_trans h1 hF13_le)
          nlinarith only [h2, hH_pos, hρ_le]
        -- Step 2: `y := 1 - ρ (1 - b(r)) ∈ (b(1/3), 1)`, so `q* = h₂⁻¹(y) > 1/3`, and `s* = 1 - 2 q* ∈ (0, r)`:
        set y := 1 - ρ * (1 - bEnt r)
        have hy_gt : bEnt (1 / 3) < y := by
          have hb_13 : bEnt (1 / 3) ≤ 1 - (L_const / 2) * (1 / 3 : ℝ) ^ 2 := bEnt_le_quad (by norm_num) (by norm_num)
          have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
          have hr4 : r ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hr0) hr1 4
          have h1mb_ub : 1 - bEnt r ≤ (L_const / 2) * (1 / 5 : ℝ) ^ 2 + (L_const / 9) * (1 / 5 : ℝ) ^ 4 := by
            nlinarith only [h1mb_hi, hr2, hr4, L_const_pos]
          have hprod_ub : ρ * (1 - bEnt r) ≤ 0.85 * ((L_const / 2) * (1 / 5 : ℝ) ^ 2 + (L_const / 9) * (1 / 5 : ℝ) ^ 4) := by
            have h1mb_nn : 0 ≤ 1 - bEnt r := by nlinarith only [h1mb_lo, L_const_pos, sq_nonneg r]
            nlinarith only [hρ_lt_085, hρ_le, h1mb_ub, h1mb_nn]
          unfold y; nlinarith only [hb_13, hprod_ub, L_const_bounds.1, L_const_bounds.2]
        have hy_lt1 : y < 1 := by
          unfold y
          have h1mb_pos : 0 < 1 - bEnt r := by nlinarith only [h1mb_lo, L_const_pos, sq_pos_of_pos hr0]
          nlinarith only [hρ_le, h1mb_pos]
        have hy_pos : 0 < y := by linarith [bEnt_nonneg (by norm_num : (-1 : ℝ) ≤ 1 / 3) (by norm_num)]
        have hinv_gt : 1 / 3 < invBinaryEntropy y := by
          by_contra hle; push_neg at hle
          have hinv_nn : 0 ≤ invBinaryEntropy y :=
            le_csSup (s := { p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ binaryEntropy p ≤ y })
              ⟨1 / 2, fun p hp => hp.2.1⟩
              ⟨le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]; exact le_of_lt hy_pos⟩
          have h1 : binaryEntropy (invBinaryEntropy y) ≤ binaryEntropy (1 / 3) :=
            binaryEntropy_monoOn ⟨hinv_nn, le_trans hle (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hle
          rw [binaryEntropy_invBinaryEntropy (le_of_lt hy_pos) (le_of_lt hy_lt1), binaryEntropy_eq_bEnt] at h1
          have : (1 - 2 * (1 / 3 : ℝ)) = 1 / 3 := by ring
          rw [this] at h1; linarith
        set qStar := invBinaryEntropy y
        have hmax_eq : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 y)) = qStar := by
          rw [max_eq_right (le_of_lt hy_pos), max_eq_right (le_of_lt hinv_gt)]
        set sStar := 1 - 2 * qStar
        have hqStar_le_half : qStar ≤ 1 / 2 :=
          csSup_le ⟨0, le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]; exact le_of_lt hy_pos⟩ (fun p hp => hp.2.1)
        have hsStar_nn : 0 ≤ sStar := by unfold sStar; linarith
        have hsStar_lt_13 : sStar < 1 / 3 := by unfold sStar; linarith
        have hbsStar : bEnt sStar = y := by
          unfold sStar; rw [← binaryEntropy_eq_bEnt]; exact binaryEntropy_invBinaryEntropy (le_of_lt hy_pos) (le_of_lt hy_lt1)
        -- Step 3: `1 - b(s*) = ρ (1 - b(r))`, and `ρ H(r) ≤ F(s*)`:
        have hF_sStar : ρ * H_dsbs r ≤ F_env sStar := by
          have h := hρ.2
          rw [hmax_eq] at h
          have heq : 1 + binaryEntropy qStar - qStar = F_env sStar := by
            unfold F_env sStar; rw [binaryEntropy_eq_bEnt]; ring
          linarith
        -- Step 4: Since `1 - b(s*) = ρ (1 - b(r)) ≤ 0.85 * (L/2 r² + L/9 r⁴)`, and `1 - b(s*) ≥ (L/2) s*²`:
        -- First get `s* ≤ r`, then `ρ ≤ F(r)/H(r) ≤ 3/4 + r/4`, then `s*² ≤ ρ (r² + (2/9) r⁴) ≤ (3/4 + r/4)(r² + (2/9) r⁴)`,
        -- so `s* ≤ (√3 / 2) r + r²`, and `ρ ≤ (3/2 + s*/2) / (2 - L/2 r² - L/9 r⁴) ≤ 3/4 + (√3/8) r + 2 r²`!
        have hsStar_sq_le : (L_const / 2) * sStar ^ 2 ≤ ρ * (1 - bEnt r) := by
          have h1 : (L_const / 2) * sStar ^ 2 ≤ 1 - bEnt sStar := by
            linarith [bEnt_le_quad (by linarith : -1 ≤ sStar) (by linarith)]
          have h2 : 1 - bEnt sStar = ρ * (1 - bEnt r) := by rw [hbsStar]; unfold y; ring
          linarith
        have hsStar_le_r : sStar ≤ r := by
          have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
          have hr4 : r ^ 4 ≤ (1 / 5 : ℝ) ^ 2 * r ^ 2 := by
            have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
            nlinarith only [this, hr2, sq_nonneg r]
          have h1 : (L_const / 2) * sStar ^ 2 ≤ (L_const / 2) * r ^ 2 := by
            have h1mb_ub : 1 - bEnt r ≤ (L_const / 2 + (L_const / 9) * (1 / 5 : ℝ) ^ 2) * r ^ 2 := by
              nlinarith only [h1mb_hi, hr4, L_const_pos]
            have hstep : ρ * (1 - bEnt r) ≤ 0.85 * ((L_const / 2 + (L_const / 9) * (1 / 5 : ℝ) ^ 2) * r ^ 2) := by
              have hnn : 0 ≤ 1 - bEnt r := by nlinarith only [h1mb_lo, L_const_pos, sq_nonneg r]
              nlinarith only [hρ_lt_085, hρ_le, h1mb_ub, hnn]
            have hcoeff : 0.85 * (L_const / 2 + (L_const / 9) * (1 / 5 : ℝ) ^ 2) ≤ L_const / 2 := by
              nlinarith only [L_const_pos]
            have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
            linarith only [hsStar_sq_le, hstep, hmul]
          have hsq_le : sStar ^ 2 ≤ r ^ 2 := by nlinarith only [h1, L_const_pos]
          nlinarith only [hsq_le, hsStar_nn, hr0]
        -- Hence `ρ * H(r) ≤ F(r) ≤ 3/2 + r/2`, so `ρ ≤ (3/2 + r/2) / 1.9` — even tighter: `ρ ≤ 3/4 + 0.3 r`:
        have hρ_linear : ρ ≤ 3 / 4 + (1 / 2) * r := by
          have hF_le : F_env sStar ≤ 3 / 2 + r / 2 := by
            unfold F_env
            have hb1 : bEnt sStar ≤ 1 := bEnt_le_one (by linarith) (by linarith)
            linarith only [hb1, hsStar_le_r]
          have hr2 : r ^ 2 ≤ (1 / 5) * r := by nlinarith only [hr0, hr1]
          have hr4 : r ^ 4 ≤ (1 / 5) ^ 3 * r := by
            have : r ^ 4 = r * r ^ 3 := by ring
            have hr3 : r ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hr0) hr1 3
            nlinarith only [this, hr0, hr3]
          have hH_lb : 2 - ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r ≤ H_dsbs r := by
            nlinarith only [hH_lo, hr2, hr4, L_const_pos]
          have hmul : ρ * (2 - ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r) ≤ 3 / 2 + r / 2 := by
            have := mul_le_mul_of_nonneg_left hH_lb (by linarith only [hρ_le] : 0 ≤ ρ)
            linarith only [this, hF_sStar, hF_le]
          have hcoeff : 0.85 * ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) ≤ 0.5 := by
            nlinarith only [L_const_bounds.2, L_const_pos]
          have hmul2 : ρ * (((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r) ≤ 0.5 * r := by
            have hnn : 0 ≤ ((L_const / 2) * (1 / 5) + (L_const / 9) * (1 / 5) ^ 3) * r := by
              have := L_const_pos; positivity
            nlinarith only [hρ_lt_085, hcoeff, hr0, hnn]
          linarith only [hmul, hmul2]
        -- Now `s*² ≤ ρ * (r² + (2/9) r⁴) ≤ (3/4 + (1/2) r) * (r² + (2/9) r⁴) ≤ (√3/2 * r + r²)²`:
        have hsStar_sharp : sStar ≤ (Real.sqrt 3 / 2) * r + r ^ 2 := by
          have h1 : sStar ^ 2 ≤ ρ * (r ^ 2 + (2 / 9) * r ^ 4) := by
            have hdiv : (L_const / 2) * sStar ^ 2 ≤ (L_const / 2) * (ρ * (r ^ 2 + (2 / 9) * r ^ 4)) := by
              have hstep : 1 - bEnt r ≤ (L_const / 2) * (r ^ 2 + (2 / 9) * r ^ 4) := by linarith only [h1mb_hi]
              nlinarith only [hsStar_sq_le, hstep, hρ_le]
            nlinarith only [hdiv, L_const_pos]
          have h2 : ρ * (r ^ 2 + (2 / 9) * r ^ 4) ≤ ((Real.sqrt 3 / 2) * r + r ^ 2) ^ 2 := by
            have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hsqrt3_ge : (1.7 : ℝ) ≤ Real.sqrt 3 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hexp : ((Real.sqrt 3 / 2) * r + r ^ 2) ^ 2 = (3 / 4) * r ^ 2 + Real.sqrt 3 * r ^ 3 + r ^ 4 := by
              rw [add_sq, mul_pow, div_pow, hsq3]; ring
            rw [hexp]
            have hr3 : 0 ≤ r ^ 3 := by positivity
            have hr4 : r ^ 4 ≤ (1 / 5) * r ^ 3 := by
              have : r ^ 4 = r * r ^ 3 := by ring
              nlinarith only [this, hr1, hr3]
            have hr5 : r ^ 5 ≤ (1 / 5) ^ 2 * r ^ 3 := by
              have : r ^ 5 = r ^ 2 * r ^ 3 := by ring
              have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
              nlinarith only [this, hr2, hr3]
            have hmul : (3 / 4 + (1 / 2) * r) * (r ^ 2 + (2 / 9) * r ^ 4) =
                (3 / 4) * r ^ 2 + (1 / 2) * r ^ 3 + (1 / 6) * r ^ 4 + (1 / 9) * r ^ 5 := by ring
            have hr24 : 0 ≤ r ^ 2 + (2 / 9) * r ^ 4 := by positivity
            have hstep : ρ * (r ^ 2 + (2 / 9) * r ^ 4) ≤ (3 / 4 + (1 / 2) * r) * (r ^ 2 + (2 / 9) * r ^ 4) :=
              mul_le_mul_of_nonneg_right hρ_linear hr24
            have hr4_nn : 0 ≤ r ^ 4 := by positivity
            nlinarith only [hstep, hmul, hsqrt3_ge, hr3, hr4, hr5, hr4_nn]
          have hnn : 0 ≤ (Real.sqrt 3 / 2) * r + r ^ 2 := by positivity
          nlinarith only [h1, h2, hsStar_nn, hnn]
        -- Finally `ρ * H(r) ≤ F(s*) ≤ 3/2 + s*/2 ≤ 3/2 + (√3/4) r + (1/2) r²`:
        have hF_le2 : F_env sStar ≤ 3 / 2 + sStar / 2 := by
          unfold F_env; linarith [bEnt_le_one (by linarith : -1 ≤ sStar) (by linarith)]
        have hr4 : r ^ 4 ≤ (1 / 5) ^ 2 * r ^ 2 := by
          have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
          have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
          nlinarith only [this, hr2, sq_nonneg r]
        have hstep : ρ * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) ≤ 3 / 2 + (Real.sqrt 3 / 4) * r + (1 / 2) * r ^ 2 := by
          have h1 : ρ * (2 - (L_const / 2) * r ^ 2 - (L_const / 9) * r ^ 4) ≤ ρ * H_dsbs r :=
            mul_le_mul_of_nonneg_left hH_lo (by linarith only [hρ_le])
          linarith only [h1, hF_sStar, hF_le2, hsStar_sharp]
        have hrem_ub : ρ * ((L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4) ≤ 3.5 * r ^ 2 := by
          have h1 : (L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4 ≤ (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 2 := by
            nlinarith only [hr4, L_const_pos]
          have hnn : 0 ≤ (L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4 := by have := L_const_pos; positivity
          have h2 : ρ * ((L_const / 2) * r ^ 2 + (L_const / 9) * r ^ 4) ≤ 0.85 * ((L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) * r ^ 2) := by
            nlinarith only [hρ_lt_085, hρ_le, h1, hnn]
          have h3 : 0.85 * (L_const / 2 + (L_const / 9) * (1 / 5) ^ 2) ≤ 3.5 := by
            nlinarith only [L_const_bounds.2, L_const_pos]
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
          linarith only [h2, h4]
        linarith only [hstep, hrem_ub]
    have hLSW_upper : rhoLSW (le_of_lt hr0) hr_lt1 ≤ 3 / 4 + (Real.sqrt 3 / 8) * r + 2 * r ^ 2 := by
      refine csSup_le ⟨0, le_rfl, ?_⟩ hupper
      have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - 0 * (1 - bEnt r)))) ≤ 1 / 2 :=
        max_le (by norm_num) (csSup_le ⟨0, le_rfl, by norm_num, by rw [binaryEntropy_eq_bEnt]; simp [bEnt_one]⟩ (fun p hp => hp.2.1))
      have hq_ge : 1 / 3 ≤ max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - 0 * (1 - bEnt r)))) := le_max_left _ _
      have hb_nn : 0 ≤ binaryEntropy (max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - 0 * (1 - bEnt r))))) := by
        rw [binaryEntropy_eq_bEnt]; exact bEnt_nonneg (by linarith) (by linarith)
      linarith
    -- Now lower bound: `ρ_lo := max 0 (3/4 + (√3 / 8) r - 2 r²)` is `IsLSWFeasible`!
    -- For `r ∈ (0, 1/5]`, `3/4 + (√3 / 8) r - 2 r² > 0` anyway (`3/4 - 2/25 = 0.67 > 0`)!
    have hLSW_lower : 3 / 4 + (Real.sqrt 3 / 8) * r - 2 * r ^ 2 ≤ rhoLSW (le_of_lt hr0) hr_lt1 := by
      refine le_csSup hbdd ?_
      set ρ_lo := 3 / 4 + (Real.sqrt 3 / 8) * r - 2 * r ^ 2
      have hρ_pos : 0 < ρ_lo := by unfold ρ_lo; have := Real.sqrt_nonneg 3; nlinarith
      refine ⟨le_of_lt hρ_pos, ?_⟩
      -- Choose `s_lo := (Real.sqrt 3 / 2) * r - r ^ 2` (or `max 0 ...`, wait: for `r ≤ 1/5`, `√3/2 * r - r² ≥ (0.86 - 0.2) r > 0`!):
      set s_lo := (Real.sqrt 3 / 2) * r - r ^ 2
      have hsqrt3_ge : (1.73 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsqrt3_le : Real.sqrt 3 ≤ 1.74 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hs_pos : 0 < s_lo := by unfold s_lo; nlinarith
      have hs_lt13 : s_lo < 1 / 3 := by unfold s_lo; nlinarith
      -- Show `1 - ρ_lo (1 - b(r)) ≤ b(s_lo)` (i.e. `1 - b(s_lo) ≤ ρ_lo (1 - b(r))`):
      -- `1 - b(s_lo) ≤ (L/2) s_lo² + (L/9) s_lo⁴ = (L/2)(3/4 r² - √3 r³ + r⁴) + (L/9) s_lo⁴`
      -- `ρ_lo (1 - b(r)) ≥ (3/4 + (√3/8) r - 2 r²) * (L/2) r² = (L/2)(3/4 r² + (√3/8) r³ - 2 r⁴)`
      -- Difference `≥ (L/2)((9√3/8) r³ - 3 r⁴) - (L/9) r⁴ > 0` on `r ∈ (0, 1/5]`!
      have h1mb_s : 1 - bEnt s_lo ≤ (L_const / 2) * s_lo ^ 2 + (L_const / 9) * s_lo ^ 4 := by
        have h := bEnt_ge_quartic_tail (le_of_lt hs_pos) (by linarith)
        have hden : (3 / 4 : ℝ) ≤ 1 - s_lo ^ 2 := by nlinarith
        have hdiv : L_const / (12 * (1 - s_lo ^ 2)) ≤ L_const / 9 :=
          div_le_div_of_nonneg_left (le_of_lt L_const_pos) (by norm_num) (by linarith)
        nlinarith [show 0 ≤ s_lo ^ 4 by positivity]
      have hs_le_r : s_lo ≤ r := by unfold s_lo; nlinarith
      have hs4_le : s_lo ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (le_of_lt hs_pos) hs_le_r 4
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs2_eq : s_lo ^ 2 = (3 / 4) * r ^ 2 - Real.sqrt 3 * r ^ 3 + r ^ 4 := by
        unfold s_lo; rw [sub_sq, mul_pow, div_pow, hsq3]; ring
      have h1mb_le : 1 - bEnt s_lo ≤ ρ_lo * (1 - bEnt r) := by
        have hr3 : 0 ≤ r ^ 3 := by positivity
        have hr4 : r ^ 4 ≤ (1 / 5) * r ^ 3 := by
          have : r ^ 4 = r * r ^ 3 := by ring
          nlinarith only [this, hr1, hr3]
        have hstep : (L_const / 2) * s_lo ^ 2 + (L_const / 9) * s_lo ^ 4 ≤ ρ_lo * ((L_const / 2) * r ^ 2) := by
          rw [hs2_eq]; unfold ρ_lo
          have hdiff : (3 / 4 + (Real.sqrt 3 / 8) * r - 2 * r ^ 2) * ((L_const / 2) * r ^ 2) -
              ((L_const / 2) * ((3 / 4) * r ^ 2 - Real.sqrt 3 * r ^ 3 + r ^ 4) + (L_const / 9) * r ^ 4) =
              L_const * ((9 * Real.sqrt 3 / 16) * r ^ 3 - (29 / 18) * r ^ 4) := by ring
          have hpos_r3 : (29 / 18) * r ^ 4 ≤ (9 * Real.sqrt 3 / 16) * r ^ 3 := by
            nlinarith only [hr4, hr3, hsqrt3_ge]
          have hpos_L : 0 ≤ L_const * ((9 * Real.sqrt 3 / 16) * r ^ 3 - (29 / 18) * r ^ 4) :=
            mul_nonneg (le_of_lt L_const_pos) (by linarith only [hpos_r3])
          have hs4_L : (L_const / 9) * s_lo ^ 4 ≤ (L_const / 9) * r ^ 4 := by
            nlinarith only [hs4_le, L_const_pos]
          linarith only [hdiff, hpos_L, hs4_L]
        have hmul := mul_le_mul_of_nonneg_left h1mb_lo (le_of_lt hρ_pos)
        linarith only [h1mb_s, hstep, hmul]
      have hq_le : max (1 / 3 : ℝ) (invBinaryEntropy (max 0 (1 - ρ_lo * (1 - bEnt r)))) ≤ (1 - s_lo) / 2 := by
        refine max_le (by linarith) ?_
        have h1 : invBinaryEntropy (max 0 (1 - ρ_lo * (1 - bEnt r))) ≤ invBinaryEntropy (bEnt s_lo) :=
          invBinaryEntropy_mono (le_max_left _ _) (max_le (bEnt_nonneg (by linarith) (by linarith)) (by linarith))
        have h2 : invBinaryEntropy (bEnt s_lo) ≤ (1 - s_lo) / 2 := by
          unfold bEnt; exact invBinaryEntropy_binaryEntropy_le (by linarith) (by linarith)
        exact le_trans h1 h2
      have hanti := one_add_h2_sub_antiOn ⟨le_max_left _ _, le_trans hq_le (by linarith)⟩
        ⟨by linarith, by linarith⟩ hq_le
      have hF_eq : 1 + binaryEntropy ((1 - s_lo) / 2) - (1 - s_lo) / 2 = F_env s_lo := by
        unfold F_env bEnt; ring
      dsimp only at hanti; rw [hF_eq] at hanti
      -- Now verify `ρ_lo * H(r) ≤ F(s_lo)`:
      -- `F(s_lo) ≥ 3/2 + s_lo/2 - (L/2) s_lo² - (L/9) s_lo⁴ ≥ 3/2 + (√3/4) r - (1/2 + 3L/8) r² - ...`
      -- `ρ_lo * H(r) ≤ (3/4 + (√3/8) r - 2 r²) * 2 = 3/2 + (√3/4) r - 4 r²`!
      -- Since `4 > 1/2 + L/2 + L/9` (`4 > 1.38`), `ρ_lo * H(r) ≤ F(s_lo)` holds with HUGE margin!
      have hF_lo : 3 / 2 + s_lo / 2 - (L_const / 2) * s_lo ^ 2 - (L_const / 9) * s_lo ^ 4 ≤ F_env s_lo := by
        unfold F_env; linarith
      have hH_le2 : H_dsbs r ≤ 2 := by unfold H_dsbs; linarith [bEnt_le_one (by linarith : -1 ≤ r) (by linarith)]
      have hs2_le : s_lo ^ 2 ≤ r ^ 2 := by nlinarith
      have hr4_le : r ^ 4 ≤ (1 / 5) ^ 2 * r ^ 2 := by
        have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
        have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith only [hr0, hr1]
        nlinarith only [this, hr2, sq_nonneg r]
      have hfinal : ρ_lo * H_dsbs r ≤ F_env s_lo := by
        unfold ρ_lo s_lo at *
        nlinarith [L_const_bounds.2, L_const_pos, sq_nonneg r]
      linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
