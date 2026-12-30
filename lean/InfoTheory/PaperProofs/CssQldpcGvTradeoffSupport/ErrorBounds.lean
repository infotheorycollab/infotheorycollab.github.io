import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite error-term bounds and asymptotic corollaries (Appendix B of `css-qldpc-gv-tradeoff`)

Exact algebraic and real-analytic bounds for `thm:css-superlog`, `cor:gv-weight-6`,
and `thm:stab-superlog`.
-/

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ErrorBounds

open InfoTheory

/-- By induction, `(w + 1)^T ≥ 4 * T` for all `w ≥ 3` and `T ≥ 1`. -/
theorem four_mul_le_pow {w T : ℕ} (hw : 3 ≤ w) (hT : 1 ≤ T) :
    4 * T ≤ (w + 1) ^ T := by
  have h1 : 4 ^ T ≤ (w + 1) ^ T := Nat.pow_le_pow_left (by omega) T
  refine le_trans ?_ h1
  induction T with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk := ih (by omega) (Nat.pow_le_pow_left (by omega) _)
      have : 4 * (k' + 2) ≤ 4 * (4 * (k' + 1)) := by omega
      have hmul : 4 * (4 * (k' + 1)) ≤ 4 * 4 ^ (k' + 1) := Nat.mul_le_mul_left 4 hk
      calc 4 * (k' + 2) ≤ 4 * 4 ^ (k' + 1) := this.trans hmul
        _ = 4 ^ (k' + 2) := by rw [pow_succ]; ring

/-- Strict Appendix B error bound for binary CSS codes (`w ≥ 4`, `T ≥ 1`):
`E_CSS < 8 / T`. -/
theorem err_css_lt {w T : ℕ} (hw : 4 ≤ w) (hT : 1 ≤ T) :
    let B : ℝ := ((w + 1) ^ T : ℕ)
    let e : ℝ := 1 / B
    let d : ℝ := e + ((w + 1 : ℕ) : ℝ) / (T : ℝ)
    let f : ℝ := 4 * e + 2 / (T : ℝ)
    (((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2)) *
      (6 * d + 2 * e + (6 * e + 2 * f) / ((w : ℝ) - 2)) < 8 / (T : ℝ) := by
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hw2_pos : (0 : ℝ) < (w : ℝ) - 2 := by linarith
  have hden_pos : (0 : ℝ) < (w : ℝ) ^ 2 + 2 := by positivity
  have hB_ge : 4 * (T : ℝ) ≤ (((w + 1) ^ T : ℕ) : ℝ) := by
    exact_mod_cast four_mul_le_pow (by omega : 3 ≤ w) hT
  have he_lt : 1 / (((w + 1) ^ T : ℕ) : ℝ) < 1 / (T : ℝ) :=
    one_div_lt_one_div_of_lt hT_pos (by linarith)
  have he_pos : (0 : ℝ) < 1 / (((w + 1) ^ T : ℕ) : ℝ) :=
    one_div_pos.mpr (by linarith)
  have hsimp : (((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2)) *
      (6 * (1 / (((w + 1) ^ T : ℕ) : ℝ) + ((w + 1 : ℕ) : ℝ) / (T : ℝ)) +
        2 * (1 / (((w + 1) ^ T : ℕ) : ℝ)) +
        (6 * (1 / (((w + 1) ^ T : ℕ) : ℝ)) +
          2 * (4 * (1 / (((w + 1) ^ T : ℕ) : ℝ)) + 2 / (T : ℝ))) / ((w : ℝ) - 2)) =
      ((6 * ((w : ℝ) + 1) * ((w : ℝ) - 2) + 4) / (T : ℝ) +
        (8 * ((w : ℝ) - 2) + 14) * (1 / (((w + 1) ^ T : ℕ) : ℝ))) / ((w : ℝ) ^ 2 + 2) := by
    push_cast
    field_simp [hw2_pos.ne', hden_pos.ne', hT_pos.ne']
    ring
  rw [hsimp, div_lt_iff₀ hden_pos]
  have h1 : 6 * ((w : ℝ) + 1) * ((w : ℝ) - 2) + 4 < 6 * ((w : ℝ) ^ 2 + 2) := by nlinarith
  have h2 : 8 * ((w : ℝ) - 2) + 14 < 2 * ((w : ℝ) ^ 2 + 2) := by nlinarith
  have h3 : (6 * ((w : ℝ) + 1) * ((w : ℝ) - 2) + 4) / (T : ℝ) < 6 * ((w : ℝ) ^ 2 + 2) / (T : ℝ) :=
    div_lt_div_of_pos_right h1 hT_pos
  have h4 : (8 * ((w : ℝ) - 2) + 14) * (1 / (((w + 1) ^ T : ℕ) : ℝ)) <
      2 * ((w : ℝ) ^ 2 + 2) * (1 / (T : ℝ)) := by nlinarith
  linarith [show 6 * ((w : ℝ) ^ 2 + 2) / (T : ℝ) + 2 * ((w : ℝ) ^ 2 + 2) * (1 / (T : ℝ)) =
      8 / (T : ℝ) * ((w : ℝ) ^ 2 + 2) by ring]

/-- Strict Appendix B error bound for general stabilizer codes (`w ≥ 3`, `T ≥ 1`):
`E_stab < 5 / T`. -/
theorem err_stab_lt {w T : ℕ} (hw : 3 ≤ w) (hT : 1 ≤ T) :
    let B : ℝ := ((w + 1) ^ T : ℕ)
    let e : ℝ := 1 / B
    let d : ℝ := e + ((w + 1 : ℕ) : ℝ) / (T : ℝ)
    (5 * d + e) / ((w : ℝ) + 2) < 5 / (T : ℝ) := by
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hden_pos : (0 : ℝ) < (w : ℝ) + 2 := by linarith
  have hB_ge : 4 * (T : ℝ) ≤ (((w + 1) ^ T : ℕ) : ℝ) := by
    exact_mod_cast four_mul_le_pow hw hT
  have he_le : 1 / (((w + 1) ^ T : ℕ) : ℝ) ≤ 1 / (4 * (T : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hB_ge
  rw [div_lt_iff₀ hden_pos]
  rw [show 5 * (1 / (((w + 1) ^ T : ℕ) : ℝ) + ((w + 1 : ℕ) : ℝ) / (T : ℝ)) +
      1 / (((w + 1) ^ T : ℕ) : ℝ) =
      5 * ((w : ℝ) + 1) / (T : ℝ) + 6 * (1 / (((w + 1) ^ T : ℕ) : ℝ)) by push_cast; ring]
  have h6 : 6 * (1 / (((w + 1) ^ T : ℕ) : ℝ)) ≤ 6 / (4 * (T : ℝ)) := by
    rw [show (6 : ℝ) / (4 * (T : ℝ)) = 6 * (1 / (4 * (T : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left he_le (by norm_num)
  have hlt : 5 * ((w : ℝ) + 1) / (T : ℝ) + 6 / (4 * (T : ℝ)) <
      5 / (T : ℝ) * ((w : ℝ) + 2) := by
    have : 5 / (T : ℝ) * ((w : ℝ) + 2) - (5 * ((w : ℝ) + 1) / (T : ℝ) + 6 / (4 * (T : ℝ))) =
        7 / (2 * (T : ℝ)) := by field_simp [hT_pos.ne']; ring
    linarith [show (0 : ℝ) < 7 / (2 * (T : ℝ)) by positivity]
  linarith

/-- CSS asymptotic redundancy identity: `1 - (w-4)(w-2)/(w^2+2) = 6(w-1)/(w^2+2)`. -/
theorem css_redundancy_eq (w : ℝ) :
    1 - (w - 4) * (w - 2) / (w ^ 2 + 2) = 6 * (w - 1) / (w ^ 2 + 2) := by
  have hpos : w ^ 2 + 2 ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Stabilizer asymptotic redundancy identity: `1 - (w-3)/(w+2) = 5/(w+2)`. -/
theorem stab_redundancy_eq {w : ℝ} (hw : w + 2 ≠ 0) :
    1 - (w - 3) / (w + 2) = 5 / (w + 2) := by
  field_simp [hw]; ring

/-- CSS improvement over Wei et al. `d ≥ 3` bound `1 - 4/(w+1)`. -/
theorem css_improvement_eq {w : ℝ} (hw : 4 ≤ w) :
    (1 - 4 / (w + 1)) - (w - 4) * (w - 2) / (w ^ 2 + 2) =
      2 * (w ^ 2 - 7) / ((w + 1) * (w ^ 2 + 2)) := by
  have h1 : w + 1 ≠ 0 := by linarith
  have h2 : w ^ 2 + 2 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Stabilizer improvement over Wei et al. `d ≥ 4` bound `1 - 3/w`. -/
theorem stab_improvement_eq {w : ℝ} (hw : 3 ≤ w) :
    (1 - 3 / w) - (w - 3) / (w + 2) =
      2 * (w - 3) / (w * (w + 2)) := by
  have h1 : w ≠ 0 := by linarith
  have h2 : w + 2 ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- **Corollary `cor:gv-weight-6` (algebraic core).**
From the asymptotic CSS ceiling `1 - 2 h(δ) - ε ≤ (w-4)(w-2)/(w^2+2)` for `w ≥ 4`
(and `≤ 0` for `w ≤ 4`), positivity forces `w ≥ 5` and `2 h(δ) + ε ≥ 6(w-1)/(w^2+2)`. -/
theorem cor_gv_weight_6_core {δ ε : ℝ} {w : ℕ}
    (hpos : 0 < 1 - 2 * binaryEntropy δ - ε)
    (hceil : ∀ w' : ℕ, 4 ≤ w' → w ≤ w' →
      1 - 2 * binaryEntropy δ - ε ≤ (((w' : ℝ) - 4) * ((w' : ℝ) - 2)) / ((w' : ℝ) ^ 2 + 2)) :
    5 ≤ w ∧ 6 * ((w : ℝ) - 1) / ((w : ℝ) ^ 2 + 2) ≤ 2 * binaryEntropy δ + ε := by
  have hw5 : 5 ≤ w := by
    by_contra hlt
    have h4 := hceil 4 le_rfl (by omega)
    norm_num at h4
    linarith
  have h := hceil w (by omega) le_rfl
  have hid := css_redundancy_eq (w : ℝ)
  exact ⟨hw5, by linarith⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ErrorBounds
