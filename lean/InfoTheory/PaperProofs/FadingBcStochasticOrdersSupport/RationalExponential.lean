import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A rational approximation to each AWGN scatter exponential. The
exponent is chosen separately for each rational argument and tolerance. -/

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def scatterExp (x ε : ℚ) : ℚ :=
  let k := ⌈x^2/ε⌉₊ + 1
  ((1 + x/k)^k)⁻¹

private theorem scatter_exp_estimate {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    |((1 + x/n)^n)⁻¹ - Real.exp (-x)| ≤ x^2/n := by
  let a := 1 + x/n
  let y := (n:ℝ) * Real.log a
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hy : 0 ≤ y := mul_nonneg hn₀.le (Real.log_nonneg ha)
  have he : (a^n)⁻¹ = Real.exp (-y) := by
    rw [Real.exp_neg,show y = Real.log (a^n) from (Real.log_pow _ _).symm,
      Real.exp_log (by positivity)]
  have hyx : y ≤ x := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha₀) hn₀.le).trans_eq ?_
    unfold a
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hn₀.ne']
  have hb : x - y ≤ x^2/n := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha₀)
    rw [Real.log_inv] at h
    have hh : x-y ≤ x - (n:ℝ)*(1-a⁻¹) := by unfold y; nlinarith
    refine hh.trans ?_
    have hq : x - (n:ℝ)*(1-a⁻¹) = x^2/((n:ℝ)*a) := by
      field_simp
      unfold a
      field_simp
      ring
    rw [hq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hn₀ (le_mul_of_one_le_right hn₀.le ha)
  rw [he,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hyx)))]
  calc
    _ = Real.exp (-y) * (1 - Real.exp (y-x)) := by
      rw [mul_sub,mul_one,← Real.exp_add,show -y+(y-x) = -x by ring]
    _ ≤ 1 * (x-y) := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
      (by linarith [Real.add_one_le_exp (y-x)])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hyx))) zero_le_one
    _ ≤ _ := by simpa using hb

private theorem scatter_rat_bound {x ε : ℚ} {k : ℕ}
    (hx : 0 ≤ x) (hε : 0 < ε) (hn : 0 < k) (hk : x^2/ε ≤ (k:ℚ)) :
    |((((1+x/k)^k)⁻¹ : ℚ) : ℝ) - Real.exp (-(x:ℝ))| ≤ (ε:ℝ) := by
  have hh : x^2 ≤ ε * k := ((div_le_iff₀ hε).mp hk).trans_eq (mul_comm _ _)
  have h : (x:ℝ)^2 ≤ (ε:ℝ)*k := by exact_mod_cast hh
  push_cast
  exact (scatter_exp_estimate (x := (x:ℝ)) (by exact_mod_cast hx) hn).trans
    ((div_le_iff₀ (by positivity)).mpr h)

theorem scatterExp_bound {x ε : ℚ} (hx : 0 ≤ x) (hε : 0 < ε) :
    |(scatterExp x ε : ℝ) - Real.exp (-(x:ℝ))| ≤ ε := by
  exact scatter_rat_bound hx hε (Nat.succ_pos ⌈x^2/ε⌉₊)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

open Lean in
run_cmd do
  for decl in [``scatterExp,``scatterExp_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
