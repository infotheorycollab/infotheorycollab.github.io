import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Lean.Util.CollectAxioms

/-! The normalized weight budget of the valuation corrections vanishes. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter
open scoped BigOperators Topology

/-- A correction supported by at most three cubes of codimension at
least `u`, with `u ≥ m/7`, has exponentially small relative weight. -/
theorem gadget_fraction_le_of_weight_le {m u n : ℕ} (hum : u ≤ m) (hu : m ≤ 7*u)
    (hn : n ≤ 3*2^(m-u)) :
    (n:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7) := by
  have he : (2:ℝ)^m = (2:ℝ)^(m-u)*(2:ℝ)^u := by
    rw [← pow_add,Nat.sub_add_cancel hum]
  have hu₇ : (m:ℝ)/7 ≤ (u:ℝ) := by
    have hR : (m:ℝ) ≤ 7*(u:ℝ) := by exact_mod_cast hu
    linarith
  have hsmall : (2:ℝ)^((m:ℝ)/7) ≤ (2:ℝ)^u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu₇
  calc
    _ ≤ 3*(2:ℝ)^(m-u)/(2:ℝ)^m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hn
    _ = 3/(2:ℝ)^u := by
      rw [he]
      field_simp <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hsmall

theorem valuation_total_fraction_le {m a d : ℕ} {g : ℕ → ℕ} (hd : d ≤ m)
    (hg : ∀ j ∈ Finset.Ico a d, (g j:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7)) :
    ((∑ j ∈ Finset.Ico a d, g j : ℕ):ℝ)/(2:ℝ)^m ≤
      3*(m:ℝ)/(2:ℝ)^((m:ℝ)/7) := by
  rw [Nat.cast_sum,Finset.sum_div]
  refine (Finset.sum_le_sum hg).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcount : (Finset.Ico a d).card ≤ m := by
    rw [Nat.card_Ico]
    omega
  have hterm : 0 ≤ 3/(2:ℝ)^((m:ℝ)/7) := by positivity
  calc
    _ ≤ (m:ℝ)*(3/(2:ℝ)^((m:ℝ)/7)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hterm
    _ = _ := by ring

theorem three_times_exponential_fraction_tendsto_zero :
    Tendsto (fun m : ℕ => 3*(m:ℝ)/(2:ℝ)^((m:ℝ)/7)) atTop (𝓝 0) := by
  let b := (2:ℝ)^(1/7:ℝ)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul 3
  simp only [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  change 3*((m:ℝ)^1/b^m) = 3*(m:ℝ)/(2:ℝ)^((m:ℝ)/7)
  unfold b
  rw [pow_one, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (1/7:ℝ)*(m:ℝ) = (m:ℝ)/7 by ring]
  ring

/-- A family of at most m corrections with exponentially small
normalized weights has vanishing total normalized weight. The lower
index may vary with the divisibility lattice. -/
theorem valuation_total_fraction_tendsto_zero
    (g : ℕ → ℕ → ℕ) (a d : ℕ → ℕ)
    (hd : ∀ᶠ m in atTop, d m ≤ m)
    (hg : ∀ᶠ m in atTop, ∀ j ∈ Finset.Ico (a m) (d m),
      (g m j:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7)) :
    Tendsto (fun m => ((∑ j ∈ Finset.Ico (a m) (d m), g m j : ℕ):ℝ)/(2:ℝ)^m)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    three_times_exponential_fraction_tendsto_zero
  · exact Eventually.of_forall fun m => by positivity
  · filter_upwards [hd,hg] with m hm hmg
    exact valuation_total_fraction_le hm hmg

open Lean in
run_cmd do
  for name in #[``gadget_fraction_le_of_weight_le, ``valuation_total_fraction_le,
      ``three_times_exponential_fraction_tendsto_zero, ``valuation_total_fraction_tendsto_zero] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
