import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Integer sizes of the independently drawn Gaussian bins and outer messages. -/

open Real Filter

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

theorem gaussian_binning_count {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 < ⌊exp (n*R)⌋₊ ∧
    (⌊exp (n*R)⌋₊ : ℝ) ≤ exp (n*R) ∧ log (⌊exp (n*R)⌋₊ : ℝ) ≤ n*R := by
  have h₁ : (1:ℝ) ≤ exp (n*R) := one_le_exp (mul_nonneg (Nat.cast_nonneg _) hR)
  have hn : 0 < ⌊exp (n*R)⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr (by exact h₁)
  have hu := Nat.floor_le (exp_pos (n*R)).le
  refine ⟨hn,hu,?_⟩
  exact (log_le_log (Nat.cast_pos.mpr hn) hu).trans_eq (log_exp (n*R))

/-- Rounding the published exponential message count down preserves every
strictly smaller target rate in bits per channel use. -/
theorem gaussian_binning_rate {R r : ℝ} (hr : 0 ≤ r) (h : r*log 2 < R) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^((n:ℝ)*r) ≤ (⌊exp ((n:ℝ)*R)⌋₊ : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (R-r*log 2)*(n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr h)
  filter_upwards [ht.eventually_ge_atTop (log 2)] with n hn
  have he : (2:ℝ) ≤ exp ((R-r*log 2)*(n:ℝ)) := by
    calc
      _ = exp (log 2) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.mpr hn
  have h₂ : (2:ℝ)^((n:ℝ)*r) ≥ 1 :=
    one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr)
  rw [rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  have he' := mul_le_mul_of_nonneg_right he (exp_pos (log 2*((n:ℝ)*r))).le
  rw [← exp_add, show (R-r*log 2)*(n:ℝ)+log 2*((n:ℝ)*r) = n*R by ring] at he'
  rw [rpow_def_of_pos (by norm_num : 0 < (2:ℝ))] at h₂
  linarith [Nat.lt_floor_add_one (exp ((n:ℝ)*R))]

open Lean in
run_cmd do
  for decl in #[``gaussian_binning_count, ``gaussian_binning_rate] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
