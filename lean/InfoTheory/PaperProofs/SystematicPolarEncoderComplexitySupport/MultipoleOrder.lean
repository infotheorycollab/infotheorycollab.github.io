import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ComplexMatrixSchur
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Truncation order and the relative Frobenius comparison. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Order chosen for an operator-norm tolerance on a depth-m hierarchy. -/
noncomputable def multipoleOrder (m : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (3 * (m : ℝ) / ε) / Real.log (5 / 3)⌉₊

theorem multipoleOrder_error_le {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    3 * (m : ℝ) * (3 / 5 : ℝ) ^ multipoleOrder m ε ≤ ε := by
  let c := 3 * (m : ℝ)
  let p := multipoleOrder m ε
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < Real.log (5 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hceil : Real.log (c / ε) / Real.log (5 / 3 : ℝ) ≤ p := Nat.le_ceil _
  have hp := (div_le_iff₀ hb).mp hceil
  have hlog : Real.log ((3 / 5 : ℝ) ^ p) ≤ Real.log (ε / c) := by
    rw [Real.log_pow, show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_div hε.ne' hc.ne']
    rw [Real.log_div hc.ne' hε.ne'] at hp
    linarith only [hp]
  have hBound := (Real.log_le_log_iff (by positivity : 0 < (3 / 5 : ℝ) ^ p)
    (div_pos hε hc)).mp hlog
  change c * (3 / 5 : ℝ) ^ p ≤ ε
  linarith only [(le_div_iff₀ hc).mp hBound, mul_comm c ((3 / 5 : ℝ) ^ p)]

/-- A quantitative version of the printed order estimate. -/
theorem multipoleOrder_lt_log_sum {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    (multipoleOrder m ε : ℝ) <
      (Real.log 3 + Real.log (m : ℝ) + Real.log (1 / ε)) / Real.log (5 / 3) + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hb : 0 < Real.log (5 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (1 : ℝ) ≤ 3 * (m : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hn := div_nonneg (Real.log_nonneg hx) hb.le
  have he : Real.log (3 * (m : ℝ) / ε) = Real.log 3 + Real.log (m : ℝ) + Real.log (1 / ε) := by
    rw [Real.log_div hc.ne' hε.ne', Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hm'.ne',
      one_div, Real.log_inv]
    ring
  simpa only [multipoleOrder, he] using Nat.ceil_lt_add_one hn

/-- For a reference matrix of Frobenius energy k, a Euclidean operator
    estimate also bounds the relative Frobenius error as printed. -/
theorem complexMatrix_relative_frobenius_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (E : Matrix I I ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖E i j‖ ^ 2) / Real.sqrt (Fintype.card I : ℝ) ≤ ‖E‖ := by
  have hCard : (0 : ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hEnergy := complexMatrix_frobenius_energy_le E
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hCard)).mpr
  calc
    _ ≤ Real.sqrt ((Fintype.card I : ℝ) * ‖E‖ ^ 2) := Real.sqrt_le_sqrt hEnergy
    _ = _ := by rw [Real.sqrt_mul hCard.le, Real.sqrt_sq (norm_nonneg _), mul_comm]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
