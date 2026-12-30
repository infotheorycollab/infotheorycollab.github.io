import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-! # Exact precision selection for a positive rational tolerance -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Binary precision whose dyadic error bound is at most the given tolerance. -/
def binaryPrecision (tolerance : ℚ) : ℕ :=
  Nat.clog 2 ⌈tolerance⁻¹⌉₊

theorem binaryPrecision_spec {tolerance : ℚ} (ht : 0 < tolerance) :
    (1 / 2 : ℚ) ^ binaryPrecision tolerance ≤ tolerance := by
  have hpow : (⌈tolerance⁻¹⌉₊ : ℚ) ≤ (2 : ℚ) ^ binaryPrecision tolerance := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈tolerance⁻¹⌉₊
  have hinv := (Nat.le_ceil tolerance⁻¹).trans hpow
  have hg : ((2 : ℚ) ^ binaryPrecision tolerance)⁻¹ ≤ (tolerance⁻¹)⁻¹ :=
    (inv_le_inv₀ (pow_pos (by norm_num) _) (inv_pos.mpr ht)).2 hinv
  simpa [one_div, inv_pow] using hg

theorem binaryPrecision_bound {tolerance : ℚ} (ht : 0 < tolerance) {bits : ℕ}
    (hden : tolerance.den ≤ 2 ^ bits) :
    binaryPrecision tolerance ≤ bits := by
  have hnum : (1 : ℚ) ≤ (tolerance.num : ℚ) := by
    have hn := Rat.num_pos.mpr ht
    exact_mod_cast (show (1 : ℤ) ≤ tolerance.num by omega)
  have hpos : (0 : ℚ) < (tolerance.den : ℚ) := by exact_mod_cast tolerance.pos
  have hlow : 1 / (tolerance.den : ℚ) ≤ tolerance := by
    calc
      1 / (tolerance.den : ℚ) ≤ (tolerance.num : ℚ) / (tolerance.den : ℚ) :=
        div_le_div_of_nonneg_right hnum hpos.le
      _ = tolerance := tolerance.num_div_den
  have hinv : tolerance⁻¹ ≤ (tolerance.den : ℚ) := by
    have h := (inv_le_inv₀ ht (inv_pos.mpr hpos)).2 (by simpa [one_div] using hlow)
    simpa using h
  have hceil : ⌈tolerance⁻¹⌉₊ ≤ tolerance.den := Nat.ceil_le.mpr hinv
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (hceil.trans hden)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
