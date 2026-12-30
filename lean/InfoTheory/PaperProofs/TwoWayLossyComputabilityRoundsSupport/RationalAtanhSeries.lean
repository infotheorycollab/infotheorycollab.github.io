import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Rational certificates for the logarithm on the reduced interval -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Argument of the atanh expansion after dividing out a binary power. -/
def atanhArgument (q : ℚ) : ℚ :=
  (q - 1) / (q + 1)

/-- Finite odd-power expansion, with no real-number operations. -/
def atanhLogLower (terms : ℕ) (q : ℚ) : ℚ :=
  2 * ∑ j ∈ Finset.range terms, atanhArgument q ^ (2 * j + 1) / (2 * (j : ℚ) + 1)

/-- Rational upper bound on the omitted positive tail. -/
def atanhLogTail (terms : ℕ) (q : ℚ) : ℚ :=
  2 * atanhArgument q ^ (2 * terms + 1) /
    ((2 * (terms : ℚ) + 1) * (1 - atanhArgument q ^ 2))

private theorem atanhArgument_bounds {q : ℚ} (hq : 1 ≤ q) (hq₂ : q ≤ 2) :
    0 ≤ atanhArgument q ∧ atanhArgument q ≤ 1 / 3 := by
  have hden : 0 < q + 1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hq) hden.le
  · rw [atanhArgument, div_le_iff₀ hden]
    linarith

/-- Exact rational atanh enclosure, including the factor 2m+1 in the
denominator of the omitted tail. -/
theorem atanhLog_bounds (terms : ℕ) {q : ℚ} (hq : 1 ≤ q) (hq₂ : q ≤ 2) :
    (atanhLogLower terms q : ℝ) ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ (atanhLogLower terms q : ℝ) + (atanhLogTail terms q : ℝ) := by
  let u : ℝ := (atanhArgument q : ℝ)
  have hu₀ : 0 ≤ u := by
    change (0 : ℝ) ≤ (atanhArgument q : ℝ)
    exact_mod_cast (atanhArgument_bounds hq hq₂).1
  have hu₃ : u ≤ 1 / 3 := by
    have h : (atanhArgument q : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (atanhArgument_bounds hq hq₂).2
    norm_num at h
    exact h
  have hu₁ : u < 1 := by linarith
  have hu₂ : u ^ 2 < 1 := by nlinarith only [hu₀, hu₃, mul_nonneg hu₀ (sub_nonneg.mpr hu₃)]
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hratio : (1 + u) / (1 - u) = (q : ℝ) := by
    dsimp [u, atanhArgument]
    push_cast
    have hqden : (q : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    <;> ring
  let term (j : ℕ) := 2 * (u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
  have hsum : HasSum term (Real.log (q : ℝ)) := by
    have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu₀])
    rw [← Real.log_div (by positivity : 1 + u ≠ 0) (by linarith : 1 - u ≠ 0), hratio] at h
    convert h using 1
    funext j
    dsimp [term]
    ring
  have hshift : Summable (fun j : ℕ => term (j + terms)) :=
    (summable_nat_add_iff terms).mpr hsum.summable
  have hsplit := hsum.summable.sum_add_tsum_nat_add terms
  rw [hsum.tsum_eq] at hsplit
  let majorant : ℝ := 2 * u ^ (2 * terms + 1) / (2 * (terms : ℝ) + 1)
  have hmajor : HasSum (fun j : ℕ => majorant * (u ^ 2) ^ j)
      (majorant * (1 - u ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg u) hu₂).mul_left _
  have hpoint (j : ℕ) : term (j + terms) ≤ majorant * (u ^ 2) ^ j := by
    have hle : 2 * (terms : ℝ) + 1 ≤ 2 * ((j + terms : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hexponent : 2 * (j + terms) + 1 = (2 * terms + 1) + 2 * j := by omega
    dsimp [term, majorant]
    calc
      2 * (u ^ (2 * (j + terms) + 1) / (2 * ((j + terms : ℕ) : ℝ) + 1)) ≤
          2 * (u ^ (2 * (j + terms) + 1) / (2 * (terms : ℝ) + 1)) := by
        gcongr
      _ = (2 * u ^ (2 * terms + 1) / (2 * (terms : ℝ) + 1)) * (u ^ 2) ^ j := by
        rw [hexponent, pow_add, pow_mul]
        ring
  have hnonneg : 0 ≤ ∑' j : ℕ, term (j + terms) :=
    tsum_nonneg fun j => by dsimp [term]; positivity
  have htail := hshift.tsum_le_tsum hpoint hmajor.summable
  rw [hmajor.tsum_eq] at htail
  have hcastLower : (atanhLogLower terms q : ℝ) = ∑ j ∈ Finset.range terms, term j := by
    unfold atanhLogLower
    push_cast
    simp only [Finset.mul_sum, term, u]
  have hcastTail : (atanhLogTail terms q : ℝ) = majorant * (1 - u ^ 2)⁻¹ := by
    unfold atanhLogTail majorant u
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcastLower, hcastTail]
  constructor <;> linarith

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
