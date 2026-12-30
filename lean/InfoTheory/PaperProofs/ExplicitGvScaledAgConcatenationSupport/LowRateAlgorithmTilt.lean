import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateBisection
import Mathlib.Data.Nat.Log

/-! Compute the bisection depth from the rational input using integer arithmetic. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The least binary precision whose grid width is at most the specified
fourth power of the input. -/
def lowRateTiltBits (x : ℚ) : ℕ := Nat.clog 2 ⌈(x ^ 4)⁻¹⌉₊

/-- A lower approximation to the exact entropy tilt using only rational and
integer arithmetic. -/
def lowRateAlgorithmTilt (x : ℚ) : ℚ :=
  (lowRateBisectedTilt x (lowRateTiltBits x) (lowRateTiltBits x)).1

theorem lowRateTiltBits_spec {x : ℚ} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    ((2 : ℝ) ^ lowRateTiltBits x)⁻¹ ≤ (x : ℝ) ^ 4 ∧
    (lowRateTiltBits x : ℝ) < 4 * log2 (1 / (x : ℝ)) + 2 := by
  let target : ℚ := (x ^ 4)⁻¹
  let q := ⌈target⌉₊
  let budget := lowRateDimension 4 (x : ℝ)
  have hCast : (target : ℝ) = ((x : ℝ) ^ 4)⁻¹ := by simp [target]
  have hPow : 0 < (x : ℝ) ^ 4 := pow_pos hx0 _
  have hLower : ((x : ℝ) ^ 4)⁻¹ ≤ (2 : ℝ) ^ lowRateTiltBits x := by
    have hCeil : (target : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.le_ceil target)
    have hBound : (q : ℝ) ≤ (2 : ℝ) ^ lowRateTiltBits x := by
      exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) q
    simpa only [hCast] using hCeil.trans hBound
  have hBudget : ((x : ℝ) ^ 4)⁻¹ ≤ (2 : ℝ) ^ budget := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
    simpa only [Nat.cast_ofNat] using (lowRateAlphabet_bounds (p := 4) (by norm_num) hx0 hx1).1
  have hBudgetQ : target ≤ ((2 ^ budget : ℕ) : ℚ) := by
    have hBudgetN : (target : ℝ) ≤ ((2 ^ budget : ℕ) : ℝ) := by
      simpa only [hCast, Nat.cast_pow, Nat.cast_ofNat] using hBudget
    exact_mod_cast hBudgetN
  have hDepth : lowRateTiltBits x ≤ budget :=
    Nat.clog_le_of_le_pow (Nat.ceil_le.mpr hBudgetQ)
  refine ⟨?_, (Nat.cast_le.mpr hDepth).trans_lt
    ((lowRateDimension_bounds (p := 4) (by norm_num) hx0 hx1).2)⟩
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hPow) hLower

/-- The exact terminating procedure obtains the needed tilt with logarithmic
search depth and dyadic precision. -/
theorem lowRateAlgorithmTilt_spec {x : ℚ} {b : ℝ}
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1 / 32) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * ((x : ℝ) ^ 2 + (x : ℝ) ^ 4)) :
    let s := lowRateAlgorithmTilt x
    0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + (x : ℝ) ^ 4 ∧
    ∃ a : ℕ, s = (a : ℚ) / (2 : ℚ) ^ (lowRateTiltBits x + 1) := by
  have hUnit : (x : ℝ) < 1 := hx1.trans_lt (by norm_num)
  obtain ⟨hs0, hsb, hbs⟩ := lowRateBisectedTilt_spec hx0 hx1 hb0 hb1 hDeficit
    (steps := lowRateTiltBits x) (lowRateTiltBits_spec hx0 hUnit).1
  obtain ⟨a, _, ha⟩ := lowRateBisectedTilt_dyadic x (lowRateTiltBits x) (lowRateTiltBits x)
  exact ⟨hs0, hsb, hbs, a, congrArg Prod.fst ha⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateTiltBits, ``lowRateAlgorithmTilt, ``lowRateTiltBits_spec,
      ``lowRateAlgorithmTilt_spec] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
