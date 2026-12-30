import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalTaylor
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyPiApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Bounded rational evaluation of the Cayley Fourier cosines. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem clamp_one_error {x y error : ℝ} (hLow : -1 ≤ x) (hHi : x ≤ 1)
    (h : |y - x| ≤ error) : |max (-1) (min 1 y) - x| ≤ error := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h0 : 0 ≤ error := (abs_nonneg _).trans h
  apply abs_le.mpr
  constructor
  · have hm : x - error ≤ min 1 y := le_min (by linarith only [h0, hHi]) (by linarith only [hl])
    linarith only [hm.trans (le_max_right (-1) (min 1 y))]
  · have hm : max (-1) (min 1 y) ≤ x + error :=
      max_le (by linarith only [h0, hLow]) ((min_le_right _ _).trans (by linarith only [hu]))
    linarith only [hm]

/-- Every argument of the truncated cosine series is rational. Its Taylor
length uses the coarse bound `10*q` on the Fourier angle. -/
def cayleyCosRational (q j g bits : ℕ) : ℚ :=
  let angle := 2 * cayleyRationalPi (bits + q + 3) * (j : ℚ) * (g : ℚ) / (q : ℚ)
  max (-1) (min 1 (cayleyCosPartial angle (cayleyTaylorHalfTerms (10 * q) (bits + 1))))

theorem cayleyCosRational_bounds {q j g : ℕ} (hq : 0 < q) (hj : j ≤ q) (hg : g ≤ q) (bits : ℕ) :
    -1 ≤ (cayleyCosRational q j g bits : ℝ) ∧ (cayleyCosRational q j g bits : ℝ) ≤ 1 ∧
    |(cayleyCosRational q j g bits : ℝ) - Real.cos (2 * Real.pi * (j : ℝ) * (g : ℝ) / (q : ℝ))| ≤
      ((2 : ℝ) ^ bits)⁻¹ := by
  let piApprox := cayleyRationalPi (bits + q + 3)
  let angleScale := 2 * (j : ℝ) * (g : ℝ) / (q : ℝ)
  let angle : ℚ := 2 * piApprox * (j : ℚ) * (g : ℚ) / (q : ℚ)
  let a := 2 * Real.pi * (j : ℝ) * (g : ℝ) / (q : ℝ)
  have hangleScale0 : 0 ≤ angleScale := by dsimp only [angleScale]; positivity
  have hangleScale : angleScale ≤ 2 * q := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj
    have hg' : (g : ℝ) ≤ q := by exact_mod_cast hg
    apply (div_le_iff₀ hq').mpr
    nlinarith only [mul_le_mul hj' hg' (Nat.cast_nonneg g) hq'.le]
  have hπ := cayleyRationalPi_error (bits + q + 3)
  have hPrec : ((2 : ℝ) ^ (bits + q + 3))⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hPi5 : |(piApprox : ℝ)| ≤ 5 := by
    have h₁ := (abs_le.mp (hπ.trans hPrec)).1
    have h₂ := (abs_le.mp (hπ.trans hPrec)).2
    apply abs_le.mpr
    constructor <;> linarith only [h₁, h₂, Real.pi_pos, Real.pi_le_four]
  have hAngle : (angle : ℝ) = angleScale * (piApprox : ℝ) := by
    simp only [angle, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, angleScale]
    ring
  have ha : a = angleScale * Real.pi := by
    dsimp only [a, angleScale]
    ring
  have hBound : |(angle : ℝ)| ≤ ((10 * q : ℕ) : ℝ) := by
    rw [hAngle, abs_mul, abs_of_nonneg hangleScale0]
    push_cast
    nlinarith only [mul_le_mul hangleScale hPi5 (abs_nonneg (piApprox : ℝ)) (by positivity : 0 ≤ 2 * (q : ℝ))]
  have hArg : |(angle : ℝ) - a| ≤ ((2 : ℝ) ^ (bits + 1))⁻¹ := by
    rw [hAngle, ha, ← mul_sub, abs_mul, abs_of_nonneg hangleScale0, abs_sub_comm]
    have hqPow : (2 * q : ℝ) ≤ (2 : ℝ) ^ (q + 2) := by
      have hq2 : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      rw [pow_add]
      nlinarith only [hq2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q]
    refine (mul_le_mul hangleScale hπ (abs_nonneg _) (by positivity)).trans ?_
    rw [show bits + q + 3 = (q + 2) + (bits + 1) by omega, pow_add, mul_inv, ← mul_assoc]
    have hOne : 2 * (q : ℝ) * ((2 : ℝ) ^ (q + 2))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hqPow
    exact mul_le_of_le_one_left (by positivity) hOne
  have hLipschitz := Real.lipschitzWith_cos.dist_le_mul (angle : ℝ) a
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hLipschitz
  let value := cayleyCosPartial angle (cayleyTaylorHalfTerms (10 * q) (bits + 1))
  have hTaylor := cayleyCosPartial_error (bits := bits + 1) hBound
  have hRaw : |(value : ℝ) - Real.cos a| ≤ ((2 : ℝ) ^ bits)⁻¹ := by
    rw [abs_sub_comm] at hTaylor
    refine (abs_sub_le (value : ℝ) (Real.cos angle) (Real.cos a)).trans
      ((add_le_add hTaylor (hLipschitz.trans hArg)).trans_eq ?_)
    rw [pow_succ, mul_inv]
    ring
  have hCast : (cayleyCosRational q j g bits : ℝ) = max (-1) (min 1 (value : ℝ)) := by
    simp [cayleyCosRational, value, angle, piApprox]
  rw [hCast]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _),
    clamp_one_error (Real.neg_one_le_cos a) (Real.cos_le_one a) hRaw⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``cayleyCosRational_bounds
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for cayleyCosRational_bounds: {axioms}"
