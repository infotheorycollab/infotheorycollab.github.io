import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyPolynomialBounds

/-! Select a rational interval using one comparison per bisection step. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Repeatedly keep the half-bracket whose two endpoints straddle the target. -/
def rationalBisect (score : ℚ → ℚ) (target : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, interval => interval
  | steps + 1, (lo, hi) =>
    let middle := (lo + hi) / 2
    if score middle ≤ target then rationalBisect score target steps (middle, hi)
    else rationalBisect score target steps (lo, middle)

theorem rationalBisect_spec (score : ℚ → ℚ) (target : ℚ) (steps : ℕ) {lo hi : ℚ}
    (hOrdered : lo ≤ hi) (hLo : score lo ≤ target) (hHi : target < score hi) :
    let result := rationalBisect score target steps (lo, hi)
    lo ≤ result.1 ∧ result.1 ≤ result.2 ∧ result.2 ≤ hi ∧
      score result.1 ≤ target ∧ target < score result.2 ∧
      result.2 - result.1 = (hi - lo) / (2 : ℚ) ^ steps := by
  induction steps generalizing lo hi with
  | zero => simp [rationalBisect, hOrdered, hLo, hHi]
  | succ steps ih =>
    let middle := (lo + hi) / 2
    have hLeft : lo ≤ middle := by dsimp only [middle]; linarith
    have hRight : middle ≤ hi := by dsimp only [middle]; linarith
    by_cases hMid : score middle ≤ target
    · obtain ⟨hl, ho, hh, hScoreLo, hScoreHi, hw⟩ := ih hRight hMid hHi
      simp only [rationalBisect, ← show middle = (lo + hi) / 2 from rfl, if_pos hMid]
      refine ⟨hLeft.trans hl, ho, hh, hScoreLo, hScoreHi, hw.trans ?_⟩
      rw [pow_succ]
      dsimp only [middle]
      ring
    · obtain ⟨hl, ho, hh, hScoreLo, hScoreHi, hw⟩ := ih hLeft hLo (lt_of_not_ge hMid)
      simp only [rationalBisect, ← show middle = (lo + hi) / 2 from rfl, if_neg hMid]
      refine ⟨hl, ho, hh.trans hRight, hScoreLo, hScoreHi, hw.trans ?_⟩
      rw [pow_succ]
      dsimp only [middle]
      ring

/-- Each midpoint doubles the common denominator at most once. -/
theorem rationalBisect_dyadic (score : ℚ → ℚ) (target : ℚ) (steps bits lo hi : ℕ) :
    ∃ a b : ℕ,
      rationalBisect score target steps ((lo : ℚ) / (2 : ℚ) ^ bits, (hi : ℚ) / (2 : ℚ) ^ bits) =
        ((a : ℚ) / (2 : ℚ) ^ (bits + steps), (b : ℚ) / (2 : ℚ) ^ (bits + steps)) := by
  induction steps generalizing bits lo hi with
  | zero => exact ⟨lo, hi, by simp [rationalBisect]⟩
  | succ steps ih =>
    let left := (lo : ℚ) / (2 : ℚ) ^ bits
    let right := (hi : ℚ) / (2 : ℚ) ^ bits
    let mid := (left + right) / 2
    have hMid : mid = ((lo + hi : ℕ) : ℚ) / (2 : ℚ) ^ (bits + 1) := by
      simp only [mid, left, right, pow_succ, Nat.cast_add]
      field_simp <;> ring
    have hLeft : left = ((2 * lo : ℕ) : ℚ) / (2 : ℚ) ^ (bits + 1) := by
      simp only [left, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    have hRight : right = ((2 * hi : ℕ) : ℚ) / (2 : ℚ) ^ (bits + 1) := by
      simp only [right, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    change ∃ a b : ℕ, rationalBisect score target (steps + 1) (left, right) = _
    rw [rationalBisect]
    change ∃ a b : ℕ, (if score mid ≤ target then rationalBisect score target steps (mid, right)
      else rationalBisect score target steps (left, mid)) = _
    by_cases hKeep : score mid ≤ target
    · rw [if_pos hKeep, hMid, hRight, show bits + (steps + 1) = bits + 1 + steps by omega]
      exact ih (bits + 1) (lo + hi) (2 * hi)
    · rw [if_neg hKeep, hLeft, hMid, show bits + (steps + 1) = bits + 1 + steps by omega]
      exact ih (bits + 1) (2 * lo) (lo + hi)

/-- The upper entropy enclosure used for exact rational comparisons. -/
def balanceDeficitUpper {R : Type*} [Field R] (t : R) : R :=
  balanceDeficitPolynomial t + t ^ 8 / 6

theorem balanceDeficitUpper_strictMonoOn :
    StrictMonoOn (balanceDeficitUpper (R := ℝ)) (Set.Ici 0) := by
  intro a ha b _hb hab
  have hab2 := pow_lt_pow_left₀ hab ha (n := 2) (by decide)
  have hab4 := pow_le_pow_left₀ ha hab.le 4
  have hab6 := pow_le_pow_left₀ ha hab.le 6
  have hab8 := pow_le_pow_left₀ ha hab.le 8
  dsimp only [balanceDeficitUpper, balanceDeficitPolynomial]
  linarith only [hab2, hab4, hab6, hab8]

/-- The actual tilt computation uses the lower rational target and an upper
entropy polynomial, so its output lies on the safe side of the true tilt. -/
def lowRateBisectedTilt (x : ℚ) (terms steps : ℕ) : ℚ × ℚ :=
  rationalBisect balanceDeficitUpper (logTwoPartial terms * (x ^ 2 + x ^ 4)) steps (0, 1 / 2)

theorem lowRateBisectedTilt_dyadic (x : ℚ) (terms steps : ℕ) :
    ∃ a b : ℕ, lowRateBisectedTilt x terms steps =
      ((a : ℚ) / (2 : ℚ) ^ (steps + 1), (b : ℚ) / (2 : ℚ) ^ (steps + 1)) := by
  simpa only [lowRateBisectedTilt, Nat.cast_zero, Nat.cast_one, zero_div, pow_one, Nat.add_comm 1 steps] using
    rationalBisect_dyadic balanceDeficitUpper (logTwoPartial terms * (x ^ 2 + x ^ 4)) steps 1 0 1

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``rationalBisect_spec, ``rationalBisect_dyadic, ``balanceDeficitUpper_strictMonoOn,
      ``lowRateBisectedTilt, ``lowRateBisectedTilt_dyadic] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
