import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.MarginBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Filter Finset Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The first-match geometric correction in two copies of a nonzero tier. -/
theorem geometricTierCorrection (j : ℕ) :
    (∑ i ∈ range j, ((1 / 49 : ℝ) ^ (i + 1))) + (1 / 48 : ℝ) * (1 / 49) ^ j = 1 / 48 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ]
    have hp : ((1 / 49 : ℝ) ^ (j + 1)) + (1 / 48 : ℝ) * (1 / 49) ^ (j + 1) =
        (1 / 48 : ℝ) * (1 / 49) ^ j := by
      rw [pow_succ]
      ring
    rw [add_assoc, hp]
    exact ih

/-- The two independent draws in the large bucket, conditional on their
tier indices, have the stated conditional prefix contribution. -/
noncomputable def tierPairContribution (r : ℕ) (k : ℝ) (i j : Fin r) : ℝ :=
  if i ≠ j then (r - 1 - max i.val j.val : ℕ)
  else if i.val = 0 then ((r - 1 : ℕ) : ℝ) + 49 / (48 * k)
  else ((r - 1 - i.val : ℕ) : ℝ) + 49 / (48 ^ 2)

noncomputable def tierConditionalEntropy {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ) : ℝ :=
  (∑ j, p j * Real.log ((if j.val = 0 then k else (48 : ℝ) * 49 ^ j.val) / p j)) / q

/-- The constant and the coefficient of `1-δ` in the expected prefix
contribution for the specified one-bucket tier model. -/
noncomputable def tierDriftCoefficients {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ) : ℝ × ℝ :=
  let singletonSame := (r : ℝ) + 1 / 48
  let singletonDifferent : ℝ := (r - 1 : ℕ)
  let mixed := ∑ j, p j * (r - 1 - j.val : ℕ)
  let bothLarge := ∑ i, ∑ j, p i * p j * tierPairContribution r k i j
  let cd := ((q : ℝ) - 2) / q * singletonDifferent + 2 / (q : ℝ) * mixed
  (cd, ((q : ℝ) - 1) / q * singletonSame + (1 / (q : ℝ)) * bothLarge - cd)

/-- The margin used in the exact rational certificate. Its distributional
parameters are the tier probabilities printed for the corresponding order. -/
noncomputable def tierThresholdMargin {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ) (δ : ℝ) : ℝ :=
  let L := Real.log 49
  let h := tierConditionalEntropy q k p
  let D := tierDriftCoefficients q k p
  let E := D.1 + D.2 * (1 - δ)
  let a₀ := (r : ℝ) + 1 / 6 - (Real.qaryEntropy q δ + h) / L
  L * (E - a₀)

theorem tierThresholdMargin_eq {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ) (δ : ℝ) :
    let L := Real.log 49
    let h := tierConditionalEntropy q k p
    let D := tierDriftCoefficients q k p
    tierThresholdMargin q k p δ =
      affineMargin q (h + (D.1 + D.2 - (r : ℝ) - 1 / 6) * L) (-D.2 * L) δ := by
  dsimp only [tierThresholdMargin, affineMargin]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 49)).ne']
  <;> ring

/-- The global implication of a certified tangent value from the exact
arithmetic in Theorem 2. -/
theorem tierThresholdMargin_certified {r : ℕ} (q : ℕ) (k : ℝ) (p : Fin r → ℝ)
    {d δ U : ℝ} (hd : d ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hcert : tierThresholdMargin q k p d +
      (deriv (Real.qaryEntropy q) d - (tierDriftCoefficients q k p).2 * Real.log 49)^2 / 8 ≤ U) :
    tierThresholdMargin q k p δ ≤ U := by
  rw [tierThresholdMargin_eq] at hcert ⊢
  exact (affineMargin_global_upper (q := q) _ _ hδ hd).trans
    (by simpa only [neg_mul, sub_eq_add_neg] using hcert)

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
