import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarMoment
import Mathlib.Basic.Real.Basic

/-! Converting the finite star moment into its normalized tail estimate. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Bound the ratio of binomial coefficients by bounding each falling factorial. -/
theorem choose_ratio_le_pow {d t j : ℕ} (hjt : j ≤ t) :
    (d.choose j : ℝ) / (t.choose j : ℝ) ≤
      ((d : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j := by
  have hLo : ((t + 1 - j : ℕ) : ℝ) ^ j ≤ (t.descFactorial j : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial t j
  have hHi : (d.descFactorial j : ℝ) ≤ (d : ℝ) ^ j := by
    exact_mod_cast Nat.descFactorial_le_pow d j
  have hBase : 0 < ((t + 1 - j : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < t + 1 - j by omega)
  have hFactorial : 0 < (j.factorial : ℝ) := by positivity
  calc
    _ = (d.descFactorial j : ℝ) / (t.descFactorial j : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hFactorial.ne']
    _ ≤ (d : ℝ) ^ j / ((t + 1 - j : ℕ) : ℝ) ^ j :=
      div_le_div₀ (by positivity) hHi (pow_pos hBase j) hLo
    _ = _ := (div_pow _ _ _).symm

/-- A uniform upper bound on the probability of missing any `j` specified
arcs yields the star tail in the same finite sampling law. -/
theorem prob_missed_threshold_le {Ω I : Type*} (samples : Finset Ω) (demands : Finset I)
    (miss : Ω → I → Prop) (hSamples : samples.Nonempty) {t j : ℕ} (hjt : j ≤ t)
    {p : ℝ} (hp : 0 ≤ p)
    (hSubsets : ∀ S ∈ demands.powersetCard j,
      ((samples.filter fun ω => ∀ i ∈ S, miss ω i).card : ℝ) ≤ p * (samples.card : ℝ)) :
    ((samples.filter (fun ω => t ≤ (demands.filter (miss ω)).card)).card : ℝ) /
        (samples.card : ℝ) ≤
      ((demands.card : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * p := by
  let bad := (samples.filter (fun ω => t ≤ (demands.filter (miss ω)).card)).card
  have hChoose : 0 < (t.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjt
  have hSize : 0 < (samples.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSamples
  have hSum : (bad : ℝ) * (t.choose j : ℝ) ≤
      ∑ S ∈ demands.powersetCard j, ((samples.filter fun ω => ∀ i ∈ S, miss ω i).card : ℝ) := by
    exact_mod_cast card_missed_threshold_mul_choose_le samples demands miss t j
  have hUpper : (bad : ℝ) * (t.choose j : ℝ) ≤
      (demands.card.choose j : ℝ) * (p * (samples.card : ℝ)) := by
    refine hSum.trans ?_
    calc
      _ ≤ ∑ _S ∈ demands.powersetCard j, p * (samples.card : ℝ) := Finset.sum_le_sum hSubsets
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hDiv : (bad : ℝ) / (samples.card : ℝ) ≤
      ((demands.card.choose j : ℝ) / (t.choose j : ℝ)) * p := by
    apply (div_le_iff₀ hSize).mpr
    calc
      _ ≤ ((demands.card.choose j : ℝ) * (p * (samples.card : ℝ))) / (t.choose j : ℝ) :=
        (le_div_iff₀ hChoose).mpr hUpper
      _ = _ := by ring
  exact hDiv.trans (mul_le_mul_of_nonneg_right (choose_ratio_le_pow hjt) hp)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
