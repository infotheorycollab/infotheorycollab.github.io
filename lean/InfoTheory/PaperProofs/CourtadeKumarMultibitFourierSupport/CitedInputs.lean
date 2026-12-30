import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Fang–Huang majorant (statement)

The two-cosine majorant of Fang and Huang (arXiv preprint) is stated here as a named `Prop`;
the support lemmas take it as an explicit hypothesis.  It is proved in `FangHuang.lean`
(`fangHuangMajorant_holds`), and the paper-level theorems in the entry module are stated
without it.  Nothing here is an axiom.
-/

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

open Real

/-- **Fang–Huang two-cosine majorant.**  Y. Fang and H. Huang, "Average pairwise Hamming
distance of a subset in a hypercube", arXiv:2610.40486v1 (Oct. 2026), Lemma 2.3:
with `Φ(u) = u² - 1 + (4/π) cos(πu/2) - (2/(3π)) cos²(πu/2)`, for every real `u`,
`Φ(u) ≥ 8 (|u| - 2)₊`.  (The equality statement of the source is not used.) -/
def FangHuangMajorant : Prop :=
  ∀ u : ℝ, 8 * max (|u| - 2) 0 ≤
    u ^ 2 - 1 + 4 / π * Real.cos (π * u / 2) - 2 / (3 * π) * Real.cos (π * u / 2) ^ 2

/-- Non-vacuity check of the cited inequality at `u = 0`, where it reads
`0 ≤ -1 + 10/(3π)`. -/
theorem fangHuangMajorant_at_zero :
    8 * max (|(0:ℝ)| - 2) 0 ≤
      (0:ℝ) ^ 2 - 1 + 4 / π * Real.cos (π * 0 / 2) - 2 / (3 * π) * Real.cos (π * 0 / 2) ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  simp only [abs_zero, zero_sub, mul_zero, zero_div, Real.cos_zero, one_pow, mul_one]
  rw [max_eq_right (by norm_num)]
  have : 4 / π - 2 / (3 * π) = (10/3) / π := by field_simp; ring
  rw [show (0:ℝ) ^ 2 - 1 + 4 / π - 2 / (3 * π) = (10/3) / π - 1 by rw [← this]; ring]
  rw [mul_zero, sub_nonneg, le_div_iff₀ hpi0]
  linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
