import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Word3

/-!
# Theorem 3 at `p = 1 / 4`: exact rational violation of (dual-op) for `B = 3`

`P` is the bit-flip symmetric distribution of Table III and `g(y) = E[f(X) | Y = y]` for the
odd test function `f` of Table III (exact rationals).
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- explicit table -/
noncomputable def PQ14 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => (0 : ℝ)
  | false, false, true => ((17 : ℝ) / 50)
  | false, true, false => ((31 : ℝ) / 200)
  | false, true, true => ((1 : ℝ) / 200)
  | true, false, false => ((1 : ℝ) / 200)
  | true, false, true => ((31 : ℝ) / 200)
  | true, true, false => ((17 : ℝ) / 50)
  | true, true, true => (0 : ℝ)

/-- explicit table -/
noncomputable def gQ14 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => ((383597 : ℝ) / 2000000)
  | false, false, true => ((9729209 : ℝ) / 11440000)
  | false, true, false => ((-5785911 : ℝ) / 8480000)
  | false, true, true => ((1258119 : ℝ) / 6080000)
  | true, false, false => ((-1258119 : ℝ) / 6080000)
  | true, false, true => ((5785911 : ℝ) / 8480000)
  | true, true, false => ((-9729209 : ℝ) / 11440000)
  | true, true, true => ((-383597 : ℝ) / 2000000)

theorem etaRep_Q14 : betaRep3 (1 / 4) = ![((29 : ℝ) / 56), ((2 : ℝ) / 5), ((1 : ℝ) / 4)] := by
  funext j
  fin_cases j <;>
    simp [betaRep3, etaRep, Finset.sum_range_succ, Nat.choose] <;> norm_num

theorem isDist_PQ14 : IsDist PQ14 := by
  constructor
  · intro x; unfold PQ14; split <;> norm_num
  · rw [sum_word3]; simp [PQ14]; norm_num

/-- Theorem 3 at `p = 1 / 4`: the `B = 3` repetition weights violate (dual-op). -/
theorem not_dualOp_rep3_Q14 : ¬ DualOp (1 / 4 : ℝ) (betaRep3 (1 / 4)) := by
  intro h
  have H := h PQ14 isDist_PQ14 gQ14
  rw [etaRep_Q14] at H
  simp only [mdNormSq, condPrefix, variance, outDist, chan, expect, bscProd, Fin.sum_univ_three,
    Fin.prod_univ_three, sum_word3, PQ14, gQ14] at H
  simp (config := {decide := true}) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue] at H
  norm_num at H

end InfoTheory.PaperProofs.InformationVelocityBscTandem
