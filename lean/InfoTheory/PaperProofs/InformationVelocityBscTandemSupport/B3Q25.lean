import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Word3

/-!
# Theorem 3 at `p = 2 / 5`: exact rational violation of (dual-op) for `B = 3`

`P` is the bit-flip symmetric distribution of Table III and `g(y) = E[f(X) | Y = y]` for the
odd test function `f` of Table III (exact rationals).
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- explicit table -/
noncomputable def PQ25 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => (0 : ℝ)
  | false, false, true => ((7 : ℝ) / 20)
  | false, true, false => ((1499 : ℝ) / 10000)
  | false, true, true => ((1 : ℝ) / 10000)
  | true, false, false => ((1 : ℝ) / 10000)
  | true, false, true => ((1499 : ℝ) / 10000)
  | true, true, false => ((7 : ℝ) / 20)
  | true, true, true => (0 : ℝ)

/-- explicit table -/
noncomputable def gQ25 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => ((20411463 : ℝ) / 250000000)
  | false, false, true => ((376265611 : ℝ) / 837500000)
  | false, true, false => ((-121737657 : ℝ) / 393737500)
  | false, true, true => ((122700353 : ℝ) / 1500050000)
  | true, false, false => ((-122700353 : ℝ) / 1500050000)
  | true, false, true => ((121737657 : ℝ) / 393737500)
  | true, true, false => ((-376265611 : ℝ) / 837500000)
  | true, true, true => ((-20411463 : ℝ) / 250000000)

theorem etaRep_Q25 : betaRep3 (2 / 5) = ![((487 : ℝ) / 4375), ((1 : ℝ) / 13), ((1 : ℝ) / 25)] := by
  funext j
  fin_cases j <;>
    simp [betaRep3, etaRep, Finset.sum_range_succ, Nat.choose] <;> norm_num

theorem isDist_PQ25 : IsDist PQ25 := by
  constructor
  · intro x; unfold PQ25; split <;> norm_num
  · rw [sum_word3]; simp [PQ25]; norm_num

/-- Theorem 3 at `p = 2 / 5`: the `B = 3` repetition weights violate (dual-op). -/
theorem not_dualOp_rep3_Q25 : ¬ DualOp (2 / 5 : ℝ) (betaRep3 (2 / 5)) := by
  intro h
  have H := h PQ25 isDist_PQ25 gQ25
  rw [etaRep_Q25] at H
  simp only [mdNormSq, condPrefix, variance, outDist, chan, expect, bscProd, Fin.sum_univ_three,
    Fin.prod_univ_three, sum_word3, PQ25, gQ25] at H
  simp (config := {decide := true}) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue] at H
  norm_num at H

end InfoTheory.PaperProofs.InformationVelocityBscTandem
