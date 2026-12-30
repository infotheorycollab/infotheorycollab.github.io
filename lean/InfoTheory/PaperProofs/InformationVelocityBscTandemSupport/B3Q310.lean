import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Word3

/-!
# Theorem 3 at `p = 3 / 10`: exact rational violation of (dual-op) for `B = 3`

`P` is the bit-flip symmetric distribution of Table III and `g(y) = E[f(X) | Y = y]` for the
odd test function `f` of Table III (exact rationals).
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- explicit table -/
noncomputable def PQ310 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => (0 : ℝ)
  | false, false, true => ((33 : ℝ) / 100)
  | false, true, false => ((167 : ℝ) / 1000)
  | false, true, true => ((3 : ℝ) / 1000)
  | true, false, false => ((3 : ℝ) / 1000)
  | true, false, true => ((167 : ℝ) / 1000)
  | true, true, false => ((33 : ℝ) / 100)
  | true, true, true => (0 : ℝ)

/-- explicit table -/
noncomputable def gQ310 (x : Word 3) : ℝ :=
  match x 0, x 1, x 2 with
  | false, false, false => ((845683 : ℝ) / 6250000)
  | false, false, true => ((49080219 : ℝ) / 65750000)
  | false, true, false => ((-97059293 : ℝ) / 164650000)
  | false, true, true => ((6297031 : ℝ) / 43950000)
  | true, false, false => ((-6297031 : ℝ) / 43950000)
  | true, false, true => ((97059293 : ℝ) / 164650000)
  | true, true, false => ((-49080219 : ℝ) / 65750000)
  | true, true, true => ((-845683 : ℝ) / 6250000)

theorem etaRep_Q310 : betaRep3 (3 / 10) = ![((8572 : ℝ) / 23125), ((8 : ℝ) / 29), ((4 : ℝ) / 25)] := by
  funext j
  fin_cases j <;>
    simp [betaRep3, etaRep, Finset.sum_range_succ, Nat.choose] <;> norm_num

theorem isDist_PQ310 : IsDist PQ310 := by
  constructor
  · intro x; unfold PQ310; split <;> norm_num
  · rw [sum_word3]; simp [PQ310]; norm_num

/-- Theorem 3 at `p = 3 / 10`: the `B = 3` repetition weights violate (dual-op). -/
theorem not_dualOp_rep3_Q310 : ¬ DualOp (3 / 10 : ℝ) (betaRep3 (3 / 10)) := by
  intro h
  have H := h PQ310 isDist_PQ310 gQ310
  rw [etaRep_Q310] at H
  simp only [mdNormSq, condPrefix, variance, outDist, chan, expect, bscProd, Fin.sum_univ_three,
    Fin.prod_univ_three, sum_word3, PQ310, gQ310] at H
  simp (config := {decide := true}) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue] at H
  norm_num at H

end InfoTheory.PaperProofs.InformationVelocityBscTandem
