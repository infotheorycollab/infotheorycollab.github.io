import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights

/-! A geometric DST matrix factor is the sum over paths of every length.
A common real exponent on the edges is a power of the whole path weight. -/

noncomputable section

open Finset Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A uniform real tilt of the edge probabilities. -/
def tiltedEdgeMat {s : ℕ} (M : PosMarkov s) (a : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => M.P i j ^ a

private theorem transitionPathProduct_nonneg {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : List (Fin s)) : 0 ≤ transitionPathProduct M i w := by
  induction w generalizing i with
  | nil => exact zero_le_one
  | cons j w ih => exact mul_nonneg (M.pos i j).le (ih j)

/-- Exact path expansion of a power of the tilted transition matrix. -/
theorem tiltedEdgeMat_pow_paths {s : ℕ} (M : PosMarkov s) (a : ℝ) (i j : Fin s) (n : ℕ) :
    (tiltedEdgeMat M a ^ n) i j = ∑ w : Fin n → Fin s,
      if (List.ofFn w).getLastD i = j then transitionPathProduct M i (List.ofFn w) ^ a else 0 := by
  induction n generalizing i with
  | zero =>
    have hZero : ∀ w : Fin 0 → Fin s, w = Fin.elim0 := fun w => funext fun k => k.elim0
    simp [Matrix.one_apply, hZero, transitionPathProduct]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.getLastD_cons, transitionPathProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    let R := transitionPathProduct M k (List.ofFn w)
    let hEnd := (List.ofFn w).getLastD k = j
    change M.P i k ^ a * (if hEnd then R ^ a else 0) =
      if hEnd then (M.P i k * R) ^ a else 0
    by_cases h : hEnd
    · simp only [h, ite_true]
      exact (Real.mul_rpow (M.pos i k).le (show 0 ≤ R from transitionPathProduct_nonneg M k _)).symm
    · simp only [h, ite_false, mul_zero]

/-- The fractional shift used to bound the weighted Laplace expansion
remains a strict geometric contraction for any exponent above one. -/
theorem tiltedEdgeMat_norm_le {s : ℕ} (M : PosMarkov s) {a : ℝ} (ha : 1 ≤ a) :
    M.matInfNorm (tiltedEdgeMat M a) ≤ M.pMax ^ (a - 1) := by
  rw [M.matInfNorm_le_iff]
  intro i
  calc
    _ = ∑ j, M.P i j * M.P i j ^ (a - 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [tiltedEdgeMat, Matrix.of_apply, abs_of_nonneg (Real.rpow_nonneg (M.pos i j).le _)]
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add (M.pos i j), Real.rpow_one]
    _ ≤ ∑ j, M.P i j * M.pMax ^ (a - 1) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (M.pos i j).le (M.le_pMax i j) (sub_nonneg.mpr ha)) (M.pos i j).le
    _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]

/-- Each tilted Neumann inverse is an absolutely convergent sum of
all actual paths with the specified endpoint. -/
theorem tiltedNeumannInv_paths {s : ℕ} (M : PosMarkov s) {a : ℝ} (ha : 1 < a) (i j : Fin s) :
    let pathSum : ℕ → ℝ := fun n => ∑ w : Fin n → Fin s,
      if (List.ofFn w).getLastD i = j then transitionPathProduct M i (List.ofFn w) ^ a else 0
    HasSum pathSum (PosMarkov.neumannInv (tiltedEdgeMat M a) i j) := by
  intro pathSum
  have hNorm : M.matInfNorm (tiltedEdgeMat M a) < 1 :=
    (tiltedEdgeMat_norm_le M ha.le).trans_lt
      (Real.rpow_lt_one M.pMax_pos.le M.pMax_lt_one (sub_pos.mpr ha))
  have hPath : pathSum = fun n => (tiltedEdgeMat M a ^ n) i j := by
    funext n
    exact (tiltedEdgeMat_pow_paths M a i j n).symm
  rw [hPath]
  exact (M.summable_pow_entry hNorm i j).hasSum

/-- The contribution of a path with an exponent assigned to each edge. -/
def gradedPathWeight {s : ℕ} (M : PosMarkov s) : Fin s → List (ℝ × Fin s) → ℝ
  | _, [] => 1
  | i, (a, j) :: w => M.P i j ^ a * gradedPathWeight M j w

/-- All level shifts factor into one power of the ordinary path weight.
The same identity gives the weighted summability estimate at shift `-1/2`. -/
theorem gradedPathWeight_shift {s : ℕ} (M : PosMarkov s) (a : ℝ) (i : Fin s)
    (w : List (ℝ × Fin s)) :
    gradedPathWeight M i (w.map (fun p => (p.1 + a, p.2))) =
      gradedPathWeight M i w * transitionPathProduct M i (w.map Prod.snd) ^ a := by
  induction w generalizing i with
  | nil => simp [gradedPathWeight, transitionPathProduct]
  | cons t w ih =>
    obtain ⟨b, j⟩ := t
    simp only [List.map_cons, gradedPathWeight, transitionPathProduct, ih,
      Real.rpow_add (M.pos i j),
      Real.mul_rpow (M.pos i j).le (transitionPathProduct_nonneg M j _)]
    ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
