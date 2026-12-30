import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform finite-word second moments for binary and larger polar kernels. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Centered sums on independent uniform letters have additive second moment. -/
theorem uniformWord_sum_squares {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (hmean : ∑ a, f a = 0) (m : ℕ) :
    (∑ w : Fin m → A, (∑ j, f (w j)) ^ 2) =
      (Fintype.card A : ℝ) ^ m * ((m : ℝ) * ((∑ a, f a ^ 2) / (Fintype.card A : ℝ))) := by
  classical
  let n : ℝ := Fintype.card A
  let Q : ℝ := ∑ a, f a ^ 2
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  change _ = n ^ m * ((m : ℝ) * (Q / n))
  induction m with
  | zero => simp
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => A)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hPoint (v : Fin m → A) :
        (∑ a : A, (f a + ∑ j, f (v j)) ^ 2) = Q + n * (∑ j, f (v j)) ^ 2 := by
      let x := ∑ j, f (v j)
      change (∑ a : A, (f a + x) ^ 2) = Q + n * x ^ 2
      have he (a : A) : (f a + x) ^ 2 = f a ^ 2 + (2 * x) * f a + x ^ 2 := by ring
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Q, n]
    change (∑ v : Fin m → A, ∑ a : A, (f a + ∑ j, f (v j)) ^ 2) = _
    simp only [hPoint]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_succ, pow_succ n m]
    change n ^ m * Q + n * (n ^ m * ((m : ℝ) * (Q / n))) =
      n ^ m * n * (((m : ℝ) + 1) * (Q / n))
    field_simp [hn]
    ring

/-- Centered fluctuations exceeding a positive tolerance cost at least its
    square per word, giving a finite Chebyshev proportion. -/
theorem uniformWord_deviation_bound {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (hmean : ∑ a, f a = 0) (m : ℕ) (d : ℝ) (hd : 0 < d) :
    (by
      classical
      exact ((Finset.univ.filter fun w : Fin m → A => d ≤ |∑ j, f (w j)|).card : ℝ) /
        (Fintype.card A : ℝ) ^ m ≤
          ((m : ℝ) * ((∑ a, f a ^ 2) / (Fintype.card A : ℝ))) / d ^ 2) := by
  classical
  let n : ℝ := Fintype.card A
  let Q : ℝ := ∑ a, f a ^ 2
  let fsum (w : Fin m → A) := ∑ j, f (w j)
  let S := Finset.univ.filter fun w => d ≤ |fsum w|
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hCount : (S.card : ℝ) * d ^ 2 ≤ n ^ m * ((m : ℝ) * (Q / n)) := by
    calc
      _ = ∑ _w ∈ S, d ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, fsum w ^ 2 := by
        apply Finset.sum_le_sum
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        rw [← sq_abs (fsum w)]
        exact pow_le_pow_left₀ hd.le hw' 2
      _ ≤ ∑ w : Fin m → A, fsum w ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => sq_nonneg _
      _ = _ := uniformWord_sum_squares f hmean m
  change (S.card : ℝ) / n ^ m ≤ ((m : ℝ) * (Q / n)) / d ^ 2
  apply (div_le_iff₀ (pow_pos hn m)).mpr
  rw [mul_comm (((m : ℝ) * (Q / n)) / d ^ 2), ← mul_div_assoc]
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mpr hCount

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
