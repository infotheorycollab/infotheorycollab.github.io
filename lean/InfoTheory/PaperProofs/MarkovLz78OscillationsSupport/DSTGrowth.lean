import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTTaylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sublinear growth of the Poissonized depth derivative

A square-root supersolution of the differentiated depth equation suffices
for decay of the renewal reward at positive infinity.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem sqrt_rescaling_gap {p q x : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < 1) (hx : 1 ≤ x) :
    (1 - q) / 4 ≤ Real.sqrt (x + 1) - Real.sqrt (p * x + 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpx : 0 ≤ p * x + 1 := by positivity
  have hxx : 0 ≤ x + 1 := by positivity
  let s := Real.sqrt (x + 1)
  let t := Real.sqrt (p * x + 1)
  have hss : s ^ 2 = x + 1 := Real.sq_sqrt hxx
  have htt : t ^ 2 = p * x + 1 := Real.sq_sqrt hpx
  have hst : t ≤ s :=
    Real.sqrt_le_sqrt (by linarith [mul_le_of_le_one_left hx0 (hpq.trans hq.le)])
  have hs : s ≤ 2 * x := (Real.sqrt_le_left (by positivity)).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0])
  have hst_pos : 0 < s + t :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
  have hst_le : s + t ≤ 4 * x := by linarith
  have hprod : (s - t) * (s + t) = (1 - p) * x := by
    nlinarith only [hss, htt]
  apply le_of_mul_le_mul_right _ hst_pos
  calc
    ((1 - q) / 4) * (s + t) ≤ ((1 - q) / 4) * (4 * x) :=
      mul_le_mul_of_nonneg_left hst_le (by linarith)
    _ = (1 - q) * x := by ring
    _ ≤ (1 - p) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    _ = (s - t) * (s + t) := hprod.symm

/-- For the exact depth equation, the derivative is at least one and at
most a square-root envelope. The coefficient depends only on the largest
transition probability. -/
theorem dstDepth_deriv_bounds {s : ℕ} (M : PosMarkov s) (F : Fin s → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hrec : ∀ i x, deriv (F i) x + F i x = 1 + x + ∑ j, F j (M.P i j * x))
    (i : Fin s) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ deriv (F i) x ∧
      deriv (F i) x ≤ (4 / (1 - M.pMax)) * Real.sqrt (x + 1) := by
  let q := fun j => deriv (F j)
  let q' := fun j => iteratedDeriv 2 (F j)
  have hrec' (j : Fin s) (z : ℝ) :
      q' j z + q j z = 1 + ∑ k, M.P j k * q k (M.P j k * z) := by
    apply dstAffine_derivative_ode M F (fun _ => 1) (fun _ => 1) hF
    simpa only [one_mul] using hrec
  have hq0 (j : Fin s) : q j 0 = 1 := by
    simpa only [q, mul_zero, hzero, add_zero, Finset.sum_const_zero] using hrec j 0
  have hq (j : Fin s) (z : ℝ) : HasDerivAt (q j) (q' j z) z := by
    have h2 : ContDiff ℝ (1 + 1) (F j) := (hF j).of_le le_top
    have h := (h2.differentiable_iteratedDeriv' 1 z).hasDerivAt
    simpa only [q, q', iteratedDeriv_succ (n := 1), iteratedDeriv_one] using h
  have hlow : 1 ≤ q i x :=
    stochastic_rescaling_preserves_lower_bound_of_le M q q' 1
      (fun j => (hq0 j).ge) (fun j z _ => hq j z)
      (fun j z _ => by rw [hrec']; exact le_add_of_nonneg_left zero_le_one) i hx
  let C := 4 / (1 - M.pMax)
  let w := fun z => C * Real.sqrt (z + 1)
  let w' := fun z => C / (2 * Real.sqrt (z + 1))
  have hgap : 0 < 1 - M.pMax := sub_pos.mpr M.pMax_lt_one
  have hC : 0 < C := div_pos (by norm_num) hgap
  have hC4 : 4 ≤ C := (le_div_iff₀ hgap).mpr (by linarith [M.pMax_pos])
  have hw (z : ℝ) (hz : 0 ≤ z) : HasDerivAt w (w' z) z := by
    have hp : 0 < z + 1 := by linarith
    simpa only [w, w', id_eq, Function.comp_apply, mul_one, div_eq_mul_inv, one_mul] using
      (((Real.hasDerivAt_sqrt hp.ne').comp z ((hasDerivAt_id z).add_const 1)).const_mul C)
  have hW (j : Fin s) (z : ℝ) (hz : 0 ≤ z) :
      1 + ∑ k, M.P j k * w (M.P j k * z) ≤ w' z + w z := by
    have hs : 0 < Real.sqrt (z + 1) := Real.sqrt_pos.mpr (by linarith)
    by_cases hsmall : z ≤ 1
    · have hw' : 1 ≤ w' z := by
        have hs2 : Real.sqrt (z + 1) ≤ 2 :=
          (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hrow : ∑ k, M.P j k * w (M.P j k * z) ≤ w z := by
        calc
          _ ≤ ∑ k, M.P j k * w z := by
            refine Finset.sum_le_sum fun k _ => ?_
            apply mul_le_mul_of_nonneg_left _ (M.pos j k).le
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
              linarith [mul_le_of_le_one_left hz (M.P_lt_one j k).le])) hC.le
          _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]
      exact add_le_add hw' hrow
    · have hz1 : 1 ≤ z := (lt_of_not_ge hsmall).le
      have hwgap (k : Fin s) : 1 + w (M.P j k * z) ≤ w z := by
        have hh := sqrt_rescaling_gap (M.pos j k).le (M.le_pMax j k) M.pMax_lt_one hz1
        have hdiff := mul_le_mul_of_nonneg_left hh hC.le
        have hunit : C * ((1 - M.pMax) / 4) = 1 := by
          unfold C
          field_simp [hgap.ne']
        rw [hunit, mul_sub] at hdiff
        exact le_sub_iff_add_le.mp hdiff
      have hrow : ∑ k, M.P j k * (1 + w (M.P j k * z)) ≤ w z := by
        calc
          _ ≤ ∑ k, M.P j k * w z :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwgap k) (M.pos j k).le
          _ = _ := by rw [← Finset.sum_mul, M.row_sum, one_mul]
      simp only [mul_add, mul_one, Finset.sum_add_distrib, M.row_sum] at hrow
      exact hrow.trans (le_add_of_nonneg_left (by dsimp [w']; positivity))
  have hupper := stochastic_rescaling_preserves_lower_bound_of_le M
    (fun j z => w z - q j z) (fun j z => w' z - q' j z) 0
    (fun j => by rw [hq0]; dsimp [w]; simp; linarith)
    (fun j z hz => (hw z hz).sub (hq j z))
    (fun j z hz => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith only [hW j z hz, hrec' j z]) i hx
  exact ⟨hlow, sub_nonneg.mp hupper⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
