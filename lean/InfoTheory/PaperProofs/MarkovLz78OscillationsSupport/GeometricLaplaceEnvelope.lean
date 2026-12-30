import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summable geometric-rate majorants for the differentiated half-plane
series and for extraction at positive inward displacements. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem pow_mul_exp_neg_le_inv {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (m : ℕ) :
    x ^ m * Real.exp (-(a * x)) ≤ ((m + 1).factorial : ℝ) / a ^ (m + 1) * x⁻¹ := by
  have hfact : 0 < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
  have hPow := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx.le) (m + 1))
  rw [mul_pow, pow_succ x] at hPow
  have hPos : 0 < a ^ (m + 1) * x := mul_pos (pow_pos ha _) hx
  have hSplit : x ^ m ≤ Real.exp (a * x) * ((m + 1).factorial : ℝ) / (a ^ (m + 1) * x) :=
    (le_div_iff₀ hPos).mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hPow)
  calc
    _ ≤ (Real.exp (a * x) * ((m + 1).factorial : ℝ) / (a ^ (m + 1) * x)) *
        Real.exp (-(a * x)) := mul_le_mul_of_nonneg_right hSplit (Real.exp_nonneg _)
    _ = _ := by
      simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev]
      calc
        _ = (Real.exp (a * x) * (Real.exp (a * x))⁻¹) *
            (((m + 1).factorial : ℝ) * (a ^ (m + 1))⁻¹ * x⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- The two tails of a geometric family of positive rates are summable
after a positive Laplace tilt, including any positive integral moment. -/
theorem summable_geometricRate_pow_mul_exp {Q a b : ℝ} (hQ : 1 < Q) (ha : 0 < a)
    (hb : 0 < b) {m : ℕ} (hm : 0 < m) :
    Summable (fun n : ℤ => (b * Q ^ n) ^ m * Real.exp (-(a * (b * Q ^ n)))) := by
  have hQPos : 0 < Q := zero_lt_one.trans hQ
  have hQInv : 0 < Q⁻¹ := inv_pos.mpr hQPos
  have hQInvOne : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ
  have hGeom : Summable (fun n : ℕ => (Q⁻¹) ^ n) :=
    summable_geometric_of_lt_one hQInv.le hQInvOne
  have hGeomPow : Summable (fun n : ℕ => ((Q⁻¹) ^ m) ^ n) :=
    summable_geometric_of_lt_one (pow_nonneg hQInv.le _) (pow_lt_one₀ hQInv.le hQInvOne hm.ne')
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (mul_nonneg hb.le (zpow_nonneg hQPos.le _)) _) (Real.exp_nonneg _))
      (fun n => ?_) (hGeom.mul_left (((m + 1).factorial : ℝ) / a ^ (m + 1) * b⁻¹))
    calc
      _ ≤ ((m + 1).factorial : ℝ) / a ^ (m + 1) * (b * Q ^ (n : ℤ))⁻¹ :=
        pow_mul_exp_neg_le_inv ha (mul_pos hb (zpow_pos hQPos _)) m
      _ = _ := by rw [zpow_natCast, mul_inv_rev, inv_pow]; ring
  · refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (mul_nonneg hb.le (zpow_nonneg hQPos.le _)) _) (Real.exp_nonneg _))
      (fun n => ?_) (hGeomPow.mul_left (b ^ m))
    have hx : 0 ≤ b * Q ^ (-(n : ℤ)) := mul_nonneg hb.le (zpow_nonneg hQPos.le _)
    calc
      _ ≤ (b * Q ^ (-(n : ℤ))) ^ m * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hx))) (pow_nonneg hx _)
      _ = _ := by
        simp only [mul_one, zpow_neg, zpow_natCast, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm]

/-- A geometric Laplace term stays below its bound at the smallest
allowed real argument. This also applies to a unit-modulus phase factor. -/
theorem norm_geometricLaplace_term_le {a μ : ℝ} (ha : a ≤ μ) {z θ : ℂ} (hμ : μ ≤ z.re)
    {rate : ℝ} (hRate : 0 ≤ rate) (hPhase : ‖θ‖ ≤ 1) (m : ℕ) :
    ‖θ * (rate : ℂ) ^ m * Complex.exp (-(rate : ℂ) * z)‖ ≤ rate ^ m * Real.exp (-(a * rate)) := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRate, Complex.norm_exp]
  have hExp : Real.exp ((-(rate : ℂ) * z).re) ≤ Real.exp (-(a * rate)) := by
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, neg_mul]
    rw [mul_comm a rate]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (ha.trans hμ) hRate)
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hPhase (pow_nonneg hRate _)).trans_eq (one_mul _))
    hExp (Real.exp_nonneg _) (pow_nonneg hRate _)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
