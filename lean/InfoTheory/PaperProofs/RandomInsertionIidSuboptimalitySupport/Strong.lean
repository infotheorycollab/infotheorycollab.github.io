import Mathlib

/-! # Appendix: strong concavity of the binary entropy (nats). -/

noncomputable section
open Real Set

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- `k(u) = h(u) - 2u(1-u)`. -/
def kq (u : ℝ) : ℝ := Real.binEntropy u - 2 * u + 2 * u ^ 2

theorem kq_concave : ConcaveOn ℝ (Icc 0 1) kq := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun u => Real.log (1 - u) - Real.log u - 2 + 4 * u)
    (f'' := fun u => -1 / (1 - u) - 1 / u + 4) ?_ ?_ ?_ ?_
  · exact ((Real.binEntropy_continuous.sub (by fun_prop)).add (by fun_prop)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : x ≠ 0 := hx.1.ne'
    have h1 : x ≠ 1 := hx.2.ne
    have hd := ((Real.hasDerivAt_binEntropy h0 h1).sub ((hasDerivAt_id x).const_mul 2)).add
      ((hasDerivAt_pow 2 x).const_mul 2)
    refine (hd.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun y _ => ?_) ?_
    · simp; ring
    · simp [kq]
    · rw [interior_Icc]; exact hx
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : x ≠ 0 := hx.1.ne'
    have h1 : (1 - x) ≠ 0 := by have := hx.2; intro h; linarith
    have hd := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1).sub
      (Real.hasDerivAt_log h0)).sub (hasDerivAt_const x (2 : ℝ)) |>.add
      ((hasDerivAt_id x).const_mul 4)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp
  · intro x hx
    rw [interior_Icc] at hx
    have h0 := hx.1
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have e : -1 / (1 - x) - 1 / x + 4 = (4 * x * (1 - x) - 1) / (x * (1 - x)) := by
      field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 1 / 2)])
      (mul_pos h0 h1).le

theorem kq_symm (v : ℝ) : kq (1 - v) = kq v := by
  simp only [kq, Real.binEntropy_one_sub]; ring

/-- Appendix item: `h(u) - h(v) ≥ 2 (1 - u - v)(u - v)` (nats) for `0 ≤ v ≤ u ≤ 1 - v`. -/
theorem strong_gap {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - v) :
    2 * (1 - u - v) * (u - v) ≤ Real.binEntropy u - Real.binEntropy v := by
  have hk := kq_concave.min_le_of_mem_Icc (x := v) (y := 1 - v) (z := u)
    ⟨hv, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨hvu, hu⟩
  rw [kq_symm, min_self] at hk
  simp only [kq] at hk
  nlinarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
