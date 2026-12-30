import Mathlib
import Lean.Util.CollectAxioms

/-! Exact last-slot covariance for two binary potential service marks. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Covariance of coordinate tests under a normalized binary joint law. -/
def mprBinaryCovariance (w : Bool × Bool → ℝ) (f g : Bool → ℝ) : ℝ :=
  (∑ z, w z * f z.1 * g z.2) -
    (∑ z, w z * f z.1) * (∑ z, w z * g z.2)

/-- The interaction determinant controls the covariance of two tests. -/
theorem mpr_binary_covariance_det (w : Bool × Bool → ℝ) (hw : ∑ z, w z = 1)
    (f g : Bool → ℝ) :
    mprBinaryCovariance w f g =
      (w (false, false) * w (true, true) - w (true, false) * w (false, true)) *
        (f true - f false) * (g true - g false) := by
  have hEq : mprBinaryCovariance w f g =
      (w (false, false) * w (true, true) - w (true, false) * w (false, true)) *
        (f true - f false) * (g true - g false) +
      (1 - ∑ z, w z) * (∑ z, w z * f z.1 * g z.2) := by
    simp only [mprBinaryCovariance, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  rw [hEq, hw, sub_self, zero_mul, add_zero]

/-- Equal marginal means make covariance affine under mixing. -/
theorem mpr_binary_covariance_mix (w v : Bool × Bool → ℝ) (α : ℝ) (f g : Bool → ℝ)
    (hf : (∑ z, w z * f z.1) = ∑ z, v z * f z.1)
    (hg : (∑ z, w z * g z.2) = ∑ z, v z * g z.2) :
    mprBinaryCovariance (fun z => α * w z + (1 - α) * v z) f g =
      α * mprBinaryCovariance w f g + (1 - α) * mprBinaryCovariance v f g := by
  have hsum (k : Bool × Bool → ℝ) :
      (∑ z, (α * w z + (1 - α) * v z) * k z) =
        α * (∑ z, w z * k z) + (1 - α) * (∑ z, v z * k z) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  unfold mprBinaryCovariance
  simp only [mul_assoc]
  rw [hsum (fun z => f z.1 * g z.2), hsum (fun z => f z.1), hsum (fun z => g z.2), hf, hg]
  ring

open Lean Elab Command in
run_cmd do
  for n in [``mpr_binary_covariance_det, ``mpr_binary_covariance_mix] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
