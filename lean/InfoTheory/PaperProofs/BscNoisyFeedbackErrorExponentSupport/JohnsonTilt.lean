import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Replacing a geometric kernel by an even power of a linear kernel
with bounded loss, uniformly over all distances up to the blocklength. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real
variable {z c a x : ℝ} {n t d r : ℕ}

theorem log_quadratic (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    -x-2*x^2 ≤ log (1-x) := by
  have h : 0 < 1-x := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hh
  have hi : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  linarith

theorem tilt_upper (hz : 0 < z) (hc : 0 < c) (hx : a*d/2 ≤ 1/2)
    (ht : log (c/z) ≤ t*a) :
    c^d * (1-a*d/2)^(t+t) ≤ z^d := by
  have h : 0 < 1-a*d/2 := by linarith
  have h₁ := log_le_sub_one_of_pos h
  rw [log_div hc.ne' hz.ne'] at ht
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)]

theorem tilt_lower (hz : 0 < z) (hc : 0 < c ∧ c ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hx : a*r ≤ 1/2) (hq : 4*(a*r)^2 ≤ a)
    (ht : t*a ≤ log (c/z)+a) :
    exp (log z - 2) * z^(2*r) ≤ c^(2*r)*(1-a*r)^(t+t) := by
  have h : 0 < 1-a*r := by linarith
  have h₁ := log_quadratic (mul_nonneg ha.1 (Nat.cast_nonneg r)) hx
  rw [log_div hc.1.ne' hz.ne'] at ht
  have ht' : t*a ≤ 1-log z := by linarith [log_nonpos hc.1.le hc.2,ha.2]
  have hc' := hc.1
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht',hx,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t),mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg t)]

def scale (n : ℕ) := ((n:ℝ)^2)⁻¹
def halfSteps (n : ℕ) (c z : ℝ) := ⌈(n:ℝ)^2*log (c/z)⌉₊

theorem scale_pos (hn : 0 < n) : 0 < scale n ∧ scale n ≤ 1 := by
  have hi : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold scale
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith)⟩

theorem scale_small (hn : 0 < n) (hr : 2*r ≤ n) :
    scale n*r ≤ 1/2 ∧ 4*(scale n*r)^2 ≤ scale n := by
  have hi : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : 2*(r:ℝ) ≤ n := by exact_mod_cast hr
  have h : 0 < (n:ℝ) := by positivity
  unfold scale
  constructor
  · field_simp
    nlinarith
  field_simp
  nlinarith

theorem steps_bounds (hn : 0 < n) (hz : 0 < z) (hc : z ≤ c) :
    log (c/z) ≤ halfSteps n c z*scale n ∧
    halfSteps n c z*scale n ≤ log (c/z)+scale n := by
  have h₀ : 0 ≤ log (c/z) := log_nonneg ((one_le_div hz).mpr hc)
  have h₁ : 0 < (n:ℝ)^2 := by positivity
  unfold halfSteps scale
  rw [← div_eq_mul_inv,le_div_iff₀ h₁,div_le_iff₀ h₁,add_mul,inv_mul_cancel₀ h₁.ne',mul_comm (log _)]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``log_quadratic,``tilt_upper,``tilt_lower,``scale_pos,``scale_small,``steps_bounds] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
