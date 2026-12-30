module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Peaks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp

/-! The four-point exponential estimate and a finite direction net. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Real
open scoped ComplexConjugate

theorem quartic_root : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h := ZMod.toCircle_natCast (N := 4) 1
  norm_num at h
  rw [ZMod.stdAddChar_apply, h]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  ring

theorem four_point (x : ℂ) :
    exp x.re + exp (Complex.I*x).re + exp (-x).re + exp (-(Complex.I*x)).re ≤
    4 * exp (‖x‖^2/4) := by
  let u := (x.re+x.im)/2
  let v := (x.re-x.im)/2
  have he : ‖x‖^2/4 = u^2/2 + v^2/2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    unfold u v
    ring
  rw [he, exp_add]
  refine le_trans (b := 4*(cosh u * cosh v)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul (cosh_le_exp_half_sq _) (cosh_le_exp_half_sq _)
      (cosh_pos _).le (exp_pos _).le) (by norm_num))
  have h1 := cosh_add u v
  have h2 := cosh_sub u v
  rw [show u+v=x.re by unfold u v; ring, cosh_eq] at h1
  rw [show u-v=x.im by unfold u v; ring, cosh_eq] at h2
  simp [Complex.mul_re]
  linarith

variable {L : ℕ} [NeZero L]

theorem direction (hL : 3 ≤ L) (x : ℂ) :
    ∃ j : ZMod L, Real.cos (π/L) * ‖x‖ ≤ (ZMod.stdAddChar j * x).re := by
  have hl : 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  let a := 2*π/(L : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let m := round (x.arg / a)
  let d := x.arg - m*a
  have hd : |d| ≤ π/L := by
    rw [show d = (x.arg / a - m)*a by unfold d; field_simp,
      abs_mul, abs_of_pos ha]
    apply le_trans (mul_le_mul_of_nonneg_right (abs_sub_round _) ha.le)
    unfold a
    ring_nf
    exact le_rfl
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d)
      (show π/(L : ℝ) ≤ π by rw [div_le_iff₀ hl0]; nlinarith [pi_pos]) hd
  rw [Real.cos_abs] at hc
  refine ⟨((-m : ℤ) : ZMod L), ?_⟩
  have he : ZMod.stdAddChar ((-m : ℤ) : ZMod L) * x =
      Complex.exp (d * Complex.I) * ‖x‖ := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
    calc
      _ = Complex.exp (2*π*Complex.I*((-m : ℤ) : ℂ)/L) *
          (‖x‖ * Complex.exp (x.arg * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_left_comm, ← Complex.exp_add, mul_comm]
        congr 2
        unfold d a
        push_cast
        ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
