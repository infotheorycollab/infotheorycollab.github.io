import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom
import Lean.Util.CollectAxioms

/-! The nonreal quadratic root lies on the actual queueing kernel for both
canonical arrival laws. All denominators cleared in the calculation are
nonzero at those points. -/

open Complex

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
namespace Params3

noncomputable section

variable {P : Params3}

private theorem xPlusCurve_quadratic_root (law : ArrivalLaw) (y : ℝ)
    (hA : 0 < P.coeffA law y) (hD : P.discX law y < 0) :
    let x := P.xPlusCurve law y
    (P.coeffA law y : ℂ) * x^2 + (P.coeffB law y : ℂ) * x + (P.coeffC law y : ℂ) = 0 := by
  let x := P.xPlusCurve law y
  let A := P.coeffA law y
  let B := P.coeffB law y
  let C := P.coeffC law y
  let d := Real.sqrt (-P.discX law y)
  have hAne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hx : x = (-(B : ℂ) + (d : ℂ) * Complex.I) / (2 * (A : ℂ)) := by
    dsimp only [x, xPlusCurve, A, B, d]
    rw [Complex.mk_eq_add_mul_I]
    push_cast
    ring
  have hlin : 2 * (A : ℂ) * x + (B : ℂ) = (d : ℂ) * Complex.I := by
    rw [hx]
    field_simp [hAne]
    ring
  have hd : d ^ 2 = - (B ^ 2 - 4 * A * C) := Real.sq_sqrt (neg_nonneg.mpr hD.le)
  have hdc : (d : ℂ) ^ 2 = - ((B : ℂ) ^ 2 - 4 * (A : ℂ) * (C : ℂ)) := by
    exact_mod_cast hd
  have hsq := congrArg (fun z : ℂ => z^2) hlin
  change (2 * (A : ℂ) * x + (B : ℂ)) ^ 2 = ((d : ℂ) * Complex.I) ^ 2 at hsq
  rw [mul_pow, hdc, Complex.I_sq] at hsq
  have hzero : (4 * (A : ℂ)) *
      ((A : ℂ) * x^2 + (B : ℂ) * x + (C : ℂ)) = 0 := by
    linear_combination hsq
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hAne)

private theorem bernoulli_kernelR_zero_of_quadratic (hB1 : P.Branch1)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y)
    (hquad : (P.coeffA .bernoulli y : ℂ) * x^2 + (P.coeffB .bernoulli y : ℂ) * x +
      (P.coeffC .bernoulli y : ℂ) = 0) :
    kernelR P .bernoulli x (y : ℂ) = 0 := by
  have hx : x ≠ 0 := by
    intro he
    simpa [he] using hxim
  have hy : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hφx : (1 : ℂ) - (P.lam2 : ℂ) + (P.lam2 : ℂ) * x ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.one_im, Complex.ofReal_re, zero_mul, add_zero, sub_zero, zero_add, Complex.zero_im] at hi
    exact (mul_pos P.hlam2_pos hxim).ne' hi
  have hφy_pos : 0 < 1 - P.lam3 + P.lam3 * y :=
    add_pos (sub_pos.mpr (P.lam3_lt_one hB1)) (mul_pos P.hlam3_pos hy0)
  have hφy : (1 : ℂ) - (P.lam3 : ℂ) + (P.lam3 : ℂ) * (y : ℂ) ≠ 0 := by
    exact_mod_cast hφy_pos.ne'
  have hclear : kernelR P .bernoulli x (y : ℂ) *
      (x * (1 - (P.lam2 : ℂ) + (P.lam2 : ℂ) * x)) =
      -((P.coeffA .bernoulli y : ℂ) * x^2 + (P.coeffB .bernoulli y : ℂ) * x +
        (P.coeffC .bernoulli y : ℂ)) := by
    unfold kernelR arrivalPGF coeffA coeffB coeffC arrivalPGFReal
    push_cast
    field_simp [hx, hy, hφx, hφy]
    ring
  rw [hquad, neg_zero] at hclear
  exact (mul_eq_zero.mp hclear).resolve_right (mul_ne_zero hx hφx)

private theorem geometric_kernelR_zero_of_quadratic {x : ℂ} {y : ℝ}
    (hxim : 0 < x.im) (hy0 : 0 < y) (hy1 : y < 1)
    (hquad : (P.coeffA .geometric y : ℂ) * x^2 + (P.coeffB .geometric y : ℂ) * x +
      (P.coeffC .geometric y : ℂ) = 0) :
    kernelR P .geometric x (y : ℂ) = 0 := by
  have hx : x ≠ 0 := by
    intro he
    simpa [he] using hxim
  have hy : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hφx : (1 : ℂ) + (P.lam2 : ℂ) * (1 - x) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.one_im, Complex.ofReal_re, zero_mul, add_zero, zero_add, zero_sub, Complex.zero_im] at hi
    exact (mul_neg_of_pos_of_neg P.hlam2_pos (neg_neg_of_pos hxim)).ne hi
  have hφy_pos : 0 < 1 + P.lam3 * (1 - y) :=
    add_pos zero_lt_one (mul_pos P.hlam3_pos (sub_pos.mpr hy1))
  have hφy : (1 : ℂ) + (P.lam3 : ℂ) * (1 - (y : ℂ)) ≠ 0 := by
    exact_mod_cast hφy_pos.ne'
  have hclear : kernelR P .geometric x (y : ℂ) * x =
      -((P.coeffA .geometric y : ℂ) * x^2 + (P.coeffB .geometric y : ℂ) * x +
        (P.coeffC .geometric y : ℂ)) := by
    unfold kernelR arrivalPGF coeffA coeffB coeffC
    push_cast
    field_simp [hx, hy, hφx, hφy]
    ring
  rw [hquad, neg_zero] at hclear
  exact (mul_eq_zero.mp hclear).resolve_right hx

/-- The open upper arc from the quadratic formula satisfies the hypotheses
of the monomial identity with the actual Bernoulli or geometric kernel. -/
theorem thm2_kernel_upper_arc (hB1 : P.Branch1) (law : ArrivalLaw)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hD : P.discX law y < 0) :
    let x := P.xPlusCurve law y
    0 < x.im ∧ kernelR P law x (y : ℂ) = 0 ∧
      Complex.normSq x = P.coeffC law y / P.coeffA law y := by
  have hA := P.coeffA_pos_of_mem_Ioc law hy0 hy1.le
  have hxpos : 0 < (P.xPlusCurve law y).im := by
    unfold xPlusCurve
    exact div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hD)) (mul_pos (by norm_num) hA)
  have hquad := xPlusCurve_quadratic_root law y hA hD
  refine ⟨hxpos, ?_, P.xPlusCurve_normSq law hA hD.le⟩
  cases law with
  | bernoulli => exact bernoulli_kernelR_zero_of_quadratic hB1 hxpos hy0 hquad
  | geometric => exact geometric_kernelR_zero_of_quadratic hxpos hy0 hy1 hquad

open Lean Elab Command in
run_cmd do
  let n := ``thm2_kernel_upper_arc
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end Params3
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
