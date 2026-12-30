import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDiscriminantPolynomial
import Mathlib.Order.Interval.Set.Infinite

/-! Polynomial coefficients of the actual denominator-cleared dual kernel. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Polynomial Complex Set

variable {P : Params3}

private def dualBilinear (P : Params3) : ℝ[X] :=
  C (1 - P.s2 - P.s3) * X + C P.s2

private def bernArrivalPoly (P : Params3) : ℝ[X] := C (1 - P.lam2) + C P.lam2 * X

private def geomArrivalDenPoly (P : Params3) : ℝ[X] := C (1 + P.lam2) - C P.lam2 * X

def kernelYPolyA (P : Params3) (law : ArrivalLaw) : ℝ[X] :=
  match law with
  | .bernoulli => C P.lam3 * P.dualBilinear * P.bernArrivalPoly
  | .geometric => C P.lam3 * X * P.geomArrivalDenPoly

def kernelYPolyB (P : Params3) (law : ArrivalLaw) : ℝ[X] :=
  match law with
  | .bernoulli =>
      (C (1 - P.lam3) * P.dualBilinear + C (P.lam3 * P.s3) * X) * P.bernArrivalPoly - X
  | .geometric => P.dualBilinear - C (1 + P.lam3) * X * P.geomArrivalDenPoly

def kernelYPolyC (P : Params3) (law : ArrivalLaw) : ℝ[X] :=
  match law with
  | .bernoulli => C ((1 - P.lam3) * P.s3) * X * P.bernArrivalPoly
  | .geometric => C P.s3 * X

theorem kernelY_poly_discriminant (hB1 : P.Branch1) (law : ArrivalLaw) :
    P.swap23.kernelDiscriminantPolynomial law =
      P.kernelYPolyB law ^ 2 - 4 * P.kernelYPolyA law * P.kernelYPolyC law := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  change (P.swap23.kernelDiscriminantPolynomial law).eval x = _
  have hx' : 0 < x := hx
  rw [kernelDiscriminantPolynomial_eval_of_lam3_lt_one (P.lam2_lt_one hB1) law hx']
  cases law
  · have hphi : 1 - P.lam2 + P.lam2 * x ≠ 0 := by
      linarith [P.lam2_lt_one hB1, mul_pos P.hlam2_pos hx']
    simp only [kernelYPolyA, kernelYPolyB, kernelYPolyC, dualBilinear, bernArrivalPoly,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    change x ^ 2 * (1 - P.lam2 + P.lam2 * x) ^ 2 *
      (((1 - P.lam3) * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) +
          P.lam3 * P.s3 - (1 - P.lam2 + P.lam2 * x)⁻¹) ^ 2 -
        4 * (P.lam3 * (1 - P.s3 + P.s2 * (x⁻¹ - 1))) * ((1 - P.lam3) * P.s3)) = _
    set g := 1 - P.lam2 + P.lam2 * x
    set t := 1 - P.s3 + P.s2 * (x⁻¹ - 1)
    set T := (1 - P.s2 - P.s3) * x + P.s2
    have hgi : g * g⁻¹ = 1 := mul_inv_cancel₀ hphi
    have hxi := mul_inv_cancel₀ hx'.ne'
    have hTx : x * t = T := by
      dsimp only [t, T]
      linear_combination P.s2 * hxi
    have hBc : (x * g) * ((1 - P.lam3) * t + P.lam3 * P.s3 - g⁻¹) =
        ((1 - P.lam3) * T + P.lam3 * P.s3 * x) * g - x := by
      linear_combination (1 - P.lam3) * g * hTx - x * hgi
    have hAc : (x * g) * (P.lam3 * t) = P.lam3 * T * g := by
      linear_combination P.lam3 * g * hTx
    calc
      _ = ((x * g) * ((1 - P.lam3) * t + P.lam3 * P.s3 - g⁻¹)) ^ 2 -
          4 * ((x * g) * (P.lam3 * t)) * ((x * g) * ((1 - P.lam3) * P.s3)) := by ring
      _ = _ := by rw [hBc, hAc]; ring
  · simp only [kernelYPolyA, kernelYPolyB, kernelYPolyC, dualBilinear, geomArrivalDenPoly,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    change x ^ 2 *
      ((1 - P.s3 + P.s2 * (x⁻¹ - 1) - (1 + P.lam3) * (1 + P.lam2 * (1 - x))) ^ 2 -
        4 * (P.lam3 * (1 + P.lam2 * (1 - x))) * P.s3) = _
    field_simp [hx'.ne']
    ring

def kernelYA (P : Params3) (law : ArrivalLaw) (x : ℂ) : ℂ :=
  ((P.kernelYPolyA law).map Complex.ofRealHom).eval x

def kernelYB (P : Params3) (law : ArrivalLaw) (x : ℂ) : ℂ :=
  ((P.kernelYPolyB law).map Complex.ofRealHom).eval x

def kernelYC (P : Params3) (law : ArrivalLaw) (x : ℂ) : ℂ :=
  ((P.kernelYPolyC law).map Complex.ofRealHom).eval x

theorem kernelY_poly_discriminant_eval (hB1 : P.Branch1) (law : ArrivalLaw) (x : ℂ) :
    ((P.swap23.kernelDiscriminantPolynomial law).map Complex.ofRealHom).eval x =
      P.kernelYB law x ^ 2 - 4 * P.kernelYA law x * P.kernelYC law x := by
  rw [kernelY_poly_discriminant hB1 law]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    eval_sub, eval_mul, eval_pow, eval_ofNat, kernelYA, kernelYB, kernelYC]

private lemma complex_ofRealHom_apply (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl

/-- On the domain of the rational kernel, the cleared dual quadratic has
the same zeros as the kernel equation. -/
theorem kernelY_quadratic_iff_kernel (law : ArrivalLaw) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0) :
    P.kernelYA law x * y ^ 2 + P.kernelYB law x * y + P.kernelYC law x = 0 ↔
      kernelR P law x y = 0 := by
  cases law
  · let f := arrivalPGF .bernoulli P.lam2 x * arrivalPGF .bernoulli P.lam3 y
    have hclear : P.kernelYA .bernoulli x * y ^ 2 + P.kernelYB .bernoulli x * y +
        P.kernelYC .bernoulli x = -(x * y * f) * kernelR P .bernoulli x y := by
      calc
        _ = f * ((1 - (P.s2 : ℂ) - (P.s3 : ℂ)) * x * y + (P.s2 : ℂ) * y +
              (P.s3 : ℂ) * x) - x * y := by
          simp only [kernelYA, kernelYB, kernelYC, kernelYPolyA, kernelYPolyB, kernelYPolyC,
            dualBilinear, bernArrivalPoly, eval_map, eval₂_add, eval₂_mul, eval₂_sub, eval₂_X,
            eval₂_C, eval₂_one, map_mul, map_sub, map_one, complex_ofRealHom_apply, f, arrivalPGF]
          ring
        _ = _ := by
          have hf : f * f⁻¹ = 1 := mul_inv_cancel₀ hpgf
          have hxx := mul_inv_cancel₀ hx
          have hyy := mul_inv_cancel₀ hy
          unfold kernelR
          change _ = -(x * y * f) * (f⁻¹ - 1 - (P.s2 : ℂ) * (x⁻¹ - 1) -
            (P.s3 : ℂ) * (y⁻¹ - 1))
          linear_combination x * y * hf - f * (P.s2 : ℂ) * y * hxx - f * (P.s3 : ℂ) * x * hyy
    rw [hclear, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx hy) hpgf))]
  · have hclear : P.kernelYA .geometric x * y ^ 2 + P.kernelYB .geometric x * y +
        P.kernelYC .geometric x = -(x * y) * kernelR P .geometric x y := by
      simp only [kernelYA, kernelYB, kernelYC, kernelYPolyA, kernelYPolyB, kernelYPolyC,
        dualBilinear, geomArrivalDenPoly, eval_map, eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C,
        eval₂_one, map_add, map_sub, map_one, complex_ofRealHom_apply, kernelR, arrivalPGF, mul_inv_rev, inv_inv]
      field_simp [hx, hy]
      ring
    rw [hclear, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero hx hy))]

end

open Lean Elab Command in
run_cmd do
  for n in [``kernelY_poly_discriminant, ``kernelY_poly_discriminant_eval,
      ``kernelY_quadratic_iff_kernel] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
