import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicCoordinates
import Lean.Util.CollectAxioms

/-! The explicit symmetric Bernoulli and geometric upper contours
satisfy their respective arrival PGF kernel equations. -/

open Complex Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The endpoint of the reciprocal real coordinate on the symmetric upper arc. -/
def symmetricAlgebraicArcEndpoint (law : ArrivalLaw) (lam s : ℝ) : ℝ :=
  match law with
  | .bernoulli => lam*(2-lam)/(2*s*(1-lam)^2)
  | .geometric => lam*(2+lam)/(2*s)

/-- The squared modulus of the upper-arc point at reciprocal coordinate `u`. -/
def symmetricAlgebraicArcRadius (law : ArrivalLaw) (lam s u : ℝ) : ℝ :=
  match law with
  | .bernoulli =>
      (lam*(2-lam)-2*s*(1-lam)^2*u)/(lam*(1+2*s*u)*(2-lam+2*(1-lam)*u))
  | .geometric =>
      (lam*(2+lam)-2*s*u)/(lam*(2+lam+2*(1+lam)*u))

/-- The upper complex contour point in the Bernoulli or geometric model. -/
def symmetricAlgebraicArcPoint (law : ArrivalLaw) (lam s u : ℝ) : ℂ :=
  let q := symmetricAlgebraicArcRadius law lam s u
  let X := (1+u)*q
  ⟨X, Real.sqrt (q-X^2)⟩

private theorem algebraic_arc_geometry {q u : ℝ} (hu : 0 < u) (hq : 0 < q)
    (hY : 0 < q-((1+u)*q)^2) :
    let X := (1+u)*q
    let x : ℂ := ⟨X,Real.sqrt (q-X^2)⟩
    ‖x‖ ≤ 1 ∧ 0 < x.im ∧ x.normSq = q ∧ (x⁻¹-1).re = u ∧
      (x⁻¹-1).re / (-(x⁻¹-1).im) = u*q/x.im := by
  let X := (1+u)*q
  let x : ℂ := ⟨X,Real.sqrt (q-X^2)⟩
  have him : 0 < x.im := Real.sqrt_pos.mpr hY
  have him2 : x.im^2 = q-X^2 := Real.sq_sqrt hY.le
  have hX : x.re = X := rfl
  have hqX : x.normSq = q := by
    rw [Complex.normSq_apply, ← pow_two, ← pow_two, hX, him2]
    ring
  have hW : (1 : ℝ) ≤ (1+u)^2 := by nlinarith only [hu,sq_nonneg u]
  have hwn : (1+u)^2*q < 1 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh hq.le
    nlinarith only [hh',hY]
  have hQlt : q < 1 := by
    have hh := mul_le_mul_of_nonneg_right hW hq.le
    nlinarith only [hh,hwn]
  have hnorm : ‖x‖ ≤ 1 := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn.le 2
    rw [Complex.sq_norm,hqX] at hh
    norm_num at hh
    linarith only [hQlt,hh]
  have hre : (x⁻¹-1).re = u := by
    rw [Complex.sub_re, Complex.one_re, Complex.inv_re, hqX, hX]
    dsimp only [X]
    rw [mul_div_cancel_right₀ _ hq.ne']
    ring
  refine ⟨hnorm,him,hqX,hre,?_⟩
  rw [hre, Complex.sub_im, Complex.one_im, sub_zero, Complex.inv_im, hqX]
  field_simp [hq.ne',him.ne']
  <;> ring

private theorem real_linear_conjugate_product (a b : ℝ) (x : ℂ) :
    ((a : ℂ)+(b : ℂ)*x)*((a : ℂ)+(b : ℂ)*starRingEnd ℂ x) =
      ((a^2+2*a*b*x.re+b^2*x.normSq : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring

/-- The exact modulus, reciprocal coordinate, oblique weight and PGF product
along either of the explicit algebraic upper contours. -/
theorem symmetric_algebraic_arc_kernel (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law lam s)) :
    let q := symmetricAlgebraicArcRadius law lam s u
    let x := symmetricAlgebraicArcPoint law lam s u
    ‖x‖ ≤ 1 ∧ 0 < x.im ∧ x.normSq = q ∧ (x⁻¹-1).re = u ∧
      (x⁻¹-1).re / (-(x⁻¹-1).im) = u*q/x.im ∧
      arrivalPGF law lam x * arrivalPGF law lam (starRingEnd ℂ x) =
        ((1+2*s*u : ℝ) : ℂ)⁻¹ := by
  let q := symmetricAlgebraicArcRadius law lam s u
  let x := symmetricAlgebraicArcPoint law lam s u
  have hu0 := hu.1
  have hs0 := hl.trans hls
  have hS : 0 < 1+2*s*u := by positivity
  have hc : 0 < q ∧ 0 < q-((1+u)*q)^2 := by
    cases law
    · exact symmetric_bernoulli_arc_coordinates hl hls hs hu0 hu.2
    · exact symmetric_geometric_arc_coordinates hl hls hs hu0 hu.2
  obtain ⟨hnorm,him,hqX,hre,hκ⟩ := algebraic_arc_geometry hu0 hc.1 hc.2
  change ‖x‖ ≤ 1 at hnorm
  change 0 < x.im at him
  change x.normSq = q at hqX
  change (x⁻¹-1).re = u at hre
  change (x⁻¹-1).re / (-(x⁻¹-1).im) = u*q/x.im at hκ
  have hX : x.re = (1+u)*q := rfl
  refine ⟨hnorm,him,hqX,hre,hκ,?_⟩
  cases law
  · have hl1 : 0 < 1-lam := by linarith only [hls,hs]
    have hl2 : 0 < 2-lam := by linarith only [hls,hs]
    let D := lam*(1+2*s*u)*(2-lam+2*(1-lam)*u)
    have hD : 0 < D := by dsimp [D]; positivity
    have hqd : D*q = lam*(2-lam)-2*s*(1-lam)^2*u :=
      mul_div_cancel₀ _ hD.ne'
    have hp (z : ℂ) : arrivalPGF .bernoulli lam z = ((1-lam : ℝ) : ℂ)+(lam : ℂ)*z := by
      simp [arrivalPGF]
    have hreal : (1-lam)^2+2*(1-lam)*lam*((1+u)*q)+lam^2*q = (1+2*s*u)⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff hS.ne').2
      dsimp only [D] at hqd
      nlinarith only [hqd]
    change arrivalPGF .bernoulli lam x * arrivalPGF .bernoulli lam (starRingEnd ℂ x) = _
    rw [hp,hp,real_linear_conjugate_product,hX,hqX,hreal,Complex.ofReal_inv]
  · let D := lam*(2+lam+2*(1+lam)*u)
    have hD : 0 < D := by dsimp [D]; positivity
    have hqd : D*q = lam*(2+lam)-2*s*u := mul_div_cancel₀ _ hD.ne'
    have hp (z : ℂ) : arrivalPGF .geometric lam z =
        (((1+lam : ℝ) : ℂ)+((-lam : ℝ) : ℂ)*z)⁻¹ := by
      unfold arrivalPGF
      push_cast
      congr 1
      ring
    have hreal : (1+lam)^2+2*(1+lam)*(-lam)*((1+u)*q)+(-lam)^2*q = 1+2*s*u := by
      dsimp only [D] at hqd
      nlinarith only [hqd]
    change arrivalPGF .geometric lam x * arrivalPGF .geometric lam (starRingEnd ℂ x) = _
    rw [hp,hp,← mul_inv,real_linear_conjugate_product,hX,hqX,hreal]

open Lean Elab Command in
run_cmd do
  for n in [``symmetricAlgebraicArcEndpoint, ``symmetricAlgebraicArcRadius,
      ``symmetricAlgebraicArcPoint, ``symmetric_algebraic_arc_kernel] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
