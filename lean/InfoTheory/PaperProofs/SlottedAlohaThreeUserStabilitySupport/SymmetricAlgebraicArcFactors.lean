import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicKernel
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Lean.Util.CollectAxioms

/-! The common simple-zero factorization of the height of the two algebraic
symmetric ALOHA contours. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped Topology

/-- The coefficient of the reciprocal parameter in the numerator of the squared radius. -/
def symmetricAlgebraicArcSlope (law : ArrivalLaw) (lam s : ℝ) : ℝ :=
  match law with
  | .bernoulli => 2*s*(1-lam)^2
  | .geometric => 2*s

/-- The denominator of the squared radius. -/
def symmetricAlgebraicArcDenominator (law : ArrivalLaw) (lam s u : ℝ) : ℝ :=
  match law with
  | .bernoulli => lam*(1+2*s*u)*(2-lam+2*(1-lam)*u)
  | .geometric => lam*(2+lam+2*(1+lam)*u)

private def numeratorConstant (law : ArrivalLaw) (lam : ℝ) : ℝ :=
  match law with
  | .bernoulli => lam*(2-lam)
  | .geometric => lam*(2+lam)

private def heightPolynomial (law : ArrivalLaw) (lam s u : ℝ) : ℝ :=
  let a := symmetricAlgebraicArcSlope law lam s
  let L := numeratorConstant law lam
  let η := match law with
    | .bernoulli => 1-lam
    | .geometric => 1
  2*(s-lam)+(4*s*η-L)*u+a*u^2

/-- The analytic positive factor left after removing both endpoint zeros
from the squared imaginary coordinate. -/
def symmetricAlgebraicArcHeightFactor (law : ArrivalLaw) (lam s u : ℝ) : ℝ :=
  symmetricAlgebraicArcSlope law lam s * heightPolynomial law lam s u /
    symmetricAlgebraicArcDenominator law lam s u ^ 2

theorem symmetric_algebraic_arc_slope_pos (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    0 < symmetricAlgebraicArcSlope law lam s := by
  have hs0 := hl.trans hls
  have hl1 : 0 < 1-lam := by linarith
  cases law <;> dsimp [symmetricAlgebraicArcSlope] <;> positivity

theorem symmetric_algebraic_arc_endpoint_pos (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    0 < symmetricAlgebraicArcEndpoint law lam s := by
  have hs0 := hl.trans hls
  have hl1 : 0 < 1-lam := by linarith
  have hl2 : 0 < 2-lam := by linarith
  cases law <;> dsimp [symmetricAlgebraicArcEndpoint] <;> positivity

theorem symmetric_algebraic_arc_denominator_pos (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (hu : 0 ≤ u) :
    0 < symmetricAlgebraicArcDenominator law lam s u := by
  have hs0 := hl.trans hls
  have hl1 : 0 < 1-lam := by linarith
  have hl2 : 0 < 2-lam := by linarith
  cases law <;> dsimp [symmetricAlgebraicArcDenominator] <;> positivity

theorem symmetric_algebraic_arc_radius_factor (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (u : ℝ) :
    symmetricAlgebraicArcRadius law lam s u =
      symmetricAlgebraicArcSlope law lam s *
        (symmetricAlgebraicArcEndpoint law lam s-u) /
          symmetricAlgebraicArcDenominator law lam s u := by
  have ha := (symmetric_algebraic_arc_slope_pos law hl hls hs).ne'
  have he : symmetricAlgebraicArcEndpoint law lam s =
      numeratorConstant law lam / symmetricAlgebraicArcSlope law lam s := by cases law <;> rfl
  have hq : symmetricAlgebraicArcRadius law lam s u =
      (numeratorConstant law lam-symmetricAlgebraicArcSlope law lam s*u) /
        symmetricAlgebraicArcDenominator law lam s u := by cases law <;> rfl
  rw [he, hq]
  congr 1
  rw [mul_sub, mul_div_cancel₀ _ ha]

theorem symmetric_algebraic_arc_height_factor_pos (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (hu : 0 ≤ u) :
    0 < symmetricAlgebraicArcHeightFactor law lam s u := by
  have ha := symmetric_algebraic_arc_slope_pos law hl hls hs
  have hD := symmetric_algebraic_arc_denominator_pos law hl hls hs hu
  have hgap := sub_pos.mpr hls
  have hB : 0 < heightPolynomial law lam s u := by
    cases law
    · have hη : 0 < 4*(1-lam) := by linarith
      have h := mul_lt_mul_of_pos_right hls hη
      have h' := mul_pos hl (show 0 < 2-3*lam by linarith)
      have hc : 0 < 4*s*(1-lam)-lam*(2-lam) := by nlinarith only [h,h']
      dsimp [heightPolynomial, numeratorConstant] at *
      positivity
    · have h := mul_pos hl (show 0 < 2-lam by linarith)
      have hc : 0 < 4*s-lam*(2+lam) := by nlinarith only [h,hls]
      simp only [heightPolynomial, numeratorConstant, mul_one]
      positivity
  exact div_pos (mul_pos ha hB) (pow_pos hD _)

theorem symmetric_algebraic_arc_height_factorization (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (hu : 0 ≤ u) :
    let q := symmetricAlgebraicArcRadius law lam s u
    q-((1+u)*q)^2 =
      u*(symmetricAlgebraicArcEndpoint law lam s-u)*symmetricAlgebraicArcHeightFactor law lam s u := by
  let D := symmetricAlgebraicArcDenominator law lam s u
  let N := numeratorConstant law lam-symmetricAlgebraicArcSlope law lam s*u
  let B := heightPolynomial law lam s u
  let q := symmetricAlgebraicArcRadius law lam s u
  let a := symmetricAlgebraicArcSlope law lam s
  let K := symmetricAlgebraicArcEndpoint law lam s
  have hD : D ≠ 0 := (symmetric_algebraic_arc_denominator_pos law hl hls hs hu).ne'
  have hq : q = N/D := by cases law <;> rfl
  have hf : q = a*(K-u)/D := symmetric_algebraic_arc_radius_factor law hl hls hs u
  have hpoly : D-(1+u)^2*N=u*B := by
    cases law <;> dsimp [D,N,B,symmetricAlgebraicArcSlope,symmetricAlgebraicArcDenominator,
      numeratorConstant,heightPolynomial] <;> ring
  change q-((1+u)*q)^2 = u*(K-u)*(a*B/D^2)
  calc
    q-((1+u)*q)^2 = q*(1-(1+u)^2*q) := by ring
    _ = q*(u*B/D) := by
      congr 1
      rw [hq, ← mul_div_assoc, eq_div_iff hD]
      field_simp
      nlinarith only [hpoly]
    _ = _ := by rw [hf]; field_simp

/-- Square root is real analytic at every strictly positive argument. -/
theorem symmetric_algebraic_analyticAt_sqrt {q : ℝ} (hq : 0 < q) :
    AnalyticAt ℝ Real.sqrt q := by
  let t := Real.sqrt q
  let F : ℝ → ℝ := fun x => x ^ 2
  have ht : 0 < t := Real.sqrt_pos.mpr hq
  have hFq : F t = q := Real.sq_sqrt hq.le
  have hF : AnalyticAt ℝ F t := analyticAt_id.pow 2
  have hF' : deriv F t ≠ 0 := by
    change deriv (fun x : ℝ => x ^ 2) t ≠ 0
    rw [(hasDerivAt_pow 2 t).deriv]
    simpa using ht.ne'
  let V := hF.hasStrictDerivAt.localInverse F (deriv F t) t hF'
  have hV : AnalyticAt ℝ V q := hFq ▸ hF.analyticAt_localInverse hF'
  have hVl : ∀ᶠ y in 𝓝 t, V (F y) = y :=
    HasStrictDerivAt.eventually_left_inverse hF.hasStrictDerivAt hF'
  have hVq : V q = t := by simpa only [hFq] using hVl.self_of_nhds
  have hVr : ∀ᶠ y in 𝓝 q, F (V y) = y := hFq ▸
    HasStrictDerivAt.eventually_right_inverse hF.hasStrictDerivAt hF'
  have hVp : 0 < V q := hVq ▸ ht
  refine hV.congr ?_
  filter_upwards [hVr, Ioi_mem_nhds hq, continuousAt_const.eventually_lt hV.continuousAt hVp]
    with y hy hpos hposV
  change (V y) ^ 2 = y at hy
  exact (sq_eq_sq₀ hposV.le (Real.sqrt_nonneg y)).mp (hy.trans (Real.sq_sqrt hpos.le).symm)

theorem symmetric_algebraic_arc_denominator_analytic (law : ArrivalLaw) (lam s u : ℝ) :
    AnalyticAt ℝ (symmetricAlgebraicArcDenominator law lam s) u := by
  have hlin (c d : ℝ) : AnalyticAt ℝ (fun v : ℝ => c+d*v) u :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  cases law
  · change AnalyticAt ℝ (fun v : ℝ => lam*(1+(2*s)*v)*(2-lam+(2*(1-lam))*v)) u
    exact (analyticAt_const.mul (hlin 1 (2*s))).mul (hlin (2-lam) (2*(1-lam)))
  · change AnalyticAt ℝ (fun v : ℝ => lam*(2+lam+(2*(1+lam))*v)) u
    exact analyticAt_const.mul (hlin (2+lam) (2*(1+lam)))

theorem symmetric_algebraic_arc_analytic (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (hu : 0 ≤ u) :
    AnalyticAt ℝ (symmetricAlgebraicArcRadius law lam s) u ∧
    AnalyticAt ℝ (fun v => (1+v)*symmetricAlgebraicArcRadius law lam s v) u ∧
    AnalyticAt ℝ (symmetricAlgebraicArcHeightFactor law lam s) u := by
  have hD := symmetric_algebraic_arc_denominator_analytic law lam s u
  have hd := (symmetric_algebraic_arc_denominator_pos law hl hls hs hu).ne'
  have hpoly (c d e : ℝ) : AnalyticAt ℝ (fun v : ℝ => c+d*v+e*v^2) u :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hB : AnalyticAt ℝ (heightPolynomial law lam s) u := by
    cases law
    · exact hpoly (2*(s-lam)) (4*s*(1-lam)-lam*(2-lam)) (2*s*(1-lam)^2)
    · exact hpoly (2*(s-lam)) (4*s*1-lam*(2+lam)) (2*s)
  have hq : AnalyticAt ℝ (symmetricAlgebraicArcRadius law lam s) u := by
    have he : symmetricAlgebraicArcRadius law lam s = fun v =>
        symmetricAlgebraicArcSlope law lam s*(symmetricAlgebraicArcEndpoint law lam s-v) /
          symmetricAlgebraicArcDenominator law lam s v :=
      funext (symmetric_algebraic_arc_radius_factor law hl hls hs)
    rw [he]
    have hN : AnalyticAt ℝ (fun v : ℝ =>
        symmetricAlgebraicArcSlope law lam s*(symmetricAlgebraicArcEndpoint law lam s-v)) u :=
      analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
    exact hN.div hD hd
  refine ⟨hq, (analyticAt_const.add analyticAt_id).mul hq, ?_⟩
  exact (analyticAt_const.mul hB).div (hD.pow 2) (pow_ne_zero _ hd)

/-- Analyticity of a complex curve with real analytic coordinate functions. -/
theorem symmetric_algebraic_complex_parameter_analytic {f : ℝ → ℂ} {t : ℝ}
    (hRe : AnalyticAt ℝ (fun s => (f s).re) t)
    (hIm : AnalyticAt ℝ (fun s => (f s).im) t) : AnalyticAt ℝ f t := by
  have hre : AnalyticAt ℝ (fun s => ((f s).re : ℂ)) t := (ofRealCLM.analyticAt _).comp hRe
  have him : AnalyticAt ℝ (fun s => ((f s).im : ℂ)) t := (ofRealCLM.analyticAt _).comp hIm
  exact (hre.add (him.mul analyticAt_const)).congr
    (Eventually.of_forall fun s => Complex.re_add_im (f s))

open Lean Elab Command in
run_cmd do
  for n in [``symmetricAlgebraicArcSlope, ``symmetricAlgebraicArcDenominator,
      ``symmetricAlgebraicArcHeightFactor, ``symmetric_algebraic_arc_slope_pos,
      ``symmetric_algebraic_arc_endpoint_pos, ``symmetric_algebraic_arc_denominator_pos,
      ``symmetric_algebraic_arc_radius_factor, ``symmetric_algebraic_arc_height_factor_pos,
      ``symmetric_algebraic_arc_height_factorization, ``symmetric_algebraic_analyticAt_sqrt,
      ``symmetric_algebraic_arc_denominator_analytic, ``symmetric_algebraic_arc_analytic,
      ``symmetric_algebraic_complex_parameter_analytic] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
