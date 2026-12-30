import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicArcFactors
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricEndpointDerivatives
import Lean.Util.CollectAxioms

/-! Signed square-root coordinates for the two algebraic symmetric ALOHA
contours and the odd extension of their oblique weight. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped Topology

/-- The reciprocal parameter under the signed endpoint chart. The value
`false` selects the physical endpoint one, and `true` selects zero. -/
def symmetricAlgebraicEndpointCoordinate (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) (t : ℝ) : ℝ :=
  if atZero then symmetricAlgebraicArcEndpoint law lam s-t^2 else t^2

/-- The radicand left after the square reparametrization removes a factor
of the squared chart parameter from the height. -/
def symmetricAlgebraicEndpointRadicand (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) (t : ℝ) : ℝ :=
  (symmetricAlgebraicArcEndpoint law lam s-t^2) *
    symmetricAlgebraicArcHeightFactor law lam s (symmetricAlgebraicEndpointCoordinate law lam s atZero t)

/-- The upper and lower half-curves in a single signed real parameter. -/
def symmetricAlgebraicEndpointChart (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) (t : ℝ) : ℂ :=
  let u := symmetricAlgebraicEndpointCoordinate law lam s atZero t
  ⟨(1+u)*symmetricAlgebraicArcRadius law lam s u,
    t*Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t)⟩

/-- The reflected boundary formed by the closed upper algebraic contour. -/
def symmetricAlgebraicReflectedBoundary (law : ArrivalLaw) (lam s : ℝ) : Set ℂ :=
  let upper := symmetricAlgebraicArcPoint law lam s '' Icc 0 (symmetricAlgebraicArcEndpoint law lam s)
  upper ∪ (starRingEnd ℂ) '' upper

/-- The oblique coefficient in the signed endpoint coordinate, defined
through the removable zero and odd under reflection. -/
def symmetricAlgebraicEndpointKappa (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) (t : ℝ) : ℝ :=
  let u := symmetricAlgebraicEndpointCoordinate law lam s atZero t
  let J := if atZero then
    u*symmetricAlgebraicArcSlope law lam s / symmetricAlgebraicArcDenominator law lam s u
    else symmetricAlgebraicArcRadius law lam s u
  t*(J/Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t))

private theorem endpoint_coordinate_sq (law : ArrivalLaw) (lam s : ℝ) (atZero : Bool)
    (t : ℝ) :
    symmetricAlgebraicEndpointCoordinate law lam s atZero t *
      (symmetricAlgebraicArcEndpoint law lam s-symmetricAlgebraicEndpointCoordinate law lam s atZero t) =
      t^2*(symmetricAlgebraicArcEndpoint law lam s-t^2) := by
  cases atZero <;> simp [symmetricAlgebraicEndpointCoordinate, mul_comm]

theorem symmetric_algebraic_endpoint_coordinate_mem (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) {t : ℝ} (ht : t^2 ≤ symmetricAlgebraicArcEndpoint law lam s) :
    symmetricAlgebraicEndpointCoordinate law lam s atZero t ∈
      Icc 0 (symmetricAlgebraicArcEndpoint law lam s) := by
  cases atZero
  · exact ⟨sq_nonneg t, ht⟩
  · exact ⟨sub_nonneg.mpr ht, sub_le_self _ (sq_nonneg t)⟩

theorem symmetric_algebraic_endpoint_radicand_pos (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) {t : ℝ}
    (ht : t^2 < symmetricAlgebraicArcEndpoint law lam s) :
    0 < symmetricAlgebraicEndpointRadicand law lam s atZero t :=
  mul_pos (sub_pos.mpr ht) (symmetric_algebraic_arc_height_factor_pos law hl hls hs
    (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le).1)

private theorem endpoint_coordinate_analytic (law : ArrivalLaw) (lam s : ℝ) (atZero : Bool) :
    AnalyticAt ℝ (symmetricAlgebraicEndpointCoordinate law lam s atZero) 0 := by
  cases atZero
  · exact analyticAt_id.pow 2
  · exact analyticAt_const.sub (analyticAt_id.pow 2)

private theorem endpoint_sqrt_analytic (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    AnalyticAt ℝ (fun t => Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t)) 0 := by
  have ht : (0 : ℝ)^2 < symmetricAlgebraicArcEndpoint law lam s := by
    simpa using symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hu := (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le).1
  have ha := (symmetric_algebraic_arc_analytic law hl hls hs hu).2.2
  exact (symmetric_algebraic_analyticAt_sqrt
    (symmetric_algebraic_endpoint_radicand_pos law hl hls hs atZero ht)).comp
      ((analyticAt_const.sub (analyticAt_id.pow 2)).mul
        (ha.comp (endpoint_coordinate_analytic law lam s atZero)))

/-- The signed endpoint chart is real analytic and has a strictly positive
imaginary derivative and therefore nonzero velocity. -/
theorem symmetric_algebraic_endpoint_chart_regular (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    let z := symmetricAlgebraicEndpointChart law lam s atZero
    AnalyticAt ℝ z 0 ∧ deriv z 0 ≠ 0 ∧
      HasDerivAt (fun t => (z t).im)
        (Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero 0)) 0 := by
  let z := symmetricAlgebraicEndpointChart law lam s atZero
  let R := fun t => Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t)
  have hR : AnalyticAt ℝ R 0 := endpoint_sqrt_analytic law hl hls hs atZero
  have ht : (0 : ℝ)^2 < symmetricAlgebraicArcEndpoint law lam s := by
    simpa using symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hu := (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le).1
  have hRe := (symmetric_algebraic_arc_analytic law hl hls hs hu).2.1.comp
    (endpoint_coordinate_analytic law lam s atZero)
  have hz : AnalyticAt ℝ z 0 :=
    symmetric_algebraic_complex_parameter_analytic hRe (analyticAt_id.mul hR)
  have hd : HasDerivAt (fun t => (z t).im) (R 0) 0 := by
    change HasDerivAt (id * R) (R 0) 0
    simpa only [id_eq, zero_mul, one_mul, add_zero] using
      (hasDerivAt_id (0 : ℝ)).mul hR.differentiableAt.hasDerivAt
  refine ⟨hz, ?_, hd⟩
  intro hzero
  have h := hz.differentiableAt.hasDerivAt
  rw [hzero] at h
  have hI : HasDerivAt (fun t => (z t).im) 0 0 := by
    simpa [Function.comp_def] using
      (imCLM.hasFDerivAt.comp (0 : ℝ) h.hasFDerivAt).hasDerivAt
  exact (Real.sqrt_pos.mpr
    (symmetric_algebraic_endpoint_radicand_pos law hl hls hs atZero ht)).ne'
      (hd.deriv.symm.trans hI.deriv)

theorem symmetric_algebraic_endpoint_chart_reflect (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) (t : ℝ) :
    symmetricAlgebraicEndpointChart law lam s atZero (-t) =
      starRingEnd ℂ (symmetricAlgebraicEndpointChart law lam s atZero t) := by
  apply Complex.ext <;>
    simp [symmetricAlgebraicEndpointChart, symmetricAlgebraicEndpointRadicand,
      symmetricAlgebraicEndpointCoordinate]

/-- On the nonnegative half of the signed chart the original upper arc is
traced with exactly the squared reciprocal parameter. -/
theorem symmetric_algebraic_endpoint_chart_upper (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t^2 ≤ symmetricAlgebraicArcEndpoint law lam s) :
    symmetricAlgebraicEndpointChart law lam s atZero t =
      symmetricAlgebraicArcPoint law lam s (symmetricAlgebraicEndpointCoordinate law lam s atZero t) := by
  let u := symmetricAlgebraicEndpointCoordinate law lam s atZero t
  have hu := (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht).1
  apply Complex.ext
  · rfl
  · change t*Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t) =
      Real.sqrt (symmetricAlgebraicArcRadius law lam s u -
        ((1+u)*symmetricAlgebraicArcRadius law lam s u)^2)
    rw [symmetric_algebraic_arc_height_factorization law hl hls hs hu]
    rw [show u*(symmetricAlgebraicArcEndpoint law lam s-u) =
        t^2*(symmetricAlgebraicArcEndpoint law lam s-t^2)
      from endpoint_coordinate_sq law lam s atZero t]
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
    rfl

theorem symmetric_algebraic_endpoint_chart_trace (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      symmetricAlgebraicEndpointChart law lam s atZero t ∈ symmetricAlgebraicReflectedBoundary law lam s := by
  have ht : (0 : ℝ)^2 < symmetricAlgebraicArcEndpoint law lam s := by
    simpa using symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hT : ∀ᶠ t : ℝ in 𝓝 0, t^2 < symmetricAlgebraicArcEndpoint law lam s :=
    (continuousAt_id.pow 2).eventually_lt continuousAt_const ht
  filter_upwards [hT] with t ht
  by_cases h : 0 ≤ t
  · exact Or.inl ⟨_, symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le,
      (symmetric_algebraic_endpoint_chart_upper law hl hls hs atZero h ht.le).symm⟩
  · have ht' : (-t)^2 ≤ symmetricAlgebraicArcEndpoint law lam s := by simpa using ht.le
    have hEq := symmetric_algebraic_endpoint_chart_upper law hl hls hs atZero
      (neg_nonneg.mpr (le_of_not_ge h)) ht'
    refine Or.inr ⟨_, ⟨_, symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht', hEq.symm⟩, ?_⟩
    simpa using (symmetric_algebraic_endpoint_chart_reflect law lam s atZero (-t)).symm

theorem symmetric_algebraic_endpoint_kappa_odd (law : ArrivalLaw) (lam s : ℝ)
    (atZero : Bool) : Function.Odd (symmetricAlgebraicEndpointKappa law lam s atZero) := by
  intro t
  simp [symmetricAlgebraicEndpointKappa, symmetricAlgebraicEndpointRadicand,
    symmetricAlgebraicEndpointCoordinate]

/-- The endpoint extension is analytic, takes value zero, and agrees with
the signed oblique coefficient off the endpoint. -/
theorem symmetric_algebraic_endpoint_kappa_regular (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    let κ := symmetricAlgebraicEndpointKappa law lam s atZero
    AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
      let u := symmetricAlgebraicEndpointCoordinate law lam s atZero t
      let z := symmetricAlgebraicEndpointChart law lam s atZero t
      κ t = (z.re-symmetricAlgebraicArcRadius law lam s u)/z.im := by
  let U := symmetricAlgebraicEndpointCoordinate law lam s atZero
  let R := fun t => Real.sqrt (symmetricAlgebraicEndpointRadicand law lam s atZero t)
  have hU : AnalyticAt ℝ U 0 := endpoint_coordinate_analytic law lam s atZero
  have hR : AnalyticAt ℝ R 0 := endpoint_sqrt_analytic law hl hls hs atZero
  have ht : (0 : ℝ)^2 < symmetricAlgebraicArcEndpoint law lam s := by
    simpa using symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hu := (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le).1
  have hR0 : R 0 ≠ 0 := (Real.sqrt_pos.mpr
    (symmetric_algebraic_endpoint_radicand_pos law hl hls hs atZero ht)).ne'
  let J := fun t => if atZero then
    U t*symmetricAlgebraicArcSlope law lam s/symmetricAlgebraicArcDenominator law lam s (U t)
    else symmetricAlgebraicArcRadius law lam s (U t)
  have hJ : AnalyticAt ℝ J 0 := by
    cases atZero
    · exact (symmetric_algebraic_arc_analytic law hl hls hs hu).1.comp hU
    · exact (hU.mul analyticAt_const).div
        ((symmetric_algebraic_arc_denominator_analytic law lam s _).comp hU)
        (symmetric_algebraic_arc_denominator_pos law hl hls hs hu).ne'
  refine ⟨analyticAt_id.mul (hJ.div hR hR0), by simp [symmetricAlgebraicEndpointKappa], ?_⟩
  have hT : ∀ᶠ t : ℝ in 𝓝 0, t^2 < symmetricAlgebraicArcEndpoint law lam s :=
    (continuousAt_id.pow 2).eventually_lt continuousAt_const ht
  filter_upwards [hT] with t ht ht0
  change t*(J t/R t) =
    ((1+U t)*symmetricAlgebraicArcRadius law lam s (U t) -
      symmetricAlgebraicArcRadius law lam s (U t))/(t*R t)
  have h : U t * symmetricAlgebraicArcRadius law lam s (U t) = t^2*J t := by
    cases atZero
    · rfl
    · rw [symmetric_algebraic_arc_radius_factor law hl hls hs]
      simp only [J, U, symmetricAlgebraicEndpointCoordinate, ↓reduceIte, sub_sub_cancel]
      ring
  rw [show (1+U t)*symmetricAlgebraicArcRadius law lam s (U t) -
      symmetricAlgebraicArcRadius law lam s (U t) =
      U t*symmetricAlgebraicArcRadius law lam s (U t) by ring, h]
  have hRt : R t ≠ 0 := (Real.sqrt_pos.mpr
    (symmetric_algebraic_endpoint_radicand_pos law hl hls hs atZero ht)).ne'
  field_simp

open Lean Elab Command in
run_cmd do
  for n in [``symmetricAlgebraicEndpointCoordinate, ``symmetricAlgebraicEndpointRadicand,
      ``symmetricAlgebraicEndpointChart, ``symmetricAlgebraicReflectedBoundary,
      ``symmetricAlgebraicEndpointKappa, ``symmetric_algebraic_endpoint_coordinate_mem,
      ``symmetric_algebraic_endpoint_radicand_pos, ``symmetric_algebraic_endpoint_chart_regular,
      ``symmetric_algebraic_endpoint_chart_reflect, ``symmetric_algebraic_endpoint_chart_upper,
      ``symmetric_algebraic_endpoint_chart_trace, ``symmetric_algebraic_endpoint_kappa_odd,
      ``symmetric_algebraic_endpoint_kappa_regular] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
