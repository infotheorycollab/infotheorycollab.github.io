import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicBoundaryCharts
import Lean.Util.CollectAxioms

/-! The actual symmetric algebraic oblique coefficient is the real
trace of a holomorphic function near each point of the reflected curve. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped Topology

/-- The signed oblique coefficient. At the two real boundary points its
value is the removable limit zero. -/
def symmetricAlgebraicBoundaryKappa (z : ℂ) : ℝ :=
  (z.re-z.normSq)/z.im

theorem symmetric_algebraic_boundary_kappa_reflect (z : ℂ) :
    symmetricAlgebraicBoundaryKappa (starRingEnd ℂ z) =
      -symmetricAlgebraicBoundaryKappa z := by
  simp [symmetricAlgebraicBoundaryKappa, Complex.normSq_apply, div_neg_eq_neg_div]

theorem symmetric_algebraic_boundary_kappa_reciprocal {z : ℂ} (hi : z.im ≠ 0) :
    symmetricAlgebraicBoundaryKappa z = (z⁻¹-1).re / (-(z⁻¹-1).im) := by
  have hq : z.normSq ≠ 0 := by
    intro h
    exact hi (by simp [Complex.normSq_eq_zero.mp h])
  rw [symmetricAlgebraicBoundaryKappa, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero, Complex.inv_re, Complex.inv_im]
  field_simp

theorem symmetric_algebraic_boundary_kappa_upper (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law lam s)) :
    let z := symmetricAlgebraicArcPoint law lam s u
    symmetricAlgebraicBoundaryKappa z = u*symmetricAlgebraicArcRadius law lam s u/z.im ∧
      0 < symmetricAlgebraicBoundaryKappa z := by
  let z := symmetricAlgebraicArcPoint law lam s u
  obtain ⟨_,hi,hq,_,he,_⟩ := symmetric_algebraic_arc_kernel law hl hls hs hu
  have hκ := (symmetric_algebraic_boundary_kappa_reciprocal hi.ne').trans he
  have hz : z ≠ 0 := by
    intro hz
    change 0 < z.im at hi
    simp [hz] at hi
  have hqpos := Complex.normSq_pos.mpr hz
  rw [hq] at hqpos
  refine ⟨hκ, ?_⟩
  change 0 < symmetricAlgebraicBoundaryKappa z
  rw [hκ]
  exact div_pos (mul_pos hu.1 hqpos) hi

private theorem extension_of_analytic_boundary_trace {Γ : Set ℂ} {z : ℂ}
    (p : Params3.HolomorphicBoundaryParameter Γ z) {κ : ℂ → ℝ} {r : ℝ → ℝ}
    (hA : AnalyticAt ℝ r p.t)
    (hTrace : ∀ᶠ t : ℝ in 𝓝 p.t, r t = κ (p.f (t : ℂ))) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧ ∀ᶠ w in 𝓝 z, w ∈ Γ → H w = (κ w : ℂ) := by
  obtain ⟨F,hF,hFr,_⟩ := aloha_real_analytic_complexification ((ofRealCLM.analyticAt _).comp hA)
  let t := (p.t : ℂ)
  let R := p.analyticAt.hasStrictDerivAt.localInverse p.f (deriv p.f t) t p.deriv_ne
  have hLeft : ∀ᶠ w in 𝓝 t, R (p.f w) = w :=
    HasStrictDerivAt.eventually_left_inverse p.analyticAt.hasStrictDerivAt p.deriv_ne
  have hRz : R z = t := by rw [← p.value]; exact hLeft.self_of_nhds
  have hRa : AnalyticAt ℂ R z := by
    rw [← p.value]
    exact p.analyticAt.analyticAt_localInverse p.deriv_ne
  have hLr : ∀ᶠ s : ℝ in 𝓝 p.t, R (p.f (s : ℂ)) = (s : ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto hLeft
  let U := {s : ℝ | (R (p.f (s : ℂ)) = (s : ℂ) ∧ F (s : ℂ) = (r s : ℂ)) ∧
      r s = κ (p.f (s : ℂ))}
  have hU : U ∈ 𝓝 p.t := (hLr.and hFr).and hTrace
  refine ⟨F ∘ R, (show AnalyticAt ℂ F (R z) by rwa [hRz]).comp hRa, ?_⟩
  filter_upwards [p.parameter_near U hU] with w hw hΓ
  obtain ⟨s, ⟨⟨hRs,hFs⟩,hκ⟩, rfl⟩ := hw hΓ
  change F (R (p.f (s : ℂ))) = (κ (p.f (s : ℂ)) : ℂ)
  rw [hRs,hFs,hκ]

private theorem interior_kappa_analytic {X : ℝ → ℂ} {u : ℝ}
    (hX : AnalyticAt ℝ X u) (hI : (X u).im ≠ 0) :
    AnalyticAt ℝ (fun v => symmetricAlgebraicBoundaryKappa (X v)) u := by
  have hr : AnalyticAt ℝ (fun v => (X v).re) u := (reCLM.analyticAt _).comp hX
  have hi : AnalyticAt ℝ (fun v => (X v).im) u := (imCLM.analyticAt _).comp hX
  have hq : AnalyticAt ℝ (fun v => (X v).normSq) u := by
    refine ((hr.pow 2).add (hi.pow 2)).congr (Eventually.of_forall fun v => ?_)
    change (X v).re^2+(X v).im^2 = (X v).normSq
    rw [Complex.normSq_apply, sq, sq]
  exact (hr.sub hq).div hi hI

private theorem endpoint_chart_kappa (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    ∀ᶠ t : ℝ in 𝓝 0, symmetricAlgebraicEndpointKappa law lam s atZero t =
      symmetricAlgebraicBoundaryKappa (symmetricAlgebraicEndpointChart law lam s atZero t) := by
  let Z := symmetricAlgebraicEndpointChart law lam s atZero
  let U := symmetricAlgebraicEndpointCoordinate law lam s atZero
  let q := symmetricAlgebraicArcRadius law lam s
  let K := symmetricAlgebraicArcEndpoint law lam s
  let R := symmetricAlgebraicEndpointRadicand law lam s atZero
  have h0 : (0 : ℝ)^2 < K := by simpa using symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hN : ∀ᶠ t : ℝ in 𝓝 0, t^2 < K := (continuousAt_id.pow 2).eventually_lt continuousAt_const h0
  obtain ⟨_,hκ0,hκ⟩ := symmetric_algebraic_endpoint_kappa_regular law hl hls hs atZero
  filter_upwards [hN,hκ] with t ht hκt
  by_cases ht0 : t = 0
  · subst t
    rw [hκ0]
    simp [symmetricAlgebraicBoundaryKappa, symmetricAlgebraicEndpointChart]
  have hu := (symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht.le).1
  have hR := symmetric_algebraic_endpoint_radicand_pos law hl hls hs atZero ht
  have hF := symmetric_algebraic_arc_height_factorization law hl hls hs hu
  have he : U t*(K-U t) = t^2*(K-t^2) := by
    cases atZero <;> simp [U, K, symmetricAlgebraicEndpointCoordinate, mul_comm]
  have hi : (Z t).im^2 = q (U t)-((1+U t)*q (U t))^2 := by
    change (t*Real.sqrt (R t))^2 = q (U t)-((1+U t)*q (U t))^2
    rw [mul_pow, Real.sq_sqrt hR.le, hF]
    change t^2*((K-t^2)*symmetricAlgebraicArcHeightFactor law lam s (U t)) =
      U t*(K-U t)*symmetricAlgebraicArcHeightFactor law lam s (U t)
    rw [he, mul_assoc]
  have hq : (Z t).normSq = q (U t) := by
    rw [Complex.normSq_apply, ← pow_two, ← pow_two, hi]
    change ((1+U t)*q (U t))^2+(q (U t)-((1+U t)*q (U t))^2) = q (U t)
    ring
  change symmetricAlgebraicEndpointKappa law lam s atZero t =
    ((Z t).re-(Z t).normSq)/(Z t).im
  rw [hq]
  exact hκt ht0

/-- At every point of either reflected algebraic contour, the actual
signed oblique coefficient has a local holomorphic extension. -/
theorem symmetric_algebraic_boundary_kappa_holomorphic (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    ∀ z ∈ symmetricAlgebraicReflectedBoundary law lam s,
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧ ∀ᶠ w in 𝓝 z,
        w ∈ symmetricAlgebraicReflectedBoundary law lam s → H w = (symmetricAlgebraicBoundaryKappa w : ℂ) := by
  let Γ := symmetricAlgebraicReflectedBoundary law lam s
  let X := symmetricAlgebraicArcPoint law lam s
  let K := symmetricAlgebraicArcEndpoint law lam s
  let κ := symmetricAlgebraicBoundaryKappa
  let P := fun z : ℂ => ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧
    ∀ᶠ w in 𝓝 z, w ∈ Γ → H w = (κ w : ℂ)
  have hInterior {u : ℝ} (hu : u ∈ Ioo 0 K) (lower : Bool) :
      P (if lower then starRingEnd ℂ (X u) else X u) := by
    let Y := fun v => if lower then starRingEnd ℂ (X v) else X v
    have hX := (symmetric_algebraic_arc_regular law hl hls hs hu).1
    have hI : 0 < (X u).im := (symmetric_algebraic_arc_kernel law hl hls hs hu).2.1
    have hY : AnalyticAt ℝ Y u := by
      cases lower
      · exact hX
      · exact (conjCLE.toContinuousLinearMap.analyticAt _).comp hX
    have hYI : (Y u).im ≠ 0 := by
      cases lower
      · exact hI.ne'
      · simpa [Y, Complex.conj_im] using hI.ne'
    obtain ⟨p,hpt,htr⟩ := symmetric_algebraic_interior_holomorphic_chart law hl hls hs hu lower
    refine extension_of_analytic_boundary_trace p
      (r := fun v => κ (Y v)) (hpt.symm ▸ interior_kappa_analytic hY hYI) ?_
    rw [hpt]
    filter_upwards [htr] with t ht
    change κ (Y t) = κ (p.f (t : ℂ))
    rw [ht]
  have hEnd (atZero : Bool) : P (X (symmetricAlgebraicEndpointCoordinate law lam s atZero 0)) := by
    obtain ⟨p,hpt,htr⟩ := symmetric_algebraic_endpoint_holomorphic_chart law hl hls hs atZero
    refine extension_of_analytic_boundary_trace p (hpt.symm ▸
      (symmetric_algebraic_endpoint_kappa_regular law hl hls hs atZero).1) ?_
    rw [hpt]
    filter_upwards [htr, endpoint_chart_kappa law hl hls hs atZero] with t ht hκ
    rwa [ht]
  have h0 : P (X 0) := by simpa [symmetricAlgebraicEndpointCoordinate] using hEnd false
  have hK : P (X K) := by simpa [K,symmetricAlgebraicEndpointCoordinate] using hEnd true
  have hcase {u : ℝ} (hu : u ∈ Icc 0 K) : u ∈ Ioo 0 K ∨ u = 0 ∨ u = K := by
    rcases eq_or_lt_of_le hu.1 with he | he
    · exact Or.inr (Or.inl he.symm)
    rcases eq_or_lt_of_le hu.2 with he' | he'
    · exact Or.inr (Or.inr he')
    exact Or.inl ⟨he,he'⟩
  intro z hz
  change P z
  change z ∈ X '' Icc 0 K ∪ (starRingEnd ℂ) '' (X '' Icc 0 K) at hz
  rcases hz with ⟨u,hu,rfl⟩ | ⟨w,⟨u,hu,rfl⟩,rfl⟩
  · rcases hcase hu with hu | rfl | rfl
    · exact hInterior hu false
    · exact h0
    · exact hK
  · rcases hcase hu with hu | rfl | rfl
    · exact hInterior hu true
    · simpa [X,symmetric_algebraic_arc_at_one law hl hls hs] using h0
    · simpa [X,K,symmetric_algebraic_arc_at_zero law hl hls hs] using hK

open Lean Elab Command in
run_cmd do
  for n in [``symmetricAlgebraicBoundaryKappa, ``symmetric_algebraic_boundary_kappa_reflect,
      ``symmetric_algebraic_boundary_kappa_reciprocal, ``symmetric_algebraic_boundary_kappa_upper,
      ``symmetric_algebraic_boundary_kappa_holomorphic] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
