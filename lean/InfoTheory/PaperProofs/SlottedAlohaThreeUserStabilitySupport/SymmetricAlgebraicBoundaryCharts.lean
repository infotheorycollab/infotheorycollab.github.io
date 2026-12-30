import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicEndpointCharts
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveHolomorphicParameter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Lean.Util.CollectAxioms

/-! Regular local holomorphic parameters for the reflected algebraic
symmetric ALOHA boundaries. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped Topology

theorem symmetric_algebraic_arc_at_one (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    symmetricAlgebraicArcPoint law lam s 0 = 1 := by
  have hq : symmetricAlgebraicArcRadius law lam s 0 = 1 := by
    have hD := (symmetric_algebraic_arc_denominator_pos law hl hls hs
      (show (0 : ℝ) ≤ 0 from le_rfl)).ne'
    cases law <;> norm_num [symmetricAlgebraicArcDenominator] at hD <;>
      simp [symmetricAlgebraicArcRadius, hD]
  apply Complex.ext <;> simp [symmetricAlgebraicArcPoint, hq]

theorem symmetric_algebraic_arc_at_zero (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    symmetricAlgebraicArcPoint law lam s (symmetricAlgebraicArcEndpoint law lam s) = 0 := by
  have hq : symmetricAlgebraicArcRadius law lam s (symmetricAlgebraicArcEndpoint law lam s) = 0 := by
    rw [symmetric_algebraic_arc_radius_factor law hl hls hs]
    simp
  apply Complex.ext <;> simp [symmetricAlgebraicArcPoint, hq]

theorem symmetric_algebraic_arc_continuousOn (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    ContinuousOn (symmetricAlgebraicArcPoint law lam s)
      (Icc 0 (symmetricAlgebraicArcEndpoint law lam s)) := by
  intro u hu
  obtain ⟨hq,hX,_⟩ := symmetric_algebraic_arc_analytic law hl hls hs hu.1
  have hY := Real.continuous_sqrt.continuousAt.comp (hq.sub (hX.pow 2)).continuousAt
  have hRe := Complex.continuous_ofReal.continuousAt.comp hX.continuousAt
  have hIm := Complex.continuous_ofReal.continuousAt.comp hY
  have hI : ContinuousAt (fun _ : ℝ => I) u := continuousAt_const
  have hh := (hRe.add (hIm.mul hI)).continuousWithinAt
    (s := Icc 0 (symmetricAlgebraicArcEndpoint law lam s))
  convert hh using 1
  ext v
  exact (Complex.re_add_im (symmetricAlgebraicArcPoint law lam s v)).symm

theorem symmetric_algebraic_arc_injOn (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    InjOn (symmetricAlgebraicArcPoint law lam s) (Icc 0 (symmetricAlgebraicArcEndpoint law lam s)) := by
  let K := symmetricAlgebraicArcEndpoint law lam s
  let X := symmetricAlgebraicArcPoint law lam s
  have h0 : X 0 = 1 := symmetric_algebraic_arc_at_one law hl hls hs
  have hK : X K = 0 := symmetric_algebraic_arc_at_zero law hl hls hs
  have hcase {u : ℝ} (hu : u ∈ Icc 0 K) : u ∈ Ioo 0 K ∨ u = 0 ∨ u = K := by
    rcases eq_or_lt_of_le hu.1 with he | he
    · exact Or.inr (Or.inl he.symm)
    rcases eq_or_lt_of_le hu.2 with he' | he'
    · exact Or.inr (Or.inr he')
    exact Or.inl ⟨he,he'⟩
  have him {u : ℝ} (hu : u ∈ Ioo 0 K) : 0 < (X u).im :=
    (symmetric_algebraic_arc_kernel law hl hls hs hu).2.1
  have hre {u : ℝ} (hu : u ∈ Ioo 0 K) : ((X u)⁻¹-1).re = u :=
    (symmetric_algebraic_arc_kernel law hl hls hs hu).2.2.2.1
  intro v hv w hw he
  change v ∈ Icc 0 K at hv
  change w ∈ Icc 0 K at hw
  change X v = X w at he
  rcases hcase hv with hv | rfl | rfl <;> rcases hcase hw with hw | rfl | rfl
  · rw [← hre hv, ← hre hw, he]
  · have h := him hv
    simp only [he,h0,Complex.one_im,lt_self_iff_false] at h
  · have h := him hv
    simp only [he,hK,Complex.zero_im,lt_self_iff_false] at h
  · have h := him hw
    simp only [← he,h0,Complex.one_im,lt_self_iff_false] at h
  · rfl
  · rw [h0,hK] at he
    exact (one_ne_zero he).elim
  · have h := him hw
    simp only [← he,hK,Complex.zero_im,lt_self_iff_false] at h
  · rw [h0,hK] at he
    exact (zero_ne_one he).elim
  · rfl

/-- Away from the two endpoints the reciprocal parameter itself is a regular
real analytic coordinate on the algebraic upper arc. -/
theorem symmetric_algebraic_arc_regular (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law lam s)) :
    let z := symmetricAlgebraicArcPoint law lam s
    AnalyticAt ℝ z u ∧ deriv z u ≠ 0 := by
  let z := symmetricAlgebraicArcPoint law lam s
  let q := symmetricAlgebraicArcRadius law lam s
  obtain ⟨hq,hX,_⟩ := symmetric_algebraic_arc_analytic law hl hls hs hu.1.le
  have him := (symmetric_algebraic_arc_kernel law hl hls hs hu).2.1
  have hp : 0 < q u-((1+u)*q u)^2 := by
    change 0 < Real.sqrt (q u-((1+u)*q u)^2) at him
    exact Real.sqrt_pos.mp him
  have hY : AnalyticAt ℝ (fun v => (z v).im) u :=
    (symmetric_algebraic_analyticAt_sqrt hp).comp
      (f := fun v => q v-((1+v)*q v)^2) (hq.sub (hX.pow 2))
  have hz : AnalyticAt ℝ z u := symmetric_algebraic_complex_parameter_analytic hX hY
  refine ⟨hz, ?_⟩
  intro hZero
  have hd : HasDerivAt z 0 u := hZero ▸ hz.differentiableAt.hasDerivAt
  have hR : HasDerivAt (fun v => (z v).re) 0 u := by
    simpa [Function.comp_def] using (reCLM.hasFDerivAt.comp u hd.hasFDerivAt).hasDerivAt
  have hI : HasDerivAt (fun v => (z v).im) 0 u := by
    simpa [Function.comp_def] using (imCLM.hasFDerivAt.comp u hd.hasFDerivAt).hasDerivAt
  have hQ : HasDerivAt (fun v => Complex.normSq (z v)) 0 u := by
    convert (hR.pow 2).add (hI.pow 2) using 1
    · ext v
      rw [Complex.normSq_apply, sq, sq]
      rfl
    · simp
  have hnz : Complex.normSq (z u) ≠ 0 := by
    intro hz0
    have hh := Complex.normSq_eq_zero.mp hz0
    change 0 < (z u).im at him
    rw [hh,Complex.zero_im] at him
    exact (lt_irrefl 0 him).elim
  have hdu : HasDerivAt (fun v => (z v).re / Complex.normSq (z v)-1) 0 u := by
    simpa using (hR.div hQ hnz).sub_const 1
  have hEq : (fun v : ℝ => v) =ᶠ[𝓝 u] fun v => (z v).re / Complex.normSq (z v)-1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    have hh := (symmetric_algebraic_arc_kernel law hl hls hs hv).2.2.2.1
    simpa only [z, Complex.sub_re, Complex.one_re, Complex.inv_re] using hh.symm
  have hdu' := (hdu.congr_of_eventuallyEq hEq).deriv
  change deriv id u = 0 at hdu'
  rw [(hasDerivAt_id u).deriv] at hdu'
  exact one_ne_zero hdu'

private theorem local_arc_image {X : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hX : ContinuousOn X K) (hi : InjOn X K) {t : ℝ} (ht : t ∈ K)
    {V : Set ℝ} (hV : V ∈ 𝓝 t) :
    ∀ᶠ z in 𝓝 (X t), z ∈ X '' K → ∃ s ∈ K ∩ V, X s = z := by
  obtain ⟨U, hUV, hO, htU⟩ := mem_nhds_iff.mp hV
  have hcompact : IsCompact (X '' (K \ U)) :=
    (hK.diff hO).image_of_continuousOn (hX.mono sdiff_subset)
  have hnot : X t ∉ X '' (K \ U) := by
    rintro ⟨s, hs, he⟩
    exact hs.2 ((hi hs.1 ht he).symm ▸ htU)
  filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hnot] with z hz
  rintro ⟨s, hs, rfl⟩
  have hU : s ∈ U := by
    by_contra hsU
    exact hz ⟨s, ⟨hs, hsU⟩, rfl⟩
  exact ⟨s, ⟨hs, hUV hU⟩, rfl⟩

private theorem interior_holomorphic_chart {X : ℝ → ℂ} {l r t : ℝ} {Γ : Set ℂ}
    (ht : t ∈ Ioo l r) (hcont : ContinuousOn X (Icc l r)) (hinj : InjOn X (Icc l r))
    (hAn : AnalyticAt ℝ X t) (hD : deriv X t ≠ 0) (hΓ : X '' Icc l r ⊆ Γ)
    (hsep : ∀ᶠ z in 𝓝 (X t), z ∈ Γ → z ∈ X '' Icc l r) :
    ∃ p : Params3.HolomorphicBoundaryParameter Γ (X t),
      p.t = t ∧ ∀ᶠ s : ℝ in 𝓝 t, p.f (s : ℂ) = X s := by
  obtain ⟨F, hF, hEq, hFD⟩ := aloha_real_analytic_complexification hAn
  refine ⟨⟨t, F, hF, hFD.symm ▸ hD, hEq.self_of_nhds, ?_, ?_⟩, rfl, hEq⟩
  · filter_upwards [hEq, isOpen_Ioo.mem_nhds ht] with s hs hsl
    exact hΓ ⟨s, ⟨hsl.1.le, hsl.2.le⟩, hs.symm⟩
  · intro V hV
    have hm : V ∩ {s : ℝ | F (s : ℂ) = X s} ∈ 𝓝 t := inter_mem hV hEq
    filter_upwards [hsep, local_arc_image isCompact_Icc hcont hinj
      (show t ∈ Icc l r from ⟨ht.1.le, ht.2.le⟩) hm] with z hsep' hnear hz
    obtain ⟨s, ⟨_, hsV, hsEq⟩, hs⟩ := hnear (hsep' hz)
    exact ⟨s, hsV, hsEq.trans hs⟩

theorem symmetric_algebraic_endpoint_holomorphic_chart (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) (atZero : Bool) :
    ∃ p : Params3.HolomorphicBoundaryParameter (symmetricAlgebraicReflectedBoundary law lam s)
      (symmetricAlgebraicArcPoint law lam s (symmetricAlgebraicEndpointCoordinate law lam s atZero 0)),
      p.t = 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, p.f (t : ℂ) = symmetricAlgebraicEndpointChart law lam s atZero t := by
  let X := symmetricAlgebraicArcPoint law lam s
  let Z := symmetricAlgebraicEndpointChart law lam s atZero
  let U := symmetricAlgebraicEndpointCoordinate law lam s atZero
  let K := symmetricAlgebraicArcEndpoint law lam s
  let e := U 0
  let R := fun u : ℝ => Real.sqrt (if atZero then K-u else u)
  have hK := symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have ht0 : (0 : ℝ)^2 ≤ K := by simpa using hK.le
  have he := symmetric_algebraic_endpoint_coordinate_mem law lam s atZero ht0
  have hZe : Z 0 = X e :=
    symmetric_algebraic_endpoint_chart_upper law hl hls hs atZero le_rfl ht0
  have hConj : starRingEnd ℂ (X e) = X e := by
    rw [← hZe, ← symmetric_algebraic_endpoint_chart_reflect law lam s atZero 0, neg_zero]
  have hR0 : R e = 0 := by cases atZero <;> simp [R,e,U,K,symmetricAlgebraicEndpointCoordinate]
  have hRc : Continuous R := by
    cases atZero
    · exact Real.continuous_sqrt
    · exact Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hRx {u : ℝ} (hu : u ∈ Icc 0 K) : Z (R u) = X u := by
    have heR : (R u)^2 = if atZero then K-u else u := by
      apply Real.sq_sqrt
      cases atZero
      · exact hu.1
      · exact sub_nonneg.mpr hu.2
    have hRt : (R u)^2 ≤ K := by
      rw [heR]
      cases atZero
      · exact hu.2
      · exact sub_le_self _ hu.1
    have hUr : U (R u) = u := by
      cases atZero <;> simp [U,K,symmetricAlgebraicEndpointCoordinate,heR]
    exact (symmetric_algebraic_endpoint_chart_upper law hl hls hs atZero
      (Real.sqrt_nonneg _) hRt).trans (congrArg X hUr)
  obtain ⟨hZ,hZd,_⟩ := symmetric_algebraic_endpoint_chart_regular law hl hls hs atZero
  obtain ⟨F,hF,hEq,hFd⟩ := aloha_real_analytic_complexification hZ
  refine ⟨⟨0, F, hF, hFd.symm ▸ hZd, hEq.self_of_nhds.trans hZe, ?_, ?_⟩, rfl, hEq⟩
  · filter_upwards [hEq, symmetric_algebraic_endpoint_chart_trace law hl hls hs atZero] with t ht h
    rwa [ht]
  · intro V hV
    let W := V ∩ {t : ℝ | F (t : ℂ) = Z t}
    let S := {u : ℝ | R u ∈ W ∧ -R u ∈ W}
    have hW : W ∈ 𝓝 (0 : ℝ) := inter_mem hV hEq
    have hpos : Tendsto R (𝓝 e) (𝓝 (0 : ℝ)) := by
      rw [← hR0]
      exact hRc.continuousAt
    have hneg : Tendsto (fun u => -R u) (𝓝 e) (𝓝 (0 : ℝ)) := by
      simpa using hpos.neg
    have hPlus : ∀ᶠ u in 𝓝 e, R u ∈ W := hpos hW
    have hMinus : ∀ᶠ u in 𝓝 e, -R u ∈ W := hneg hW
    have hS : S ∈ 𝓝 e := hPlus.and hMinus
    have hNear := local_arc_image isCompact_Icc
      (symmetric_algebraic_arc_continuousOn law hl hls hs)
      (symmetric_algebraic_arc_injOn law hl hls hs) he hS
    have hDown : ∀ᶠ w in 𝓝 (X e), starRingEnd ℂ w ∈ X '' Icc 0 K →
        ∃ u ∈ Icc 0 K ∩ S, X u = starRingEnd ℂ w :=
      (Complex.continuous_conj.continuousAt (x := X e)).tendsto.eventually
        (by rw [hConj]; exact hNear)
    filter_upwards [hNear,hDown] with w hUp hDown hΓ
    rcases hΓ with hUpperMem | ⟨v,hv,rfl⟩
    · obtain ⟨u, ⟨huI, huS⟩, hXu⟩ := hUp hUpperMem
      exact ⟨R u, huS.1.1, huS.1.2.trans ((hRx huI).trans hXu)⟩
    · obtain ⟨u, ⟨huI,huS⟩, hXu⟩ := hDown (by simpa using hv)
      refine ⟨-R u, huS.2.1, huS.2.2.trans ?_⟩
      calc
        Z (-R u) = starRingEnd ℂ (Z (R u)) :=
          symmetric_algebraic_endpoint_chart_reflect law lam s atZero (R u)
        _ = _ := by rw [hRx huI, hXu]; simp

/-- The holomorphic charts on either open half of the reflected contour
have the original parameter and trace. -/
theorem symmetric_algebraic_interior_holomorphic_chart (law : ArrivalLaw) {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law lam s)) (lower : Bool) :
    let X := fun v => if lower then starRingEnd ℂ (symmetricAlgebraicArcPoint law lam s v)
      else symmetricAlgebraicArcPoint law lam s v
    ∃ p : Params3.HolomorphicBoundaryParameter (symmetricAlgebraicReflectedBoundary law lam s) (X u),
      p.t = u ∧ ∀ᶠ v : ℝ in 𝓝 u, p.f (v : ℂ) = X v := by
  let Γ := symmetricAlgebraicReflectedBoundary law lam s
  let X := symmetricAlgebraicArcPoint law lam s
  let Y : ℝ → ℂ := fun v => starRingEnd ℂ (X v)
  let K := symmetricAlgebraicArcEndpoint law lam s
  have hcont := symmetric_algebraic_arc_continuousOn law hl hls hs
  have hinj := symmetric_algebraic_arc_injOn law hl hls hs
  obtain ⟨ha,hd⟩ := symmetric_algebraic_arc_regular law hl hls hs hu
  cases lower
  · refine interior_holomorphic_chart hu hcont hinj ha hd (fun _ h => Or.inl h) ?_
    have hP : 0 < (X u).im := (symmetric_algebraic_arc_kernel law hl hls hs hu).2.1
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt hP] with z hz hΓ
    rcases hΓ with h | ⟨w,⟨v,_,rfl⟩,rfl⟩
    · exact h
    · rw [Complex.conj_im] at hz
      exact (not_lt_of_ge (neg_nonpos.mpr (Real.sqrt_nonneg _)) hz).elim
  · have hYcont : ContinuousOn Y (Icc 0 K) := Complex.continuous_conj.comp_continuousOn hcont
    have hYinj : InjOn Y (Icc 0 K) := fun _ hv _ hw he => hinj hv hw
      (by simpa [Y] using congrArg (starRingEnd ℂ) he)
    have hYimage : Y '' Icc 0 K = (starRingEnd ℂ) '' (X '' Icc 0 K) :=
      (Set.image_image (starRingEnd ℂ) X _).symm
    have haY : AnalyticAt ℝ Y u := (conjCLE.toContinuousLinearMap.analyticAt _).comp ha
    have hDY : deriv Y u = starRingEnd ℂ (deriv X u) := by
      simpa only [Y, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply] using
        ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp u
          ha.differentiableAt.hasDerivAt.hasFDerivAt).hasDerivAt).deriv
    have hdY : deriv Y u ≠ 0 := by
      rw [hDY]
      intro h
      exact hd (by simpa using congrArg (starRingEnd ℂ) h)
    refine interior_holomorphic_chart hu hYcont hYinj haY hdY (fun _ h => Or.inr (hYimage ▸ h)) ?_
    have hN : (Y u).im < 0 := by
      simp only [Y, Complex.conj_im, neg_lt_zero]
      exact (symmetric_algebraic_arc_kernel law hl hls hs hu).2.1
    filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const hN] with z hz hΓ
    rcases hΓ with ⟨v,_,rfl⟩ | h
    · exact (not_lt_of_ge (Real.sqrt_nonneg _) hz).elim
    · exact hYimage.symm ▸ h

/-- Every point of the reflected algebraic contour has a regular local
holomorphic parametrization whose real trace covers the boundary nearby. -/
theorem symmetric_algebraic_holomorphic_boundary_parameters (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    ∀ z ∈ symmetricAlgebraicReflectedBoundary law lam s,
      Nonempty (Params3.HolomorphicBoundaryParameter (symmetricAlgebraicReflectedBoundary law lam s) z) := by
  let X := symmetricAlgebraicArcPoint law lam s
  let K := symmetricAlgebraicArcEndpoint law lam s
  have hEnd0 : Nonempty (Params3.HolomorphicBoundaryParameter (symmetricAlgebraicReflectedBoundary law lam s)
      (X 0)) := by
    obtain ⟨p, _, _⟩ := symmetric_algebraic_endpoint_holomorphic_chart law hl hls hs false
    simpa [X,symmetricAlgebraicEndpointCoordinate] using Nonempty.intro p
  have hEndK : Nonempty (Params3.HolomorphicBoundaryParameter (symmetricAlgebraicReflectedBoundary law lam s)
      (X K)) := by
    obtain ⟨p, _, _⟩ := symmetric_algebraic_endpoint_holomorphic_chart law hl hls hs true
    simpa [X,K,symmetricAlgebraicEndpointCoordinate] using Nonempty.intro p
  have hcase {u : ℝ} (hu : u ∈ Icc 0 K) : u ∈ Ioo 0 K ∨ u = 0 ∨ u = K := by
    rcases eq_or_lt_of_le hu.1 with he | he
    · exact Or.inr (Or.inl he.symm)
    rcases eq_or_lt_of_le hu.2 with he' | he'
    · exact Or.inr (Or.inr he')
    exact Or.inl ⟨he,he'⟩
  intro z hz
  change z ∈ X '' Icc 0 K ∪ (starRingEnd ℂ) '' (X '' Icc 0 K) at hz
  rcases hz with ⟨u,hu,rfl⟩ | ⟨w,⟨u,hu,rfl⟩,rfl⟩
  · rcases hcase hu with hu | rfl | rfl
    · obtain ⟨p, _, _⟩ := symmetric_algebraic_interior_holomorphic_chart law hl hls hs hu false
      exact ⟨p⟩
    · exact hEnd0
    · exact hEndK
  · rcases hcase hu with hu | rfl | rfl
    · obtain ⟨p, _, _⟩ := symmetric_algebraic_interior_holomorphic_chart law hl hls hs hu true
      exact ⟨p⟩
    · simpa [X,symmetric_algebraic_arc_at_one law hl hls hs] using hEnd0
    · simpa [X,K,symmetric_algebraic_arc_at_zero law hl hls hs] using hEndK

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_algebraic_arc_at_one, ``symmetric_algebraic_arc_at_zero,
      ``symmetric_algebraic_arc_continuousOn, ``symmetric_algebraic_arc_injOn,
      ``symmetric_algebraic_arc_regular, ``symmetric_algebraic_endpoint_holomorphic_chart,
      ``symmetric_algebraic_interior_holomorphic_chart,
      ``symmetric_algebraic_holomorphic_boundary_parameters] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
