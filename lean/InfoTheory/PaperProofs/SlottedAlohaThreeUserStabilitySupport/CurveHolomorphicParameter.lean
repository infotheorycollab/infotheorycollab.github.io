import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAsymmetricGeometry
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.RealAnalyticComplexification
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Local holomorphic parametrizations of the actual asymmetric
boundary, including its two real endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

/-- A regular holomorphic coordinate whose real trace is locally the
given curve. The neighborhood condition gives the reverse inclusion
with a parameter in any prescribed neighborhood. -/
structure HolomorphicBoundaryParameter (Γ : Set ℂ) (z : ℂ) where
  t : ℝ
  f : ℂ → ℂ
  analyticAt : AnalyticAt ℂ f (t : ℂ)
  deriv_ne : deriv f (t : ℂ) ≠ 0
  value : f (t : ℂ) = z
  real_trace : ∀ᶠ s : ℝ in 𝓝 t, f (s : ℂ) ∈ Γ
  parameter_near : ∀ V : Set ℝ, V ∈ 𝓝 t →
    ∀ᶠ w in 𝓝 z, w ∈ Γ → ∃ s ∈ V, f (s : ℂ) = w

private theorem local_image_parameter {X : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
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

private theorem complex_parameter_analytic {f : ℝ → ℂ} {t : ℝ}
    (hRe : AnalyticAt ℝ (fun s => (f s).re) t)
    (hIm : AnalyticAt ℝ (fun s => (f s).im) t) : AnalyticAt ℝ f t := by
  have hre : AnalyticAt ℝ (fun s => ((f s).re : ℂ)) t := (ofRealCLM.analyticAt _).comp hRe
  have him : AnalyticAt ℝ (fun s => ((f s).im : ℂ)) t := (ofRealCLM.analyticAt _).comp hIm
  exact (hre.add (him.mul analyticAt_const)).congr (Eventually.of_forall fun s => Complex.re_add_im (f s))

private theorem deriv_ne_of_normSq_deriv_pos {f : ℝ → ℂ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (h : 0 < deriv (fun s => Complex.normSq (f s)) t) :
    deriv f t ≠ 0 := by
  intro hz
  have hd : HasDerivAt f 0 t := hz ▸ hf.differentiableAt.hasDerivAt
  have hR : HasDerivAt (fun s => (f s).re) 0 t := by
    simpa [Function.comp_def] using (reCLM.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt
  have hI : HasDerivAt (fun s => (f s).im) 0 t := by
    simpa [Function.comp_def] using (imCLM.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt
  have he : HasDerivAt (fun s => Complex.normSq (f s)) 0 t := by
    convert (hR.pow 2).add (hI.pow 2) using 1
    · ext s
      rw [Complex.normSq_apply, sq, sq] <;> rfl
    · simp
  rw [he.deriv] at h
  exact lt_irrefl 0 h

private theorem half_arc_parameter {X : ℝ → ℂ} {l r t : ℝ}
    (ht : t ∈ Ioo l r)
    (hcont : ContinuousOn X (Icc l r)) (hinj : InjOn X (Icc l r))
    (hAn : AnalyticAt ℝ X t) (hD : deriv X t ≠ 0)
    (hsep : ∀ᶠ z in 𝓝 (X t), z ∈ X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r) →
      z ∈ X '' Icc l r) :
    Nonempty (HolomorphicBoundaryParameter
      (X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r)) (X t)) := by
  obtain ⟨F, hF, hEq, hFD⟩ := aloha_real_analytic_complexification hAn
  refine ⟨⟨t, F, hF, hFD.symm ▸ hD, hEq.self_of_nhds, ?_, ?_⟩⟩
  · filter_upwards [hEq, isOpen_Ioo.mem_nhds ht] with s hs hsl
    exact Or.inl ⟨s, ⟨hsl.1.le, hsl.2.le⟩, hs.symm⟩
  · intro V hV
    have hm : V ∩ {s : ℝ | F (s : ℂ) = X s} ∈ 𝓝 t := inter_mem hV hEq
    filter_upwards [hsep, local_image_parameter isCompact_Icc hcont hinj
      (show t ∈ Icc l r from ⟨ht.1.le, ht.2.le⟩) hm] with z hsep' hnear hz
    obtain ⟨s, ⟨_, hsV, hsEq⟩, hs⟩ := hnear (hsep' hz)
    exact ⟨s, hsV, hsEq.trans hs⟩

private theorem real_endpoint_parameter {X : ℝ → ℂ} {l r t : ℝ}
    (ht : t ∈ Icc l r) (him : (X t).im = 0)
    (hcont : ContinuousOn X (Icc l r)) (hinj : InjOn X (Icc l r))
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = (X t).re)
    (hgNear : ∀ᶠ y in 𝓝 t, y ∈ Icc l r → (X y).re = g (X y).im ∧
      (X y).re = g (-(X y).im))
    (hgImage : ∀ᶠ w in 𝓝 (0 : ℝ), ∃ y ∈ Icc l r, (X y).re = g w ∧ (X y).im = |w|) :
    Nonempty (HolomorphicBoundaryParameter
      (X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r)) (X t)) := by
  let Y := fun w : ℝ => (g w : ℂ) + (w : ℂ) * I
  have hYa : AnalyticAt ℝ Y 0 := ((ofRealCLM.analyticAt _).comp hg).add
    ((ofRealCLM.analyticAt _).mul analyticAt_const)
  have hYD : deriv Y 0 ≠ 0 := by
    have hd := (hg.differentiableAt.hasDerivAt.ofReal_comp).add
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I)
    rw [show deriv Y 0 = ((deriv g 0 : ℝ) : ℂ) + (1 : ℂ) * I from hd.deriv]
    intro hz
    have hh := congrArg Complex.im hz
    simp at hh
  obtain ⟨F, hF, hEq, hFD⟩ := aloha_real_analytic_complexification hYa
  have hF0 : F ((0 : ℝ) : ℂ) = X t := by
    rw [hEq.self_of_nhds]
    exact Complex.ext (by simp [Y, hg0]) (by simp [Y, him])
  refine ⟨⟨0, F, hF, hFD.symm ▸ hYD, hF0, ?_, ?_⟩⟩
  · filter_upwards [hEq, hgImage] with w hw ⟨y, hy, hyRe, hyIm⟩
    by_cases hs : 0 ≤ w
    · left
      refine ⟨y, hy, ?_⟩
      rw [hw]
      exact Complex.ext (by simpa [Y, Complex.add_re, Complex.mul_re] using hyRe)
        (by simpa [Y, Complex.add_im, Complex.mul_im, abs_of_nonneg hs] using hyIm)
    · right
      refine ⟨X y, ⟨y, hy, rfl⟩, ?_⟩
      rw [hw]
      exact Complex.ext (by simpa [Y, Complex.add_re, Complex.mul_re] using hyRe)
        (by simpa [Y, Complex.add_im, Complex.mul_im, abs_of_neg (lt_of_not_ge hs)] using congrArg Neg.neg hyIm)
  · intro V hV
    have hconj : conj (X t) = X t := Complex.ext (by simp) (by simp [him])
    have hVim : ∀ᶠ z in 𝓝 (X t), z.im ∈ V ∩ {s : ℝ | F (s : ℂ) = Y s} := by
      have hT : Tendsto Complex.im (𝓝 (X t)) (𝓝 (0 : ℝ)) := by
        rw [← him]
        exact Complex.continuous_im.continuousAt
      exact hT (inter_mem hV hEq)
    have hUp := local_image_parameter isCompact_Icc hcont hinj ht hgNear
    have hDown : ∀ᶠ z in 𝓝 (X t), conj z ∈ X '' Icc l r →
        ∃ s ∈ Icc l r ∩ {y | y ∈ Icc l r → (X y).re = g (X y).im ∧
          (X y).re = g (-(X y).im)}, X s = conj z := by
      exact (Complex.continuous_conj.continuousAt (x := X t)).tendsto.eventually (by
        rw [hconj]
        exact hUp)
    filter_upwards [hVim, hUp, hDown] with z ⟨hVz, hEqz⟩ hU hD hΓ
    refine ⟨z.im, hVz, ?_⟩
    rw [hEqz]
    apply Complex.ext
    · change (Y z.im).re = z.re
      have hz : (Y z.im).re = g z.im := by simp [Y, Complex.add_re, Complex.mul_re]
      rw [hz]
      rcases hΓ with hu | ⟨w, hw, he⟩
      · obtain ⟨s, ⟨hs, hg⟩, rfl⟩ := hU hu
        exact (hg hs).1.symm
      · have hc : conj z ∈ X '' Icc l r := by rw [← he]; simpa using hw
        obtain ⟨s, ⟨hs, hg⟩, hsZ⟩ := hD hc
        simpa [hsZ] using (hg hs).2.symm
    · simp [Y, Complex.add_im, Complex.mul_im]

/-- Regular holomorphic boundary parameters together with the ordered
discriminant roots and radius data of the same asymmetric domain. -/
theorem lemma1_asymmetric_holomorphic_boundary_parameters_with_geometry {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) ∧
      ∃ C : RadialContour,
        P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ) ∧
        P.xPlusCurve law r = (C.outer : ℂ) ∧
        1 < C.outer ∧ C.outer < P.xEq law ∧
        (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) ∧
        IsSimplyConnected C.interiorSet ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        ∀ z ∈ frontier C.interiorSet, Nonempty (HolomorphicBoundaryParameter (frontier C.interiorSet) z) := by
  obtain ⟨_, _, _, _, _, l, r, hl, hlr, hr, hDl, hDr, hneg, _, hmono, hReg, hEnds,
    C, hLeft, hRight, _, hOuterOne, hOuterEq, hPhi, _, hSimply, _, _, hF, _, _, _⟩ :=
    aloha_lemma1_asymmetric_curve_geometry hB1 law
  let X := P.xPlusCurve law
  let Y := fun y : ℝ => conj (X y)
  let K := Icc l r
  let Γ := X '' K ∪ (starRingEnd ℂ) '' (X '' K)
  have hr1 := hr.trans_le (yMax_le_one law)
  have hXcont := xPlusCurve_continuousOn hB1 law hl hr1.le
  have hYcont : ContinuousOn Y K := Complex.continuous_conj.comp_continuousOn hXcont
  have hXi : InjOn X K := fun _ hs _ ht he => hmono.injOn hs ht (congrArg Complex.normSq he)
  have hYi : InjOn Y K := fun _ hs _ ht he => hXi hs ht
    (by simpa [Y] using congrArg (starRingEnd ℂ) he)
  have hΓY : Γ = Y '' K ∪ (starRingEnd ℂ) '' (Y '' K) := by
    have hYim : Y '' K = (starRingEnd ℂ) '' (X '' K) :=
      (Set.image_image (starRingEnd ℂ) X K).symm
    have hYYim : (starRingEnd ℂ) '' (Y '' K) = X '' K := by
      rw [Set.image_image]
      simp [Y, Function.comp_def]
    rw [hYYim, hYim, union_comm] <;> rfl
  have hImPos (y : ℝ) (hy : y ∈ Ioo l r) : 0 < (X y).im :=
    (thm2_kernel_upper_arc hB1 law (hl.trans hy.1) (hy.2.trans hr1)
      ((hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy)).1
  have hImZero (y : ℝ) (hy : y = l ∨ y = r) : (X y).im = 0 := by
    rcases hy with rfl | rfl
    · simp [X, xPlusCurve, hDl]
    · simp [X, xPlusCurve, hDr]
  have hImNonneg (y : ℝ) (hy : y ∈ K) : 0 ≤ (X y).im := by
    rcases eq_or_lt_of_le hy.1 with he | he
    · exact (hImZero _ (Or.inl he.symm)).ge
    rcases eq_or_lt_of_le hy.2 with he' | he'
    · exact (hImZero _ (Or.inr he')).ge
    exact (hImPos _ ⟨he, he'⟩).le
  have hEnd (y : ℝ) (hy : y ∈ K) (he : y = l ∨ y = r) :
      Nonempty (HolomorphicBoundaryParameter Γ (X y)) := by
    obtain ⟨g, hg, hg0, hgNear, hgImage⟩ := hEnds y he
    exact real_endpoint_parameter hy (hImZero y he) hXcont hXi hg hg0 hgNear hgImage
  have hUpper (y : ℝ) (hy : y ∈ Ioo l r) :
      Nonempty (HolomorphicBoundaryParameter Γ (X y)) := by
    obtain ⟨hRe, hIm, hD⟩ := hReg y hy
    have hAn := complex_parameter_analytic hRe hIm
    refine half_arc_parameter hy hXcont hXi hAn (deriv_ne_of_normSq_deriv_pos hAn hD) ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt (hImPos y hy)]
      with z hz him
    rcases him with h | ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    · exact h
    · rw [Complex.conj_im] at hz
      exact (not_lt_of_ge (neg_nonpos.mpr (hImNonneg v hv)) hz).elim
  have hLower (y : ℝ) (hy : y ∈ Ioo l r) :
      Nonempty (HolomorphicBoundaryParameter Γ (Y y)) := by
    rw [hΓY]
    obtain ⟨hRe, hIm, hD⟩ := hReg y hy
    have hAn : AnalyticAt ℝ X y := complex_parameter_analytic hRe hIm
    have hYAn : AnalyticAt ℝ Y y := (conjCLE.toContinuousLinearMap.analyticAt _).comp hAn
    have hDY : deriv Y y = conj (deriv X y) := by
      simpa only [Y, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply] using
        ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp y
          hAn.differentiableAt.hasDerivAt.hasFDerivAt).hasDerivAt).deriv
    have hYD : deriv Y y ≠ 0 := by
      rw [hDY]
      intro h
      exact deriv_ne_of_normSq_deriv_pos hAn hD (by simpa using congrArg (starRingEnd ℂ) h)
    refine half_arc_parameter hy hYcont hYi hYAn hYD ?_
    have hn : (Y y).im < 0 := by simpa [Y] using neg_neg_of_pos (hImPos y hy)
    filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const hn] with z hz him
    rcases him with h | ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    · exact h
    · have he : conj (Y v) = X v := by simp [Y]
      rw [he] at hz
      exact (not_lt_of_ge (hImNonneg v hv) hz).elim
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hLeft, hRight, hOuterOne,
    hOuterEq, hPhi, hSimply, hF, ?_⟩
  rw [show frontier C.interiorSet = Γ from hF]
  rintro z (⟨y, hy, rfl⟩ | ⟨w, ⟨y, hy, rfl⟩, rfl⟩)
  · rcases eq_or_lt_of_le hy.1 with h | h
    · exact hEnd y hy (Or.inl h.symm)
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · exact hEnd y hy (Or.inr h')
    exact hUpper y ⟨h, h'⟩
  · have he (he : y = l ∨ y = r) : conj (X y) = X y :=
      Complex.ext (by simp) (by simp [hImZero y he])
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [he (Or.inl h.symm)]
      exact hEnd y hy (Or.inl h.symm)
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rw [he (Or.inr h')]
      exact hEnd y hy (Or.inr h')
    exact hLower y ⟨h, h'⟩

/-- Every point of the asymmetric Jordan curve has a regular
holomorphic parameter whose real image is locally the full boundary. -/
theorem lemma1_asymmetric_holomorphic_boundary_parameters {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      ∃ C : RadialContour,
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        ∀ z ∈ frontier C.interiorSet, Nonempty (HolomorphicBoundaryParameter (frontier C.interiorSet) z) := by
  obtain ⟨l, r, hl, hlr, hr, _, _, _, C, _, _, _, _, _, _, hF, hParam⟩ :=
    lemma1_asymmetric_holomorphic_boundary_parameters_with_geometry hB1 law
  exact ⟨l, r, hl, hlr, hr, C, hF, hParam⟩

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_asymmetric_holomorphic_boundary_parameters,
      ``lemma1_asymmetric_holomorphic_boundary_parameters_with_geometry] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
