import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveHolomorphicParameter
import Mathlib.Analysis.Complex.Convex

/-! A local regular holomorphic boundary parameter separates the two
sides of the straightened curve. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

/-- A full holomorphic straightening chart with positive imaginary side
mapped to the open domain. -/
structure HolomorphicBoundaryStraightening (Ω : Set ℂ) (z : ℂ) where
  r : ℝ
  radius_pos : 0 < r
  f : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ f (ball 0 r)
  value : f 0 = z
  deriv_ne : deriv f 0 ≠ 0
  inside : MapsTo f (ball 0 r ∩ {w | 0 < w.im}) Ω
  outside : MapsTo f (ball 0 r ∩ {w | w.im < 0}) (closure Ω)ᶜ
  on_boundary : MapsTo f (ball 0 r ∩ {w | w.im = 0}) (frontier Ω)

/-- An embedded holomorphic boundary parameter is a straightening
coordinate once both local sides accumulate at its base point. -/
theorem HolomorphicBoundaryParameter.straighten {Ω : Set ℂ} {z : ℂ}
    (p : HolomorphicBoundaryParameter (frontier Ω) z)
    (hΩ : IsOpen Ω) (hz : z ∈ frontier Ω) (hzExt : z ∈ closure (closure Ω)ᶜ) :
    Nonempty (HolomorphicBoundaryStraightening Ω z) := by
  let t : ℂ := p.t
  let f := p.f
  let d := deriv f t
  have hA : AnalyticAt ℂ f t := p.analyticAt
  have hne : d ≠ 0 := p.deriv_ne
  have hv : f t = z := p.value
  let g := hA.hasStrictDerivAt.localInverse f d t hne
  have hleft : ∀ᶠ w in 𝓝 t, g (f w) = w :=
    HasStrictDerivAt.eventually_left_inverse hA.hasStrictDerivAt hne
  have hright : ∀ᶠ w in 𝓝 z, f (g w) = w := by
    rw [← hv]
    exact HasStrictDerivAt.eventually_right_inverse hA.hasStrictDerivAt hne
  have hg : g z = t := by rw [← hv]; exact hleft.self_of_nhds
  have hgA : AnalyticAt ℂ g z := by rw [← hv]; exact hA.analyticAt_localInverse hne
  let V : Set ℝ := {s | g (f (s : ℂ)) = (s : ℂ)}
  have hV : V ∈ 𝓝 p.t := Complex.continuous_ofReal.continuousAt.tendsto hleft
  have hNear : ∀ᶠ w in 𝓝 t, f w ∈ frontier Ω →
      ∃ s ∈ V, f (s : ℂ) = f w := by
    have hh : ∀ᶠ w in 𝓝 (f t), w ∈ frontier Ω → ∃ s ∈ V, f (s : ℂ) = w := by
      rw [hv]
      exact p.parameter_near V hV
    exact hA.continuousAt.tendsto.eventually hh
  have hReal : ∀ᶠ w in 𝓝 t, p.f (w.re : ℂ) ∈ frontier Ω := by
    have h := Complex.continuous_re.continuousAt (x := t)
    have ht : t.re = p.t := rfl
    have hh : ∀ᶠ y : ℝ in 𝓝 t.re, p.f (y : ℂ) ∈ frontier Ω := by
      rw [ht]
      exact p.real_trace
    exact h.tendsto.eventually hh
  have hFront : ∀ᶠ w in 𝓝 t, f w ∈ frontier Ω ↔ w.im = 0 := by
    filter_upwards [hleft, hNear, hReal] with w hw hwN hwR
    constructor
    · intro hwF
      obtain ⟨s, hs, he⟩ := hwN hwF
      have hsw : (s : ℂ) = w := by
        change g (f (s : ℂ)) = (s : ℂ) at hs
        simpa only [he, hw] using hs.symm
      rw [← hsw, Complex.ofReal_im]
    · intro hwI
      have hwr : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hwI])
      simpa only [hwr] using hwR
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hA.eventually_analyticAt.and hFront)
  let U := ball t r
  let A := U ∩ {w : ℂ | 0 < w.im}
  let B := U ∩ {w : ℂ | w.im < 0}
  have hAnalytic : AnalyticOnNhd ℂ f U := fun w hw => (hBall w hw).1
  have hCont : ContinuousOn f U := hAnalytic.continuousOn
  have hgL : ∀ᶠ y in 𝓝 z, g y ∈ U ∧ f (g y) = y := by
    have hmem : U ∈ 𝓝 (g z) := by rw [hg]; exact ball_mem_nhds t hr
    have hgb : ∀ᶠ w in 𝓝 z, g w ∈ U := hgA.continuousAt.tendsto hmem
    exact hgb.and hright
  have hzCl := frontier_subset_closure hz
  obtain ⟨zi, hziN, hzi⟩ := mem_closure_iff_nhds.mp hzCl _ hgL
  obtain ⟨zo, hzoN, hzo⟩ := mem_closure_iff_nhds.mp hzExt _ hgL
  have hPartition : U ⊆ {w | f w ∈ Ω} ∪ {w | f w ∈ (closure Ω)ᶜ} ∪ {w | w.im = 0} := by
    intro w hw
    by_cases hs : w.im = 0
    · exact Or.inr hs
    left
    by_cases hi : f w ∈ Ω
    · exact Or.inl hi
    right
    intro hc
    apply hs
    apply (hBall w hw).2.mp
    rw [hΩ.frontier_eq]
    exact ⟨hc, hi⟩
  have hConn (S : Set ℂ) (hS : IsPreconnected S) (hSU : S ⊆ U)
      (hS0 : ∀ w ∈ S, w.im ≠ 0) (wi : ℂ) (hwi : wi ∈ S) (hwiΩ : f wi ∈ Ω) :
      MapsTo f S Ω := by
    have hSimg : IsPreconnected (f '' S) := hS.image f (hCont.mono hSU)
    have hdisj : Disjoint Ω (closure Ω)ᶜ :=
      Set.disjoint_left.2 (fun _ h hn => hn (subset_closure h))
    have hScover : f '' S ⊆ Ω ∪ (closure Ω)ᶜ := by
      rintro y ⟨w, hw, rfl⟩
      exact (hPartition (hSU hw)).resolve_right (hS0 w hw)
    exact fun w hw => hSimg.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
      hdisj hScover ⟨f wi, ⟨wi, hwi, rfl⟩, hwiΩ⟩ ⟨w, hw, rfl⟩
  have hAC : IsPreconnected A := ((convex_ball t r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBC : IsPreconnected B := ((convex_ball t r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hiN : (g zi).im ≠ 0 := by
    intro he
    have hq := (hBall (g zi) hziN.1).2.mpr he
    rw [hziN.2, hΩ.frontier_eq] at hq
    exact hq.2 hzi
  have hoN : (g zo).im ≠ 0 := by
    intro he
    have hq := (hBall (g zo) hzoN.1).2.mpr he
    rw [hzoN.2] at hq
    exact hzo (frontier_subset_closure hq)
  have hSides : (MapsTo f A Ω ∧ MapsTo f B (closure Ω)ᶜ) ∨
      (MapsTo f B Ω ∧ MapsTo f A (closure Ω)ᶜ) := by
    rcases lt_or_gt_of_ne hiN with hi | hi
    · right
      have hBin := hConn B hBC inter_subset_left (fun _ hw => hw.2.ne) (g zi)
        ⟨hziN.1, hi⟩ (hziN.2.symm ▸ hzi)
      refine ⟨hBin, fun w hw => ?_⟩
      have hp : 0 < (g zo).im := by
        rcases lt_or_gt_of_ne hoN with h | h
        · have he := hBin (show g zo ∈ B from ⟨hzoN.1, h⟩)
          rw [hzoN.2] at he
          exact (hzo (subset_closure he)).elim
        · exact h
      exact ((hPartition hw.1).resolve_right hw.2.ne').resolve_left
        (fun h => by
          have he := hConn A hAC inter_subset_left (fun _ hu => hu.2.ne') w hw h
            (show g zo ∈ A from ⟨hzoN.1, hp⟩)
          rw [hzoN.2] at he
          exact hzo (subset_closure he))
    · left
      have hAin := hConn A hAC inter_subset_left (fun _ hw => hw.2.ne') (g zi)
        ⟨hziN.1, hi⟩ (hziN.2.symm ▸ hzi)
      refine ⟨hAin, fun w hw => ?_⟩
      have hp : (g zo).im < 0 := by
        rcases lt_or_gt_of_ne hoN with h | h
        · exact h
        · have he := hAin (show g zo ∈ A from ⟨hzoN.1, h⟩)
          rw [hzoN.2] at he
          exact (hzo (subset_closure he)).elim
      exact ((hPartition hw.1).resolve_right hw.2.ne).resolve_left
        (fun h => by
          have he := hConn B hBC inter_subset_left (fun _ hu => hu.2.ne) w hw h
            (show g zo ∈ B from ⟨hzoN.1, hp⟩)
          rw [hzoN.2] at he
          exact hzo (subset_closure he))
  have hShift (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : t + w ∈ U := by
    simpa only [U, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
  have hShiftNeg (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : t - w ∈ U := by
    have hn : -w ∈ ball (0 : ℂ) r := by simpa only [mem_ball_zero_iff, norm_neg] using hw
    simpa [sub_eq_add_neg] using hShift (-w) hn
  have htIm : t.im = 0 := rfl
  rcases hSides with ⟨hi, ho⟩ | ⟨hi, ho⟩
  · let F := fun w : ℂ => f (t + w)
    refine ⟨⟨r, hr, F, ?_, by simpa [F] using hv, ?_,
      fun w hw => hi ⟨hShift w hw.1, by simpa [Complex.add_im, htIm] using hw.2⟩,
      fun w hw => ho ⟨hShift w hw.1, by simpa [Complex.add_im, htIm] using hw.2⟩,
      fun w hw => (hBall _ (hShift w hw.1)).2.mpr (by simpa [Complex.add_im, htIm] using hw.2)⟩⟩
    · intro w hw
      exact (hAnalytic _ (hShift w hw)).comp (analyticAt_const.add analyticAt_id)
    · have hBase : HasDerivAt f d (t + (0 : ℂ)) := by simpa [d] using hA.differentiableAt.hasDerivAt
      have hD := hBase.comp (0 : ℂ) ((hasDerivAt_id _).const_add t)
      have he : deriv F 0 = d := by simpa [F, Function.comp_def, d] using hD.deriv
      exact he.symm ▸ hne
  · let F := fun w : ℂ => f (t - w)
    refine ⟨⟨r, hr, F, ?_, by simpa [F] using hv, ?_,
      fun w hw => hi ⟨hShiftNeg w hw.1, by
        change (t - w).im < 0
        simpa [Complex.sub_im, htIm] using neg_neg_of_pos (show 0 < w.im from hw.2)⟩,
      fun w hw => ho ⟨hShiftNeg w hw.1, by
        change 0 < (t - w).im
        simpa [Complex.sub_im, htIm] using neg_pos.mpr (show w.im < 0 from hw.2)⟩,
      fun w hw => (hBall _ (hShiftNeg w hw.1)).2.mpr (by simpa [Complex.sub_im, htIm] using hw.2)⟩⟩
    · intro w hw
      exact (hAnalytic _ (hShiftNeg w hw)).comp (analyticAt_const.sub analyticAt_id)
    · have hBase : HasDerivAt f d (t - (0 : ℂ)) := by simpa [d] using hA.differentiableAt.hasDerivAt
      have hD := hBase.comp (0 : ℂ) ((hasDerivAt_id _).const_sub t)
      have he : deriv F 0 = -d := by simpa [F, Function.comp_def, d] using hD.deriv
      exact he.symm ▸ neg_ne_zero.mpr hne

/-- The actual asymmetric contour admits straightening charts with the
interior on the positive imaginary side at every boundary point. -/
theorem lemma1_asymmetric_boundary_straightening {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      ∃ C : RadialContour,
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        ∀ z ∈ frontier C.interiorSet,
          Nonempty (HolomorphicBoundaryStraightening C.interiorSet z) := by
  obtain ⟨l, r, hl, hlr, hr, C, hF, hParam⟩ :=
    lemma1_asymmetric_holomorphic_boundary_parameters hB1 law
  refine ⟨l, r, hl, hlr, hr, C, hF, fun z hz => ?_⟩
  obtain ⟨p⟩ := hParam z hz
  apply p.straighten C.interiorSet_open hz
  rw [C.closure_interiorSet_eq]
  rw [C.frontier_interiorSet_eq] at hz
  exact C.boundarySet_subset_exterior_closure hz

open Lean Elab Command in
run_cmd do
  for n in [``HolomorphicBoundaryParameter.straighten, ``lemma1_asymmetric_boundary_straightening] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
