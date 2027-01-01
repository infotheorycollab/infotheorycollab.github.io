import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionOde
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The printed strict initial slope yields linear separation on the full interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Positivity on the punctured closed interval and positive right derivative
at zero give a single positive slope bound throughout the interval. -/
theorem linear_separation_of_positive_right_derivative {f : ℝ → ℝ} {f' w : ℝ}
    (hw : 0 < w) (hCont : ContinuousOn f (Icc 0 w)) (hZero : f 0 = 0)
    (hPos : ∀ s ∈ Ioc 0 w, 0 < f s)
    (hDeriv : HasDerivWithinAt f f' (Icc 0 w) 0) (hSlope : 0 < f') :
    ∃ η > (0 : ℝ), ∀ s ∈ Ioc 0 w, η * s ≤ f s := by
  let q (s : ℝ) := f s / s
  have hAt : Tendsto q (𝓝[Ioc 0 w] 0) (𝓝 f') := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioc 0 w by simp)).mp
      (hDeriv.mono Ioc_subset_Icc_self)
    have hEq : slope f 0 = q := by
      funext s
      simp only [slope_def_field, hZero, sub_zero, q]
    rwa [hEq] at h
  have hNear : ∀ᶠ s in 𝓝[Ioc 0 w] 0, f' / 2 < q s :=
    (tendsto_order.mp hAt).1 (f' / 2) (by linarith)
  have hNear' := eventually_nhdsWithin_iff.mp hNear
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hNear'
  let a := min w (r / 2)
  have ha₀ : 0 < a := lt_min hw (by positivity)
  have haW : a ≤ w := min_le_left _ _
  have haR : a ≤ r / 2 := min_le_right _ _
  have hQCont : ContinuousOn q (Icc a w) :=
    (hCont.mono (Icc_subset_Icc ha₀.le le_rfl)).div continuous_id.continuousOn
      (fun s hs => (ha₀.trans_le hs.1).ne')
  obtain ⟨s₀, hs₀, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr haW) hQCont
  have hQ₀ : 0 < q s₀ :=
    div_pos (hPos s₀ ⟨ha₀.trans_le hs₀.1, hs₀.2⟩) (ha₀.trans_le hs₀.1)
  refine ⟨min (f' / 2) (q s₀), lt_min (by positivity) hQ₀, fun s hs => ?_⟩
  apply (le_div_iff₀ hs.1).mp
  change min (f' / 2) (q s₀) ≤ q s
  by_cases hsa : a ≤ s
  · exact (min_le_right _ _).trans (hMin ⟨hsa, hs.2⟩)
  · have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact (lt_of_not_ge hsa).trans_le (haR.trans (by linarith))
    exact (min_le_left _ _).trans ((hBall hdist hs).le)

/-- The slope hypothesis of Theorem 4(a) implies the coefficient bound's
linear separation condition for the literal barrier. -/
theorem compressionSubsolution_linearlySeparated {b c w slope : ℝ} {u : ℝ → ℝ}
    (hc : c < 1) (hw : 0 < w) (hCont : ContinuousOn u (Icc 0 w)) (h0 : u 0 = 1)
    (hAbove : ∀ s ∈ Ioc 0 w, dFn b c s < u s)
    (hDeriv : HasDerivWithinAt u slope (Icc 0 w) 0) (hSlope : -(b * c) < slope) :
    ∃ η > (0 : ℝ), ∀ s ∈ Ioc 0 w, η * s ≤ u s - dFn b c s := by
  have hdCont : ContinuousOn (dFn b c) (Icc 0 w) :=
    fun _ hs => (hasDerivAt_dFn hc hs.1).continuousAt.continuousWithinAt
  exact linear_separation_of_positive_right_derivative hw (hCont.sub hdCont)
    (by simp [h0, dFn_zero]) (fun s hs => sub_pos.mpr (hAbove s hs))
    (hDeriv.sub (dFn_deriv_zero hc).hasDerivWithinAt) (sub_pos.mpr hSlope)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
