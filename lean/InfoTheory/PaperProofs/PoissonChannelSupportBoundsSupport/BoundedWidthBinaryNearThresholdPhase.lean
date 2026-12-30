import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinarySupportCriterion
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurveComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvatureComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCrossingMargins
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthThreeContactStability
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The central comparison determines finite-current binary optimality near the crossing -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma mem_scaled_ball_of_div {a x z r : ℝ} (ha : 0 < a) :
    x ∈ Metric.ball (a * z) (a * r) ↔ x / a ∈ Metric.ball z r := by
  rw [Metric.mem_ball, Metric.mem_ball, Real.dist_eq, Real.dist_eq,
    show x / a - z = (x - a * z) / a by field_simp [ha.ne'],
    abs_div, abs_of_pos ha, div_lt_iff₀ ha, mul_comm r a]

set_option maxHeartbeats 1200000 in
/-- In a fixed neighborhood of the Gaussian crossing, the sign of the
central stationary contrast decides the literal Poisson support count. -/
theorem centered_poisson_binary_near_gaussian_iff_central_contrast {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ aStar / 4 ∧
      ∀ {D T : ℝ}, 0 ≤ D → 0 ≤ T → ∃ B : ℝ, 0 < B ∧
        ∀ {a b p t : ℝ}, a ∈ Icc (aStar - Δ) (aStar + Δ) → B ≤ b →
          p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b →
          t ∈ Icc (-a) a → |t| ≤ T / b →
          centeredPoissonBinaryEndpointDifference b a p = 0 →
          let P := 2 * b * a + a ^ 2
          let f := fun x => poissonKL ((b + a / 2 + x / 2) ^ 2) (twoPointQ (b ^ 2) P p)
          deriv f t = 0 →
          let g := poissonBinaryRowContrast (b ^ 2) P ((b + a / 2 + t / 2) ^ 2) p
          (∀ opt : ShamaiOptimizer (b ^ 2) P, opt.k = 2 ↔ g ≤ 0) ∧
          deriv f (-a) < 0 ∧ 0 < deriv f a ∧ deriv (deriv f) t < 0 ∧
          (g ≤ 0 → ∀ x ∈ Icc (-a) a, x ≠ -a → x ≠ t → x ≠ a → f x < f (-a)) := by
  obtain ⟨Δ, ρ, m, e, hΔ, hΔa, hρ, hρ₁, hm, he, hGeom⟩ :=
    symBinaryGaussDiv_crossing_margins haStar hroot
  let a₀ := aStar - Δ
  let A := aStar + Δ
  have ha₀ : 0 < a₀ := by unfold a₀; linarith only [haStar, hΔa]
  have haA : a₀ ≤ A := by unfold a₀ A; linarith only [hΔ]
  have hA := ha₀.le.trans haA
  refine ⟨Δ, hΔ, hΔa, fun {D T} hD hT => ?_⟩
  obtain ⟨C₁, C₀, hC₁, hC₀, hComp⟩ := centered_poisson_binary_curve_comparison ha₀ haA hD
  obtain ⟨C₂, hC₂, hCurve⟩ := centered_poisson_binary_curvature_comparison hA hD
  let B := max (2 * A + 2) (max (max (C₁ / m) (C₂ / m)) (max (C₀ / e) (T / (a₀ * ρ) + 1)))
  have hB : 0 < B := lt_of_lt_of_le (by linarith only [hA] : 0 < 2 * A + 2) (le_max_left _ _)
  refine ⟨B, hB, fun {a b p t} ha hb hp hpnear ht htn hstat => ?_⟩
  intro P f hCrit g
  have ha' := ha₀.trans_le ha.1
  have hb' := hB.trans_le hb
  have hbA : 2 * A + 2 ≤ b := (le_max_left _ _).trans hb
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : p < 1 := by linarith only [hp.2]
  have hC1 : C₁ / b ≤ m :=
    (div_le_iff₀ hb').mpr (by
      have h := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
      linarith only [(div_le_iff₀ hm).mp h])
  have hC2 : C₂ / b ≤ m :=
    (div_le_iff₀ hb').mpr (by
      have h := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb
      linarith only [(div_le_iff₀ hm).mp h])
  have hC0 : C₀ / b ≤ e :=
    (div_le_iff₀ hb').mpr (by
      have h := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
      linarith only [(div_le_iff₀ he).mp h])
  have hSmallT : T / b < a * ρ := by
    have h := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
    have hρa : 0 < a₀ * ρ := mul_pos ha₀ hρ
    have ht' : T / b < a₀ * ρ := (div_lt_iff₀ hb').mpr (by
      have h' := (div_lt_iff₀ hρa).mp (show T / (a₀ * ρ) < b by linarith only [h])
      linarith only [h'])
    exact ht'.trans_le (mul_le_mul_of_nonneg_right ha.1 hρ.le)
  let Q := twoPointQ (b ^ 2) P p
  have hPeq : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have fL : f (-a) = poissonKL (b ^ 2) Q := by
    unfold f Q
    rw [show b + a / 2 + -a / 2 = b by ring]
  have fR : f a = f (-a) := by
    rw [fL]
    unfold f Q
    rw [show b + a / 2 + a / 2 = b + a by ring]
    exact sub_eq_zero.mp hstat
  have hcontrast : poissonBinaryRowContrast (b ^ 2) P ((b + a / 2 + t / 2) ^ 2) p = f t - f (-a) := by
    rw [fL]
    unfold poissonBinaryRowContrast
    rw [hPeq, sub_eq_zero.mp hstat]
    change f t - (poissonKL (b ^ 2) Q + poissonKL (b ^ 2) Q) / 2 = _
    ring
  let δ := a * ρ
  have hδ : 0 < δ := mul_pos ha' hρ
  have hc : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact htn.trans_lt hSmallT
  have hdf (x : ℝ) (hx : x ∈ Icc (-a) a) : DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
    have hz : 0 < b + a / 2 + x / 2 := by linarith only [hb', hx.1]
    have h := centered_poisson_binary_root_derivatives ha' hb' hp₀ hp₁ hz
    exact ⟨h.1.differentiableAt, h.2.differentiableAt⟩
  have hdiv (x : ℝ) : a * (x / a) = x := mul_div_cancel₀ _ ha'.ne'
  have hdδ : δ < 2 * δ := by linarith only [hδ]
  have hDa : δ ≤ a := by
    unfold δ
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ρ ≤ 1 by linarith only [hρ₁]) ha'.le
  have hLeft (x : ℝ) (hx : x ∈ Icc (-a) a) (hnear : x ∈ Metric.ball (-a) (2 * δ)) :
      deriv f x < 0 := by
    have hZ := (mem_scaled_ball_of_div (x := x) (z := -1) (r := 2 * ρ) ha').mp
      (by simpa only [mul_neg, mul_one, show a * (2 * ρ) = 2 * δ by unfold δ; ring] using hnear)
    have h := (hGeom a ha).1 (x / a) hZ
    rw [hdiv] at h
    have hD := (abs_le.mp (hComp ha hbA hp hpnear x hx).1).2
    change deriv f x - deriv (symBinaryGaussDiv a) x ≤ C₁ / b at hD
    linarith only [h, hD, hC1]
  have hRight (x : ℝ) (hx : x ∈ Icc (-a) a) (hnear : x ∈ Metric.ball a (2 * δ)) :
      0 < deriv f x := by
    have hZ := (mem_scaled_ball_of_div (x := x) (z := 1) (r := 2 * ρ) ha').mp
      (by simpa only [mul_one, show a * (2 * ρ) = 2 * δ by unfold δ; ring] using hnear)
    have h := (hGeom a ha).2.1 (x / a) hZ
    rw [hdiv] at h
    have hD := (abs_le.mp (hComp ha hbA hp hpnear x hx).1).1
    change -(C₁ / b) ≤ deriv f x - deriv (symBinaryGaussDiv a) x at hD
    linarith only [h, hD, hC1]
  have hMid (x : ℝ) (hx : x ∈ Icc (-a) a) (hnear : x ∈ Metric.ball (0 : ℝ) (2 * δ)) :
      DifferentiableAt ℝ (deriv f) x ∧ deriv (deriv f) x < 0 := by
    have hZ := (mem_scaled_ball_of_div (x := x) (z := 0) (r := 2 * ρ) ha').mp
      (by simpa only [mul_zero, show a * (2 * ρ) = 2 * δ by unfold δ; ring] using hnear)
    have h := (hGeom a ha).2.2.1 (x / a) hZ
    rw [hdiv] at h
    have hD := (abs_le.mp (hCurve ha' ha.2 hbA hp hpnear (abs_le.mpr hx))).2
    change deriv (deriv f) x - deriv (deriv (symBinaryGaussDiv a)) x ≤ C₂ / b at hD
    exact ⟨(hdf x hx).2, by linarith only [h, hD, hC2]⟩
  let U := Metric.ball (-a) δ ∪ Metric.ball (0 : ℝ) δ ∪ Metric.ball a δ
  have hGap (x : ℝ) (hx : x ∈ Icc (-a) a \ U) : f x < f (-a) := by
    have hX : x / a ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨(le_div_iff₀ ha').mpr ?_, (div_le_iff₀ ha').mpr ?_⟩
      · simpa only [neg_one_mul] using hx.1.1
      · simpa only [one_mul] using hx.1.2
    have hZ : x / a ∉ Metric.ball (-1 : ℝ) ρ ∪ Metric.ball (0 : ℝ) ρ ∪ Metric.ball (1 : ℝ) ρ := by
      intro hx'
      apply hx.2
      rcases hx' with (hl | hm) | hr
      · exact Or.inl (Or.inl (by
          simpa only [mul_neg, mul_one, δ] using (mem_scaled_ball_of_div ha').mpr hl))
      · exact Or.inl (Or.inr (by simpa only [mul_zero, δ] using (mem_scaled_ball_of_div ha').mpr hm))
      · exact Or.inr (by simpa only [mul_one, δ] using (mem_scaled_ball_of_div ha').mpr hr)
    have h := (hGeom a ha).2.2.2 (x / a) ⟨hX, hZ⟩
    rw [hdiv] at h
    have hD := (abs_le.mp (hComp ha hbA hp hpnear x hx.1).2).2
    change (f x - f (-a)) - (symBinaryGaussDiv a x - symBinaryGaussDiv a (-a)) ≤ C₀ / b at hD
    linarith only [h, hD, hC0]

  have haa : -a ≤ a := by linarith only [ha']
  have hGlobal (h : g ≤ 0) : ∀ x ∈ Icc (-a) a, f x ≤ f (-a) := by
    have hft : f t ≤ f (-a) := sub_nonpos.mp (hcontrast ▸ h)
    exact threeContact_upperBound (c₀ := 0) hdδ hdδ hdδ (by linarith only [hDa])
      (by linarith only [hDa]) hc (fun x hx => (hdf x hx).1)
      hLeft hRight hMid ⟨hft, fR, hCrit⟩ (fun x hx => (hGap x hx).le)
  have htBig : t ∈ Metric.ball (0 : ℝ) (2 * δ) := Metric.ball_subset_ball hdδ.le hc
  have hsignL : deriv f (-a) < 0 := hLeft (-a) ⟨le_rfl, haa⟩
    (Metric.mem_ball_self (hδ.trans hdδ))
  have hsignR : 0 < deriv f a := hRight a ⟨haa, le_rfl⟩
    (Metric.mem_ball_self (hδ.trans hdδ))
  refine ⟨?_, hsignL, hsignR, (hMid t ht htBig).2, ?_⟩
  · intro opt
    have hK : opt.k = 2 ↔ ∀ x ∈ Icc (-a) a, f x ≤ f (-a) :=
      centered_shamaiOptimizer_binary_iff_curve ha' hb' hp₀ hp₁ hstat opt
    refine hK.trans ⟨?_, hGlobal⟩
    intro h
    change poissonBinaryRowContrast (b ^ 2) P ((b + a / 2 + t / 2) ^ 2) p ≤ 0
    rw [hcontrast]
    exact sub_nonpos.mpr (h t ht)
  intro hg x hx hxl hxt hxr
  by_cases hxU : x ∈ U
  · refine lt_of_le_of_ne (hGlobal hg x hx) ?_
    intro heq
    have hLocal : IsLocalMax f x := by
      unfold IsLocalMax IsMaxFilter
      filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hx.1 hxl.symm) (lt_of_le_of_ne hx.2 hxr)]
        with y hy
      rw [heq]
      exact hGlobal hg y hy
    have hdz := hLocal.deriv_eq_zero
    rcases hxU with (hl | hm) | hr
    · exact (hLeft x hx (Metric.ball_subset_ball hdδ.le hl)).ne hdz
    · let J := Icc (-δ) δ
      have hsub : J ⊆ Icc (-a) a := Icc_subset_Icc (by linarith only [hDa]) hDa
      have hBig (y : ℝ) (hy : y ∈ J) : y ∈ Metric.ball (0 : ℝ) (2 * δ) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (abs_le.mpr hy).trans_lt hdδ
      have hAnti : StrictAntiOn (deriv f) J := strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun y hy => (hMid y (hsub hy) (hBig y hy)).1.continuousAt.continuousWithinAt)
        (fun y hy => (hMid y (hsub (interior_subset hy)) (hBig y (interior_subset hy))).2)
      have hBall (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) δ) : y ∈ J := by
        have h' : |y| < δ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
        exact abs_le.mp h'.le
      exact hxt (hAnti.injOn (hBall x hm) (hBall t hc) (hdz.trans hCrit.symm))
    · exact (hRight x hx (Metric.ball_subset_ball hdδ.le hr)).ne' hdz
  · exact hGap x ⟨hx, hxU⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_near_gaussian_iff_central_contrast
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
