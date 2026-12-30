import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgCurveBase

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
open Parametric Set

lemma odds_pos {x : ℝ} (hx : x ∈ Ioc 0 threshold) : 0 < odds x :=
  mul_pos (div_pos hx.1 (by linarith [hx.1])) (div_pos
    (by linarith [hx.2,threshold_lt]) (by linarith [hx.2,threshold_lt]))

lemma odds_end : odds threshold = 1 := by
  have h₁ : 0 < 1/2 + threshold := by linarith [threshold_pos]
  have h₂ : 0 < 1/2 - 2*threshold := by linarith [threshold_lt]
  rw [odds,div_mul_div_comm,div_eq_iff (mul_pos h₁ h₂).ne']
  linarith [threshold_sq]

lemma odds_strictMono : StrictMonoOn odds (Ioc 0 threshold) := by
  intro x hx y hy hxy
  have hp : 0 < 1/2+x := by linarith [hx.1]
  have hq : 0 < 1/2+y := by linarith [hy.1]
  have hr : 0 < 1/2-2*x := by linarith [hx.2,threshold_lt]
  have hs : 0 < 1/2-2*y := by linarith [hy.2,threshold_lt]
  have h₁ : x/(1/2+x) < y/(1/2+y) := by rw [div_lt_div_iff₀ hp hq]; linarith
  have h₂ : (1/2-x)/(1/2-2*x) < (1/2-y)/(1/2-2*y) := by
    rw [div_lt_div_iff₀ hr hs]
    linarith
  exact (mul_lt_mul_of_pos_right h₁ (div_pos (by linarith) hr)).trans
    (mul_lt_mul_of_pos_left h₂ (div_pos hy.1 hq))

theorem psi_strictAnti : StrictAntiOn psi (Icc 0 threshold) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) psi_cont
  rw [interior_Icc]
  intro x hx
  have hx' : x ∈ Ioc 0 threshold := ⟨hx.1,hx.2.le⟩
  have he : threshold ∈ Ioc 0 threshold := ⟨threshold_pos,le_rfl⟩
  have hu := odds_strictMono hx' he hx.2
  rw [odds_end] at hu
  rw [(psi_deriv hx').deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (odds_pos hx') hu)

theorem psi_strictConvex : StrictConvexOn ℝ (Icc 0 threshold) psi := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) psi_cont
  rw [interior_Icc]
  intro x hx y hy hxy
  have hx' : x ∈ Ioc 0 threshold := ⟨hx.1,hx.2.le⟩
  have hy' : y ∈ Ioc 0 threshold := ⟨hy.1,hy.2.le⟩
  rw [(psi_deriv hx').deriv,(psi_deriv hy').deriv]
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (odds_pos hx') (odds_strictMono hx' hy' hxy)) (by positivity)

lemma clipped {x : ℝ} (hx : 0 ≤ x) : min x threshold ∈ Icc 0 threshold :=
  ⟨le_min hx threshold_pos.le,min_le_right _ _⟩

theorem curve_anti : AntitoneOn curve (Icc 0 1) := by
  intro x hx y hy h
  exact add_le_add_right (psi_strictAnti.antitoneOn (clipped hx.1) (clipped hy.1)
    (min_le_min h le_rfl)) _

theorem curve_convex : ConvexOn ℝ (Icc 0 1) curve := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hc := psi_strictConvex.convexOn
  have hm := hc.1 (clipped hx.1) (clipped hy.1) ha hb hab
  have hv := hc.2 (clipped hx.1) (clipped hy.1) ha hb hab
  simp only [smul_eq_mul] at hm hv ⊢
  have hxy := clipped (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1))
  have hg := psi_strictAnti.antitoneOn hm hxy (le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) hm.2)
  unfold curve
  linarith

run_cmd do
  for result in [``odds_pos,``odds_end,``odds_strictMono,``psi_strictAnti,``psi_strictConvex,
      ``clipped,``curve_anti,``curve_convex] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
