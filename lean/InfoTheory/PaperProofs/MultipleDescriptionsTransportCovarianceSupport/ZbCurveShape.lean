import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveMinimum

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

theorem base_der {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    HasDerivAt base (Parametric.slope t) (D t) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ho : HasDerivAt opt (1/(2*t^2) + speed t) (param (D t)) := by
    rw [param_D ht]
    exact (z_der ht0).add (dist_der ht0)
  have he : arg (D t) = p t := by rw [arg,param_D ht,p_eq ht.1]
  have h := rate_der (D_maps ht).1 (bounds ht).1 (bounds ht).2.le
    (ho.comp (D t) (param_der ht)) (hasDerivAt_id' (D t)) he rfl
  rw [dx_zero ht,dd_slope ht,zero_mul,zero_add,mul_one] at h
  exact h

theorem curve_der {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    HasDerivAt curve (Parametric.slope t) (D t) := by
  refine (base_der ht).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (D_maps ht).2] with d hd
  exact congrArg base (min_eq_left hd.le)

lemma slope_strict : StrictMonoOn Parametric.slope (Ioc 1 endpoint) := by
  intro s hs t ht h
  have ha := sub_pos.mpr hs.1
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity)
    (by nlinarith [hs.1])) (div_pos (by norm_num) (Real.log_pos (by norm_num)))

lemma slope_limit : Tendsto Parametric.slope (𝓝[<] endpoint) (𝓝 0) := by
  have h : (endpoint-1)^2/2 = 1 := by unfold endpoint;ring_nf;linarith [sq]
  have hc : ContinuousAt Parametric.slope endpoint := by
    unfold Parametric.slope
    exact continuousAt_const.mul ((show ContinuousAt (fun t : ℝ => (t-1)^2/2) endpoint
      by fun_prop).log (by rw [h];norm_num))
  have hz : Parametric.slope endpoint = 0 := by simp [Parametric.slope,h]
  exact hz ▸ hc.continuousWithinAt

lemma slope_left : Tendsto Parametric.slope (𝓝[>] 1) atBot := by
  have hh : Tendsto (fun t : ℝ => (t-1)^2/2) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun t : ℝ => (t-1)^2/2) 1 := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h : 0 < t-1 := sub_pos.mpr ht
      exact div_pos (pow_pos h 2) (by norm_num : (0:ℝ) < 2)
  exact (Real.tendsto_log_nhdsGT_zero.comp hh).const_mul_atBot
    (div_pos (by norm_num) (Real.log_pos (by norm_num)))

lemma slope_neg {t : ℝ} (ht : t ∈ Ioo 1 endpoint) : Parametric.slope t < 0 := by
  have hz : Parametric.slope endpoint = 0 := by simp [Parametric.slope,endpoint]
  exact (slope_strict ⟨ht.1,ht.2.le⟩ ⟨ends.1,le_rfl⟩ ht.2).trans_eq hz

lemma base_decrease : StrictAntiOn base (Icc 0 threshold) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) base_cont
  rw [interior_Icc]
  intro d hd
  obtain ⟨t,ht,rfl⟩ := D_surj hd
  rw [(base_der ht).deriv]
  exact slope_neg ht

lemma base_convex : StrictConvexOn ℝ (Icc 0 threshold) base := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) base_cont
  rw [interior_Icc]
  intro a ha b hb h
  obtain ⟨s,hs,rfl⟩ := D_surj ha
  obtain ⟨t,ht,rfl⟩ := D_surj hb
  rw [(base_der hs).deriv,(base_der ht).deriv]
  exact slope_strict ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ ((D_strict.lt_iff_lt hs ht).mp h)

lemma cap_mem {d : ℝ} (hd : 0 ≤ d) : min d threshold ∈ Icc 0 threshold :=
  ⟨le_min hd ends.2.1.le,min_le_right _ _⟩

theorem curve_anti : AntitoneOn curve (Icc 0 1) := by
  intro x hx y hy h
  exact base_decrease.antitoneOn (cap_mem hx.1) (cap_mem hy.1) (min_le_min_right _ h)

theorem curve_convex : ConvexOn ℝ (Icc 0 1) curve := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb h
  have h1 := cap_mem hx.1
  have h2 := cap_mem hy.1
  have h3 := convex_Icc (0:ℝ) threshold h1 h2 ha hb h
  refine le_trans (base_decrease.antitoneOn h3 (cap_mem
    ((convex_Icc (0:ℝ) 1 hx hy ha hb h).1)) ?_) (base_convex.convexOn.2 h1 h2 ha hb h)
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) h3.2

theorem curve_cont : ContinuousOn curve (Icc 0 1) :=
  base_cont.comp (show ContinuousOn (fun x : ℝ => min x threshold) (Icc 0 1) by fun_prop) fun _ hd => cap_mem hd.1

theorem strict_curve : StrictAntiOn curve (Ioo 0 threshold) ∧
    StrictConvexOn ℝ (Ioo 0 threshold) curve := by
  have he : EqOn curve base (Ioo 0 threshold) := fun d hd => congrArg base (min_eq_left hd.2.le)
  constructor
  · intro x hx y hy h
    rw [he hx,he hy]
    exact base_decrease (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy h a b ha hb hab
  rw [he hx,he hy,he (convex_Ioo (0:ℝ) threshold hx hy ha.le hb.le hab)]
  exact base_convex.2 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h ha hb hab

open Lean in
run_cmd do
  for n in #[``curve_der, ``slope_left, ``slope_limit, ``slope_strict, ``curve_anti, ``curve_convex, ``curve_cont, ``strict_curve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
