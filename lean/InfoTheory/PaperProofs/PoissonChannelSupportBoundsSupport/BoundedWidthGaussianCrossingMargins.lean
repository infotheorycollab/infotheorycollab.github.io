import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurveContinuity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianCurvatureMargin

/-! # Uniform Gaussian contact margins near the first crossing -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma positive_in_rectangle {F : ℝ × ℝ → ℝ} {a z m : ℝ}
    (hF : ContinuousAt F (a, z)) (h : m < F (a, z)) :
    ∃ r > (0 : ℝ), ∀ {u v : ℝ}, |u - a| ≤ r → |v - z| ≤ r → m < F (u, v) := by
  have he : F ⁻¹' Ioi m ∈ 𝓝 (a, z) := hF.preimage_mem_nhds (Ioi_mem_nhds h)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R / 2, half_pos hR, fun {u v} hu hv => ?_⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by linarith only [hu, hR], by linarith only [hv, hR]⟩

set_option maxHeartbeats 1000000 in
/-- Near the Gaussian transition, the two endpoint slopes, the central
curvature and the gap away from the contact neighborhoods have fixed margins. -/
theorem symBinaryGaussDiv_crossing_margins {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ Δ ρ m e : ℝ, 0 < Δ ∧ Δ ≤ aStar / 4 ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < m ∧ 0 < e ∧
      ∀ a ∈ Icc (aStar - Δ) (aStar + Δ),
        (∀ z ∈ Metric.ball (-1 : ℝ) (2 * ρ), deriv (symBinaryGaussDiv a) (a * z) < -m) ∧
        (∀ z ∈ Metric.ball (1 : ℝ) (2 * ρ), m < deriv (symBinaryGaussDiv a) (a * z)) ∧
        (∀ z ∈ Metric.ball (0 : ℝ) (2 * ρ), deriv (deriv (symBinaryGaussDiv a)) (a * z) < -m) ∧
        (∀ z ∈ Icc (-1 : ℝ) 1 \ (Metric.ball (-1 : ℝ) ρ ∪ Metric.ball (0 : ℝ) ρ ∪
            Metric.ball (1 : ℝ) ρ),
          symBinaryGaussDiv a (a * z) - symBinaryGaussDiv a (-a) < -e) := by
  let U := fun x : ℝ × ℝ => (x.1, x.1 * x.2)
  let E := fun x : ℝ × ℝ => (x.1, -x.1)
  let W := fun x : ℝ × ℝ => symBinaryGaussDiv x.1 x.2
  let S := fun x : ℝ × ℝ => deriv (symBinaryGaussDiv x.1) (x.1 * x.2)
  let C := fun x : ℝ × ℝ => deriv (deriv (symBinaryGaussDiv x.1)) (x.1 * x.2)
  let V := (W ∘ U) - (W ∘ E)
  have hU : Continuous U := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hE : Continuous E := continuous_fst.prodMk continuous_fst.neg
  have hW : Continuous W := symBinaryGaussDiv_joint_continuous
  have hS : Continuous S := symBinaryGaussDiv_slope_joint_continuous.comp hU
  have hC : Continuous C := symBinaryGaussDiv_curvature_joint_continuous.comp hU
  have hV : Continuous V := (hW.comp hU).sub (hW.comp hE)
  obtain ⟨hle, _, hgap, hl, hr, _, hc⟩ := symBinaryGaussDiv_threshold_contacts haStar hroot
  have hl' : 0 < -S (aStar, -1) := by simpa only [S, mul_neg, mul_one] using neg_pos.mpr hl
  have hr' : 0 < S (aStar, 1) := by simpa only [S, mul_one] using hr
  have hc' : 0 < -C (aStar, 0) := by simpa only [C, mul_zero] using neg_pos.mpr hc
  let m := min (min (-S (aStar, -1)) (S (aStar, 1))) (-C (aStar, 0)) / 2
  have hm : 0 < m := half_pos (lt_min (lt_min hl' hr') hc')
  have hmL : m < -S (aStar, -1) := by
    have h := (min_le_left (min (-S (aStar, -1)) (S (aStar, 1))) (-C (aStar, 0))).trans
      (min_le_left _ _)
    unfold m
    linarith only [h, hl']
  have hmR : m < S (aStar, 1) := by
    have h := (min_le_left (min (-S (aStar, -1)) (S (aStar, 1))) (-C (aStar, 0))).trans
      (min_le_right _ _)
    unfold m
    linarith only [h, hr']
  have hmC : m < -C (aStar, 0) := by
    have h := min_le_right (min (-S (aStar, -1)) (S (aStar, 1))) (-C (aStar, 0))
    unfold m
    linarith only [h, hc']
  obtain ⟨L, hL, hRectL⟩ := positive_in_rectangle hS.neg.continuousAt hmL
  obtain ⟨R, hR, hRectR⟩ := positive_in_rectangle hS.continuousAt hmR
  obtain ⟨M, hM, hRectM⟩ := positive_in_rectangle hC.neg.continuousAt hmC
  let ρ := min (min L (min R M) / 4) (1 / 4)
  have hρ : 0 < ρ := lt_min (div_pos (lt_min hL (lt_min hR hM)) (by norm_num)) (by norm_num)
  have hρ₁ : ρ ≤ 1 / 4 := min_le_right _ _
  have hρL : 2 * ρ ≤ L := by
    have h := min_le_left (min L (min R M) / 4) (1 / 4)
    have h' := min_le_left L (min R M)
    unfold ρ
    linarith only [h, h', hL]
  have hρR : 2 * ρ ≤ R := by
    have h := min_le_left (min L (min R M) / 4) (1 / 4)
    have h' := (min_le_right L (min R M)).trans (min_le_left R M)
    unfold ρ
    linarith only [h, h', hR]
  have hρM : 2 * ρ ≤ M := by
    have h := min_le_left (min L (min R M) / 4) (1 / 4)
    have h' := (min_le_right L (min R M)).trans (min_le_right R M)
    unfold ρ
    linarith only [h, h', hM]
  let K := Icc (-1 : ℝ) 1 \ (Metric.ball (-1 : ℝ) ρ ∪ Metric.ball (0 : ℝ) ρ ∪ Metric.ball (1 : ℝ) ρ)
  have hK : IsCompact K := isCompact_Icc.diff
    ((Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball)
  have hnK : K.Nonempty := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rintro ((h | h) | h) <;> norm_num [Metric.mem_ball, Real.dist_eq] at h <;> linarith only [h, hρ₁]
  have hneg (z : ℝ) (hz : z ∈ K) : V (aStar, z) < 0 := by
    have hnl : z ≠ -1 := by
      intro h
      subst z
      exact hz.2 (Or.inl (Or.inl (Metric.mem_ball_self hρ)))
    have hnr : z ≠ 1 := by
      intro h
      subst z
      exact hz.2 (Or.inr (Metric.mem_ball_self hρ))
    have hnc : z ≠ 0 := by
      intro h
      subst z
      exact hz.2 (Or.inl (Or.inr (Metric.mem_ball_self hρ)))
    have hz' : z ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hz.1.1 hnl.symm, lt_of_le_of_ne hz.1.2 hnr⟩
    have htz : aStar * z ∈ Ioo (-aStar) aStar := by
      constructor
      · simpa only [mul_neg, mul_one] using mul_lt_mul_of_pos_left hz'.1 haStar
      · simpa only [mul_one] using mul_lt_mul_of_pos_left hz'.2 haStar
    have hh := hgap (aStar * z) htz (mul_ne_zero haStar.ne' hnc)
    change symBinaryGaussDiv aStar (aStar * z) - symBinaryGaussDiv aStar (-aStar) < 0
    rw [hle]
    exact sub_neg.mpr hh
  have hline : Continuous (fun z : ℝ => (aStar, z)) := continuous_const.prodMk continuous_id
  have hV₀ : Continuous (fun z => V (aStar, z)) := hV.comp hline
  obtain ⟨zmax, hmax, hmaxVal⟩ := hK.exists_isMaxOn hnK hV₀.continuousOn
  let e := -V (aStar, zmax) / 2
  have he : 0 < e := half_pos (neg_pos.mpr (hneg zmax hmax))
  have hstrict : ∀ᶠ a in 𝓝 aStar, ∀ z ∈ K, V (a, z) < -e := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hmax' : V (aStar, z) ≤ V (aStar, zmax) := hmaxVal hz
    have hNeg : V (aStar, z) < -e := by unfold e; linarith only [hmax', hneg zmax hmax]
    exact hV.continuousAt.eventually_lt continuousAt_const hNeg
  have hNear : {a : ℝ | ∀ z ∈ K, V (a, z) < -e} ∈ 𝓝 aStar := hstrict
  obtain ⟨d, hd, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let Δ := min (min ρ (d / 2)) (aStar / 4)
  have hΔ : 0 < Δ := lt_min (lt_min hρ (half_pos hd)) (div_pos haStar (by norm_num))
  have hΔρ : Δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hΔd : Δ ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨Δ, ρ, m, e, hΔ, min_le_right _ _, hρ, hρ₁, hm, he, fun a ha => ?_⟩
  have haΔ : |a - aStar| ≤ Δ := abs_le.mpr
    ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have haρ : |a - aStar| ≤ 2 * ρ := (haΔ.trans hΔρ).trans (by linarith only [hρ])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : |z - -1| < 2 * ρ := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
    have h := hRectL (haρ.trans hρL) (hz'.le.trans hρL)
    change m < -S (a, z) at h
    change S (a, z) < -m
    linarith only [h]
  · intro z hz
    have hz' : |z - 1| < 2 * ρ := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
    exact hRectR (haρ.trans hρR) (hz'.le.trans hρR)
  · intro z hz
    have hz' : |z - 0| < 2 * ρ := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
    have h := hRectM (haρ.trans hρM) (hz'.le.trans hρM)
    change m < -C (a, z) at h
    change C (a, z) < -m
    linarith only [h]
  · intro z hz
    have ha' : a ∈ Metric.ball aStar d := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith only [haΔ, hΔd, hd]
    exact hBall ha' z hz

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_crossing_margins
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
