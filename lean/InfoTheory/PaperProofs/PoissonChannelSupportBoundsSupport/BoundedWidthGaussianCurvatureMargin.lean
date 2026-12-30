import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianBinaryContacts
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSechSquareExpectation

/-!
# A uniform Gaussian concavity margin near the binary crossing

Joint continuity in width and test coordinate transfers the strict midpoint
curvature to a fixed rectangle around the crossing.
-/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The Gaussian binary curvature is continuous jointly in width and test position. -/
theorem symBinaryGaussDiv_curvature_joint_continuous :
    Continuous (fun q : ℝ × ℝ => deriv (deriv (symBinaryGaussDiv q.1)) q.2) := by
  let F := fun (q : ℝ × ℝ) (z : ℝ) =>
    gaussPdf z * (q.1 ^ 2 * (Real.cosh (q.1 * (q.2 + z)))⁻¹ ^ 2)
  have heq : (fun q : ℝ × ℝ => deriv (deriv (symBinaryGaussDiv q.1)) q.2) =
      fun q => 1 - ∫ z : ℝ, F q z := by
    funext q
    rw [symBinaryGaussDiv_second_deriv_eq]
    simp only [gaussSmooth, F, one_mul]
  rw [heq]
  apply continuous_const.sub
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hmeas (v : ℝ × ℝ) : Continuous (F v) := by
    have hGauss : Continuous gaussPdf := by unfold gaussPdf; fun_prop
    have hC : Continuous (fun z : ℝ => Real.cosh (v.1 * (v.2 + z))) := by fun_prop
    exact hGauss.mul (continuous_const.mul ((hC.inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2))
  have hp (z : ℝ) : Continuous (fun v : ℝ × ℝ => F v z) := by
    have hC : Continuous (fun v : ℝ × ℝ => Real.cosh (v.1 * (v.2 + z))) := by fun_prop
    exact continuous_const.mul ((continuous_fst.pow 2).mul
      ((hC.inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2))
  have hnear : ∀ᶠ v in 𝓝 q, v.1 ∈ Metric.ball q.1 1 :=
    continuous_fst.continuousAt (Metric.ball_mem_nhds q.1 zero_lt_one)
  let M := (|q.1| + 1) ^ 2
  have hdom : Integrable (fun z : ℝ => M * gaussPdf z) volume := by
    exact (by simpa only [sub_zero] using integrable_gaussPdf_shift 0 :
      Integrable gaussPdf volume).const_mul M
  refine continuousAt_of_dominated
    (Eventually.of_forall fun v => (hmeas v).aestronglyMeasurable) (hnear.mono ?_) hdom
    (Eventually.of_forall fun z => (hp z).continuousAt)
  intro v hv
  refine Eventually.of_forall fun z => ?_
  have hv' : |v.1 - q.1| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hv
  have habs : |v.1| ≤ |q.1| + 1 := by
    have h := abs_add_le (v.1 - q.1) q.1
    rw [sub_add_cancel] at h
    linarith
  have hv₂ : v.1 ^ 2 ≤ M := by
    unfold M
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcosh := pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos (v.1 * (v.2 + z))).le)
    (inv_le_one_of_one_le₀ (Real.one_le_cosh (v.1 * (v.2 + z)))) (n := 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F v z from
    mul_nonneg (gaussPdf_pos z).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  unfold F
  rw [mul_comm M]
  apply mul_le_mul_of_nonneg_left _ (gaussPdf_pos z).le
  simpa only [mul_one] using mul_le_mul hv₂ hcosh (sq_nonneg _) (sq_nonneg _)

private lemma continuous_lt_on_rectangle {G : ℝ × ℝ → ℝ} {a c : ℝ}
    (hG : Continuous G) (ha : 0 < a) (hc : G (a, 0) < c) :
    ∃ δ > (0 : ℝ), δ ≤ a / 4 ∧
      ∀ x ∈ Icc (a - δ) (a + δ), ∀ t ∈ Icc (-δ) δ, G (x, t) < c := by
  have hNear : G ⁻¹' Iio c ∈ 𝓝 (a, (0 : ℝ)) :=
    hG.continuousAt.preimage_mem_nhds (Iio_mem_nhds hc)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min (R / 2) (a / 4)
  have hδ : 0 < δ := lt_min (div_pos hR (by norm_num)) (div_pos ha (by norm_num))
  have hδR : δ ≤ R / 2 := min_le_left _ _
  refine ⟨δ, hδ, min_le_right _ _, fun x hx t ht => ?_⟩
  have hmem : (x, t) ∈ Metric.ball (a, 0) R := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist x a < R ∧ dist t 0 < R
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
    exact ⟨⟨by linarith only [hx.1, hδR, hR], by linarith only [hx.2, hδR, hR]⟩,
      ⟨by linarith only [ht.1, hδR, hR], by linarith only [ht.2, hδR, hR]⟩⟩
  exact hsub hmem

/-- The negative Gaussian center curvature is bounded away from zero on a
fixed neighborhood of the Gaussian crossing. -/
theorem symBinaryGaussDiv_uniform_curvature_at_threshold {aStar : ℝ}
    (haStar : 0 < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ aStar / 4 ∧ 0 < c ∧
      ∀ a ∈ Icc (aStar - δ) (aStar + δ), ∀ t ∈ Icc (-δ) δ,
        deriv (deriv (symBinaryGaussDiv a)) t < -c := by
  let G := fun q : ℝ × ℝ => deriv (deriv (symBinaryGaussDiv q.1)) q.2
  have hG : Continuous G := symBinaryGaussDiv_curvature_joint_continuous
  have hneg : G (aStar, 0) < 0 := (symBinaryGaussDiv_threshold_contacts haStar hroot).2.2.2.2.2.2
  let c := -G (aStar, 0) / 2
  have hc : 0 < c := div_pos (neg_pos.mpr hneg) (by norm_num)
  have hlt : G (aStar, 0) < -c := by unfold c; linarith only [hneg]
  obtain ⟨δ, hδ, hδa, hbound⟩ := continuous_lt_on_rectangle hG haStar hlt
  exact ⟨δ, c, hδ, hδa, hc, hbound⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_curvature_joint_continuous,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_uniform_curvature_at_threshold] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
