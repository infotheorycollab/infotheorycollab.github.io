import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.ScoreUniform
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallBall
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Shrink

/-! Minimum-residual search over weight-`k` binary vectors: separation of the wrong candidates by the
small-ball bound and uniqueness of the minimizer. Used in both parts of Theorem 3. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

/-- `1_T` has weight `k` and minimal residual norm among all weight-`k` binary vectors. -/
def MinResidual (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (T : Finset (Fin p)) : Prop :=
  T.card = k ∧ ∀ T' : Finset (Fin p), T'.card = k → ‖screeningResidual X y T‖ ≤ ‖screeningResidual X y T'‖

theorem exists_minResidual {k : ℕ} (hk : k ≤ p) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    ∃ T, MinResidual k X y T := by
  classical
  have hne : (univ.powersetCard k : Finset (Finset (Fin p))).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ, Fintype.card_fin]; exact hk)
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ (fun T => ‖screeningResidual X y T‖) hne
  exact ⟨T, (mem_powersetCard.mp hT).2, fun T' hT' =>
    hmin T' (mem_powersetCard.mpr ⟨subset_univ _, hT'⟩)⟩

theorem gaussianRows_smallBall (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (gaussianRows n).real {x | ‖(WithLp.toLp 2 x : Obs n)‖ ≤ r} ≤ (r * √(exp 1) / √n)^n := by
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
  have h := gaussian_smallBall hn hr
  have he : (gaussianRows n).map (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) = stdGaussian (Obs n) :=
    map_pi_eq_stdGaussian
  rw [← he, Measure.map_apply hm Metric.isClosed_closedBall.measurableSet] at h
  have hs : (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) ⁻¹' Metric.closedBall 0 r =
      {x | ‖(WithLp.toLp 2 x : Obs n)‖ ≤ r} := by ext x; simp
  rw [hs] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Small-ball bound for `X v` when `‖v‖² ≥ 2`. -/
theorem design_smallBall (hn : 0 < n) {v : Fin p → ℝ} (hv : 2 ≤ ∑ j, v j ^ 2) {r : ℝ} (hr : 0 < r) :
    (designMeasure n p).real {X | ‖designApply X v‖ ≤ r} ≤ (r/√2 * √(exp 1) / √n)^n := by
  set d := ∑ j, v j ^ 2 with hd
  have hd0 : 0 < d := by linarith
  have hsd : 0 < √d := sqrt_pos.mpr hd0
  let w : Fin p → ℝ := fun j => v j / √d
  have hw : ∑ j, w j ^ 2 = 1 := by
    simp only [w, div_pow, sq_sqrt hd0.le]
    rw [← sum_div, ← hd, div_self hd0.ne']
  have hvw (X : Matrix (Fin n) (Fin p) ℝ) : ‖designApply X v‖ = √d * ‖designApply X w‖ := by
    have h1 : v = √d • w := by
      funext j; simp only [w, Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 : designApply X v = √d • designApply X w := by
      rw [h1, designApply_smul]
    rw [h2, norm_smul, norm_of_nonneg hsd.le]
  have hm : MeasurableSet {x : Fin n → ℝ | ‖(WithLp.toLp 2 x : Obs n)‖ ≤ r/√2} := by
    have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
    exact measurableSet_le (measurable_norm.comp hm) measurable_const
  have h := gaussianRows_smallBall hn (show 0 < r/√2 by positivity)
  rw [← map_design_mulVec hw, map_measureReal_apply (measurable_mulVec w) hm] at h
  refine (measureReal_mono ?_).trans h
  intro X hX
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hX ⊢
  rw [hvw] at hX
  change ‖designApply X w‖ ≤ r/√2
  rw [le_div_iff₀ (by positivity)]
  have h2 : √2 ≤ √d := sqrt_le_sqrt hv
  calc _ ≤ ‖designApply X w‖ * √d := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ r := by linarith

/-- Two different supports of the same size differ in at least two coordinates. -/
theorem indicator_distance {S T : Finset (Fin p)} (hc : T.card = S.card) (hne : T ≠ S) :
    2 ≤ ∑ j, (regressionIndicator S - regressionIndicator T) j ^ 2 := by
  classical
  have h1 : (S \ T).Nonempty := by
    rw [sdiff_nonempty]; intro h
    exact hne (eq_of_subset_of_card_le h hc.le).symm
  have h2 : (T \ S).Nonempty := by
    rw [sdiff_nonempty]; intro h
    exact hne (eq_of_subset_of_card_le h hc.ge)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
  have hab : a ≠ b := fun h => hb2 (h ▸ ha1)
  have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b} : Finset (Fin p)))
    (f := fun j => (regressionIndicator S - regressionIndicator T) j ^ 2) (fun j _ _ => sq_nonneg _)
  rw [sum_pair hab] at h3
  simp only [Pi.sub_apply, regressionIndicator, ha1, ha2, hb1, hb2, if_true, if_false] at h3
  norm_num at h3
  simpa [regressionIndicator] using h3

/-- Union bound over the wrong supports. -/
theorem separation_tail (hn : 0 < n) (σ : ℝ) {k : ℕ} {S : Finset (Fin p)} (hS : S.card = k) {r : ℝ} (hr : 0 < r) :
    (regressionMeasure n p σ).real {ω | ∃ T : Finset (Fin p), T.card = k ∧ T ≠ S ∧
      ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ ≤ r} ≤
      (p.choose k : ℝ) * (r/√2 * √(exp 1) / √n)^n := by
  classical
  have hsub : {ω : Sample n p | ∃ T : Finset (Fin p), T.card = k ∧ T ≠ S ∧
      ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ ≤ r} ⊆
      Prod.fst ⁻¹' ⋃ T ∈ (univ.powersetCard k).filter (· ≠ S),
        {X | ‖designApply X (regressionIndicator S - regressionIndicator T)‖ ≤ r} := by
    rintro ω ⟨T, h1, h2, h3⟩
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h1⟩, h2⟩, h3⟩
  have hb0 : 0 ≤ (r/√2 * √(exp 1) / √n)^n := by positivity
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ (designMeasure n p).real (⋃ T ∈ (univ.powersetCard k).filter (· ≠ S),
        {X | ‖designApply X (regressionIndicator S - regressionIndicator T)‖ ≤ r}) :=
        real_preimage_le measurePreserving_fst _
    _ ≤ ∑ T ∈ (univ.powersetCard k).filter (· ≠ S), _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ (univ.powersetCard k).filter (· ≠ S), (r/√2 * √(exp 1) / √n)^n := by
        refine sum_le_sum fun T hT => ?_
        obtain ⟨h1, h2⟩ := mem_filter.mp hT
        exact design_smallBall hn (indicator_distance ((mem_powersetCard.mp h1).2.trans hS.symm) h2) hr
    _ = (((univ.powersetCard k).filter (· ≠ S)).card : ℝ) * (r/√2 * √(exp 1) / √n)^n := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hb0
        have h := (card_filter_le (univ.powersetCard k : Finset (Finset (Fin p))) (· ≠ S))
        rw [card_powersetCard, card_univ, Fintype.card_fin] at h
        exact_mod_cast h

theorem residual_true (S : Finset (Fin p)) (ω : Sample n p) :
    screeningResidual ω.1 (observation S ω) S = ω.2 := by
  rw [screeningResidual_eq]; unfold observation; abel

theorem residual_wrong (S T : Finset (Fin p)) (ω : Sample n p) :
    screeningResidual ω.1 (observation S ω) T =
      designApply ω.1 (regressionIndicator S - regressionIndicator T) + ω.2 := by
  rw [screeningResidual_eq, designApply_sub]; unfold observation; abel

/-- On the separation event the true support is the strict minimizer. -/
theorem residual_strict {S T : Finset (Fin p)} {ω : Sample n p} {ρ : ℝ} (hz : ‖ω.2‖ ≤ ρ)
    (hT : 2*ρ < ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖) :
    ‖screeningResidual ω.1 (observation S ω) S‖ < ‖screeningResidual ω.1 (observation S ω) T‖ := by
  rw [residual_true, residual_wrong]
  have h := norm_sub_le (designApply ω.1 (regressionIndicator S - regressionIndicator T) + ω.2) ω.2
  rw [add_sub_cancel_right] at h
  linarith

/-- Gaussian noise-norm tail at a general level. -/
theorem noise_norm_tail (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (h : (n:ℝ) * (1+u) ≤ s^2) :
    (noiseMeasure n σ).real {z | σ * s < ‖z‖} ≤ 2 * exp (-((n:ℝ)/8 * min (u^2) u)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hscale : noiseMeasure n σ = (gaussianRows n).map (fun g => WithLp.toLp 2 (fun i => σ * g i)) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (f := fun _ (x : ℝ) => σ * x) (fun _ => by fun_prop)
    have h1 : (gaussianReal 0 1).map (fun x => σ * x) = gaussianReal 0 (σ^2).toNNReal := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    simp_rw [h1] at h
    unfold noiseMeasure gaussianRows
    have hm1 : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
    have hm2 : Measurable (fun (x : Fin n → ℝ) (i : Fin n) => σ * x i) := by fun_prop
    rw [← h, Measure.map_map hm1 hm2]
    rfl
  have hm : MeasurableSet {z : Obs n | σ * s < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hmap : Measurable (fun g : Fin n → ℝ => (WithLp.toLp 2 (fun i => σ * g i) : Obs n)) := by fun_prop
  rw [hscale, map_measureReal_apply hmap hm]
  refine (measureReal_mono ?_).trans (chiSquare_two_sided hn hu)
  intro g hg
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hg ⊢
  have hE : 0 ≤ rowEnergy g := sum_nonneg fun i _ => sq_nonneg _
  have hnorm : ‖(WithLp.toLp 2 (fun i => σ * g i) : Obs n)‖ = σ * √(rowEnergy g) := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖(WithLp.toLp 2 (fun i => σ * g i) : Obs n) i‖^2 = σ^2 * rowEnergy g := by
      simp [rowEnergy, mul_sum, mul_pow]
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq hσ]
  rw [hnorm] at hg
  have h2 : s < √(rowEnergy g) := lt_of_mul_lt_mul_left hg hσ
  have h3 : s^2 < rowEnergy g := (lt_sqrt hs).mp h2
  refine le_abs.mpr (Or.inl ?_)
  rw [le_sub_iff_add_le, le_div_iff₀ hnR]
  linarith

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
