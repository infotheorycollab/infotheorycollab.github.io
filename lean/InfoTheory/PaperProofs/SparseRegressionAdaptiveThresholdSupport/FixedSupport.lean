import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Separation
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.FixedThreshold
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.NullBudget
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Kernel.Basic

/-! Theorem 3(b): the exact integer threshold for fixed `k` and `n`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
open InfoTheory.PaperProofs.CascadeRateDistortion

variable {n p : ℕ}

/-! ### Achievability -/

/-- For `α n > k`, every minimum-residual weight-`k` vector equals `β` with probability `1 - o(1)`,
uniformly over the supports. -/
theorem fixed_support_recovery {k n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (k:ℝ) < α * n) :
    Whp (fun _ => k) (fun _ => n) (noiseLevel α)
      (fun _ S => {ω | ∀ T, MinResidual k ω.1 (observation S ω) T → T = S}) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set K : ℝ := (√2 * √(exp 1) / √n)^n with hK
  have hlim : Tendsto (fun p : ℕ => 2 * exp (-((log (p:ℝ)^2 - n)/8)) + K * (log (p:ℝ)^n / (p:ℝ)^(α*n - k)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have e1 : Tendsto (fun p : ℕ => 2 * exp (-((log (p:ℝ)^2 - n)/8))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℕ => (log (p:ℝ)^2 - n)/8) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-(n:ℝ)) ((tendsto_pow_atTop two_ne_zero).comp hlog)).atTop_div_const
          (by norm_num)
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    have e2 : Tendsto (fun p : ℕ => K * (log (p:ℝ)^n / (p:ℝ)^(α*n - k))) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (sub_pos.mpr hα)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul K
      rw [mul_zero] at h2
      refine h2.congr fun p => ?_
      simp [rpow_natCast]
    simpa using e1.add e2
  refine Whp.of_bound hlim ?_
  have hlog : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
    ((tendsto_pow_atTop two_ne_zero).comp hlog).eventually_ge_atTop (2*(n:ℝ))] with p hp hs hs2 S hS
  change 2*(n:ℝ) ≤ log (p:ℝ)^2 at hs2
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hσ := noiseLevel_pos α hp
  set s := log (p:ℝ) with hsdef
  have hs0 : 0 < s := by linarith
  let E₁ : Set (Sample n p) := Prod.snd ⁻¹' {z | noiseLevel α p * s < ‖z‖}
  let E₂ : Set (Sample n p) := {ω | ∃ T : Finset (Fin p), T.card = k ∧ T ≠ S ∧
      ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ ≤ 2*(noiseLevel α p * s)}
  have hsub : {ω : Sample n p | ∀ T, MinResidual k ω.1 (observation S ω) T → T = S}ᶜ ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    refine hω fun T hT => ?_
    by_contra hTS
    have h1 : ‖ω.2‖ ≤ noiseLevel α p * s := not_lt.mp hcon.1
    have h2 : 2*(noiseLevel α p * s) < ‖designApply ω.1 (regressionIndicator S - regressionIndicator T)‖ :=
      not_le.mp fun h => hcon.2 ⟨T, hT.1, hTS, h⟩
    exact absurd (hT.2 S hS) (not_le.mpr (residual_strict h1 h2))
  have b1 : (regressionMeasure n p (noiseLevel α p)).real E₁ ≤ 2 * exp (-((s^2 - n)/8)) := by
    refine (real_preimage_le measurePreserving_snd _).trans ?_
    have hu : 1 ≤ s^2/n - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hnR]; linarith
    refine (noise_norm_tail (u := s^2/n - 1) hn hσ.le hs0.le (by linarith) (le_of_eq (by field_simp; ring))).trans
      (le_of_eq ?_)
    rw [min_eq_right (by nlinarith)]
    congr 2
    field_simp
  have b2 : (regressionMeasure n p (noiseLevel α p)).real E₂ ≤ K * (s^n / (p:ℝ)^(α*n - k)) := by
    refine (separation_tail hn _ hS (by positivity)).trans ?_
    have h1 : (p.choose k : ℝ) ≤ (p:ℝ)^k := by exact_mod_cast Nat.choose_le_pow p k
    have h2 : 2*(noiseLevel α p * s)/√2 = noiseLevel α p * s * √2 := by
      rw [div_eq_iff (by positivity)]
      calc _ = noiseLevel α p * s * 2 := by ring
        _ = noiseLevel α p * s * (√2 * √2) := by rw [mul_self_sqrt two_pos.le]
        _ = _ := by ring
    have h3 : (2*(noiseLevel α p * s)/√2 * √(exp 1) / √n)^n = noiseLevel α p^n * s^n * K := by
      rw [h2, hK, ← mul_pow, ← mul_pow]; congr 1; ring
    have h4 : noiseLevel α p^n = (p:ℝ)^(-(α*n)) := by
      unfold noiseLevel; rw [← rpow_natCast, ← rpow_mul hpR.le]; congr 1; ring
    rw [h3, h4]
    have hK0 : 0 ≤ K := by positivity
    calc _ ≤ (p:ℝ)^k * ((p:ℝ)^(-(α*n)) * s^n * K) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K * (s^n * ((p:ℝ)^(k:ℝ) * (p:ℝ)^(-(α*n)))) := by rw [rpow_natCast]; ring
      _ = K * (s^n * (p:ℝ)^(-(α*n - k))) := by rw [← rpow_add hpR]; congr 3; ring
      _ = _ := by rw [rpow_neg hpR.le]; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add b1 b2))

/-! ### Converse -/

/-- A possibly randomized estimator: a Markov kernel from `(X, y)` to `ℝ^p`. A measurable function of
`(X, y, U)` with independent internal randomness `U` induces such a kernel. -/
abbrev Estimator (n p : ℕ) := Kernel (Matrix (Fin n) (Fin p) ℝ × Obs n) (Fin p → ℝ)

/-- Success probability `P(β̂(X,y) = β)` under `β ∼ Unif(B_k)`. -/
def estimatorSuccess (k : ℕ) (σ : ℝ) (κ : Estimator n p) : ℝ :=
  (∑ S ∈ (univ : Finset (Fin p)).powersetCard k,
    ∫ ω, (κ (ω.1, observation S ω)).real {regressionIndicator S} ∂(regressionMeasure n p σ)) / (p.choose k)

theorem noiseMeasure_density {σ : ℝ} (hσ : 0 < σ) :
    noiseMeasure n σ = volume.withDensity (fun x => ENNReal.ofReal (gaussianBlockDensity (σ^2) x)) := by
  rw [← gaussianBlock_eq_density n (by positivity)]
  rfl

/-- Lower bound of the noise law by a multiple of Lebesgue measure on the ball of radius `σρ`. -/
theorem noise_lower {σ ρ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1/√(2*π*σ^2))^n * exp (-ρ^2/2)) • volume.restrict (Metric.closedBall (0:Obs n) (σ*ρ)) ≤
      noiseMeasure n σ := by
  have hB : MeasurableSet (Metric.closedBall (0:Obs n) (σ*ρ)) := Metric.isClosed_closedBall.measurableSet
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [noiseMeasure_density hσ, withDensity_apply _ hs, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  calc _ = ∫⁻ _x in s ∩ Metric.closedBall 0 (σ*ρ), ENNReal.ofReal ((1/√(2*π*σ^2))^n * exp (-ρ^2/2)) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ x in s ∩ Metric.closedBall 0 (σ*ρ), ENNReal.ofReal (gaussianBlockDensity (σ^2) x) := by
        refine setLIntegral_mono' (hs.inter hB) fun x hx => ENNReal.ofReal_le_ofReal ?_
        have hx2 : ‖x‖ ≤ σ*ρ := by simpa using hx.2
        have h1 : ‖x‖^2 ≤ σ^2*ρ^2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx2 2
        unfold gaussianBlockDensity
        rw [finrank_euclideanSpace_fin]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left

/-- Total failure over a family of codewords inside a ball. -/
theorem failure_lower {ι : Type*} (C : Finset ι) {φ : ι → Obs n → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hφ0 : ∀ i y, 0 ≤ φ i y) (hφ1 : ∀ i y, φ i y ≤ 1) (hsum : ∀ y, ∑ i ∈ C, φ i y ≤ 1) {m : ι → Obs n} {R ρ σ : ℝ}
    (hm : ∀ i ∈ C, ‖m i‖ ≤ R) (hσ : 0 < σ) (hσρ : σ*ρ ≤ 1) :
    (1/√(2*π*σ^2))^n * exp (-ρ^2/2) * (C.card * volume.real (Metric.closedBall (0:Obs n) (σ*ρ)) -
        volume.real (Metric.closedBall (0:Obs n) (R+1))) ≤
      ∑ i ∈ C, ∫ z, (1 - φ i (m i + z)) ∂(noiseMeasure n σ) := by
  set w := (1/√(2*π*σ^2))^n * exp (-ρ^2/2) with hw
  have hw0 : 0 ≤ w := by positivity
  set B := Metric.closedBall (0:Obs n) (σ*ρ) with hB
  set B' := Metric.closedBall (0:Obs n) (R+1) with hB'
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBm' : MeasurableSet B' := Metric.isClosed_closedBall.measurableSet
  have hBf : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hBf' : volume B' ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBf.lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict B') := ⟨by simpa using hBf'.lt_top⟩
  have hint (i) (μ : Measure (Obs n)) [IsFiniteMeasure μ] : Integrable (φ i) μ :=
    Integrable.of_bound (hφm i).aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [norm_of_nonneg (hφ0 i y)]; exact hφ1 i y)
  have hint2 (i) (μ : Measure (Obs n)) [IsFiniteMeasure μ] : Integrable (fun z => φ i (m i + z)) μ :=
    Integrable.of_bound ((hφm i).comp (measurable_const_add _)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by rw [norm_of_nonneg (hφ0 i _)]; exact hφ1 i _)
  have hone (i) (hi : i ∈ C) : w * (volume.real B - ∫ y in B', φ i y) ≤
      ∫ z, (1 - φ i (m i + z)) ∂(noiseMeasure n σ) := by
    have h1 := integral_mono_measure (noise_lower (n := n) (ρ := ρ) hσ)
      (f := fun z => 1 - φ i (m i + z)) (Eventually.of_forall fun z => sub_nonneg.mpr (hφ1 i _))
      ((integrable_const 1).sub (hint2 i _))
    rw [integral_smul_measure, ENNReal.toReal_ofReal hw0, smul_eq_mul,
      integral_sub (integrable_const _) (hint2 i _)] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hw0) h1
    rw [setIntegral_const, smul_eq_mul, mul_one]
    refine sub_le_sub_left ?_ _
    -- translate and enlarge the ball
    rw [← integral_indicator hBm, ← integral_indicator hBm']
    have ht : ∫ z, B.indicator (fun z => φ i (m i + z)) z = ∫ y, B.indicator (fun z => φ i (m i + z)) (-(m i) + y) :=
      (integral_add_left_eq_self _ _).symm
    rw [ht]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => hφ0 i _) _)
      ((integrable_indicator_iff hBm').mpr (hint i _)) (Eventually.of_forall fun y => ?_)
    change B.indicator (fun z => φ i (m i + z)) (-(m i) + y) ≤ B'.indicator (φ i) y
    by_cases hy : -(m i) + y ∈ B
    · have hy' : y ∈ B' := by
        rw [hB, mem_closedBall_zero_iff] at hy
        rw [hB', mem_closedBall_zero_iff]
        calc ‖y‖ = ‖m i + (-(m i) + y)‖ := by rw [add_neg_cancel_left]
          _ ≤ ‖m i‖ + ‖-(m i) + y‖ := norm_add_le _ _
          _ ≤ R + 1 := add_le_add (hm i hi) (hy.trans hσρ)
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', add_neg_cancel_left]
    · rw [Set.indicator_of_notMem hy]; exact Set.indicator_nonneg (fun _ _ => hφ0 i _) _
  have htot : ∑ i ∈ C, ∫ y in B', φ i y ≤ volume.real B' := by
    rw [← integral_finsetSum _ fun i _ => hint i _]
    calc _ ≤ ∫ _y in B', (1:ℝ) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i _) (integrable_const _) hsum
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  calc _ ≤ w * (C.card * volume.real B - ∑ i ∈ C, ∫ y in B', φ i y) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left htot _) hw0
    _ = ∑ i ∈ C, w * (volume.real B - ∫ y in B', φ i y) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hone

/-- `P(‖X 1_S‖ ≤ 5√(nk)) ≥ 3/4`. -/
theorem codeword_bounded {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {S : Finset (Fin p)} (hS : S.card = k) :
    3/4 ≤ (designMeasure n p).real {X | ‖designApply X (regressionIndicator S)‖ ≤ 5*√((n:ℝ)*k)} := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  let v : Fin p → ℝ := (1/√(k:ℝ)) • regressionIndicator S
  have hv : ∑ j, v j ^ 2 = 1 := by
    have h1 : ∑ j, regressionIndicator S j ^ 2 = k := by simp [regressionIndicator, hS]
    simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_sum, h1, div_pow, one_pow, sq_sqrt hkR.le]; field_simp
  have h := design_energy_tail (n := n) hn hv (u := 24) (by norm_num)
  have hm : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | ‖designApply X (regressionIndicator S)‖ ≤ 5*√((n:ℝ)*k)} :=
    measurableSet_le (measurable_norm.comp (measurable_designApply _)) measurable_const
  have hsub : {X : Matrix (Fin n) (Fin p) ℝ | ‖designApply X (regressionIndicator S)‖ ≤ 5*√((n:ℝ)*k)}ᶜ ⊆
      {X | 24 ≤ |‖designApply X v‖^2/n - 1|} := by
    intro X hX
    have h1 : 5*√((n:ℝ)*k) < ‖designApply X (regressionIndicator S)‖ := not_le.mp hX
    have h2 : 25*((n:ℝ)*k) < ‖designApply X (regressionIndicator S)‖^2 := by
      have h3 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      rw [mul_pow, sq_sqrt (by positivity)] at h3
      linarith
    change 24 ≤ |‖designApply X v‖^2/n - 1|
    refine le_abs.mpr (Or.inl ?_)
    simp only [v]
    rw [designApply_smul, norm_smul, mul_pow, norm_of_nonneg (by positivity), div_pow, one_pow, sq_sqrt hkR.le,
      le_sub_iff_add_le, le_div_iff₀ (by linarith), one_div, inv_mul_eq_div, le_div_iff₀ hkR]
    linarith
  have h2 := (measureReal_mono hsub).trans h
  rw [measureReal_compl hm, probReal_univ] at h2
  have h3 : 2 * exp (-((n:ℝ)/8 * min ((24:ℝ)^2) 24)) ≤ 1/4 := by
    have h4 : min ((24:ℝ)^2) 24 = 24 := by norm_num
    rw [h4]
    have h5 : (8:ℝ) ≤ exp 3 := by
      have h6 := add_one_le_exp (1:ℝ)
      calc (8:ℝ) = (1+1)^3 := by norm_num
        _ ≤ exp 1^3 := by gcongr
        _ = exp 3 := by rw [← exp_nat_mul]; norm_num
    have h7 : exp (-((n:ℝ)/8*24)) ≤ (exp 3)⁻¹ := by
      rw [← exp_neg]; exact exp_le_exp.mpr (by linarith)
    have h8 : (exp 3)⁻¹ ≤ (8:ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
    linarith
  linarith

theorem measurable_success (κ : Estimator n p) (S : Finset (Fin p)) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × Obs n => (κ q).real {regressionIndicator S}) :=
  (κ.measurable_coe (measurableSet_singleton _)).ennreal_toReal

/-- Averaged failure bound for every estimator at a fixed dimension. -/
theorem estimator_failure {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hkp : k ≤ p) {σ ρ : ℝ} (hσ : 0 < σ)
    (hσρ : σ*ρ ≤ 1) (κ : Estimator n p) [IsMarkovKernel κ] :
    (1/√(2*π*σ^2))^n * exp (-ρ^2/2) * (3/4 * (p.choose k : ℝ) * volume.real (Metric.closedBall (0:Obs n) (σ*ρ)) -
        volume.real (Metric.closedBall (0:Obs n) (5*√((n:ℝ)*k)+1))) ≤
      (p.choose k : ℝ) * (1 - estimatorSuccess k σ κ) := by
  classical
  set w := (1/√(2*π*σ^2))^n * exp (-ρ^2/2) with hw
  have hw0 : 0 ≤ w := by positivity
  set R := 5*√((n:ℝ)*k) with hR
  set V := volume.real (Metric.closedBall (0:Obs n) (σ*ρ)) with hV
  set V' := volume.real (Metric.closedBall (0:Obs n) (R+1)) with hV'
  have hV0 : 0 ≤ V := measureReal_nonneg
  let P := (univ : Finset (Fin p)).powersetCard k
  have hPc : (P.card : ℝ) = p.choose k := by simp [P]
  have hM : (0:ℝ) < p.choose k := by exact_mod_cast Nat.choose_pos hkp
  let φ (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (y : Obs n) : ℝ := (κ (X, y)).real {regressionIndicator S}
  have hφ0 (X S y) : 0 ≤ φ X S y := measureReal_nonneg
  have hφ1 (X S y) : φ X S y ≤ 1 := measureReal_le_one
  have hφm (S) : Measurable (fun ω : Sample n p => φ ω.1 S (observation S ω)) := by
    have hpair : Measurable (fun ω : Sample n p => (ω.1, observation S ω)) :=
      measurable_fst.prodMk (measurable_observation S)
    exact (measurable_success κ S).comp hpair
  have hφi (S) : Integrable (fun ω : Sample n p => φ ω.1 S (observation S ω)) (regressionMeasure n p σ) :=
    Integrable.of_bound (hφm S).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [norm_of_nonneg (hφ0 _ _ _)]; exact hφ1 _ _ _)
  -- the supports give disjoint outputs
  have hsum (X y) (C : Finset (Finset (Fin p))) : ∑ S ∈ C, φ X S y ≤ 1 := by
    have hinj : Function.Injective (regressionIndicator : Finset (Fin p) → Fin p → ℝ) := by
      intro A B hAB
      ext j
      have h1 := congrFun hAB j
      unfold regressionIndicator at h1
      by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [ha, hb] at h1 ⊢
    have h1 := measureReal_biUnion_finset (μ := κ (X, y)) (s := C) (f := fun S => {regressionIndicator S})
      (fun A _ B _ hAB => Set.disjoint_singleton.mpr fun h => hAB (hinj h)) (fun S _ => measurableSet_singleton _)
    change ∑ S ∈ C, (κ (X, y)).real {regressionIndicator S} ≤ 1
    rw [← h1]; exact measureReal_le_one
  -- per-design bound
  let good (S : Finset (Fin p)) : Set (Matrix (Fin n) (Fin p) ℝ) := {X | ‖designApply X (regressionIndicator S)‖ ≤ R}
  have hgood (S) : MeasurableSet (good S) :=
    measurableSet_le (measurable_norm.comp (measurable_designApply _)) measurable_const
  let fail (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) : ℝ :=
    ∫ z, (1 - φ X S (designApply X (regressionIndicator S) + z)) ∂(noiseMeasure n σ)
  have hX (X : Matrix (Fin n) (Fin p) ℝ) :
      w * ((∑ S ∈ P, (good S).indicator (fun _ => (1:ℝ)) X) * V - V') ≤ ∑ S ∈ P, fail X S := by
    let C := P.filter fun S => X ∈ good S
    have h1 := failure_lower (n := n) C (φ := φ X) (m := fun S => designApply X (regressionIndicator S)) (R := R)
      (ρ := ρ) (σ := σ) (fun S => (measurable_success κ S).comp measurable_prodMk_left) (hφ0 X) (hφ1 X)
      (fun y => hsum X y C) (fun S hS => (mem_filter.mp hS).2) hσ hσρ
    have h2 : (C.card : ℝ) = ∑ S ∈ P, (good S).indicator (fun _ => (1:ℝ)) X := by
      rw [card_filter]; push_cast
      exact sum_congr rfl fun S _ => by by_cases h : X ∈ good S <;> simp [h]
    rw [← h2]
    refine h1.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => ?_)
    exact integral_nonneg fun z => sub_nonneg.mpr (hφ1 _ _ _)
  -- integrate over the design
  have hfi (S) : Integrable (fun ω : Sample n p => 1 - φ ω.1 S (observation S ω)) (regressionMeasure n p σ) :=
    (integrable_const 1).sub (hφi S)
  have hfail (S) : ∫ X, fail X S ∂(designMeasure n p) =
      1 - ∫ ω, φ ω.1 S (observation S ω) ∂(regressionMeasure n p σ) := by
    have h1 := integral_prod (fun ω : Sample n p => 1 - φ ω.1 S (observation S ω)) (hfi S)
    rw [← show regressionMeasure n p σ = (designMeasure n p).prod (noiseMeasure n σ) from rfl,
      integral_sub (integrable_const _) (hφi S), integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  have hfailI (S) : Integrable (fun X => fail X S) (designMeasure n p) := (hfi S).integral_prod_left
  have hgi (S) : Integrable ((good S).indicator fun _ => (1:ℝ)) (designMeasure n p) :=
    (integrable_const _).indicator (hgood S)
  have hlhs : Integrable (fun X => w * ((∑ S ∈ P, (good S).indicator (fun _ => (1:ℝ)) X) * V - V')) (designMeasure n p) :=
    (((integrable_finsetSum P fun S _ => hgi S).mul_const V).sub (integrable_const _)).const_mul w
  have hmono := integral_mono hlhs (integrable_finsetSum P fun S _ => hfailI S) hX
  rw [integral_finsetSum _ fun S _ => hfailI S, integral_const_mul,
    integral_sub ((integrable_finsetSum P fun S _ => hgi S).mul_const V) (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_mul_const, integral_finsetSum _ fun S _ => hgi S] at hmono
  have hE : 3/4 * (p.choose k : ℝ) ≤ ∑ S ∈ P, ∫ X, (good S).indicator (fun _ => (1:ℝ)) X ∂(designMeasure n p) := by
    calc _ = ∑ _S ∈ P, (3/4:ℝ) := by rw [sum_const, nsmul_eq_mul, hPc]; ring
      _ ≤ _ := by
        refine sum_le_sum fun S hS => ?_
        rw [integral_indicator (hgood S), setIntegral_const, smul_eq_mul, mul_one]
        exact codeword_bounded hk hn (mem_powersetCard.mp hS).2
  have hR : ∑ S ∈ P, ∫ X, fail X S ∂(designMeasure n p) = (p.choose k : ℝ) * (1 - estimatorSuccess k σ κ) := by
    simp_rw [hfail]
    unfold estimatorSuccess
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hPc, mul_sub, mul_div_cancel₀ _ hM.ne', mul_one]
  rw [hR] at hmono
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw0) hmono
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hE hV0) _

/-- The converse with a constant depending only on `(k,n)`: at `α n ≤ k` every randomized estimator has
success probability at most `1 - c₀` for all large `p`. -/
theorem fixed_support_converse {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ α : ℝ, 0 < α → α * n ≤ k →
      ∀ᶠ p : ℕ in atTop, ∀ (κ : Estimator n p) [IsMarkovKernel κ],
        estimatorSuccess k (noiseLevel α p) κ ≤ 1 - c₀ := by
  set R : ℝ := 5*√((n:ℝ)*k)+1 with hR
  have hR1 : 1 ≤ R := by have := sqrt_nonneg ((n:ℝ)*k); linarith
  set D : ℝ := 2^k * (k.factorial : ℝ) with hD
  have hD1 : 1 ≤ D := by
    have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    nlinarith
  set ρ : ℝ := 4*D*R with hρ
  have hρ1 : 1 ≤ ρ := by nlinarith
  set ω₁ : ℝ := volume.real (Metric.ball (0:Obs n) 1) with hω
  have hω0 : 0 < ω₁ := by
    refine ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' ?_
    exact measure_ball_lt_top.ne
  have hball (r : ℝ) (hr : 0 ≤ r) : volume.real (Metric.closedBall (0:Obs n) r) = r^n * ω₁ := by
    have h := Measure.addHaar_closedBall (volume : Measure (Obs n)) 0 hr
    unfold Measure.real
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  refine ⟨(1/√(2*π))^n * exp (-ρ^2/2) * ω₁, by positivity, fun α hα hαn => ?_⟩
  filter_upwards [eventually_ge_atTop (2*k), eventually_ge_atTop 1,
    ((noiseLevel_tendsto hα).mul_const ρ).eventually (gt_mem_nhds (by rw [zero_mul]; exact one_pos))]
    with p hp2 hp1 hσρ κ hκ
  have hkp : k ≤ p := by omega
  have hσ := noiseLevel_pos α hp1
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hM : (0:ℝ) < p.choose k := by exact_mod_cast Nat.choose_pos hkp
  have h := estimator_failure hk hn hkp hσ hσρ.le κ
  set s := noiseLevel α p with hs
  rw [← hR, hball _ (by positivity), hball _ (by linarith)] at h
  -- `σ^{-n} ≤ D · C(p,k)`
  have hsn : 1 ≤ s^n * (D * p.choose k) := by
    have h1 : s^n = ((p:ℝ)^(α*n))⁻¹ := by
      rw [hs]; unfold noiseLevel
      rw [← rpow_natCast, ← rpow_mul (by linarith), ← rpow_neg (by linarith)]; congr 1; ring
    have h2 : (p:ℝ)^(α*n) ≤ (p:ℝ)^k := by
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hpR hαn
    have h3 := Nat.pow_le_choose (α := ℝ) k p
    have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h3
    have h4 : (p:ℝ)/2 ≤ ((p + 1 - k : ℕ):ℝ) := by
      rw [div_le_iff₀ two_pos]
      have : p ≤ (p+1-k)*2 := by omega
      exact_mod_cast this
    have h5 : ((p:ℝ)/2)^k ≤ (p.choose k : ℝ) * k.factorial := (pow_le_pow_left₀ (by positivity) h4 k).trans (by
      push_cast at h3 ⊢; exact h3)
    have h6 : (p:ℝ)^k ≤ D * p.choose k := by
      rw [div_pow, div_le_iff₀ (by positivity)] at h5
      rw [hD]; linarith
    rw [h1, inv_mul_eq_div, one_le_div (by positivity)]
    exact h2.trans h6
  have hρn : 4*D*R^n ≤ ρ^n := by
    rw [hρ, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_self_pow₀ (by linarith) (by omega)
  have hconst : (1/√(2*π*s^2))^n * s^n = (1/√(2*π))^n := by
    rw [← mul_pow, sqrt_mul (by positivity), sqrt_sq hσ.le]
    congr 1; field_simp
  set u := (1/√(2*π*s^2))^n with hu
  have hu0 : 0 ≤ u := by positivity
  set e := exp (-ρ^2/2) with he
  have he0 : 0 < e := exp_pos _
  -- lower bound of the bracket
  have hb : s^n * (p.choose k : ℝ) ≤ 3/4 * p.choose k * (s*ρ)^n - R^n := by
    have hsn0 : 0 < s^n * (p.choose k : ℝ) := by positivity
    have h1 : R^n ≤ s^n * p.choose k * (D * R^n) := by
      have h2 := mul_le_mul_of_nonneg_right hsn (show 0 ≤ R^n by positivity)
      linarith
    have h2 : s^n * p.choose k * (4*D*R^n) ≤ s^n * p.choose k * ρ^n := mul_le_mul_of_nonneg_left hρn hsn0.le
    have h3 : 1 ≤ D * R^n := by
      have : (1:ℝ) ≤ R^n := one_le_pow₀ hR1
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hsn0.le
    rw [mul_pow]
    nlinarith
  have h7 : u * e * (s^n * (p.choose k : ℝ) * ω₁) ≤
      u * e * (3/4 * p.choose k * ((s*ρ)^n * ω₁) - R^n * ω₁) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hb hω0.le
    linarith
  have h8 : (p.choose k : ℝ) * ((1/√(2*π))^n * e * ω₁) ≤ p.choose k * (1 - estimatorSuccess k s κ) := by
    refine le_trans (le_of_eq ?_) (h7.trans h)
    rw [← hconst]; ring
  have h9 := le_of_mul_le_mul_left h8 hM
  linarith

theorem estimatorSuccess_nonneg (k : ℕ) (σ : ℝ) (κ : Estimator n p) : 0 ≤ estimatorSuccess k σ κ :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg fun _ => measureReal_nonneg) (Nat.cast_nonneg _)

/-- The printed form: `limsup_p P(β̂ = β) ≤ 1 - c₀ < 1`. -/
theorem fixed_support_converse_limsup {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ 1 - c₀ < 1 ∧ ∀ α : ℝ, 0 < α → α * n ≤ k →
      ∀ (κ : ∀ p, Estimator n p) [∀ p, IsMarkovKernel (κ p)],
        limsup (fun p => estimatorSuccess k (noiseLevel α p) (κ p)) atTop ≤ 1 - c₀ := by
  obtain ⟨c₀, h0, h⟩ := fixed_support_converse hk hn
  refine ⟨c₀, h0, by linarith, fun α hα hαn κ hκ => ?_⟩
  refine limsup_le_of_le ?_ ((h α hα hαn).mono fun p hp => hp (κ p))
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun p => estimatorSuccess k (noiseLevel α p) (κ p)) :=
    isBoundedUnder_of ⟨0, fun p => estimatorSuccess_nonneg _ _ _⟩
  exact hb.isCoboundedUnder_le

/-- Theorem 3(b), assembled at `n_min = ⌊k/α⌋ + 1`, together with the limit of `n_IT`. -/
theorem fixed_support_threshold {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    (⌊(k:ℝ)/α⌋₊ + 1 ≤ n → Whp (fun _ => k) (fun _ => n) (noiseLevel α)
      (fun _ S => {ω | ∀ T, MinResidual k ω.1 (observation S ω) T → T = S})) ∧
    (n ≤ ⌊(k:ℝ)/α⌋₊ → α * n ≤ k) ∧
    Tendsto (fun p : ℕ => fixedSupportInfoThreshold k α p) atTop (𝓝 ((k:ℝ)/α)) := by
  refine ⟨fun h => fixed_support_recovery hn ((fixedSupportIntegerCutoff hα).mp h), fun h => ?_,
    fixedSupportInfoThreshold_limit hk hα⟩
  by_contra h1
  have := (fixedSupportIntegerCutoff (n := n) hα).mpr (not_le.mp h1)
  omega

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
