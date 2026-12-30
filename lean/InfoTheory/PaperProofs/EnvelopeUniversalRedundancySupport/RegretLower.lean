import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.RegretBounds

/-! A lower bound for the Shtarkov sum of an envelope whose first letter is unconstrained. -/

open MeasureTheory Measure InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The count vector with `m` at the letter `0` followed by `z`. -/
def consCounts (m : ℕ) (z : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => z j

/-- One count vector: the product of capped masses times a Poisson mass for the free letter. -/
theorem capped_mul_poisson_le (f : ℕ → ℝ≥0) (h0 : 1 ≤ f 0) (L : ℕ)
    (hs : ∑ j ∈ Finset.range L, f (j + 1) ≤ 1) {t : ℝ≥0} (ht : 0 < t) (z : ℕ → ℕ)
    (hz : ∀ j, L ≤ j → z j = 0) (m n : ℕ) (hn : m + ∑ j ∈ Finset.range L, z j = n) :
    (∏ j ∈ Finset.range L, cappedPoissonMass (t * f (j + 1)) (z j)) *
        poissonMeasure (t - ∑ j ∈ Finset.range L, min (z j : ℝ≥0) (t * f (j + 1))) {m} ≤
      poissonMeasure t {n} * ⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)),
        envelopeHistogramMeasure n P.val {consCounts m z} := by
  classical
  let r (j : ℕ) : ℝ≥0 := min (z j : ℝ≥0) (t * f (j + 1))
  have hr0 (j : ℕ) (hj : L ≤ j) : r j = 0 := by simp [r, hz j hj]
  set R := ∑ j ∈ Finset.range L, r j with hR
  have hRt : R ≤ t := by
    calc R ≤ ∑ j ∈ Finset.range L, t * f (j + 1) := Finset.sum_le_sum fun j _ => min_le_right _ _
      _ = t * ∑ j ∈ Finset.range L, f (j + 1) := by rw [Finset.mul_sum]
      _ ≤ t * 1 := by gcongr
      _ = t := mul_one t
  let p : ℕ → ℝ≥0 := fun j => match j with
    | 0 => (t - R) / t
    | j + 1 => r j / t
  have hp0 : p 0 = (t - R) / t := rfl
  have hps (j : ℕ) : p (j + 1) = r j / t := rfl
  have hout (j : ℕ) (hj : j ∉ Finset.range (L + 1)) : p j = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := Finset.mem_range.not.mp hj; omega⟩
    rw [hps, hr0 i (by have := Finset.mem_range.not.mp hj; omega), zero_div]
  have hsum : ∑' j, (p j : ℝ≥0∞) = 1 := by
    rw [tsum_eq_sum (s := Finset.range (L + 1)) (fun j hj => by rw [hout j hj]; rfl),
      ← ENNReal.ofNNReal_finsetSum, Finset.sum_range_succ', hp0]
    simp_rw [hps]
    rw [← Finset.sum_div, ← hR, ← add_div, add_tsub_cancel_of_le hRt, div_self ht.ne']
    rfl
  let P : PMF ℕ := ⟨fun j => p j, hsum ▸ ENNReal.summable.hasSum⟩
  have hPp (j : ℕ) : (P j).toNNReal = p j := ENNReal.toNNReal_coe _
  have hP : P ∈ envelopeClass (fun j => (f j : ℝ≥0∞)) := by
    intro j
    change (p j : ℝ≥0∞) ≤ f j
    rw [ENNReal.coe_le_coe]
    cases j with
    | zero => exact (div_le_one_of_le₀ tsub_le_self zero_le).trans h0
    | succ j =>
      rw [hps, div_le_iff₀ ht, mul_comm]
      exact min_le_right _ _
  have hA (j : ℕ) (hj : j ∉ Finset.range (L + 1)) : consCounts m z j = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := Finset.mem_range.not.mp hj; omega⟩
    exact hz i (by have := Finset.mem_range.not.mp hj; omega)
  have hsumy : ∑ j ∈ Finset.range (L + 1), consCounts m z j = n := by
    rw [Finset.sum_range_succ', ← hn, add_comm]; rfl
  have key := poissonCountMass_eq_clock_mul_histogram n P t (Finset.range (L + 1))
    (consCounts m z) hA hsumy
  rw [tprod_eq_prod (s := Finset.range (L + 1)) (fun j hj => by
    rw [hPp, hout j hj, hA j hj, mul_zero, poissonMeasure_real_singleton]; simp),
    Finset.prod_range_succ'] at key
  have e0 : t * (P 0).toNNReal = t - R := by rw [hPp, hp0, mul_div_cancel₀ _ ht.ne']
  have es (j : ℕ) : t * (P (j + 1)).toNNReal = r j := by rw [hPp, hps, mul_div_cancel₀ _ ht.ne']
  simp_rw [es] at key
  rw [e0] at key
  have key' : (∏ j ∈ Finset.range L, cappedPoissonMass (t * f (j + 1)) (z j)) *
      poissonMeasure (t - R) {m} = poissonMeasure t {n} *
        envelopeHistogramMeasure n P {consCounts m z} := by
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ =>
      cappedPoissonMass_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
    exact key
  rw [key']
  gcongr
  exact le_iSup (fun P : envelopeClass (fun j => (f j : ℝ≥0∞)) =>
    envelopeHistogramMeasure n P.val {consCounts m z}) ⟨P, hP⟩

/-- Extension by zero of a finite count vector. -/
def extendCounts {L : ℕ} (z : Fin L → ℕ) (j : ℕ) : ℕ := if h : j < L then z ⟨j, h⟩ else 0

theorem extendCounts_fin {L : ℕ} (z : Fin L → ℕ) (i : Fin L) : extendCounts z i = z i := by
  simp [extendCounts]

/-- The product of the tilted laws on finitely many letters. -/
noncomputable def finiteTilted {L : ℕ} (a : Fin L → ℝ≥0) : Measure (Fin L → ℕ) :=
  Measure.pi fun i => (tiltedPoissonLaw (a i)).toMeasure

instance {L : ℕ} (a : Fin L → ℝ≥0) : IsProbabilityMeasure (finiteTilted a) := by
  unfold finiteTilted; infer_instance

theorem prod_capped_eq {L : ℕ} (a : Fin L → ℝ≥0) (z : Fin L → ℕ) :
    ∏ i, cappedPoissonMass (a i) (z i) =
      (∏ i, poissonShtarkovSum (a i)) * finiteTilted a {z} := by
  rw [finiteTilted, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), tiltedPoissonLaw_apply,
    ENNReal.mul_div_cancel (zero_lt_one.trans_le (one_le_poissonShtarkovSum _)).ne'
      (poissonShtarkovSum_ne_top' _)]

/-- Summation of the pointwise bound over a set of count vectors. -/
theorem product_mul_measure_le (f : ℕ → ℝ≥0) (h0 : 1 ≤ f 0) (L : ℕ)
    (hs : ∑ j ∈ Finset.range L, f (j + 1) ≤ 1) {t : ℝ≥0} (ht : 0 < t) (n : ℕ) (κ : ℝ≥0∞)
    (G : Set (Fin L → ℕ)) (hG1 : ∀ z ∈ G, ∑ i, z i ≤ n)
    (hG2 : ∀ z ∈ G, κ ≤ poissonMeasure (t - ∑ i, min (z i : ℝ≥0) (t * f (i + 1)))
      {n - ∑ i, z i}) :
    (∏ i : Fin L, poissonShtarkovSum (t * f (i + 1))) * κ *
        finiteTilted (fun i : Fin L => t * f (i + 1)) G ≤
      poissonMeasure t {n} * shtarkovSum (fun j => (f j : ℝ≥0∞)) n := by
  classical
  set a : Fin L → ℝ≥0 := fun i => t * f (i + 1) with ha
  let e : G → envelopeCountSlice n := fun z =>
    ⟨consCounts (n - ∑ i, z.val i) (extendCounts z.val), by
      change (∑' j, (consCounts _ (extendCounts z.val) j : ℝ≥0∞)) = n
      rw [tsum_eq_sum (s := Finset.range (L + 1)) (fun j hj => by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := Finset.mem_range.not.mp hj; omega⟩
        have : ¬ i < L := by have := Finset.mem_range.not.mp hj; omega
        simp [consCounts, extendCounts, this]), Finset.sum_range_succ', Finset.sum_range]
      simp only [consCounts, extendCounts_fin]
      have := hG1 z.val z.property
      rw [← Nat.cast_sum, ← Nat.cast_add]
      congr 1
      omega⟩
  have he : Function.Injective e := by
    intro z w h
    apply Subtype.ext
    funext i
    have := congrFun (congrArg Subtype.val h) (i.val + 1)
    simpa only [e, consCounts, extendCounts_fin] using this
  have hpt (z : G) : (∏ i, poissonShtarkovSum (a i)) * κ * finiteTilted a {z.val} ≤
      poissonMeasure t {n} * ⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)),
        envelopeHistogramMeasure n P.val {(e z).val} := by
    have h1 := capped_mul_poisson_le f h0 L hs ht (extendCounts z.val)
      (fun j hj => by simp [extendCounts, not_lt.mpr hj]) (n - ∑ i, z.val i) n (by
        rw [Finset.sum_range]
        simp only [extendCounts_fin]
        have := hG1 z.val z.property
        omega)
    rw [Finset.prod_range, Finset.sum_range] at h1
    simp only [extendCounts_fin] at h1
    refine le_trans ?_ h1
    rw [prod_capped_eq (fun i : Fin L => t * f (i + 1)) z.val]
    calc _ = (∏ i, poissonShtarkovSum (a i)) * finiteTilted a {z.val} * κ := by ring
      _ ≤ _ := by
        gcongr
        exact hG2 z.val z.property
  have hGm : finiteTilted a G = ∑' z : G, finiteTilted a {z.val} := by
    have h := lintegral_countable (μ := finiteTilted a) (fun _ => 1) (s := G) (Set.to_countable _)
    rw [lintegral_const, Measure.restrict_apply_univ] at h
    simpa only [one_mul] using h
  rw [hGm, ← ENNReal.tsum_mul_left, shtarkovSum_eq_tsum_histogram, ← ENNReal.tsum_mul_left]
  exact (tsum_le_tsum hpt).trans (ENNReal.tsum_comp_le_tsum_of_injective he
    (fun y : envelopeCountSlice n => poissonMeasure t {n} *
      ⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)), envelopeHistogramMeasure n P.val {y.val}))

theorem meanExcess_bounds (a : ℝ≥0) : 0 ≤ meanExcess a ∧ meanExcess a ≤ a := by
  rw [← integral_excess_eq]
  exact ⟨integral_nonneg fun k => le_max_right _ _, (excess_moments a).2.2.2⟩

/-- The good event has probability at least `3/8`. -/
theorem good_event {L : ℕ} (a : Fin L → ℝ≥0) {t : ℝ} (ht : 0 < t)
    (ha : ∑ i, (a i : ℝ) ≤ t / 8) :
    ENNReal.ofReal (3 / 8) ≤ finiteTilted a {z | (∑ i, (z i : ℝ)) ≤ t / 2 ∧
      |∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)| < √t} := by
  classical
  set μ := finiteTilted a with hμ
  have hmp (i : Fin L) : MeasurePreserving (fun z : Fin L → ℕ => z i) μ
      (tiltedPoissonLaw (a i)).toMeasure := by
    rw [hμ, finiteTilted]; exact measurePreserving_eval _ i
  have hint (g : ℕ → ℝ) (i : Fin L) :
      ∫ z, g (z i) ∂μ = ∫ k, g k ∂(tiltedPoissonLaw (a i)).toMeasure :=
    integral_comp_eval (i := i) Measurable.of_discrete.aestronglyMeasurable
  -- the total count
  have i1 (i : Fin L) : Integrable (fun z : Fin L → ℕ => (z i : ℝ)) μ :=
    (hmp i).integrable_comp_of_integrable (integral_tilted_id (a i)).1
  have m1 : ∫ z, ∑ i, (z i : ℝ) ∂μ ≤ t / 4 := by
    rw [integral_finsetSum _ fun i _ => i1 i]
    calc _ ≤ ∑ i, 2 * (a i : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [hint (fun k => (k : ℝ)) i]; exact (integral_tilted_id (a i)).2
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  have p1 : μ.real {z | t / 2 < ∑ i, (z i : ℝ)} ≤ 1 / 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun z : Fin L → ℕ => ∑ i, (z i : ℝ))
      (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
      (integrable_finsetSum _ fun i _ => i1 i) (t / 2)
    have h2 : μ.real {z | t / 2 < ∑ i, (z i : ℝ)} ≤ μ.real {z | t / 2 ≤ ∑ i, (z i : ℝ)} :=
      measureReal_mono fun z (hz : t / 2 < ∑ i, (z i : ℝ)) =>
        (show t / 2 ≤ ∑ i, (z i : ℝ) from hz.le)
    have h3 : t / 2 * μ.real {z | t / 2 ≤ ∑ i, (z i : ℝ)} ≤ t / 4 := h.trans m1
    nlinarith
  -- the excess
  have hmem (i : Fin L) : MemLp (excess (a i)) 2 (tiltedPoissonLaw (a i)).toMeasure :=
    (excess_moments (a i)).1
  have hD : MemLp (fun z : Fin L → ℕ => ∑ i, excess (a i) (z i)) 2 μ :=
    memLp_finsetSum _ fun i _ => (hmem i).comp_measurePreserving (hmp i)
  have mD : ∫ z, ∑ i, excess (a i) (z i) ∂μ = ∑ i, meanExcess (a i) := by
    have i2 (i : Fin L) : Integrable (fun z : Fin L → ℕ => excess (a i) (z i)) μ :=
      (hmp i).integrable_comp_of_integrable (excess_moments (a i)).2.2.1
    rw [integral_finsetSum _ fun i _ => i2 i]
    exact Finset.sum_congr rfl fun i _ => by rw [hint (excess (a i)) i, integral_excess_eq]
  have vD : variance (fun z : Fin L → ℕ => ∑ i, excess (a i) (z i)) μ ≤ t / 8 := by
    have e : (fun z : Fin L → ℕ => ∑ i, excess (a i) (z i)) =
        ∑ i, fun z : Fin L → ℕ => excess (a i) (z i) := by
      funext z; rw [Finset.sum_apply]
    rw [e, hμ, finiteTilted, variance_sum_pi hmem]
    refine (Finset.sum_le_sum fun i _ => ?_).trans ha
    refine (variance_le_expectation_sq (hmem i).aestronglyMeasurable).trans ?_
    exact (excess_moments (a i)).2.1
  have p2 : μ.real {z | √t ≤ |∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)|} ≤ 1 / 8 := by
    have h := meas_ge_le_variance_div_sq hD (Real.sqrt_pos.mpr ht)
    rw [mD, Real.sq_sqrt ht.le] at h
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (h.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ ht]
    linarith
  set G : Set (Fin L → ℕ) := {z | (∑ i, (z i : ℝ)) ≤ t / 2 ∧
      |∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)| < √t} with hG
  have hc : μ.real Gᶜ ≤ 1 / 2 + 1 / 8 := by
    refine (measureReal_mono (?_ : Gᶜ ⊆ {z | t / 2 < ∑ i, (z i : ℝ)} ∪
      {z | √t ≤ |∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)|})).trans
      ((measureReal_union_le _ _).trans (add_le_add p1 p2))
    intro z hz
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le] at hn
    exact hz hn
  have hGm : MeasurableSet G := (Set.to_countable G).measurableSet
  rw [measureReal_compl hGm, probReal_univ] at hc
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ G), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The intensity at which the mean total of the tilted counts equals the length. -/
theorem exists_intensity (f : ℕ → ℝ≥0) (L : ℕ) {n : ℝ} (hn : 0 < n) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ n ∧
      (t : ℝ) + ∑ i : Fin L, meanExcess ((t * f (i + 1) : ℝ≥0) : ℝ) = n := by
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℝ, ∀ t, F t = t + ∑ i : Fin L, meanExcess (t * f (i + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hF : ContinuousOn F (Icc 0 n) := by
    rw [funext hFd]
    have hterm (i : Fin L) : ContinuousOn (fun t : ℝ => meanExcess (t * f (i + 1))) (Icc 0 n) := by
      have hg : ContinuousOn (fun t : ℝ => t * (f (i + 1) : ℝ)) (Icc 0 n) :=
        (continuous_id.mul continuous_const).continuousOn
      have hm : MapsTo (fun t : ℝ => t * (f (i + 1) : ℝ)) (Icc 0 n) (Icc 0 (n * f (i + 1))) :=
        fun t ht => ⟨mul_nonneg ht.1 (NNReal.coe_nonneg _),
          mul_le_mul_of_nonneg_right ht.2 (NNReal.coe_nonneg _)⟩
      exact (meanExcess_continuousOn (n * f (i + 1))).comp hg hm
    have hsum : ContinuousOn (fun t : ℝ => ∑ i : Fin L, meanExcess (t * f (i + 1))) (Icc 0 n) :=
      continuousOn_finsetSum _ fun i _ => hterm i
    exact continuousOn_id.add hsum
  have h0 : F 0 ≤ n := by
    have hz : meanExcess 0 = 0 := by
      have := meanExcess_bounds 0
      simp only [NNReal.coe_zero] at this
      exact le_antisymm this.2 this.1
    simp only [hFd, zero_mul, hz, Finset.sum_const_zero, add_zero]
    exact hn.le
  have h1 : n ≤ F n := by
    rw [hFd]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
    have := (meanExcess_bounds (⟨n, hn.le⟩ * f (i + 1))).1
    exact this
  obtain ⟨t, ht, htF⟩ := intermediate_value_Icc hn.le hF ⟨h0, h1⟩
  have hne : t ≠ 0 := by
    rintro rfl
    have hz : meanExcess 0 = 0 := by
      have := meanExcess_bounds 0
      simp only [NNReal.coe_zero] at this
      exact le_antisymm this.2 this.1
    simp only [hFd, zero_mul, hz, Finset.sum_const_zero, add_zero] at htF
    exact hn.ne htF
  have htp : 0 < t := lt_of_le_of_ne ht.1 hne.symm
  exact ⟨⟨t, ht.1⟩, htp, ht.2, (hFd t).symm.trans htF⟩

/-- The lower bound for the Shtarkov sum, for finitely many letters. -/
theorem product_le_shtarkovSum (f : ℕ → ℝ≥0) (h0 : 1 ≤ f 0) (L : ℕ)
    (hs : ∑ j ∈ Finset.range L, (f (j + 1) : ℝ) ≤ 1 / 8) (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) ≤ n ∧
      (∏ i : Fin L, poissonShtarkovSum (t * f (i + 1))) *
          ENNReal.ofReal (3 / 8 * (Real.exp (-3) / √n)) ≤
        poissonMeasure t {n} * shtarkovSum (fun j => (f j : ℝ≥0∞)) n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, ht, htn, hteq⟩ := exists_intensity f L hn0
  have ht0 : (0 : ℝ) < t := ht
  refine ⟨t, ht, htn, ?_⟩
  set a : Fin L → ℝ≥0 := fun i => t * f (i + 1) with ha
  have hsa : ∑ i, (a i : ℝ) ≤ t / 8 := by
    have : ∑ i, (a i : ℝ) = t * ∑ j ∈ Finset.range L, (f (j + 1) : ℝ) := by
      rw [Finset.sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [ha]
    rw [this]
    nlinarith
  have hs1 : ∑ j ∈ Finset.range L, f (j + 1) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  set G : Set (Fin L → ℕ) := {z | (∑ i, (z i : ℝ)) ≤ (t : ℝ) / 2 ∧
      |∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)| < √(t : ℝ)} with hG
  have hgood := good_event a ht0 hsa
  rw [← hG] at hgood
  have hG1 (z) (hz : z ∈ G) : ∑ i, z i ≤ n := by
    have : ((∑ i, z i : ℕ) : ℝ) ≤ n := by push_cast; linarith [hz.1]
    exact_mod_cast this
  have key := product_mul_measure_le f h0 L hs1 ht n (ENNReal.ofReal (Real.exp (-3) / √n)) G hG1 (by
    intro z hz
    set R : ℝ≥0 := ∑ i, min (z i : ℝ≥0) (t * f (i + 1)) with hR
    have hexc : ∑ i, excess (a i) (z i) = ∑ i, (z i : ℝ) - R := by
      rw [hR]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [excess, ha, NNReal.coe_mul]
      rcases le_total ((z i : ℝ)) (t * f (i + 1)) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
      · rw [max_eq_left (by linarith), min_eq_right h]
    have hD0 : 0 ≤ ∑ i, excess (a i) (z i) := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hRz : (R : ℝ) ≤ t / 2 := by linarith [hz.1]
    have hRt : R ≤ t := by rw [← NNReal.coe_le_coe]; linarith
    set τ : ℝ≥0 := t - R with hτ
    have hτr : (τ : ℝ) = t - R := by rw [hτ, NNReal.coe_sub hRt]
    have hτ2 : (t : ℝ) / 2 ≤ τ := by rw [hτr]; linarith
    set m := n - ∑ i, z i with hm
    have hmr : (m : ℝ) = n - ∑ i, (z i : ℝ) := by
      rw [hm, Nat.cast_sub (hG1 z hz)]; push_cast; ring
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := by rw [hmr]; linarith [hz.1]
      exact_mod_cast this
    have hdiff : |(m : ℝ) - τ| < √(t : ℝ) := by
      have h := hz.2
      have e : (m : ℝ) - τ = -(∑ i, excess (a i) (z i) - ∑ i, meanExcess (a i)) := by
        rw [hexc, hmr, hτr]
        have : ∑ i, meanExcess (a i) = n - t := by linarith [hteq]
        rw [this]; ring
      rw [e, abs_neg]; exact h
    have hsq : ((m : ℝ) - τ) ^ 2 ≤ t := by
      rw [← sq_abs, ← Real.sq_sqrt ht0.le]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
    have hτ0 : (0 : ℝ) < τ := by linarith
    have hloc := poisson_local hτ0 hm1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure τ) {m}), ← measureReal_def,
      poissonMeasure_real_singleton]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hloc)
    have h2 : ((m : ℝ) - τ) ^ 2 / τ ≤ 2 := by rw [div_le_iff₀ hτ0]; linarith
    have hmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by
      rw [hmr]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Nat.cast_nonneg (α := ℝ) (z i)])
    have hm0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
    calc Real.exp (-3) / √(n : ℝ) ≤ Real.exp (-3) / √(m : ℝ) := by gcongr
      _ = Real.exp (-2) / (Real.exp 1 * √(m : ℝ)) := by
        rw [show (-3 : ℝ) = -2 - 1 by norm_num, Real.exp_sub]; field_simp
      _ ≤ _ := by gcongr)
  refine le_trans ?_ key
  rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal (3 / 8)), ← mul_assoc]
  gcongr

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
