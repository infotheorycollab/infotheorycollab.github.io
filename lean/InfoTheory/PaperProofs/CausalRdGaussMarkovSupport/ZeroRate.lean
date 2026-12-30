import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmMain

/-!
# Theorem 4: the exact slope of `R_c` at the zero-rate endpoint
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a s2 : ℝ} {X : ℕ → Ω → ℝ}

/-- The periodic rare-excursion coder: in every block of length `ℓ` it checks whether the first sample
exceeds `T`, and then outputs `a^j T` on the block, and `0` otherwise. -/
noncomputable def rareCoder (a T : ℝ) (ℓ : ℕ) : CausalCoder ℝ ℝ where
  enc t x := if T < x ⟨t / ℓ * ℓ, Nat.lt_succ_of_le (Nat.div_mul_le_self t ℓ)⟩ then a ^ (t % ℓ) * T else 0
  measurable_enc t := Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const
  countable_range t := (Set.to_countable ({a ^ (t % ℓ) * T, 0} : Set ℝ)).mono (by
    rintro _ ⟨x, rfl⟩
    simp only
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl)

lemma rare_out (T : ℝ) (ℓ t : ℕ) (ω : Ω) : (rareCoder a T ℓ).out X t ω
    = if T < X (t / ℓ * ℓ) ω then a ^ (t % ℓ) * T else 0 := rfl

/-! ### Entropy of the rare-excursion coder -/

/-- Indicator of an excursion at the start of block `b`. -/
noncomputable def exc (X : ℕ → Ω → ℝ) (T : ℝ) (ℓ b : ℕ) (ω : Ω) : Bool := decide (T < X (b * ℓ) ω)

lemma measurable_exc (hX : ∀ t, Measurable (X t)) (T : ℝ) (ℓ b : ℕ) : Measurable (exc X T ℓ b) := by
  refine measurable_to_bool ?_
  have : exc X T ℓ b ⁻¹' {true} = {ω | T < X (b * ℓ) ω} := by ext ω; simp [exc]
  rw [this]; exact measurableSet_lt measurable_const (hX _)

lemma exc_entropy (hX : ∀ t, Measurable (X t)) {T p : ℝ} {ℓ : ℕ}
    (hp : ∀ t, μ.real {ω | T < X t ω} = p) (m : ℕ) :
    discEntropy μ (hist (exc X T ℓ) m) ≤ (m : ℝ≥0∞) * ENNReal.ofReal (binEntropy p) := by
  have hm := measurable_exc (X := X) hX T ℓ
  induction m with
  | zero =>
    have : hist (exc X T ℓ) 0 = fun _ : Ω => (Fin.elim0 : Fin 0 → Bool) := by
      funext ω; exact Subsingleton.elim _ _
    rw [this, discEntropy_const]; simp
  | succ m ih =>
    have h1 : discEntropy μ (exc X T ℓ m) = ENNReal.ofReal (binEntropy p) := by
      rw [discEntropy_bool (hm m), ← hp (m * ℓ)]
      congr 3; ext ω; simp [exc]
    have h2 : discEntropy μ (hist (exc X T ℓ) (m + 1))
        ≤ discEntropy μ (fun ω => (hist (exc X T ℓ) m ω, exc X T ℓ m ω)) := by
      refine discEntropy_comp_le ((measurable_hist hm m).prodMk (hm m)) (Set.to_countable _)
        (measurable_hist hm (m + 1)) (Set.to_countable _)
        (fun v => (Fin.snoc v.1 v.2 : Fin (m + 1) → Bool)) fun ω => ?_
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hist]
      · simp [hist]
    refine h2.trans ((discEntropy_prod_le (measurable_hist hm m) (Set.to_countable _) (hm m)
      (Set.to_countable _)).trans ?_)
    rw [h1]; push_cast; rw [add_mul, one_mul]
    exact add_le_add ih le_rfl

lemma rare_rate (hX : ∀ t, Measurable (X t)) {T p : ℝ} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ t, μ.real {ω | T < X t ω} = p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rateNats μ ((rareCoder a T ℓ).out X) ≤ ENNReal.ofReal (binEntropy p / ℓ) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hB := binEntropy_nonneg hp0 hp1
  set Y := (rareCoder a T ℓ).out X with hY
  have hYm : ∀ t, Measurable (Y t) := (rareCoder a T ℓ).measurable_out hX
  have hYc : ∀ t, (Set.range (Y t)).Countable := (rareCoder a T ℓ).countable_range_out X
  have h1 : ∀ n : ℕ, discEntropy μ (hist Y n) ≤ ENNReal.ofReal (((n : ℝ) / ℓ + 1) * binEntropy p) := by
    intro n
    have hb : ∀ i : Fin n, (i : ℕ) / ℓ < n / ℓ + 1 := fun i =>
      Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)
    have h2 : discEntropy μ (hist Y n) ≤ discEntropy μ (hist (exc X T ℓ) (n / ℓ + 1)) := by
      refine discEntropy_comp_le (measurable_hist (measurable_exc hX T ℓ) _) (Set.to_countable _)
        (measurable_hist hYm n) (countable_range_hist hYc n)
        (fun v i => if v ⟨(i : ℕ) / ℓ, hb i⟩ = true then a ^ ((i : ℕ) % ℓ) * T else 0) fun ω => ?_
      funext i
      simp only [hist, hY, rare_out, exc, decide_eq_true_eq]
    refine h2.trans ((exc_entropy hX hp _).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB)
    push_cast
    have : ((n / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / ℓ := Nat.cast_div_le
    linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (binEntropy p / ℓ + binEntropy p / n)) atTop
      (𝓝 (ENNReal.ofReal (binEntropy p / ℓ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (binEntropy p)).const_add (binEntropy p / ℓ)
  unfold rateNats
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (ENNReal.div_le_div_right (h1 n) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn0]
  congr 1; field_simp

/-! ### Distortion of the rare-excursion coder -/

lemma gm_law (ha : a ^ 2 < 1) (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X) (t : ℕ) :
    μ.map (X t) = gaussianReal 0 (s2 / (1 - a ^ 2)).toNNReal := by
  have hm := hX.measurable
  have ha' : 0 < 1 - a ^ 2 := by linarith
  have hV : 0 ≤ s2 / (1 - a ^ 2) := (div_pos hs ha').le
  induction t with
  | zero => exact hX.init
  | succ t ih =>
    have hWm : Measurable fun ω => X (t + 1) ω - a * X t ω := (hm _).sub ((hm t).const_mul a)
    have hi : IndepFun (fun ω => a * X t ω) (fun ω => X (t + 1) ω - a * X t ω) μ :=
      (hX.indep t).comp (φ := fun z : Fin (t + 1) → ℝ => a * z (Fin.last t)) (ψ := id)
        (by fun_prop) measurable_id
    have h1 : μ.map (fun ω => a * X t ω)
        = gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * (s2 / (1 - a ^ 2)).toNNReal) := by
      have := gaussianReal_const_mul (X := X t) (P := μ) ⟨(hm t).aemeasurable, ih⟩ a
      simpa using this.map_eq
    have h2 := gaussianReal_add_gaussianReal_of_indepFun hi
      (X := fun ω => a * X t ω) (Y := fun ω => X (t + 1) ω - a * X t ω)
      ⟨((hm t).const_mul a).aemeasurable, h1⟩ ⟨hWm.aemeasurable, hX.innov t⟩
    have e : (fun ω => a * X t ω) + (fun ω => X (t + 1) ω - a * X t ω) = X (t + 1) := by
      funext ω; simp
    rw [e] at h2
    rw [h2]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
      rw [Real.coe_toNNReal _ hV, Real.coe_toNNReal _ hs.le]
      field_simp; ring

lemma gauss_mean {Z : Ω → ℝ} (hZ : Measurable Z) {v : NNReal} (h : μ.map Z = gaussianReal 0 v) :
    Integrable Z μ ∧ Integrable (fun ω => Z ω ^ 2) μ ∧ ∫ ω, Z ω ∂μ = 0 ∧ ∫ ω, Z ω ^ 2 ∂μ = v := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (μ.map Z) := by rw [h]; exact memLp_id_gaussianReal 2
  have h2 : MemLp Z 2 μ := h1.comp_of_map hZ.aemeasurable
  have i1 : Integrable Z μ := h2.integrable (by norm_num)
  have m0 : ∫ ω, Z ω ∂μ = 0 := by
    have := integral_map (μ := μ) hZ.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [← this, h, integral_id_gaussianReal]
  refine ⟨i1, h2.integrable_sq, m0, ?_⟩
  have h3 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have h4 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h4
    simp only [id, Pi.pow_apply, integral_id_gaussianReal] at h4
    linarith
  have := integral_map (μ := μ) hZ.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [← h3, ← h, this]

/-- The energy gain of an excursion: `E[(2TX - T²); X > T]` for `X ~ N(0, v)`. -/
noncomputable def gain (v : NNReal) (T : ℝ) : ℝ :=
  ∫ x in Set.Ioi T, (2 * T * x - T ^ 2) ∂(gaussianReal 0 v)

lemma excursion_mean (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X)
    (hi : ∀ t, Integrable (X t) μ) (T : ℝ) (s j : ℕ) :
    ∫ ω in {ω | T < X s ω}, X (s + j) ω ∂μ = a ^ j * ∫ ω in {ω | T < X s ω}, X s ω ∂μ := by
  have hE : MeasurableSet {ω | T < X s ω} := measurableSet_lt measurable_const (hX.measurable s)
  induction j with
  | zero => simp
  | succ j ih =>
    have hWm : Measurable fun ω => X (s + j + 1) ω - a * X (s + j) ω :=
      (hX.measurable _).sub ((hX.measurable _).const_mul a)
    obtain ⟨iW, -, mW, -⟩ := gauss_mean hWm (hX.innov (s + j))
    have hind : IndepFun ({ω | T < X s ω}.indicator (1 : Ω → ℝ))
        (fun ω => X (s + j + 1) ω - a * X (s + j) ω) μ := by
      have hm : Measurable (({x : Fin (s + j + 1) → ℝ | T < x ⟨s, by omega⟩}).indicator
          (1 : (Fin (s + j + 1) → ℝ) → ℝ)) :=
        measurable_one.indicator (measurableSet_lt measurable_const (measurable_pi_apply _))
      exact (hX.indep (s + j)).comp hm measurable_id
    have h0 : ∫ ω in {ω | T < X s ω}, (X (s + j + 1) ω - a * X (s + j) ω) ∂μ = 0 := by
      have h1 := hind.integral_fun_mul_eq_mul_integral
        (measurable_one.indicator hE).aestronglyMeasurable hWm.aestronglyMeasurable
      rw [mW, mul_zero] at h1
      rw [← integral_indicator hE, ← h1]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ {ω | T < X s ω}
      · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · simp only [Set.indicator_of_notMem h, zero_mul]
    rw [integral_sub (hi _).integrableOn ((hi _).const_mul a).integrableOn, integral_const_mul, ih] at h0
    rw [← add_assoc, pow_succ]; linarith

lemma rare_dist (ha : a ^ 2 < 1) (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X) (T : ℝ) (ℓ t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (sqDist (X t ω) ((rareCoder a T ℓ).out X t ω)) ∂μ
      = ENNReal.ofReal (s2 / (1 - a ^ 2)
        - (a ^ 2) ^ (t % ℓ) * gain (s2 / (1 - a ^ 2)).toNNReal T) := by
  have hV : 0 ≤ s2 / (1 - a ^ 2) := (div_pos hs (by linarith)).le
  set v := (s2 / (1 - a ^ 2)).toNNReal with hv
  have hf := fun t => gauss_mean (hX.measurable t) (gm_law ha hs hX t)
  set s := t / ℓ * ℓ with hsdef
  set j := t % ℓ with hj
  have hst : s + j = t := Nat.div_add_mod' t ℓ
  set E := {ω | T < X s ω} with hEdef
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hX.measurable s)
  set k := a ^ j * T with hk
  -- pointwise expansion
  have hpt : ∀ ω, sqDist (X t ω) ((rareCoder a T ℓ).out X t ω)
      = X t ω ^ 2 - E.indicator (fun ω => 2 * k * X t ω - k ^ 2) ω := by
    intro ω
    rw [rare_out]
    by_cases h : T < X s ω
    · have h' : ω ∈ E := h
      rw [if_pos h, Set.indicator_of_mem h']; unfold sqDist; ring
    · have h' : ω ∉ E := h
      rw [if_neg h, Set.indicator_of_notMem h']; unfold sqDist; ring
  have i1 : Integrable (fun ω => 2 * k * X t ω - k ^ 2) μ :=
    ((hf t).1.const_mul _).sub (integrable_const _)
  have i2 := i1.indicator hE
  have hint : Integrable (fun ω => sqDist (X t ω) ((rareCoder a T ℓ).out X t ω)) μ := by
    refine ((hf t).2.1.sub i2).congr (Eventually.of_forall fun ω => ?_)
    exact (hpt ω).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
  congr 1
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub (hf t).2.1 i2, (hf t).2.2.2,
    integral_indicator hE, integral_sub ((hf t).1.const_mul _).integrableOn (integrable_const _),
    integral_const_mul]
  have hmean := excursion_mean hs hX (fun t => (hf t).1) T s j
  rw [hst] at hmean
  have hgain : gain v T = 2 * T * (∫ ω in E, X s ω ∂μ) - T ^ 2 * μ.real E := by
    have hg : gain v T = ∫ ω in E, (2 * T * X s ω - T ^ 2) ∂μ := by
      unfold gain
      rw [← gm_law ha hs hX s, setIntegral_map measurableSet_Ioi (by fun_prop)
        (hX.measurable s).aemeasurable]
      rfl
    rw [hg, integral_sub ((hf s).1.const_mul _).integrableOn (integrable_const _),
      integral_const_mul]
    simp [mul_comm]
  change _ - (2 * k * (∫ ω in E, X t ω ∂μ) - ∫ ω in E, k ^ 2 ∂μ) = _
  rw [hmean, hgain, Real.coe_toNNReal _ hV]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [hk]; ring

lemma sum_periodic_ge {r : ℝ} (hr : 0 ≤ r) {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) :
    ((n : ℝ) / ℓ - 1) * ∑ j ∈ Finset.range ℓ, r ^ j ≤ ∑ t ∈ Finset.range n, r ^ (t % ℓ) := by
  set S := ∑ j ∈ Finset.range ℓ, r ^ j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => pow_nonneg hr j
  have hfull : ∀ m : ℕ, ∑ t ∈ Finset.range (ℓ * m), r ^ (t % ℓ) = m * S := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have : ∑ x ∈ Finset.range ℓ, r ^ ((ℓ * m + x) % ℓ) = S := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
      rw [this]; push_cast; ring
  have h1 : ∑ t ∈ Finset.range (ℓ * (n / ℓ)), r ^ (t % ℓ) ≤ ∑ t ∈ Finset.range n, r ^ (t % ℓ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mul_div_le n ℓ))
      fun _ _ _ => pow_nonneg hr _
  rw [hfull] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hS0) h1
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h2 : n < ℓ * (n / ℓ + 1) := by
    have := Nat.div_add_mod n ℓ; have := Nat.mod_lt n hℓ
    rw [Nat.mul_succ]; omega
  have h3 : (n : ℝ) < ℓ * (((n / ℓ : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  rw [sub_le_iff_le_add, div_le_iff₀ hℓ']; nlinarith

lemma rare_avgDist (ha : a ^ 2 < 1) (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X) {T : ℝ} {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hG : 0 ≤ gain (s2 / (1 - a ^ 2)).toNNReal T) :
    avgDist μ sqDist X ((rareCoder a T ℓ).out X)
      ≤ ENNReal.ofReal (s2 / (1 - a ^ 2)
        - (∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j) / ℓ * gain (s2 / (1 - a ^ 2)).toNNReal T) := by
  set V := s2 / (1 - a ^ 2)
  set G := gain V.toNNReal T
  set S := ∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- each term is a genuine second moment, so the real expression is nonnegative on average
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (V - S / ℓ * G + S * G / n)) atTop
      (𝓝 (ENNReal.ofReal (V - S / ℓ * G))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (S * G)).const_add (V - S / ℓ * G)
  have hnn : ∀ t, 0 ≤ V - (a ^ 2) ^ (t % ℓ) * G := by
    -- `E (X_t - Y_t)²` is nonnegative
    intro t
    have hV : 0 ≤ V := (div_pos hs (by linarith)).le
    have hGV : G ≤ V := by
      have h1 : ∀ x : ℝ, (Set.Ioi T).indicator (fun x => 2 * T * x - T ^ 2) x ≤ x ^ 2 := by
        intro x
        by_cases h : x ∈ Set.Ioi T
        · rw [Set.indicator_of_mem h]; nlinarith [sq_nonneg (x - T)]
        · rw [Set.indicator_of_notMem h]; exact sq_nonneg x
      have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 V.toNNReal) :=
        (memLp_id_gaussianReal (μ := 0) (v := V.toNNReal) 2).integrable (by norm_num)
      have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 V.toNNReal) :=
        (memLp_id_gaussianReal (μ := 0) (v := V.toNNReal) 2).integrable_sq
      have h2 := integral_mono (((i1.const_mul (2 * T)).sub (integrable_const (T ^ 2))).indicator
        measurableSet_Ioi) i2 h1
      rw [integral_indicator measurableSet_Ioi] at h2
      have h3 := (gauss_mean (hX.measurable 0) hX.init).2.2.2
      have h4 := integral_map (μ := μ) (hX.measurable 0).aemeasurable (f := fun x : ℝ => x ^ 2)
        (by fun_prop)
      rw [hX.init] at h4
      rw [h4, h3, Real.coe_toNNReal _ hV] at h2
      exact h2
    have h5 : (a ^ 2) ^ (t % ℓ) ≤ 1 := pow_le_one₀ (sq_nonneg a) ha.le
    nlinarith [pow_nonneg (sq_nonneg a) (t % ℓ)]
  unfold avgDist
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
      (sqDist (X t ω) ((rareCoder a T ℓ).out X t ω)) ∂μ
      = ENNReal.ofReal (n * V - (∑ t ∈ Finset.range n, (a ^ 2) ^ (t % ℓ)) * G) := by
    rw [Finset.sum_congr rfl fun t _ => rare_dist ha hs hX T ℓ t,
      ← ENNReal.ofReal_sum_of_nonneg fun t _ => hnn t]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_mul]; simp
  rw [e, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_right (sum_periodic_ge (sq_nonneg a) hℓ n) hG
  rw [div_le_iff₀ hn0]
  have h2 : (V - S / ℓ * G + S * G / n) * n = n * V - ((n : ℝ) / ℓ - 1) * S * G := by
    field_simp; ring
  rw [h2]; linarith

/-! ### Gaussian tail estimates -/

section Tail
variable {v : NNReal} (hv : v ≠ 0)

lemma tail_continuous {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous fun T : ℝ => ∫ x in Set.Ioi T, f x := by
  have h : (fun T : ℝ => ∫ x in Set.Ioi T, f x)
      = fun T => (∫ x in Set.Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..T, f x := by
    funext T
    have := intervalIntegral.integral_interval_add_Ioi' (a := 0) (b := T) (f := f) (μ := volume)
      hf.intervalIntegrable hf.integrableOn
    linarith
  rw [h]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) 0)

lemma tail_tendsto {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun T : ℝ => ∫ x in Set.Ioi T, f x) atTop (𝓝 0) := by
  have h : (fun T : ℝ => ∫ x in Set.Ioi T, f x)
      = fun T => (∫ x in Set.Ioi (0 : ℝ), f x) - ∫ x in (0 : ℝ)..T, f x := by
    funext T
    have := intervalIntegral.integral_interval_add_Ioi' (a := 0) (b := T) (f := f) (μ := volume)
      hf.intervalIntegrable hf.integrableOn
    linarith
  rw [h]
  have h1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f := f) 0 hf.integrableOn tendsto_id
  simpa using h1.const_sub (∫ x in Set.Ioi (0 : ℝ), f x)

include hv in
lemma setIntegral_gauss (f : ℝ → ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ x in A, f x ∂(gaussianReal 0 v) = ∫ x in A, gaussianPDFReal 0 v x * f x := by
  rw [← integral_indicator hA, integral_gaussianReal_eq_integral_smul hv, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, smul_eq_mul]
  · simp only [Set.indicator_of_notMem h, smul_eq_mul, mul_zero]

include hv in
lemma pdf_mom_integrable {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 v)) :
    Integrable fun x => gaussianPDFReal 0 v x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 hv] at hf
  have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
    (Eventually.of_forall fun x => gaussianPDF_lt_top)).1 hf
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [toReal_gaussianPDF]

/-- Tail probability. -/
noncomputable def tailP (v : NNReal) (T : ℝ) : ℝ := (gaussianReal 0 v).real (Set.Ioi T)

lemma tailP_eq (T : ℝ) : tailP v T = ∫ x in Set.Ioi T, (1 : ℝ) ∂(gaussianReal 0 v) := by
  simp [tailP]

lemma mom1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable (by norm_num)

lemma mom2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

lemma gain_eq (T : ℝ) :
    gain v T = 2 * T * (∫ x in Set.Ioi T, x ∂(gaussianReal 0 v)) - T ^ 2 * tailP v T := by
  unfold gain
  rw [integral_sub (mom1.const_mul _).integrableOn (integrable_const _), integral_const_mul]
  simp [tailP, mul_comm]

include hv in
lemma gain_continuous : Continuous (gain v) := by
  have h : gain v = fun T => 2 * T * (∫ x in Set.Ioi T, gaussianPDFReal 0 v x * x)
      - T ^ 2 * ∫ x in Set.Ioi T, gaussianPDFReal 0 v x * 1 := by
    funext T
    rw [gain_eq, tailP_eq, setIntegral_gauss hv _ _ measurableSet_Ioi,
      setIntegral_gauss hv _ _ measurableSet_Ioi]
  rw [h]
  have c1 := tail_continuous (pdf_mom_integrable hv mom1)
  have c2 := tail_continuous (pdf_mom_integrable hv (integrable_const (1 : ℝ)))
  fun_prop

lemma gain_ge {T : ℝ} (hT : 0 ≤ T) : T ^ 2 * tailP v T ≤ gain v T := by
  have h : ∫ x in Set.Ioi T, T ^ 2 ∂(gaussianReal 0 v) ≤ gain v T := by
    unfold gain
    refine setIntegral_mono_on (integrable_const _)
      ((mom1.const_mul _).sub (integrable_const _)).integrableOn measurableSet_Ioi fun x hx => ?_
    have : T < x := hx
    nlinarith
  refine le_trans (le_of_eq ?_) h
  simp [tailP, mul_comm]

include hv in
lemma gain_tendsto : Tendsto (gain v) atTop (𝓝 0) := by
  have h1 := tail_tendsto (pdf_mom_integrable hv mom2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact le_trans (mul_nonneg (sq_nonneg T) measureReal_nonneg) (gain_ge hT)
  · refine Eventually.of_forall fun T => ?_
    rw [← setIntegral_gauss hv _ _ measurableSet_Ioi]
    unfold gain
    refine setIntegral_mono_on ((mom1.const_mul _).sub (integrable_const _)).integrableOn
      mom2.integrableOn measurableSet_Ioi fun x _ => ?_
    nlinarith [sq_nonneg (x - T)]

include hv in
lemma tailP_ge {T : ℝ} (hT : 0 ≤ T) : gaussianPDFReal 0 v (T + 1) ≤ tailP v T := by
  rw [tailP_eq, setIntegral_gauss hv _ _ measurableSet_Ioi]
  have hi := pdf_mom_integrable hv (integrable_const (1 : ℝ))
  have h1 : ∫ x in Set.Ioc T (T + 1), gaussianPDFReal 0 v (T + 1)
      ≤ ∫ x in Set.Ioc T (T + 1), gaussianPDFReal 0 v x * 1 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Ioc
      fun x hx => ?_
    rw [mul_one]
    unfold gaussianPDFReal
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have hv0 : (0 : ℝ) < v := by positivity
    have : (x - 0) ^ 2 ≤ (T + 1 - 0) ^ 2 := by
      have := hx.1; have := hx.2; nlinarith
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have h2 : ∫ x in Set.Ioc T (T + 1), gaussianPDFReal 0 v (T + 1) = gaussianPDFReal 0 v (T + 1) := by
    simp
  rw [h2] at h1
  refine h1.trans (integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    (Eventually.of_forall fun x => ?_) hi.integrableOn)
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) zero_le_one

include hv in
lemma tailP_pos {T : ℝ} (hT : 0 ≤ T) : 0 < tailP v T :=
  (gaussianPDFReal_pos 0 v (T + 1) hv).trans_le (tailP_ge hv hT)

lemma tailP_le_one (T : ℝ) : tailP v T ≤ 1 := measureReal_le_one

lemma binEntropy_le {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) : binEntropy p ≤ p * (1 - log p) := by
  have h2 : (1 - p) * log (1 - p)⁻¹ ≤ p := by
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; simp
    · have h3 : 0 < 1 - p := by linarith
      have h4 := log_le_sub_one_of_pos (inv_pos.2 h3)
      have h5 := mul_le_mul_of_nonneg_left h4 h3.le
      have h6 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
      linarith
  unfold binEntropy
  simp only [log_inv] at h2 ⊢
  linarith

include hv in
/-- Per unit of energy gain, a rare excursion costs at most `1/(2v) + η` nats. -/
lemma rare_ratio {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, binEntropy (tailP v T) ≤ (1 / (2 * v) + η) * gain v T := by
  have hv0 : (0 : ℝ) < v := by positivity
  set c := log (√(2 * π * v))⁻¹ with hc
  -- limit of the normalized exponent
  have hlim : Tendsto (fun T : ℝ => (1 - c + (T + 1) ^ 2 / (2 * v)) / T ^ 2) atTop
      (𝓝 (1 / (2 * (v : ℝ)))) := by
    have i1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h := ((i1.pow 2).const_mul (1 - c)).add ((((i1.const_add 1).pow 2)).div_const (2 * (v : ℝ)))
    have e : (1 - c) * (0 : ℝ) ^ 2 + (1 + 0) ^ 2 / (2 * v) = 1 / (2 * v) := by ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
  have hlt : (1 / (2 * v) : ℝ) < 1 / (2 * v) + η := by linarith
  filter_upwards [hlim.eventually_lt_const hlt, eventually_gt_atTop 0] with T h1 hT
  have hp := tailP_pos hv hT.le
  have h2 := log_le_log (gaussianPDFReal_pos 0 v (T + 1) hv) (tailP_ge hv hT.le)
  have h3 : log (gaussianPDFReal 0 v (T + 1)) = c - (T + 1) ^ 2 / (2 * v) := by
    unfold gaussianPDFReal
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, hc]; ring
  rw [h3] at h2
  have h4 : 1 - log (tailP v T) ≤ (1 / (2 * v) + η) * T ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at h1; linarith
  calc binEntropy (tailP v T) ≤ tailP v T * (1 - log (tailP v T)) :=
        binEntropy_le hp (tailP_le_one T)
    _ ≤ tailP v T * ((1 / (2 * v) + η) * T ^ 2) := mul_le_mul_of_nonneg_left h4 hp.le
    _ = (1 / (2 * v) + η) * (T ^ 2 * tailP v T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gain_ge hT.le) (by positivity)

end Tail

/-! ### The slope -/

/-- The zero-rate slope in bits per unit of squared error. -/
noncomputable def zslope (a s2 : ℝ) : ℝ := (1 - a ^ 2) ^ 2 / (2 * s2 * log 2)

/-- For every `ℓ` and `η`, near the endpoint the causal rate-distortion function is at most
`(1/(2V) + η)/S_ℓ` nats per unit of distortion reduction. -/
lemma zero_rate_upper (ha : a ^ 2 < 1) (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D in 𝓝[<] (s2 / (1 - a ^ 2)), causalRD μ X sqDist D
      ≤ ENNReal.ofReal ((1 / (2 * (s2 / (1 - a ^ 2))) + η) / (∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j)
        / log 2 * (s2 / (1 - a ^ 2) - D)) := by
  set V := s2 / (1 - a ^ 2) with hVdef
  have hV : 0 < V := div_pos hs (by linarith)
  set v := V.toNNReal with hvdef
  have hvr : (v : ℝ) = V := Real.coe_toNNReal _ hV.le
  have hv : v ≠ 0 := by intro h; rw [h] at hvr; simp at hvr; linarith
  set S := ∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j with hS
  have hS0 : 0 < S := by
    have : (a ^ 2) ^ 0 ≤ S := Finset.single_le_sum (f := fun j => (a ^ 2) ^ j)
      (fun j _ => pow_nonneg (sq_nonneg a) j) (Finset.mem_range.2 hℓ)
    rw [pow_zero] at this; linarith
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((rare_ratio hv hη).and (eventually_gt_atTop (0 : ℝ)))
  have hT0p : 0 < T0 := (hT0 T0 le_rfl).2
  have hG0 : 0 < gain v T0 :=
    (mul_pos (pow_pos hT0p 2) (tailP_pos hv hT0p.le)).trans_le (gain_ge hT0p.le)
  have hl : V - S / ℓ * gain v T0 < V := by
    have : 0 < S / ℓ * gain v T0 := mul_pos (div_pos hS0 hℓ') hG0
    linarith
  filter_upwards [Ioo_mem_nhdsLT hl] with D hD
  set g := (V - D) * ℓ / S with hg
  have hg0 : 0 < g := div_pos (mul_pos (by linarith [hD.2]) hℓ') hS0
  have hg1 : g < gain v T0 := by
    rw [hg, div_lt_iff₀ hS0]
    have := hD.1
    have h2 : S / ℓ * gain v T0 * ℓ = gain v T0 * S := by field_simp
    nlinarith
  -- exact tuning of the threshold
  obtain ⟨T1, hT1a, hT1b⟩ := ((gain_tendsto hv).eventually_lt_const hg0 |>.and
    (eventually_ge_atTop T0)).exists
  obtain ⟨T, hT, hTg⟩ := intermediate_value_Icc' hT1b (gain_continuous hv).continuousOn
    ⟨hT1a.le, hg1.le⟩
  obtain ⟨hr, hTp⟩ := hT0 T hT.1
  have hdist : avgDist μ sqDist X ((rareCoder a T ℓ).out X) ≤ ENNReal.ofReal D := by
    refine (rare_avgDist ha hs hX hℓ (by rw [← hvdef, hTg]; exact hg0.le)).trans (le_of_eq ?_)
    show ENNReal.ofReal (V - S / ℓ * gain v T) = ENNReal.ofReal D
    have hS1 : S ≠ 0 := hS0.ne'
    have hℓ1 : (ℓ : ℝ) ≠ 0 := hℓ'.ne'
    have h9 : S / ℓ * g = V - D := by rw [hg]; field_simp
    rw [hTg, h9]; congr 1; ring
  have hprob : ∀ t, μ.real {ω | T < X t ω} = tailP v T := by
    intro t
    unfold tailP
    rw [hvdef, hVdef, ← gm_law ha hs hX t, map_measureReal_apply (hX.measurable t) measurableSet_Ioi]
    rfl
  have hrate := rare_rate (a := a) hX.measurable hℓ hprob (tailP_pos hv hTp.le).le (tailP_le_one T)
  have h2 := log_pos one_lt_two
  have hle : causalRD μ X sqDist D ≤ rateBits μ ((rareCoder a T ℓ).out X) :=
    iInf₂_le (rareCoder a T ℓ) hdist
  refine hle.trans ?_
  rw [rateBits_eq]
  refine (ENNReal.div_le_div_right hrate _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hTg, hvr] at hr
  have e : (1 / (2 * V) + η) / S / log 2 * (V - D) = (1 / (2 * V) + η) * g / ℓ / log 2 := by
    rw [hg]; field_simp
  rw [e]
  gcongr

lemma Rna_endpoint (ha : a ^ 2 < 1) (hs : 0 < s2) : Rna a s2 (s2 / (1 - a ^ 2)) = 0 := by
  unfold Rna
  have : s2 / (s2 / (1 - a ^ 2)) = 1 - a ^ 2 := by
    have : 1 - a ^ 2 ≠ 0 := by linarith
    field_simp
  rw [this]; simp

/-- **Theorem 4 for `R_na`.** -/
theorem Rna_slope (ha : a ^ 2 < 1) (hs : 0 < s2) :
    Tendsto (fun D => Rna a s2 D / (s2 / (1 - a ^ 2) - D)) (𝓝[<] (s2 / (1 - a ^ 2)))
      (𝓝 (zslope a s2)) := by
  set V := s2 / (1 - a ^ 2) with hVdef
  have ha' : 0 < 1 - a ^ 2 := by linarith
  have hV : 0 < V := div_pos hs ha'
  have h2 := log_pos one_lt_two
  have hsV : s2 / V = 1 - a ^ 2 := by rw [hVdef]; field_simp
  have hd : HasDerivAt (Rna a s2) (-zslope a s2) V := by
    have h1 : HasDerivAt (fun D : ℝ => a ^ 2 + s2 / D) (-(s2 / V ^ 2)) V := by
      have := ((hasDerivAt_inv hV.ne').const_mul s2).const_add (a ^ 2)
      refine HasDerivAt.congr_deriv this ?_
      field_simp
    have h3 : a ^ 2 + s2 / V = 1 := by rw [hsV]; ring
    have h4 := ((h1.log (by rw [h3]; exact one_ne_zero)).div_const 2).div_const (log 2)
    refine HasDerivAt.congr_deriv h4 ?_
    rw [h3]; unfold zslope; rw [hVdef]; field_simp
  have h5 := (hasDerivAt_iff_tendsto_slope.1 hd).neg.mono_left
    (nhdsWithin_mono V (show Set.Iio V ⊆ {V}ᶜ from fun x hx => ne_of_lt hx))
  rw [neg_neg] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hD' : D < V := hD
  rw [slope_def_field, Rna_endpoint ha hs, sub_zero, ← div_neg, neg_sub]

/-- **Theorem 4 (exact zero-rate slope).** With `V = s2/(1-a²)` the source variance,
`R_c(D)/(V - D) → (1-a²)²/(2 s2 ln 2)` as `D ↑ V`. -/
theorem zero_rate_slope (ha : a ^ 2 < 1) (hs : 0 < s2) (hX : IsGaussMarkov μ a s2 X) :
    Tendsto (fun D => causalRD μ X sqDist D / ENNReal.ofReal (s2 / (1 - a ^ 2) - D))
      (𝓝[<] (s2 / (1 - a ^ 2))) (𝓝 (ENNReal.ofReal (zslope a s2))) := by
  set V := s2 / (1 - a ^ 2) with hVdef
  have ha' : 0 < 1 - a ^ 2 := by linarith
  have hV : 0 < V := div_pos hs ha'
  have h2 := log_pos one_lt_two
  have hz : 0 < zslope a s2 := by unfold zslope; positivity
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 := ((ENNReal.continuous_ofReal.tendsto _).comp (Rna_slope ha hs)).eventually_const_lt hc
    filter_upwards [h1, Ioo_mem_nhdsLT hV] with D h3 hD
    have hpos : 0 < V - D := by linarith [hD.2]
    refine h3.trans_le ?_
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.div_le_div_right (gm_causalRD_ge_Rna ha hs hX hD.1) _
  · -- choose the block length and the slack
    obtain ⟨c', hc1, hc2⟩ : ∃ c' : ℝ, zslope a s2 < c' ∧ ENNReal.ofReal c' < c := by
      have h1 := (ENNReal.continuous_ofReal.tendsto (zslope a s2)).eventually_lt_const hc
      have h3 : ∀ᶠ x in 𝓝[>] (zslope a s2), ENNReal.ofReal x < c := h1.filter_mono nhdsWithin_le_nhds
      obtain ⟨x, hx1, hx2⟩ := (h3.and self_mem_nhdsWithin).exists
      exact ⟨x, hx2, hx1⟩
    have hgeo : Tendsto (fun ℓ : ℕ => ∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j) atTop
        (𝓝 (1 - a ^ 2)⁻¹) := (hasSum_geometric_of_lt_one (sq_nonneg a) ha).tendsto_sum_nat
    have hη : Tendsto (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun ℓ : ℕ => (1 / (2 * V) + 1 / ((ℓ : ℝ) + 1))
        / (∑ j ∈ Finset.range ℓ, (a ^ 2) ^ j) / log 2) atTop (𝓝 (zslope a s2)) := by
      have h := ((hη.const_add (1 / (2 * V))).div hgeo (inv_ne_zero ha'.ne')).div_const (log 2)
      have e : (1 / (2 * V) + 0) / (1 - a ^ 2)⁻¹ / log 2 = zslope a s2 := by
        unfold zslope; rw [hVdef]; field_simp; ring
      rw [e] at h; exact h
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := ((hlim.eventually_lt_const hc1).and (eventually_ge_atTop 1)).exists
    filter_upwards [zero_rate_upper ha hs hX hℓ2 (η := 1 / ((ℓ : ℝ) + 1)) (by positivity),
      self_mem_nhdsWithin] with D h3 hD
    have hpos : 0 < V - D := by have : D < V := hD; linarith
    refine lt_of_le_of_lt ?_ hc2
    rw [ENNReal.div_le_iff (by simpa using hpos) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (hz.trans hc1).le]
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hℓ1.le hpos.le

end InfoTheory.PaperProofs.CausalRdGaussMarkov
