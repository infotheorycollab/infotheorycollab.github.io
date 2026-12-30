import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ExpectedLower
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.RegretBounds

/-! Upper bound for the fixed-length redundancy by a sum of scalar Poisson redundancies. -/

open MeasureTheory Measure InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- A family of nonnegative numbers of total at most one is dominated by a probability law. -/
theorem exists_probability_ge {X : Type*} [Countable X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (v : X → ℝ≥0∞) (hv : ∑' x, v x ≤ 1) :
    ∃ Q : Measure X, IsProbabilityMeasure Q ∧ ∀ x, v x ≤ Q {x} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Measure.sum (fun x => v x • dirac x) + (1 - ∑' x, v x) • dirac x₀, ⟨?_⟩, fun x => ?_⟩
  · rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact add_tsub_cancel_of_le hv
  · rw [Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (ENNReal.le_tsum x)
    simp

theorem wordFiber_finite {n : ℕ} (x : Fin n → ℕ) :
    Finite {z : Fin n → ℕ // envelopeWordCounts z = envelopeWordCounts x} ∧
      Nat.card {z : Fin n → ℕ // envelopeWordCounts z = envelopeWordCounts x} ≠ 0 := by
  have hx : envelopeWordCounts x ∈ envelopeCountSlice n := by
    rw [envelopeCountSlice_eq_range]; exact mem_range_self x
  obtain ⟨A, hA, hs⟩ := exists_support_of_mem_countSlice hx
  have hc := envelopeCountFiber_card A _ hA hs
  have h0 : Nat.card {z : Fin n → ℕ // envelopeWordCounts z = envelopeWordCounts x} ≠ 0 :=
    hc ▸ (Nat.multinomial_pos A _).ne'
  exact ⟨Nat.finite_of_card_ne_zero h0, h0⟩

theorem histogram_eq_card_mul (n : ℕ) (P : PMF ℕ) (x : Fin n → ℕ) :
    envelopeHistogramMeasure n P {envelopeWordCounts x} =
      (Nat.card {z : Fin n → ℕ // envelopeWordCounts z = envelopeWordCounts x} : ℝ≥0∞) *
        wordMeasure n P {x} := by
  have h := lintegral_countable (μ := wordMeasure n P) (fun _ => 1)
    (s := (envelopeWordCounts (n := n)) ⁻¹' {envelopeWordCounts x}) (Set.to_countable _)
  rw [lintegral_const, Measure.restrict_apply_univ] at h
  rw [envelopeHistogramMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  simp only [one_mul] at h
  rw [h]
  have heq (z : (envelopeWordCounts (n := n)) ⁻¹' {envelopeWordCounts x}) :
      wordMeasure n P {z.val} = wordMeasure n P {x} := by
    have := wordLaw_eq_of_envelopeWordCounts_eq P (Set.mem_singleton_iff.mp z.property)
    simpa only [wordLaw, Measure.toPMF_apply] using this
  simp_rw [heq]
  have hfin : Finite ((envelopeWordCounts (n := n)) ⁻¹' {envelopeWordCounts x}) :=
    (wordFiber_finite x).1
  have := Fintype.ofFinite ((envelopeWordCounts (n := n)) ⁻¹' {envelopeWordCounts x})
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rfl

/-- Coding laws on count vectors give coding laws on words. -/
theorem exists_word_code (n : ℕ) (v : (ℕ → ℕ) → ℝ≥0∞) (hv : ∑' y : envelopeCountSlice n, v y ≤ 1) :
    ∃ Q : Measure (Fin n → ℕ), IsProbabilityMeasure Q ∧ ∀ (P : PMF ℕ) (x : Fin n → ℕ) (c : ℝ≥0∞),
      envelopeHistogramMeasure n P {envelopeWordCounts x} ≤ c * v (envelopeWordCounts x) →
        wordMeasure n P {x} ≤ c * Q {x} := by
  classical
  let N (x : Fin n → ℕ) : ℝ≥0∞ :=
    (Nat.card {z : Fin n → ℕ // envelopeWordCounts z = envelopeWordCounts x} : ℝ≥0∞)
  have hN0 (x) : N x ≠ 0 := by
    simp only [N, ne_eq, Nat.cast_eq_zero]; exact (wordFiber_finite x).2
  have hNt (x) : N x ≠ ∞ := ENNReal.natCast_ne_top _
  let v' (x : Fin n → ℕ) : ℝ≥0∞ := v (envelopeWordCounts x) / N x
  have htot : ∑' x, v' x ≤ 1 := by
    refine le_trans ?_ hv
    let g : (Fin n → ℕ) → envelopeCountSlice n := fun x => ⟨envelopeWordCounts x, by
      rw [envelopeCountSlice_eq_range]; exact mem_range_self x⟩
    rw [← ENNReal.tsum_fiberwise v' g]
    refine tsum_le_tsum fun y => ?_
    by_cases hy : ∃ x, g x = y
    · obtain ⟨x₀, rfl⟩ := hy
      have hset : g ⁻¹' {g x₀} = (envelopeWordCounts (n := n)) ⁻¹' {envelopeWordCounts x₀} := by
        ext x; simp [g]
      have hc (x : g ⁻¹' {g x₀}) : v' x.val = v (envelopeWordCounts x₀) / N x₀ := by
        have : envelopeWordCounts x.val = envelopeWordCounts x₀ :=
          congrArg Subtype.val (Set.mem_singleton_iff.mp x.property)
        simp only [v', N, this]
      simp_rw [hc]
      have hfin : Finite (g ⁻¹' {g x₀}) := by rw [hset]; exact (wordFiber_finite x₀).1
      have := Fintype.ofFinite (g ⁻¹' {g x₀})
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      have hcard : ((Nat.card (g ⁻¹' {g x₀}) : ℕ) : ℝ≥0∞) = N x₀ := by rw [hset]; rfl
      rw [hcard, ENNReal.mul_div_cancel (hN0 x₀) (hNt x₀)]
    · have : IsEmpty (g ⁻¹' {y}) := ⟨fun x => hy ⟨x.val, x.property⟩⟩
      simp
  obtain ⟨Q, hQ, hvQ⟩ := exists_probability_ge v' htot
  refine ⟨Q, hQ, fun P x c h => ?_⟩
  refine le_trans ?_ (mul_le_mul_right (hvQ x) c)
  rw [histogram_eq_card_mul] at h
  simp only [v']
  rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (hN0 x)) (Or.inl (hNt x)), mul_comm]
  exact h

/-- The expected log-ratio of the Poisson law to a coding law, under the binomial law. -/
theorem integral_log_ratio_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (B Q : Measure ℕ)
    [IsProbabilityMeasure B] [IsProbabilityMeasure Q] (hB : IsBinomialLaw n p B)
    (hQ : ∀ k, 0 < Q.real {k}) (hkl : klDiv B Q ≠ ∞) :
    Integrable (fun k => Real.log ((poissonMeasure (n * p.toNNReal)).real {k} / Q.real {k})) B ∧
      ∫ k, Real.log ((poissonMeasure (n * p.toNNReal)).real {k} / Q.real {k}) ∂B ≤
        (klDiv B Q).toReal := by
  set Z := poissonMeasure (n * p.toNNReal) with hZ
  set h : ℕ → ℝ := fun k => Real.log (Z.real {k} / Q.real {k}) with hh
  have hB0 (k : ℕ) (hk : n < k) : B.real {k} = 0 := by
    rw [hB k, Nat.choose_eq_zero_of_lt hk]; simp
  have hint : Integrable h B := by
    have hae : (fun k => if k ≤ n then h k else 0) =ᵐ[B] h := by
      refine ae_iff_of_countable.mpr fun k hk => ?_
      by_cases hkn : k ≤ n
      · simp [hkn]
      · exfalso
        apply hk
        have := hB0 k (not_le.mp hkn)
        simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using this
    refine Integrable.congr (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ k ∈ Finset.range (n + 1), |h k|) (Filter.Eventually.of_forall fun k => ?_)) hae
    split_ifs with hk
    · exact Finset.single_le_sum (f := fun k => |h k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    · simp only [norm_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hint, ?_⟩
  have hac : B ≪ Q := by
    by_contra hn
    exact hkl (klDiv_of_not_ac hn)
  have hkn (k : ℕ) : 0 ≤ klTerm (B.real {k}) (Q.real {k}) :=
    klTerm_nonneg measureReal_nonneg measureReal_nonneg fun h0 => absurd h0 (hQ k).ne'
  have hkl' := hkl
  rw [klDiv_eq_tsum_klTerm B Q hac] at hkl'
  have hks : Summable fun k => klTerm (B.real {k}) (Q.real {k}) := by
    refine (ENNReal.summable_toReal hkl').congr fun k => ?_
    exact ENNReal.toReal_ofReal (hkn k)
  have hkT : (klDiv B Q).toReal = ∑' k, klTerm (B.real {k}) (Q.real {k}) := by
    rw [klDiv_eq_tsum_klTerm B Q hac, ← ENNReal.ofReal_tsum_of_nonneg hkn hks,
      ENNReal.toReal_ofReal (tsum_nonneg hkn)]
  have hZs := hasSum_real_singleton Z
  have hQs := hasSum_real_singleton Q
  have hBh : Summable fun k => B.real {k} * h k := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
    rw [hB0 k (by have := Finset.mem_range.not.mp hk; omega), zero_mul]
  rw [integral_countable hint, hkT]
  simp only [smul_eq_mul]
  have hpt (k : ℕ) : B.real {k} * h k ≤
      klTerm (B.real {k}) (Q.real {k}) + (Z.real {k} - Q.real {k}) := by
    have hz0 : 0 ≤ Z.real {k} := measureReal_nonneg
    rcases (measureReal_nonneg (μ := B) (s := {k})).eq_or_lt with h0 | h0
    · rw [← h0]; simp [klTerm]
    · have hZ0 : 0 < Z.real {k} := by
        rw [hZ, poissonMeasure_real_singleton]
        push_cast
        rw [Real.coe_toNNReal p hp]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [Real.exp_pos]
        · have hp0 : 0 < p := by
            refine lt_of_le_of_ne hp fun h1 => h0.ne' ?_
            rw [hB k, ← h1, zero_pow hk.ne']; simp
          have hn0 : 0 < n := by
            by_contra hn
            exact h0.ne' (hB0 k (by omega))
          have : (0 : ℝ) < n := by exact_mod_cast hn0
          positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hZ0 h0)
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      rw [Real.log_div hZ0.ne' h0.ne'] at h2
      have e : B.real {k} * (Z.real {k} / B.real {k} - 1) = Z.real {k} - B.real {k} := by
        field_simp
      rw [e] at h2
      simp only [hh, klTerm]
      rw [Real.log_div hZ0.ne' (hQ k).ne', Real.log_div h0.ne' (hQ k).ne']
      linarith
  have hs2 := hks.hasSum.add (hZs.sub hQs)
  have := hBh.tsum_le_tsum hpt hs2.summable
  rw [hs2.tsum_eq] at this
  linarith

/-- The error charged to one letter in the upper bound. -/
noncomputable def letterError (n : ℕ) (F : ℝ) : ℝ :=
  11 * F + 2 * (F * |Real.log F|) + 10 * F * Real.log (n + 2)

theorem letterError_nonneg (n : ℕ) {F : ℝ} (hF : 0 ≤ F) : 0 ≤ letterError n F := by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold letterError
  positivity

/-- A coding law for one letter count, nearly optimal for the Poisson counts and with small
divergence from every binomial count below the cap. -/
theorem exists_letter_code (n : ℕ) {F : ℝ} (hF : 0 < F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ (∀ k, 0 < Q.real {k}) ∧
      ∀ (p : ℝ) (B : Measure ℕ), 0 ≤ p → p ≤ F → p ≤ 1 → IsProbabilityMeasure B →
        IsBinomialLaw n p B →
        klDiv B Q ≤ ENNReal.ofReal (scalarRedundancy (n * F) + δ + letterError n F) := by
  have hl2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hc0 := scalarRedundancy_nonneg (n * F)
  rcases le_or_gt F (1 / 4) with hF4 | hF4
  · have hlt : poissonRedundancy (n * F).toNNReal <
        ENNReal.ofReal (scalarRedundancy (n * F) + δ) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt (poissonRedundancy_ne_top _)]
      exact lt_add_of_pos_right _ hδ
    obtain ⟨⟨Q, hQ⟩, hQlt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨Q', hQ', h1, h2⟩ := exists_smoothed Q hF.le (by linarith)
    refine ⟨Q', hQ', fun k => lt_of_lt_of_le (by positivity) (h2 k), ?_⟩
    intro p B hp hpF _ hBp hB
    have k1 := klDiv_binomial_le_poisson hp (by linarith) hF (by linarith) hB h2
    have k2 := klDiv_le_add_log_inv (poissonMeasure (n * p.toNNReal)) Q Q' (c := 1 - F)
      (by linarith) (by linarith) h1
    have hmem : (n : ℝ≥0) * p.toNNReal ≤ (n * F).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      push_cast
      rw [Real.coe_toNNReal p hp]
      gcongr
    have k3 : klDiv (poissonMeasure (n * p.toNNReal)) Q ≤
        ENNReal.ofReal (scalarRedundancy (n * F) + δ) :=
      (le_iSup (fun x : {x : ℝ≥0 // x ≤ (n * F).toNNReal} => klDiv (poissonMeasure x.val) Q)
        ⟨_, hmem⟩).trans hQlt.le
    have hl1 : 0 ≤ Real.log (1 / F) := Real.log_nonneg (by rw [le_div_iff₀ hF]; linarith)
    have hl3 : 0 ≤ Real.log (1 / (1 - F)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hl4 : Real.log (1 / (1 - F)) ≤ 2 * F := by
      have hF' : 0 < 1 - F := by linarith
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hF'.ne', div_le_iff₀ hF']
      nlinarith
    have hpl : p * Real.log (1 / p) ≤ (F - p) + p * Real.log (1 / F) := by
      rcases hp.eq_or_lt with rfl | hp0
      · simp [hF.le]
      · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hF hp0)) hp
        rw [Real.log_div hF.ne' hp0.ne'] at h
        have e : p * (F / p - 1) = F - p := by field_simp
        rw [e] at h
        rw [one_div, one_div, Real.log_inv, Real.log_inv]
        linarith
    have hpl0 : 0 ≤ p * Real.log (1 / p) := by
      rcases hp.eq_or_lt with rfl | hp0
      · simp
      · exact mul_nonneg hp (Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith))
    refine k1.trans ((add_le_add_left (k2.trans (add_le_add_left k3 _)) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) hl3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm1 : p * Real.log (1 / F) ≤ F * Real.log (1 / F) := mul_le_mul_of_nonneg_right hpF hl1
    have hm2 : p * Real.log ((n : ℝ) + 2) ≤ F * Real.log ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hpF hl2
    have habs : Real.log (1 / F) = |Real.log F| := by
      rw [one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos hF.le (by linarith))]
    unfold letterError
    rw [← habs]
    have : 0 ≤ F * Real.log ((n : ℝ) + 2) := by positivity
    have e1 : p * (Real.log (1 / F) + 2 * Real.log ((n : ℝ) + 2)) =
        p * Real.log (1 / F) + 2 * (p * Real.log ((n : ℝ) + 2)) := by ring
    rw [e1]
    nlinarith
  · obtain ⟨Q', hQ', -, h2⟩ := exists_smoothed (dirac 0) (w := 1 / 4) (by norm_num) (by norm_num)
    refine ⟨Q', hQ', fun k => lt_of_lt_of_le (by positivity) (h2 k), ?_⟩
    intro p B hp hpF _ hBp hB
    refine (klDiv_le_of_smoothed B Q' (w := 1 / 4) (by norm_num) (Nat.cast_nonneg n) h2
      (lintegral_binomial_le hB)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
      have : (1 / (1 / 4 : ℝ)) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      push_cast
      linarith
    unfold letterError
    have h5 : 0 ≤ F * |Real.log F| := by positivity
    have h6 : 1 / 4 * Real.log ((n : ℝ) + 2) ≤ F * Real.log ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hF4.le hl2
    nlinarith

theorem poisson_product_real (r : ℕ → ℝ≥0) (hr : Summable fun j => (r j : ℝ)) (A : Finset ℕ)
    (y : ℕ → ℕ) (hy : ∀ j ∉ A, y j = 0) :
    (infinitePi fun j => poissonMeasure (r j)).real {y} =
      Real.exp (-(∑' j, (r j : ℝ))) * ∏ j ∈ A, (r j : ℝ) ^ y j / ((y j).factorial : ℝ) := by
  have h := poissonCountMass_hasProd r hr A y hy
  have h2 := (hasProd_ofReal_nonneg h (fun _ => measureReal_nonneg)).tprod_eq
  rw [measureReal_def, infinitePi_singleton]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2
  rw [h2, ENNReal.toReal_ofReal (by positivity)]

/-- The part of a count vector on the letters `L, L + 1, ...`. -/
def tailCounts (L : ℕ) (y : ℕ → ℕ) (j : ℕ) : ℕ := if j < L then 0 else y j

/-- The tail intensities. -/
noncomputable def tailRate (f : ℕ → ℝ≥0) (n L j : ℕ) : ℝ≥0 := if j < L then 0 else n * f j

/-- The coding weight of a count vector. -/
noncomputable def countCode (f : ℕ → ℝ≥0) (n L : ℕ) (q : ℕ → Measure ℕ) (y : ℕ → ℕ) : ℝ≥0∞ :=
  (∏ i : Fin L, q i {y i}) *
    (infinitePi fun j => poissonMeasure (tailRate f n L j)) {tailCounts L y}

theorem countCode_total (f : ℕ → ℝ≥0) (n L : ℕ) (q : ℕ → Measure ℕ)
    (hq : ∀ j, IsProbabilityMeasure (q j)) :
    ∑' y : envelopeCountSlice n, countCode f n L q y ≤ 1 := by
  have hcount : Countable (envelopeCountSlice n) := (envelopeCountSlice_countable n).to_subtype
  let ρ : Measure ((Fin L → ℕ) × (ℕ → ℕ)) := (Measure.pi fun i : Fin L => q i).prod
    (infinitePi fun j => poissonMeasure (tailRate f n L j))
  let J (y : ℕ → ℕ) : (Fin L → ℕ) × (ℕ → ℕ) := (fun i => y i, tailCounts L y)
  have hJ : Function.Injective J := by
    intro y z h
    funext j
    by_cases hj : j < L
    · exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
    · have := congrFun (congrArg Prod.snd h) j
      simpa only [J, tailCounts, if_neg hj] using this
  have hval (y : ℕ → ℕ) : countCode f n L q y = ρ {J y} := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
    rfl
  simp_rw [hval]
  refine (tsum_meas_le_meas_iUnion_of_disjoint ρ (As := fun y : envelopeCountSlice n => {J y.val})
    (fun y => measurableSet_singleton _) ?_).trans prob_le_one
  intro y z hyz
  exact Set.disjoint_singleton.mpr fun h => hyz (Subtype.ext (hJ h))

/-- The histogram probability is dominated by the coding weight times the ratio of the
Poisson masses on the first `L` letters. -/
theorem histogram_le_countCode (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ)) (n L : ℕ)
    (hn : 1 ≤ n) (q : ℕ → Measure ℕ) (hq : ∀ j, IsProbabilityMeasure (q j))
    (hq0 : ∀ j k, 0 < (q j).real {k}) (P : PMF ℕ)
    (hP : P ∈ envelopeClass fun j => (f j : ℝ≥0∞)) (y : ℕ → ℕ) (hy : y ∈ envelopeCountSlice n) :
    (envelopeHistogramMeasure n P).real {y} ≤
      Real.exp (1 + Real.log n / 2 + ∑' j, (tailRate f n L j : ℝ) +
        ∑ j ∈ Finset.range L, Real.log ((poissonMeasure (n * (P j).toNNReal)).real {y j} /
          (q j).real {y j})) * (countCode f n L q y).toReal := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨A₀, hA₀, hyA₀⟩ := exists_support_of_mem_countSlice hy
  set A := A₀ ∪ Finset.range L with hA'
  have hA (j) (hj : j ∉ A) : y j = 0 := hA₀ j fun h => hj (Finset.mem_union_left _ h)
  have hyA : ∑ j ∈ A, y j = n := by
    rw [← hyA₀]
    exact (Finset.sum_subset Finset.subset_union_left fun j _ hj => hA₀ j hj).symm
  have hPf (j : ℕ) : (P j).toNNReal ≤ f j := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top (hP j)
    simpa using this
  set π : ℕ → ℝ≥0 := fun j => (P j).toNNReal with hπ
  have hfn : Summable fun j => ((n * f j : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hf.mul_left (n : ℝ)
  have hrP : Summable fun j => (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) :=
    Summable.of_nonneg_of_le (fun j => NNReal.coe_nonneg _)
      (fun j => NNReal.coe_le_coe.mpr (by gcongr; exact hPf j)) hfn
  have hrT : Summable fun j => (tailRate f n L j : ℝ) :=
    Summable.of_nonneg_of_le (fun j => NNReal.coe_nonneg _)
      (fun j => NNReal.coe_le_coe.mpr (by unfold tailRate; split_ifs <;> simp)) hfn
  have hid := poissonCountMass_eq_clock_mul_histogram n P n A y hA hyA
  rw [poissonCountMass_product _ hrP A y hA] at hid
  -- the clock mass
  have hclock : Real.exp (-(1 + Real.log n / 2)) ≤ (poissonMeasure (n : ℝ≥0)).real {n} := by
    have h := poisson_local hn0 hn
    rw [poissonMeasure_real_singleton]
    push_cast
    refine le_trans (le_of_eq ?_) h
    rw [sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero]
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hn0]
    rw [one_div, mul_inv]
    congr 3
    ring_nf
  set Hy := (envelopeHistogramMeasure n P).real {y} with hHy
  have hH0 : 0 ≤ Hy := measureReal_nonneg
  -- the tail coding mass
  have htail : (infinitePi fun j => poissonMeasure (tailRate f n L j)).real {tailCounts L y} =
      Real.exp (-(∑' j, (tailRate f n L j : ℝ))) *
        ∏ j ∈ A \ Finset.range L, ((n * f j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) := by
    rw [poisson_product_real _ hrT A (tailCounts L y) fun j hj => by
      simp only [tailCounts, hA j hj, ite_self]]
    congr 1
    rw [← Finset.prod_sdiff (Finset.subset_union_right : Finset.range L ⊆ A)]
    have h1 : ∏ j ∈ Finset.range L, (tailRate f n L j : ℝ) ^ tailCounts L y j /
        ((tailCounts L y j).factorial : ℝ) = 1 := Finset.prod_eq_one fun j hj => by
      simp [tailCounts, Finset.mem_range.mp hj]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have : ¬ j < L := by
      have := (Finset.mem_sdiff.mp hj).2
      simpa using this
    simp [tailRate, tailCounts, this]
  have hcode : (countCode f n L q y).toReal = (∏ j ∈ Finset.range L, (q j).real {y j}) *
      (infinitePi fun j => poissonMeasure (tailRate f n L j)).real {tailCounts L y} := by
    rw [countCode, ENNReal.toReal_mul, ENNReal.toReal_prod, Finset.prod_range]
    rfl
  -- the first letters
  have hfirst : ∏ j ∈ Finset.range L, (poissonMeasure (n * π j)).real {y j} ≤
      Real.exp (∑ j ∈ Finset.range L, Real.log ((poissonMeasure (n * π j)).real {y j} /
          (q j).real {y j})) * ∏ j ∈ Finset.range L, (q j).real {y j} := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg) fun j _ => ?_
    have h1 : (poissonMeasure (n * π j)).real {y j} / (q j).real {y j} ≤
        Real.exp (Real.log ((poissonMeasure (n * π j)).real {y j} / (q j).real {y j})) :=
      Real.le_exp_log _
    rwa [div_le_iff₀ (hq0 j _)] at h1
  have hsplit : Real.exp (-(∑' j, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ))) *
      ∏ j ∈ A, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) ≤
      (∏ j ∈ Finset.range L, (poissonMeasure (n * π j)).real {y j}) *
        ∏ j ∈ A \ Finset.range L, ((n * f j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) := by
    rw [← Finset.prod_sdiff (Finset.subset_union_right : Finset.range L ⊆ A)]
    have h1 : Real.exp (-(∑' j, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ))) ≤
        ∏ j ∈ Finset.range L, Real.exp (-(((n : ℝ≥0) * π j : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (hrP.sum_le_tsum _ fun j _ => NNReal.coe_nonneg _))
    have h2 : ∏ j ∈ A \ Finset.range L, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) ≤
        ∏ j ∈ A \ Finset.range L, ((n * f j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) := by
      refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
      gcongr
      exact hPf j
    have h3 : ∏ j ∈ Finset.range L, (poissonMeasure (n * π j)).real {y j} =
        (∏ j ∈ Finset.range L, Real.exp (-(((n : ℝ≥0) * π j : ℝ≥0) : ℝ))) *
          ∏ j ∈ Finset.range L, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [poissonMeasure_real_singleton, mul_div_assoc]
    rw [h3]
    calc _ = Real.exp (-(∑' j, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ))) *
          (∏ j ∈ Finset.range L, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ)) *
          ∏ j ∈ A \ Finset.range L, (((n : ℝ≥0) * π j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) := by
          ring
      _ ≤ _ := by gcongr
  set T := ∑' j, (tailRate f n L j : ℝ) with hT
  set S := ∑ j ∈ Finset.range L, Real.log ((poissonMeasure (n * π j)).real {y j} /
          (q j).real {y j}) with hS
  set W := ∏ j ∈ A \ Finset.range L, ((n * f j : ℝ≥0) : ℝ) ^ y j / ((y j).factorial : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hmain : Real.exp (-(1 + Real.log n / 2)) * Hy ≤
      Real.exp S * (∏ j ∈ Finset.range L, (q j).real {y j}) * W :=
    calc _ ≤ (poissonMeasure (n : ℝ≥0)).real {n} * Hy := mul_le_mul_of_nonneg_right hclock hH0
      _ = _ := hid.symm
      _ ≤ _ := hsplit
      _ ≤ _ := mul_le_mul_of_nonneg_right hfirst hW0
  rw [hcode, htail]
  have e1 : Real.exp (1 + Real.log n / 2 + T + S) =
      Real.exp (1 + Real.log n / 2) * Real.exp T * Real.exp S := by
    rw [Real.exp_add, Real.exp_add]
  have e2 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp (1 + Real.log n / 2) * Real.exp (-(1 + Real.log n / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc Hy = Real.exp (1 + Real.log n / 2) * (Real.exp (-(1 + Real.log n / 2)) * Hy) := by
        rw [← mul_assoc, e3, one_mul]
    _ ≤ Real.exp (1 + Real.log n / 2) *
        (Real.exp S * (∏ j ∈ Finset.range L, (q j).real {y j}) * W) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = Real.exp (1 + Real.log n / 2) * Real.exp S * (∏ j ∈ Finset.range L, (q j).real {y j}) *
          W * (Real.exp T * Real.exp (-T)) := by rw [e2]; ring
    _ = _ := by rw [e1]; ring

/-- The upper bound for given coding laws `q j` of the first `L` letter counts, where the law
`q j` has divergence at most `E j` from every admissible binomial count. -/
theorem expectedRedundancy_le_of_codes (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ))
    (n L : ℕ) (hn : 1 ≤ n) (hL : ∑' j, (tailRate f n L j : ℝ) ≤ 1) (q : ℕ → Measure ℕ)
    (hq : ∀ j, IsProbabilityMeasure (q j)) (hq0 : ∀ j k, 0 < (q j).real {k}) (E : ℕ → ℝ)
    (hE : ∀ j, 0 ≤ E j)
    (hqkl : ∀ (j : ℕ) (p : ℝ) (B : Measure ℕ), 0 ≤ p → p ≤ f j → p ≤ 1 → IsProbabilityMeasure B →
      IsBinomialLaw n p B → klDiv B (q j) ≤ ENNReal.ofReal (E j)) :
    expectedRedundancy (fun j => (f j : ℝ≥0∞)) n ≤
      ENNReal.ofReal (2 + Real.log n / 2 + ∑ j ∈ Finset.range L, E j) := by
  classical
  obtain ⟨Q, hQ, hQle⟩ := exists_word_code n (countCode f n L q) (countCode_total f n L q hq)
  refine (iInf_le _ ⟨Q, hQ⟩).trans (iSup_le fun P => ?_)
  obtain ⟨P, hP⟩ := P
  have hB (j : ℕ) : IsProbabilityMeasure ((wordMeasure n P).map fun x => envelopeWordCounts x j) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hp1 (j : ℕ) : (P j).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one j)
  have hpf (j : ℕ) : (P j).toReal ≤ f j := by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hP j)
  have hkl (j : ℕ) := hqkl j (P j).toReal _ ENNReal.toReal_nonneg (hpf j) (hp1 j) (hB j)
    (count_isBinomialLaw n P j)
  have hlog (j : ℕ) := integral_log_ratio_le n (ENNReal.toReal_nonneg (a := P j)) _ (q j)
    (count_isBinomialLaw n P j) (hq0 j) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j))
  have hNN (j : ℕ) : (P j).toReal.toNNReal = (P j).toNNReal := by
    rw [ENNReal.toReal, Real.toNNReal_coe]
  simp only [hNN] at hlog
  let r (j k : ℕ) : ℝ := Real.log ((poissonMeasure (n * (P j).toNNReal)).real {k} / (q j).real {k})
  have hri (j : ℕ) : Integrable (fun x => r j (envelopeWordCounts x j)) (wordMeasure n P) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mp (hlog j).1
  have hrv (j : ℕ) : ∫ x, r j (envelopeWordCounts x j) ∂wordMeasure n P ≤
      E j := by
    have h1 := (hlog j).2
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable] at h1
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal (hE j) (hkl j))
  let g (x : Fin n → ℕ) : ℝ := (1 + Real.log n / 2 + ∑' j, (tailRate f n L j : ℝ)) +
    ∑ j ∈ Finset.range L, r j (envelopeWordCounts x j)
  have hgi2 : Integrable (fun x => ∑ j ∈ Finset.range L, r j (envelopeWordCounts x j))
      (wordMeasure n P) := integrable_finsetSum _ fun j _ => hri j
  have hgi : Integrable g (wordMeasure n P) := (integrable_const _).add hgi2
  have hpt (x : Fin n → ℕ) : (wordMeasure n P).real {x} ≤ Real.exp (g x) * Q.real {x} := by
    have hy : envelopeWordCounts x ∈ envelopeCountSlice n := by
      rw [envelopeCountSlice_eq_range]; exact mem_range_self x
    have h1 := histogram_le_countCode f hf n L hn q hq hq0 P hP _ hy
    have hct : countCode f n L q (envelopeWordCounts x) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _) (measure_ne_top _ _)
    have h2 := hQle P x (ENNReal.ofReal (Real.exp (g x))) (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (envelopeHistogramMeasure n P) _),
        ← ENNReal.ofReal_toReal hct, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal h1)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q {x})) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  refine (klDiv_le_of_le_exp _ Q g hgi hpt).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [g]
  rw [integral_add (integrable_const _) hgi2, integral_finsetSum _ fun j _ => hri j]
  simp only [integral_const, probReal_univ, one_smul]
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range L) => hrv j
  linarith

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
