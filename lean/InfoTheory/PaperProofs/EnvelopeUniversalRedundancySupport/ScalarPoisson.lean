import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.TiltedCounts
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.BinPoisson

/-! The two scalar functions of the paper: the logarithm of the Poisson Shtarkov sum and the
scalar Poisson redundancy, with elementary bounds for small and large parameters. -/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The scalar Poisson redundancy: the least worst-case divergence of a coding law on the
counts from the Poisson laws with mean at most `a`. -/
noncomputable def poissonRedundancy (a : ℝ≥0) : ℝ≥0∞ :=
  ⨅ Q : {Q : Measure ℕ // IsProbabilityMeasure Q},
    ⨆ x : {x : ℝ≥0 // x ≤ a}, klDiv (poissonMeasure x.val) Q.val

/-- `s(a)`, the logarithm of the scalar Poisson Shtarkov sum. -/
noncomputable def scalarRegret (a : ℝ) : ℝ := Real.log (poissonShtarkovSum a.toNNReal).toReal

/-- `c(a)`, the scalar Poisson redundancy as a real number. -/
noncomputable def scalarRedundancy (a : ℝ) : ℝ := (poissonRedundancy a.toNNReal).toReal

theorem poissonShtarkovSum_ne_top' (a : ℝ≥0) : poissonShtarkovSum a ≠ ∞ :=
  ne_of_lt ((poissonShtarkovSum_le_exp a).trans_lt ENNReal.ofReal_lt_top)

theorem one_le_shtarkov_toReal (a : ℝ≥0) : 1 ≤ (poissonShtarkovSum a).toReal := by
  simpa using ENNReal.toReal_mono (poissonShtarkovSum_ne_top' a) (one_le_poissonShtarkovSum a)

theorem shtarkov_toReal_pos (a : ℝ≥0) : 0 < (poissonShtarkovSum a).toReal :=
  zero_lt_one.trans_le (one_le_shtarkov_toReal a)

theorem poissonShtarkovSum_mono {a b : ℝ≥0} (h : a ≤ b) :
    poissonShtarkovSum a ≤ poissonShtarkovSum b :=
  tsum_le_tsum fun k =>
    poissonMeasure_singleton_le_cappedPoissonMass ((min_le_right _ _).trans h) k

theorem scalarRegret_nonneg (a : ℝ) : 0 ≤ scalarRegret a :=
  Real.log_nonneg (one_le_shtarkov_toReal _)

theorem scalarRegret_mono : Monotone scalarRegret := fun _ _ h =>
  Real.log_le_log (shtarkov_toReal_pos _) (ENNReal.toReal_mono (poissonShtarkovSum_ne_top' _)
    (poissonShtarkovSum_mono (Real.toNNReal_le_toNNReal h)))

theorem scalarRegret_le_self {a : ℝ} (ha : 0 ≤ a) : scalarRegret a ≤ a := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (poissonShtarkovSum_le_exp a.toNNReal)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal a ha] at h
  exact (Real.log_le_log (shtarkov_toReal_pos _) h).trans_eq (Real.log_exp a)

theorem tsum_poisson_singleton (a : ℝ≥0) : ∑' k, poissonMeasure a {k} = 1 := by
  have := lintegral_countable' (μ := poissonMeasure a) (fun _ => (1 : ℝ≥0∞))
  simpa only [lintegral_const, measure_univ, mul_one, one_mul] using this.symm

theorem poissonShtarkovSum_le_add_two (a : ℝ≥0) : poissonShtarkovSum a ≤ ENNReal.ofReal (a + 2) := by
  have h (k : ℕ) : cappedPoissonMass a k ≤
      (if k ∈ Finset.range (⌊a⌋₊ + 1) then 1 else 0) + poissonMeasure a {k} := by
    split_ifs with hk
    · exact prob_le_one.trans le_self_add
    · rw [zero_add, cappedPoissonMass, min_eq_right]
      have : ⌊a⌋₊ < k := by simpa using hk
      exact ((Nat.floor_lt zero_le).mp this).le
  calc _ ≤ ∑' k, ((if k ∈ Finset.range (⌊a⌋₊ + 1) then (1 : ℝ≥0∞) else 0) + poissonMeasure a {k}) :=
        tsum_le_tsum h
    _ = ((⌊a⌋₊ + 1 : ℕ) : ℝ≥0∞) + 1 := by
      rw [ENNReal.tsum_add, tsum_poisson_singleton,
        tsum_eq_sum (s := Finset.range (⌊a⌋₊ + 1)) (fun k hk => if_neg hk),
        Finset.sum_congr rfl (fun k hk => if_pos hk)]
      simp
    _ ≤ _ := by
      have h1 : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.floor_le (zero_le (a := a))
      have h2 : (((⌊a⌋₊ + 1 : ℕ) : ℝ≥0∞) + 1) = ENNReal.ofReal ((⌊a⌋₊ : ℝ) + 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        push_cast
        rw [add_assoc]
        norm_num
      rw [h2]
      exact ENNReal.ofReal_le_ofReal (by linarith)

theorem scalarRegret_le_log {a : ℝ} (ha : 0 ≤ a) : scalarRegret a ≤ Real.log (a + 2) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (poissonShtarkovSum_le_add_two a.toNNReal)
  rw [ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal a ha] at h
  exact Real.log_le_log (shtarkov_toReal_pos _) h

/-- `S(a) ≥ 2 - e^{-a}`. -/
theorem le_shtarkov_toReal (a : ℝ≥0) : 2 - Real.exp (-a) ≤ (poissonShtarkovSum a).toReal := by
  have h1 : (2 : ℝ≥0∞) ≤ poissonShtarkovSum a + poissonMeasure a {0} := by
    unfold poissonShtarkovSum
    rw [tsum_eq_zero_add' ENNReal.summable, cappedPoissonMass_zero, add_assoc, ← one_add_one_eq_two]
    gcongr
    rw [← tsum_poisson_singleton a, tsum_eq_zero_add' ENNReal.summable, add_comm]
    gcongr with k
    exact poissonMeasure_singleton_le_cappedPoissonMass le_rfl _
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨poissonShtarkovSum_ne_top' a, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (poissonShtarkovSum_ne_top' a) (measure_ne_top _ _), ← measureReal_def,
    poissonMeasure_real_singleton] at h2
  simp at h2
  linarith

private theorem exp_neg_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rw [abs_neg, abs_of_nonneg ha]; exact ha1)
  -- a sharper elementary argument
  have h1 := Real.quadratic_le_exp_of_nonneg ha
  have h2 : 0 < 1 + a + a ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ h2]
  nlinarith [sq_nonneg (a ^ 2)]

theorem scalarRegret_ge {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : a - a ^ 2 ≤ scalarRegret a := by
  have h := le_shtarkov_toReal a.toNNReal
  rw [Real.coe_toNNReal a ha] at h
  have h1 := exp_neg_le ha ha1
  have h2 : 1 + (a - a ^ 2 / 2) ≤ (poissonShtarkovSum a.toNNReal).toReal := by linarith
  have h3 : 0 ≤ a - a ^ 2 / 2 := by nlinarith
  have h4 : 0 < 1 + (a - a ^ 2 / 2) := by linarith
  refine le_trans ?_ (Real.log_le_log h4 h2)
  have h5 := Real.le_log_one_add_of_nonneg h3
  refine le_trans ?_ h5
  set x := a - a ^ 2 / 2 with hx
  have hxa : x ≤ a := by rw [hx]; nlinarith
  have h6 : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg h3 3]
  have h7 : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h3 hxa 2
  have h8 : x = a - a ^ 2 / 2 := hx
  linarith

theorem poissonRedundancy_mono {a b : ℝ≥0} (h : a ≤ b) : poissonRedundancy a ≤ poissonRedundancy b :=
  iInf_mono fun Q => iSup_le fun x =>
    le_iSup (fun x : {x : ℝ≥0 // x ≤ b} => klDiv (poissonMeasure x.val) Q.val)
      ⟨x.val, x.property.trans h⟩

/-- The normalized maximum likelihood law bounds the redundancy by the regret. -/
theorem poissonRedundancy_le_log (a : ℝ≥0) :
    poissonRedundancy a ≤ ENNReal.ofReal (Real.log (poissonShtarkovSum a).toReal) := by
  refine (iInf_le _ ⟨(tiltedPoissonLaw a).toMeasure, inferInstance⟩).trans (iSup_le fun x => ?_)
  refine (klDiv_le_of_le_exp _ _ (fun _ => Real.log (poissonShtarkovSum a).toReal)
    (integrable_const _) fun k => ?_).trans (by simp)
  rw [Real.exp_log (shtarkov_toReal_pos a), measureReal_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), tiltedPoissonLaw_apply,
    ← ENNReal.toReal_mul, ENNReal.mul_div_cancel (zero_lt_one.trans_le
      (one_le_poissonShtarkovSum a)).ne' (poissonShtarkovSum_ne_top' a)]
  refine ENNReal.toReal_mono ?_ (poissonMeasure_singleton_le_cappedPoissonMass x.property k)
  exact ne_top_of_le_ne_top (poissonShtarkovSum_ne_top' a) (ENNReal.le_tsum k)

theorem poissonRedundancy_ne_top (a : ℝ≥0) : poissonRedundancy a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (poissonRedundancy_le_log a)

theorem scalarRedundancy_nonneg (a : ℝ) : 0 ≤ scalarRedundancy a := ENNReal.toReal_nonneg

theorem scalarRedundancy_mono : Monotone scalarRedundancy := fun _ _ h =>
  ENNReal.toReal_mono (poissonRedundancy_ne_top _)
    (poissonRedundancy_mono (Real.toNNReal_le_toNNReal h))

theorem scalarRedundancy_le_scalarRegret (a : ℝ) : scalarRedundancy a ≤ scalarRegret a :=
  ENNReal.toReal_le_of_le_ofReal (scalarRegret_nonneg a) (poissonRedundancy_le_log _)

theorem integrable_poisson_id (a : ℝ≥0) : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure a) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ ((lintegral_poisson_id a).trans_lt ENNReal.coe_lt_top)
  refine lintegral_mono fun k => ?_
  simp [enorm_eq_nnnorm]

theorem integral_poisson_id (a : ℝ≥0) : ∫ k, (k : ℝ) ∂poissonMeasure a = a := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => by positivity)
    (integrable_poisson_id a).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, lintegral_poisson_id, ENNReal.coe_toReal]

/-- Divergence between two Poisson laws. -/
theorem klDiv_poisson_le {x y : ℝ≥0} (hy : 0 < y) :
    klDiv (poissonMeasure x) (poissonMeasure y) ≤
      ENNReal.ofReal (x * Real.log (x / y) - x + y) := by
  have hy' : (0 : ℝ) < y := hy
  have hi : Integrable (fun k : ℕ => (k : ℝ) * Real.log (x / y) + (y - x : ℝ)) (poissonMeasure x) :=
    ((integrable_poisson_id x).mul_const _).add (integrable_const _)
  refine (klDiv_le_of_le_exp _ _ _ hi fun k => ?_).trans_eq ?_
  · rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    rcases eq_or_lt_of_le (zero_le (a := x)) with rfl | hx
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [← Real.exp_add]
      · simp only [NNReal.coe_zero, zero_pow hk.ne', mul_zero, zero_div]
        positivity
    · have hx' : (0 : ℝ) < x := hx
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), div_pow]
      have : Real.exp (y - x : ℝ) = Real.exp y * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
      rw [this]
      have h2 : Real.exp (y : ℝ) * Real.exp (-(y : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      apply le_of_eq
      field_simp
      rw [mul_comm] at h2
      first
        | linear_combination (-(Real.exp (-(x : ℝ)) * (x : ℝ) ^ k)) * h2
        | linear_combination (-1 : ℝ) * h2
  · rw [integral_add ((integrable_poisson_id x).mul_const _) (integrable_const _),
      integral_mul_const, integral_poisson_id]
    simp only [integral_const, probReal_univ, one_smul]
    congr 1
    ring

/-- `c(a) ≤ a / e`. -/
theorem scalarRedundancy_le {a : ℝ} (ha : 0 ≤ a) : scalarRedundancy a ≤ a / Real.exp 1 := by
  rcases ha.eq_or_lt with rfl | ha0
  · have := (scalarRedundancy_le_scalarRegret 0).trans (scalarRegret_le_self le_rfl)
    simpa using this
  set y : ℝ≥0 := (a / Real.exp 1).toNNReal with hy
  have hyr : (y : ℝ) = a / Real.exp 1 := Real.coe_toNNReal _ (by positivity)
  have hy0 : 0 < y := by rw [hy]; exact Real.toNNReal_pos.mpr (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (iInf_le _ ⟨poissonMeasure y, inferInstance⟩).trans (iSup_le fun x => ?_)
  refine (klDiv_poisson_le hy0).trans (ENNReal.ofReal_le_ofReal ?_)
  have hxa : (x.val : ℝ) ≤ a := by
    have : ((x.val : ℝ≥0) : ℝ) ≤ a.toNNReal := by exact_mod_cast x.property
    rwa [Real.coe_toNNReal a ha] at this
  have hy' : (0 : ℝ) < y := hy0
  have : (x.val : ℝ) * Real.log (x.val / y) ≤ x.val := by
    rcases eq_or_lt_of_le (zero_le (a := x.val)) with h | h
    · rw [← h]; simp
    · have hx' : (0 : ℝ) < x.val := h
      have h1 : Real.log (x.val / y) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hy', hyr]
        field_simp
        exact hxa
      calc _ ≤ (x.val : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hx'.le
        _ = _ := mul_one _
  rw [← hyr]
  linarith

/-- Divergence is at least the divergence of the event `{0}`. -/
theorem klTerm_zero_le_klDiv (P Q : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) :
    klTerm (P.real {0}) (Q.real {0}) + klTerm (1 - P.real {0}) (1 - Q.real {0}) ≤
      (klDiv P Q).toReal ∨ klDiv P Q = ∞ := by
  by_cases ht : klDiv P Q = ∞
  · exact Or.inr ht
  left
  let e : ℕ → Bool := fun k => decide (k = 0)
  have he : Measurable e := Measurable.of_discrete
  have : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have h1 := klDiv_map_le P Q he
  rw [klDiv_eq_tsum_klTerm _ _ (h.map he), tsum_bool] at h1
  have ht (R : Measure ℕ) [IsProbabilityMeasure R] :
      (R.map e).real {true} = R.real {0} ∧ (R.map e).real {false} = 1 - R.real {0} := by
    have e1 : e ⁻¹' {true} = {0} := by ext; simp [e]
    have e2 : e ⁻¹' {false} = {0}ᶜ := by ext; simp [e]
    rw [map_measureReal_apply he (measurableSet_singleton _), map_measureReal_apply he
      (measurableSet_singleton _), e1, e2, measureReal_compl (measurableSet_singleton _), probReal_univ]
    exact ⟨rfl, rfl⟩
  rw [(ht P).1, (ht P).2, (ht Q).1, (ht Q).2] at h1
  have hac (s : Set ℕ) : Q.real s = 0 → P.real s = 0 := by
    simp only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top, or_false]
    exact fun hs => h hs
  have n1 := klTerm_nonneg (measureReal_nonneg (μ := P) (s := {0}))
    (measureReal_nonneg (μ := Q) (s := {0})) (hac {0})
  have n2 := klTerm_nonneg (sub_nonneg.mpr (measureReal_le_one (μ := P) (s := {0})))
    (sub_nonneg.mpr (measureReal_le_one (μ := Q) (s := {0}))) (by
      have := hac {0}ᶜ
      rwa [measureReal_compl (measurableSet_singleton _), measureReal_compl
        (measurableSet_singleton _), probReal_univ, probReal_univ] at this)
  rw [← ENNReal.ofReal_add n2 n1] at h1
  have := (ENNReal.ofReal_le_iff_le_toReal ‹klDiv P Q ≠ ∞›).mp h1
  linarith

/-- `c(a) ≥ a / e - a ^ 2` on the unit interval. -/
theorem scalarRedundancy_ge {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a / Real.exp 1 - a ^ 2 ≤ scalarRedundancy a := by
  rcases ha.eq_or_lt with rfl | ha0
  · simpa using scalarRedundancy_nonneg 0
  set l : ℝ := (Real.exp 1)⁻¹ with hl
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 2 := by rw [hl, one_div]; exact inv_anti₀ (by norm_num) he2
  have hlog : Real.log l = -1 := by rw [hl, Real.log_inv, Real.log_exp]
  have hae : a / Real.exp 1 = l * a := by rw [hl]; field_simp
  rw [hae]
  refine (ENNReal.ofReal_le_iff_le_toReal (poissonRedundancy_ne_top _)).mp ?_
  refine le_iInf fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  set M := ⨆ x : {x : ℝ≥0 // x ≤ a.toNNReal}, klDiv (poissonMeasure x.val) Q with hM
  by_cases hMt : M = ∞
  · rw [hMt]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hMt]
  have h1 : klDiv (poissonMeasure 0) Q ≤ M :=
    le_iSup (fun x : {x : ℝ≥0 // x ≤ a.toNNReal} => klDiv (poissonMeasure x.val) Q) ⟨0, zero_le⟩
  have h2 : klDiv (poissonMeasure a.toNNReal) Q ≤ M :=
    le_iSup (fun x : {x : ℝ≥0 // x ≤ a.toNNReal} => klDiv (poissonMeasure x.val) Q) ⟨_, le_rfl⟩
  have key (P : Measure ℕ) [IsProbabilityMeasure P] (h : klDiv P Q ≤ M) :
      klTerm (P.real {0}) (Q.real {0}) + klTerm (1 - P.real {0}) (1 - Q.real {0}) ≤ M.toReal := by
    have hne : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top hMt h
    have hac : P ≪ Q := by
      by_contra hn
      exact hne (klDiv_of_not_ac hn)
    rcases klTerm_zero_le_klDiv P Q hac with h' | h'
    · exact h'.trans (ENNReal.toReal_mono hMt h)
    · exact absurd h' hne
  have k1 := key _ h1
  have k2 := key _ h2
  have hz : (poissonMeasure 0).real {0} = 1 := by rw [poissonMeasure_real_singleton]; simp
  have hac1 : poissonMeasure 0 ≪ Q := by
    by_contra hn
    exact ne_top_of_le_ne_top hMt h1 (klDiv_of_not_ac hn)
  have hac2 : poissonMeasure a.toNNReal ≪ Q := by
    by_contra hn
    exact ne_top_of_le_ne_top hMt h2 (klDiv_of_not_ac hn)
  have hP0 : (poissonMeasure a.toNNReal).real {0} = Real.exp (-a) := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal a ha]; simp
  rw [hz] at k1
  rw [hP0] at k2
  set q := Q.real {0} with hq
  have hq0 : 0 < q := by
    rw [hq, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr fun h => ?_, measure_lt_top _ _⟩
    have := hac1 h
    rw [measureReal_def, this] at hz
    simp at hz
  set u := 1 - Real.exp (-a) with hu
  have hu0 : 0 < u := by rw [hu]; linarith [Real.exp_lt_one_iff.mpr (show -a < 0 by linarith)]
  have hu1 : u < 1 := by rw [hu]; linarith [Real.exp_pos (-a)]
  have hua : u ≤ a := by rw [hu]; linarith [Real.add_one_le_exp (-a)]
  have hua2 : a - a ^ 2 / 2 ≤ u := by rw [hu]; linarith [exp_neg_le ha ha1]
  have hexp : Real.exp (-a) = 1 - u := by rw [hu]; ring
  rw [hexp] at k2
  set v := 1 - q with hv
  have hv0 : 0 < v := by
    have h0 : 0 < Q.real {0}ᶜ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr fun h => ?_, measure_lt_top _ _⟩
      have h3 := hac2 h
      have h4 : (poissonMeasure a.toNNReal).real {0}ᶜ = 0 := by rw [measureReal_def, h3]; rfl
      rw [measureReal_compl (measurableSet_singleton _), probReal_univ, hP0] at h4
      linarith
    rwa [measureReal_compl (measurableSet_singleton _), probReal_univ, ← hq] at h0
  have hqv : q = 1 - v := by rw [hv]; ring
  rw [hqv] at k1 k2 hq0
  have e1 : (1 : ℝ) - (1 - u) = u := by ring
  have e2 : (1 : ℝ) - 1 = 0 := by ring
  rw [e2] at k1
  unfold klTerm at k1 k2
  rw [Real.log_div (by linarith) hq0.ne', Real.log_div hu0.ne' hv0.ne'] at k2
  rw [Real.log_div one_ne_zero hq0.ne', Real.log_one] at k1
  -- the average of the two divergences
  have hlu : l * u < 1 := by nlinarith
  have hlu0 : 0 < l * u := mul_pos hl0 hu0
  have b1 : l * u * (Real.log l + Real.log u - Real.log v) ≥ l * u - v := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hlu0 hv0)
    rw [Real.log_div hlu0.ne' hv0.ne', Real.log_mul hl0.ne' hu0.ne'] at h
    have := mul_le_mul_of_nonneg_left h hlu0.le
    have e : l * u * (1 - (l * u / v)⁻¹) = l * u - v := by field_simp
    linarith
  have b2 : (1 - l * u) * (Real.log (1 - l * u) - Real.log (1 - v)) ≥ v - l * u := by
    have hp : 0 < 1 - l * u := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq0)
    rw [Real.log_div hp.ne' hq0.ne'] at h
    have := mul_le_mul_of_nonneg_left h hp.le
    have e : (1 - l * u) * (1 - ((1 - l * u) / (1 - v))⁻¹) = v - l * u := by field_simp; ring
    linarith
  have b3 : (1 - u) * Real.log (1 - u) ≥ -u := by
    have hp : 0 < 1 - u := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
    have e : (1 - u) * (1 - (1 - u)⁻¹) = -u := by field_simp; ring
    linarith
  have b4 : (1 - l * u) * Real.log (1 - l * u) ≤ -(l * u) * (1 - l * u) := by
    have hp : 0 < 1 - l * u := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
    nlinarith
  rw [hlog] at b1
  have b3' := mul_le_mul_of_nonneg_left b3 hl0.le
  have k1' := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 - l by linarith)
  have k2' := mul_le_mul_of_nonneg_left k2 hl0.le
  have hfin : l * u - (l * u) ^ 2 ≤ M.toReal := by
    simp only [zero_mul, zero_div] at k1'
    nlinarith [b1, b2, b3', b4, k1', k2']
  have c1 : l * (a - a ^ 2 / 2) ≤ l * u := mul_le_mul_of_nonneg_left hua2 hl0.le
  have c2 : (l * u) ^ 2 ≤ (1 / 2 * a) ^ 2 := by
    apply pow_le_pow_left₀ hlu0.le
    exact mul_le_mul hl1 hua hu0.le (by norm_num)
  nlinarith [sq_nonneg a, mul_nonneg hl0.le (sq_nonneg a)]

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
