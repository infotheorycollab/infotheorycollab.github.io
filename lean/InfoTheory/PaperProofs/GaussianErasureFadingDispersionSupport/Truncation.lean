import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Operational

/-! # Truncating the conditional capacity at a multiple of the square root of the blocklength -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-- Conditional capacity cut at `τ √n`. -/
noncomputable def trunc (P τ : ℝ) (n : ℕ) (h : ℝ) : ℝ := min (cfun P h) (τ * √n)

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma integrable_cfun_of_sq {P : ℝ} (hP : 0 < P)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) : Integrable (cfun P) μH := by
  refine (hc2.add (integrable_const 1)).mono' (measurable_cfun P).aestronglyMeasurable
    (.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (cfun_nonneg hP h)]
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (cfun P h - 1)]

lemma measurable_trunc (P τ : ℝ) (n : ℕ) : Measurable (trunc P τ n) :=
  (measurable_cfun P).min measurable_const

lemma trunc_isTrunc {P : ℝ} (hP : 0 < P) (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {τ : ℝ}
    (hτ : 0 < τ) (n : ℕ) :
    IsTrunc μH P (trunc P τ n) (τ * √n * ∫ h, cfun P h ^ 2 ∂μH) := by
  have hT : 0 ≤ τ * √n := by positivity
  have h0 (h) : 0 ≤ trunc P τ n h := le_min (cfun_nonneg hP h) hT
  have h1 (h) : trunc P τ n h ≤ cfun P h := min_le_left _ _
  have h2 (h) : trunc P τ n h ^ 3 ≤ τ * √n * cfun P h ^ 2 := by
    calc _ = trunc P τ n h * trunc P τ n h ^ 2 := by ring
      _ ≤ _ := mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (h0 h) (h1 h) 2) (sq_nonneg _) hT
  have hi : Integrable (fun h => trunc P τ n h ^ 3) μH :=
    (hc2.const_mul _).mono' ((measurable_trunc P τ n).pow_const 3).aestronglyMeasurable
      (.of_forall fun h => by rw [Real.norm_of_nonneg (pow_nonneg (h0 h) 3)]; exact h2 h)
  refine ⟨measurable_trunc P τ n, h0, h1, hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hc2.const_mul _) h2

lemma eventually_trunc_eq {τ : ℝ} (hτ : 0 < τ) (P h : ℝ) :
    ∀ᶠ n : ℕ in atTop, trunc P τ n h = cfun P h ∧ cfun P h ≤ τ * √n := by
  have h1 : Tendsto (fun n : ℕ => τ * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hτ
  filter_upwards [h1.eventually_ge_atTop (cfun P h)] with n hn
  exact ⟨min_eq_left hn, hn⟩

/-- The dispersion of the truncated functional converges. -/
lemma tendsto_disp_trunc {P : ℝ} (hP : 0 < P) (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => disp μH P (trunc P τ n)) atTop (𝓝 (dispersion μH P)) := by
  have h0 (n : ℕ) (h) : 0 ≤ trunc P τ n h := le_min (cfun_nonneg hP h) (by positivity)
  have h1 (n : ℕ) (h) : trunc P τ n h ≤ cfun P h := min_le_left _ _
  have t1 : Tendsto (fun n : ℕ => ∫ h, trunc P τ n h ∂μH) atTop (𝓝 (∫ h, cfun P h ∂μH)) := by
    refine tendsto_integral_of_dominated_convergence (cfun P)
      (fun n => (measurable_trunc P τ n).aestronglyMeasurable) (integrable_cfun_of_sq hP hc2)
      (fun n => .of_forall fun h => ?_) (.of_forall fun h => ?_)
    · rw [Real.norm_of_nonneg (h0 n h)]; exact h1 n h
    · exact tendsto_const_nhds.congr' ((eventually_trunc_eq hτ P h).mono fun n hn => hn.1.symm)
  have t2 : Tendsto (fun n : ℕ => ∫ h, trunc P τ n h ^ 2 ∂μH) atTop
      (𝓝 (∫ h, cfun P h ^ 2 ∂μH)) := by
    refine tendsto_integral_of_dominated_convergence (fun h => cfun P h ^ 2)
      (fun n => ((measurable_trunc P τ n).pow_const 2).aestronglyMeasurable) hc2
      (fun n => .of_forall fun h => ?_) (.of_forall fun h => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h0 n h) (h1 n h) 2
    · exact tendsto_const_nhds.congr' ((eventually_trunc_eq hτ P h).mono fun n hn => by
        simp only [hn.1])
  unfold dispersion disp
  exact ((t2.sub (t1.pow 2)).add_const _).sub_const _

/-- Tail second moment above the cut. -/
noncomputable def tailSq (μH : Measure ℝ) (P τ : ℝ) (n : ℕ) : ℝ :=
  ∫ h, {h | τ * √n < cfun P h}.indicator (fun h => cfun P h ^ 2) h ∂μH

lemma tendsto_tailSq {P : ℝ} (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (tailSq μH P τ) atTop (𝓝 0) := by
  have hm := measurable_cfun P
  have h := tendsto_integral_of_dominated_convergence (μ := μH)
    (F := fun (n : ℕ) h => {h | τ * √n < cfun P h}.indicator (fun h => cfun P h ^ 2) h)
    (f := fun _ => (0 : ℝ)) (fun h => cfun P h ^ 2)
    (fun n => ((hm.pow_const 2).indicator (measurableSet_lt measurable_const hm)).aestronglyMeasurable)
    hc2 (fun n => .of_forall fun h => by
      by_cases hh : h ∈ {h | τ * √n < cfun P h}
      · rw [indicator_of_mem hh, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hh, norm_zero]; exact sq_nonneg _)
    (.of_forall fun h => tendsto_const_nhds.congr' ((eventually_trunc_eq hτ P h).mono fun n hn =>
      (indicator_of_notMem (show ¬ τ * √n < cfun P h from not_lt.2 hn.2) _).symm))
  simp only [integral_zero] at h
  exact h

lemma trunc_defect {P : ℝ} (hP : 0 < P) (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {τ : ℝ}
    (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    n * μH.real {h | trunc P τ n h ≠ cfun P h} ≤ tailSq μH P τ n / τ ^ 2 ∧
    n * ((∫ h, cfun P h ∂μH) - ∫ h, trunc P τ n h ∂μH) ≤ √n * (tailSq μH P τ n / τ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hm := measurable_cfun P
  set E : Set ℝ := {h | τ * √n < cfun P h} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hm
  have hiE : Integrable (E.indicator fun h => cfun P h ^ 2) μH := hc2.indicator hEm
  have hTpos : 0 < τ * √n := by positivity
  have htail : tailSq μH P τ n = ∫ h, E.indicator (fun h => cfun P h ^ 2) h ∂μH := rfl
  constructor
  · have hsub : {h | trunc P τ n h ≠ cfun P h} ⊆ E := by
      intro h hh
      by_contra hc
      exact hh (min_eq_left (not_lt.1 hc))
    have h1 : (τ * √n) ^ 2 * μH.real E ≤ tailSq μH P τ n := by
      rw [htail, ← integral_indicator_one hEm, ← integral_const_mul]
      refine integral_mono (((integrable_const (1 : ℝ)).indicator hEm).const_mul _) hiE fun h => ?_
      by_cases hh : h ∈ E
      · simp only [indicator_of_mem hh, Pi.one_apply, mul_one]
        exact pow_le_pow_left₀ hTpos.le (le_of_lt hh) 2
      · simp [indicator_of_notMem hh]
    have h2 : μH.real {h | trunc P τ n h ≠ cfun P h} ≤ μH.real E := measureReal_mono hsub
    rw [le_div_iff₀ (by positivity)]
    rw [mul_pow, hr2] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ n * τ ^ 2)
    linarith
  · have hci := integrable_cfun_of_sq hP hc2
    have hti := (trunc_isTrunc hP hc2 hτ n).int1
    rw [← integral_sub hci hti]
    have h1 : ∫ h, (cfun P h - trunc P τ n h) ∂μH ≤ 1 / (τ * √n) * tailSq μH P τ n := by
      rw [htail, ← integral_const_mul]
      refine integral_mono (hci.sub hti) (hiE.const_mul _) fun h => ?_
      by_cases hh : h ∈ E
      · show cfun P h - trunc P τ n h ≤ 1 / (τ * √n) * E.indicator (fun h => cfun P h ^ 2) h
        rw [indicator_of_mem hh]
        have h2 : 0 ≤ trunc P τ n h := le_min (cfun_nonneg hP h) hTpos.le
        have h3 : cfun P h ≤ 1 / (τ * √n) * cfun P h ^ 2 := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hTpos, sq]
          exact mul_le_mul_of_nonneg_left (le_of_lt hh) (cfun_nonneg hP h)
        linarith
      · show cfun P h - trunc P τ n h ≤ 1 / (τ * √n) * E.indicator (fun h => cfun P h ^ 2) h
        rw [indicator_of_notMem hh, mul_zero]
        have : trunc P τ n h = cfun P h := min_eq_left (not_lt.1 hh)
        rw [this, sub_self]
    calc _ ≤ n * (1 / (τ * √n) * tailSq μH P τ n) := by gcongr
      _ = √n ^ 2 * (1 / (τ * √n) * tailSq μH P τ n) := by rw [hr2]
      _ = _ := by field_simp

/-- Capacity is positive. -/
lemma capacity_pos {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1) (hci : Integrable (cfun P) μH) :
    0 < capacity μH P := by
  have h1 := bbar_pos (μH := μH) hP hH
  have h2 : P * bbar μH P ≤ capacity μH P := by
    rw [bbar, ← integral_const_mul]
    refine integral_mono ((integrable_bfun hP).const_mul P) hci fun h => ?_
    have h3 := Real.one_sub_inv_le_log_of_pos (sfun_pos hP h)
    have h4 := P_mul_bfun hP h
    rw [one_div] at h4
    show P * bfun P h ≤ Real.log (sfun P h) / 2
    linarith
  have : 0 < P * bbar μH P := by positivity
  linarith

lemma dispersion_pos {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) : 0 < dispersion μH P := by
  have h1 := bbar_pos (μH := μH) hP hH
  have h2 := P_mul_bbar_le (μH := μH) hP
  have h3 := sq_integral_le (μH := μH) hP (integrable_cfun_of_sq hP hc2) hc2
  have : 0 < P * bbar μH P := by positivity
  unfold dispersion disp
  nlinarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
