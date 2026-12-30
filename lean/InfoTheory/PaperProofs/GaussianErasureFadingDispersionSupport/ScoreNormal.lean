import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.OneUseTilt
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.SumApprox
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.BoxBound

/-! # Normal approximation of the transmitted score, and frequency of good observations -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma idens_third {P : ℝ} (hP : 0 < P) : ∃ K > 0, ∀ c' κ, IsTrunc μH P c' κ → ∀ x : ℝ,
    Integrable (fun o => |idens P c' x (receive x o)| ^ 3) (useLaw μH) ∧
    ∫ o, |idens P c' x (receive x o) - ∫ o, idens P c' x (receive x o) ∂useLaw μH| ^ 3
      ∂useLaw μH ≤ K * (κ + (1 + x ^ 2) ^ 3) := by
  set g := gm 3
  have hg : 1 ≤ g := one_le_gm 3
  set b := 1 / P + 1 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨32 + 32 * b ^ 3 * g, by positivity, fun c' κ hc x => ?_⟩
  set X := 1 + x ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hpt : ∀ o, |idens P c' x (receive x o)| ^ 3 ≤ 4 * (c' o.1 ^ 3 * (1 + o.2 ^ 2) ^ 0) +
      4 * (b * X) ^ 3 * (1 + o.2 ^ 2) ^ 3 := fun o => by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_idens_le hP hc x o) 3).trans ?_
    have := add_cube_le (hc.nonneg o.1) (b := b * X * (1 + o.2 ^ 2)) (by positivity)
    rw [pow_zero, mul_one]
    linarith [show (b * X * (1 + o.2 ^ 2)) ^ 3 = (b * X) ^ 3 * (1 + o.2 ^ 2) ^ 3 by ring]
  have j1 := (integrable_mul_gm hc.int3 0).const_mul 4
  have j2 := integrable_mul_gm (μH := μH) (integrable_const (4 * (b * X) ^ 3)) 3
  have hm := measurable_idens_receive hP hc x
  have i3 : Integrable (fun o => |idens P c' x (receive x o)| ^ 3) (useLaw μH) := by
    refine (j1.add j2).mono' (hm.norm.pow_const 3).aestronglyMeasurable (.of_forall fun o => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact hpt o
  refine ⟨i3, (third_central_le (integrable_idens hP hc x) i3).trans ?_⟩
  have h4 : ∫ o : ℝ × ℝ, (4 * (c' o.1 ^ 3 * (1 + o.2 ^ 2) ^ 0) +
      4 * (b * X) ^ 3 * (1 + o.2 ^ 2) ^ 3) ∂useLaw μH =
      4 * (∫ h, c' h ^ 3 ∂μH) + 4 * (b * X) ^ 3 * g := by
    rw [integral_add j1 j2, integral_const_mul,
      integral_mul_gm (fun h => c' h ^ 3) 0, integral_mul_gm (fun _ => _) 3]
    simp [gm, g]
  have h5 := (integral_mono i3 (j1.add j2) hpt).trans_eq h4
  have h6 := hc.bound
  have hκ : 0 ≤ κ := (integral_nonneg fun h => pow_nonneg (hc.nonneg h) 3).trans h6
  have h7 : 0 ≤ b ^ 3 * g * κ := by positivity
  have h8 : 0 ≤ X ^ 3 := by positivity
  have h9 : (b * X) ^ 3 * g = b ^ 3 * g * X ^ 3 := by ring
  nlinarith

/-- Berry--Esseen for the score of the transmitted word. -/
theorem score_normal {P : ℝ} (hP : 0 < P) : ∃ K > 0, ∀ c' κ, IsTrunc μH P c' κ →
    ∀ (n : ℕ) (x : Fin n → ℝ) (σ : ℝ), 0 < σ →
      σ ^ 2 = n * disp μH P c' + atwo μH P c' * (energy x - n * P) +
        afour μH P * (∑ i, x i ^ 4 - 3 * n * P ^ 2) →
      ∀ a, |(blockLaw μH n).real {ω | ∑ i, idens P c' (x i) (received x ω i) ≤ a} -
        Phi ((a - (n * (∫ h, c' h ∂μH) + bbar μH P * (energy x - n * P))) / σ)| ≤
          K * (n * κ + ∑ i, (1 + x i ^ 2) ^ 3) / σ ^ 3 := by
  obtain ⟨K, hK, h3⟩ := idens_third (μH := μH) hP
  refine ⟨30 * K, by positivity, fun c' κ hc n x σ hσ hσ2 a => ?_⟩
  have h := sum_berryEsseen (μH := μH) (X := fun i o => idens P c' (x i) (receive (x i) o))
    (fun i => measurable_idens_receive hP hc (x i)) (fun i => (h3 c' κ hc (x i)).1)
    (m := fun i => (∫ h, c' h ∂μH) + bbar μH P * (x i ^ 2 - P))
    (v := fun i => disp μH P c' + atwo μH P c' * (x i ^ 2 - P) + afour μH P * (x i ^ 4 - 3 * P ^ 2))
    (t := fun i => K * (κ + (1 + x i ^ 2) ^ 3))
    (fun i => (mean_idens hP hc (x i)).symm) (fun i => (variance_idens hP hc (x i)).symm)
    (fun i => by rw [← mean_idens hP hc (x i)]; exact (h3 c' κ hc (x i)).2) hσ (by
      rw [hσ2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, energy]
      ring) a
  have e1 : ∑ i : Fin n, ((∫ h, c' h ∂μH) + bbar μH P * (x i ^ 2 - P)) =
      n * (∫ h, c' h ∂μH) + bbar μH P * (energy x - n * P) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, energy]
  have e2 : ∑ i : Fin n, K * (κ + (1 + x i ^ 2) ^ 3) = K * (n * κ + ∑ i, (1 + x i ^ 2) ^ 3) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  rw [e1, e2] at h
  refine h.trans_eq ?_
  ring

/-- With exponentially high probability a positive fraction of the observations is good. -/
theorem good_frequency (hH : μH {0} < 1) : ∃ h1 h2 q : ℝ, 0 < h1 ∧ 0 < q ∧ ∀ (n : ℕ)
    (x : Fin n → ℝ), (blockLaw μH n).real {ω | ((goodSet h1 h2 (received x ω)).card : ℝ) <
      q * n} ≤ Real.exp (-(q * n)) := by
  classical
  -- a band of gains with positive probability
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < μH {h : ℝ | 1 / ((k : ℝ) + 1) ≤ |h| ∧ |h| ≤ k + 1} := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    intro h0
    have hsub : ({0}ᶜ : Set ℝ) ⊆ ⋃ k : ℕ, {h : ℝ | 1 / ((k : ℝ) + 1) ≤ |h| ∧ |h| ≤ k + 1} := by
      intro h hh
      have hpos : 0 < |h| := abs_pos.2 hh
      obtain ⟨k, hk⟩ := exists_nat_ge (max |h| (1 / |h|))
      refine mem_iUnion.2 ⟨k, ?_, ?_⟩
      · rw [div_le_comm₀ (by positivity) hpos]
        linarith [(le_max_right _ _).trans hk]
      · linarith [(le_max_left _ _).trans hk]
    have h1 := measure_mono_null hsub h0
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), tsub_eq_zero_iff_le] at h1
    exact absurd hH (not_lt.2 h1)
  set h1 := 1 / ((k : ℝ) + 1) with hh1
  set h2 := (k : ℝ) + 1 with hh2
  set Bd : Set ℝ := {h : ℝ | h1 ≤ |h| ∧ |h| ≤ h2} with hBd
  have hBdm : MeasurableSet Bd :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hγ {s : Set ℝ} (hs : MeasurableSet s) (hne : (volume : Measure ℝ) s ≠ 0) :
      0 < gaussianReal 0 1 s := by
    rw [pos_iff_ne_zero]
    intro h
    exact hne ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h)
  set z := min (gaussianReal 0 1 (Ici (1 : ℝ))) (gaussianReal 0 1 (Iic (-1 : ℝ))) with hz
  have hz0 : 0 < z := lt_min (hγ measurableSet_Ici (by simp)) (hγ measurableSet_Iic (by simp))
  set p := (μH Bd * z).toReal with hp
  have hpt : μH Bd * z ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _)
    (ne_top_of_le_ne_top (measure_ne_top _ _) (min_le_left _ _))
  have hp0 : 0 < p := ENNReal.toReal_pos (ENNReal.mul_pos hk.ne' hz0.ne').ne' hpt
  refine ⟨h1, h2, p / 4, by positivity, by positivity, fun n x => ?_⟩
  -- probability of a good use
  let A (x : ℝ) : Set (ℝ × ℝ) := {o | h1 ≤ |(receive x o).1| ∧ |(receive x o).1| ≤ h2 ∧
    1 ≤ |(receive x o).2|}
  have hAm (x : ℝ) : MeasurableSet (A x) := by
    have m1 : Measurable fun o => |(receive x o).1| :=
      continuous_abs.measurable.comp (measurable_fst.comp (measurable_receive x))
    have m2 : Measurable fun o => |(receive x o).2| :=
      continuous_abs.measurable.comp (measurable_snd.comp (measurable_receive x))
    exact (measurableSet_le measurable_const m1).inter
      ((measurableSet_le m1 measurable_const).inter (measurableSet_le measurable_const m2))
  have hA (x : ℝ) : p ≤ (useLaw μH).real (A x) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [useLaw, Measure.prod_apply (hAm x)]
    have hcomm : ∫⁻ a, Bd.indicator (fun _ => z) a ∂μH = z * μH Bd :=
      lintegral_indicator_const hBdm z
    calc μH Bd * z = ∫⁻ a, Bd.indicator (fun _ => z) a ∂μH := by rw [hcomm, mul_comm]
      _ ≤ _ := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ Bd
        · rw [indicator_of_mem hh]
          rcases le_total 0 (h * x) with hs | hs
          · refine (min_le_left _ _).trans (measure_mono fun w hw => ⟨hh.1, hh.2, ?_⟩)
            have hw1 : (1 : ℝ) ≤ w := hw
            show 1 ≤ |h * x + w|
            exact (by linarith : 1 ≤ h * x + w).trans (le_abs_self _)
          · refine (min_le_right _ _).trans (measure_mono fun w hw => ⟨hh.1, hh.2, ?_⟩)
            have hw1 : w ≤ (-1 : ℝ) := hw
            show 1 ≤ |h * x + w|
            exact (by linarith : 1 ≤ -(h * x + w)).trans (neg_le_abs _)
        · rw [indicator_of_notMem hh]; exact zero_le
  -- exponential moment of the count
  let f (x : ℝ) : ℝ × ℝ → ℝ := fun o => 1 - (A x).indicator (fun _ => (1 / 2 : ℝ)) o
  have hf (x : ℝ) : ∫ o, f x o ∂useLaw μH ≤ Real.exp (-(p / 2)) := by
    have h3 : ∫ o, f x o ∂useLaw μH = 1 - (useLaw μH).real (A x) * (1 / 2) := by
      simp only [f]
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hAm x)),
        integral_indicator_const _ (hAm x)]
      simp
    rw [h3]
    have := Real.add_one_le_exp (-(p / 2))
    linarith [hA x]
  have hf0 (x : ℝ) (o) : 0 ≤ f x o := by
    simp only [f]; by_cases h : o ∈ A x
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hf1 (x : ℝ) (o) : f x o ≤ 1 := by
    simp only [f]; by_cases h : o ∈ A x
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  have hfm (x : ℝ) : Measurable (f x) :=
    measurable_const.sub (measurable_const.indicator (hAm x))
  have hprod : ∫ ω, ∏ i, f (x i) (ω i) ∂blockLaw μH n ≤ Real.exp (-(p / 2 * n)) := by
    have h3 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin n => useLaw μH)
      (fun i => f (x i))
    rw [blockLaw, h3]
    calc _ ≤ ∏ _i : Fin n, Real.exp (-(p / 2)) :=
          Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hf0 _)) fun i _ => hf _
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have hval (ω : Fin n → ℝ × ℝ) : ∏ i, f (x i) (ω i) =
      (1 / 2 : ℝ) ^ (goodSet h1 h2 (received x ω)).card := by
    have : ∀ i, f (x i) (ω i) = if i ∈ goodSet h1 h2 (received x ω) then (1 / 2 : ℝ) else 1 :=
      fun i => by
        simp only [f, goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : ω i ∈ A (x i)
        · have h' : h1 ≤ |(received x ω i).1| ∧ |(received x ω i).1| ≤ h2 ∧
              1 ≤ |(received x ω i).2| := h
          rw [indicator_of_mem h, if_pos h']; norm_num
        · have h' : ¬ (h1 ≤ |(received x ω i).1| ∧ |(received x ω i).1| ≤ h2 ∧
              1 ≤ |(received x ω i).2|) := h
          rw [indicator_of_notMem h, if_neg h']; norm_num
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hGm : Measurable fun ω : Fin n → ℝ × ℝ => ∏ i, f (x i) (ω i) :=
    Finset.measurable_fun_prod _ fun i _ => (hfm (x i)).comp (measurable_pi_apply i)
  have hGi : Integrable (fun ω : Fin n → ℝ × ℝ => ∏ i, f (x i) (ω i)) (blockLaw μH n) :=
    .of_bound hGm.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hf0 _ _)]
      exact Finset.prod_le_one₀ (fun i _ => hf0 _ _) fun i _ => hf1 _ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => Finset.prod_nonneg fun i _ => hf0 (x i) (ω i)) hGi (Real.exp (-(p / 4 * n)))
  have hsub : {ω | ((goodSet h1 h2 (received x ω)).card : ℝ) < p / 4 * n} ⊆
      {ω | Real.exp (-(p / 4 * n)) ≤ ∏ i, f (x i) (ω i)} := by
    intro ω hω
    show _ ≤ ∏ i, f (x i) (ω i)
    rw [hval]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le two_pos
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc _ ≤ Real.exp (-((goodSet h1 h2 (received x ω)).card : ℝ)) :=
          Real.exp_le_exp.2 (neg_le_neg (le_of_lt hω))
      _ = Real.exp (-1) ^ (goodSet h1 h2 (received x ω)).card := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h3 _
  refine (measureReal_mono hsub).trans ?_
  have h4 := hmarkov.trans hprod
  have h5 : Real.exp (-(p / 2 * n)) = Real.exp (-(p / 4 * n)) * Real.exp (-(p / 4 * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5] at h4
  exact le_of_mul_le_mul_left h4 (Real.exp_pos _)

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
