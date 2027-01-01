import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianQR
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianMatrix
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory InnerProductSpace Module Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A Hoeffding bound for a sum of independent observations in `[0,1]`.
    Applied to the magnitude indicators, the conditional mean bound may be uniform in the signal. -/
theorem bounded_count_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {X : Fin d → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hunit : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Icc (0 : ℝ) 1)
    {p s : ℝ} (hs : 0 ≤ s) (hp : ∀ j, (∫ x, X j x ∂μ) ≤ p) :
    μ {ω | (p + s) * d ≤ ∑ j, X j ω} ≤ ENNReal.ofReal (Real.exp (-2 * d * s ^ 2)) := by
  let Y (j : Fin d) (x : Ω) := X j x - (∫ u, X j u ∂μ)
  have hY : iIndepFun Y μ := hind.comp (fun j y => y - (∫ u, X j u ∂μ))
    (fun _ => measurable_id.sub_const _)
  let c : ℝ≥0 := 1 / 4
  have hsg (j : Fin d) (_ : j ∈ Finset.univ) : HasSubgaussianMGF (Y j) c μ := by
    have H := hasSubgaussianMGF_of_mem_Icc (hX j).aemeasurable (hunit j)
    norm_num [Y, c] at H ⊢
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY hsg
    (ε := s * d) (by positivity)
  have hset : {ω | (p + s) * d ≤ ∑ j, X j ω} ⊆ {ω | s * d ≤ ∑ j, Y j ω} := by
    intro ω hω
    have hs' : (∑ j : Fin d, ∫ u, X j u ∂μ) ≤ (d : ℝ) * p := by
      calc
        _ ≤ ∑ _j : Fin d, p := Finset.sum_le_sum fun j _ => hp j
        _ = _ := by simp
    change (p + s) * d ≤ ∑ j, X j ω at hω
    change s * d ≤ ∑ j, Y j ω
    simp only [Y, Finset.sum_sub_distrib]
    linarith
  have hrate : -(s * d) ^ 2 / (2 * (∑ _ : Fin d, (c : ℝ))) = -2 * d * s ^ 2 := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
    ring
  refine (measure_mono hset).trans ?_
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [NNReal.coe_sum, hrate] using H


/-- Sum the unit indicators of the coordinates lying in a fixed measurable set. -/
noncomputable def countMembers {Y : Type*} {d : ℕ} (S : Set Y) (a : Fin d → Y) : ℝ :=
  ∑ i, S.indicator (1 : Y → ℝ) (a i)

/-- A measurable condition on a signal and a row gives a measurable count on all rows. -/
theorem measurable_countMembers {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {d : ℕ}
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable (fun p : X × (Fin d → Y) => countMembers (Prod.mk p.1 ⁻¹' S) p.2) := by
  apply Finset.measurable_sum
  intro i _
  let B := (fun p : X × (Fin d → Y) => (p.1, p.2 i)) ⁻¹' S
  have hB : MeasurableSet B := (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hS
  exact measurable_const.indicator hB

/-- If every row has event probability at most `p`, the independent row count
    obeys the uniform Hoeffding upper tail. -/
theorem product_countMembers_upper_tail {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {d : ℕ} (hd : 1 ≤ d)
    {S : Set Y} (hS : MeasurableSet S) {p s : ℝ} (hp : 0 ≤ p)
    (hprob : ν S ≤ ENNReal.ofReal p) (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin d => ν) {a | (p + s) * d ≤ countMembers S a} ≤
      ENNReal.ofReal (Real.exp (-2 * d * s ^ 2)) := by
  let U : Y → ℝ := S.indicator 1
  have hU : Measurable U := measurable_const.indicator hS
  let X (j : Fin d) (a : Fin d → Y) := U (a j)
  have hind : iIndepFun X (Measure.pi fun _ : Fin d => ν) := iIndepFun_pi (fun _ => hU.aemeasurable)
  have hX (j : Fin d) : Measurable (X j) := hU.comp (measurable_pi_apply j)
  have hunit (j : Fin d) : ∀ᵐ a ∂(Measure.pi fun _ : Fin d => ν), X j a ∈ Icc (0 : ℝ) 1 := by
    filter_upwards with a
    by_cases ha : a j ∈ S <;> simp [X, U, Set.indicator, ha]
  have hmean (j : Fin d) : ∫ a, X j a ∂(Measure.pi fun _ : Fin d => ν) ≤ p := by
    have hT : MeasurableSet ((fun a : Fin d → Y => a j) ⁻¹' S) := (measurable_pi_apply j) hS
    change (∫ a, ((fun a : Fin d → Y => a j) ⁻¹' S).indicator (1 : (Fin d → Y) → ℝ) a
      ∂(Measure.pi fun _ : Fin d => ν)) ≤ p
    rw [integral_indicator_one hT, measureReal_def, ← Measure.map_apply (measurable_pi_apply j) hS,
      Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    exact (ENNReal.toReal_mono (by simp) hprob).trans_eq (ENNReal.toReal_ofReal hp)
  exact bounded_count_upper_tail _ hd hX hind hunit hs hmean

/-- Bound a product event by the measure of the bad first-coordinate set and
    a uniform upper bound for the conditional event on its complement. -/
theorem product_event_le_bad_add_conditional {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {B : Set X} (hB : MeasurableSet B)
    {t : ℝ≥0∞} (ht : ∀ x ∉ B, ν (Prod.mk x ⁻¹' S) ≤ t) :
    (μ.prod ν) S ≤ μ B + t := by
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x, B.indicator (1 : X → ℝ≥0∞) x + t ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · simp only [indicator_of_mem hx, Pi.one_apply]
        exact prob_le_one.trans (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ t from bot_le))
      · simpa only [indicator_of_notMem hx, zero_add] using ht x hx
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hB,
        lintegral_const, measure_univ, mul_one]


/-- A standard real Gaussian has interval mass at most the interval radius. -/
theorem gaussianReal_centered_smallBall {a : ℝ} (_ha : 0 ≤ a) :
    gaussianReal 0 1 {z | |z| < a} ≤ ENNReal.ofReal a := by
  have hSet : {z : ℝ | |z| < a} = Ioo (-a) a := by
    ext z
    change |z| < a ↔ -a < z ∧ z < a
    exact abs_lt (a := z) (b := a)
  have hpdf (z : ℝ) : gaussianPDF 0 1 z ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hroot_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hroot_sq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    have hroot : 2 ≤ Real.sqrt (2 * Real.pi) := by
      nlinarith [Real.pi_gt_three]
    have hE : Real.exp (-(z ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by norm_num))
    calc
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by gcongr
      _ ≤ 1 / 2 := by
        simpa only [one_div, mul_one] using (inv_le_inv₀ hroot_pos (by norm_num)).2 hroot
  rw [hSet, gaussianReal_apply 0 one_ne_zero]
  refine (lintegral_mono hpdf).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h : (1 / 2 : ℝ) * (a - -a) = a := by ring
  rw [h]

/-- The conditional Hoeffding estimate holds for each real signal of sufficient norm. -/
theorem real_gaussian_small_magnitude_conditional {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Real.sqrt d / 2 ≤ ‖x‖) :
    (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d))))
      {a | ρ * d / 2 < countMembers {y | |⟪y, x⟫_ℝ| < ρ / 8 * Real.sqrt d} a} ≤
        ENNReal.ofReal (Real.exp (-2 * d * (ρ / 4)^2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := stdGaussian E
  let q := ρ / 8 * Real.sqrt d
  let B := {y : E | |⟪y, x⟫_ℝ| < q}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hNx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNx.le), inv_mul_cancel₀ hNx.ne']
  have hBsub : B ⊆ (fun y : E => ⟪v, y⟫_ℝ) ⁻¹' {z : ℝ | |z| < ρ / 4} := by
    intro y hy
    change |⟪y, x⟫_ℝ| < q at hy
    change |⟪v, y⟫_ℝ| < ρ / 4
    dsimp only [v]
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNx.le), inv_mul_lt_iff₀ hNx]
    rw [real_inner_comm y x]
    refine hy.trans_le ?_
    calc
      q = (Real.sqrt d / 2) * (ρ / 4) := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  have hmeasureB : μ B ≤ ENNReal.ofReal (ρ / 4) := by
    have hscalar := gaussianReal_centered_smallBall (show 0 ≤ ρ / 4 by positivity)
    rw [← stdGaussian_map_real_inner_unit hv, Measure.map_apply (by fun_prop)
      (measurableSet_lt (by fun_prop) measurable_const)] at hscalar
    exact (measure_mono hBsub).trans hscalar
  have H := product_countMembers_upper_tail μ hd hB (by positivity) hmeasureB
    (s := ρ / 4) (by positivity)
  refine (measure_mono ?_).trans H
  intro a ha
  change ρ * d / 2 < countMembers B a at ha
  change (ρ / 4 + ρ / 4) * d ≤ countMembers B a
  linarith

/-- A lower energy tail for a standard Gaussian in any finite-dimensional real space. -/
private theorem stdGaussian_energy_quarter_tail {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 1 ≤ n) (hE : finrank ℝ E = n) :
    stdGaussian E {v | ‖v‖ ^ 2 ≤ (n : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (3 / 4 : ℝ)^2 / 4)) := by
  have H := chiSq_lower_tail_cramer hn (t := 3 / 4) (by norm_num) (by norm_num)
  have H' := H.1.trans (ENNReal.ofReal_le_ofReal H.2)
  have hnorm : (stdGaussian E).map (fun x : E => ‖x‖ ^ 2) = gammaMeasure ((n : ℝ) / 2) (1 / 2) := by
    have H₀ := stdGaussian_map_norm_sq (E := E) (show 1 ≤ finrank ℝ E from hE.symm ▸ hn)
    rw [hE] at H₀
    exact H₀
  have hcut : (1 - 3 / 4 : ℝ) * n = (n : ℝ) / 4 := by ring
  rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Iic, hcut] at H'
  have he : -((n : ℝ) * (3 / 4 : ℝ)^2 / 4) = -(n : ℝ) * (3 / 4 : ℝ)^2 / 4 := by ring
  rw [he] at H'
  exact H'

/-- Lemma 2(c) for the real Gaussian law, with explicit exponents and both sources of failure. -/
theorem real_gaussian_small_magnitude_unconditional {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d)))))
        {xa | ρ * d / 2 < countMembers {y | |⟪y, xa.1⟫_ℝ| < ρ / 8 * Real.sqrt d} xa.2} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
      ENNReal.ofReal (Real.exp (-2 * d * (ρ / 4)^2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := stdGaussian E
  let ν := Measure.pi (fun _ : Fin d => μ)
  let q := ρ / 8 * Real.sqrt d
  let C := {xa : E × E | |⟪xa.2, xa.1⟫_ℝ| < q}
  have hC : MeasurableSet C := measurableSet_lt (by fun_prop) measurable_const
  let S := {xa : E × (Fin d → E) | ρ * d / 2 < countMembers (Prod.mk xa.1 ⁻¹' C) xa.2}
  let B := {x : E | ‖x‖ < Real.sqrt d / 2}
  let t := ENNReal.ofReal (Real.exp (-2 * d * (ρ / 4)^2))
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_countMembers hC)
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hbound (x : E) (hx : x ∉ B) : ν (Prod.mk x ⁻¹' S) ≤ t :=
    real_gaussian_small_magnitude_conditional hd hρ (le_of_not_gt hx)
  change (μ.prod ν) S ≤ _
  refine (product_event_le_bad_add_conditional μ ν hS hB hbound).trans ?_
  apply add_le_add_left
  have H := stdGaussian_energy_quarter_tail (E := E) hd (by simp [E])
  refine (measure_mono (μ := μ) (s := B) (t := {v : E | ‖v‖ ^ 2 ≤ (d : ℝ) / 4}) ?_).trans H
  intro x hx
  have hsq := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  change ‖x‖ < Real.sqrt d / 2 at hx
  change ‖x‖ ^ 2 ≤ (d : ℝ) / 4
  have h := (sq_lt_sq₀ (norm_nonneg x) (by positivity)).mpr hx
  rw [div_pow, hsq] at h
  linarith

/-- The standardized circular Gaussian small-ball bound, applied to an isotropic
    Gaussian with unit variance in each real coordinate before normalization. -/
theorem stdGaussian_complex_smallBall {q : ℝ} (hq : 0 ≤ q) :
    stdGaussian ℂ {z | ‖z‖ / Real.sqrt 2 < q} ≤ ENNReal.ofReal (q ^ 2) := by
  have hs := stdGaussian_map_norm_sq (E := ℂ) (by simp [Complex.finrank_real_complex])
  rw [Complex.finrank_real_complex] at hs
  norm_num at hs
  have he : (stdGaussian ℂ).map (fun z => ‖z‖ ^ 2 / 2) = expMeasure 1 := by
    have hdiv : (fun z : ℂ => ‖z‖ ^ 2 / 2) = ((fun x : ℝ => (1 / 2) * x) ∘ fun z : ℂ => ‖z‖ ^ 2) := by
      funext z
      change ‖z‖ ^ 2 / 2 = (1 / 2) * ‖z‖ ^ 2
      ring
    rw [hdiv, ← Measure.map_map (by fun_prop) (by fun_prop), hs,
      gammaMeasure_map_pos_mul one_pos (by norm_num) (by norm_num)]
    norm_num [expMeasure]
  have H : expMeasure 1 (Iic (q ^ 2)) ≤ ENNReal.ofReal (q ^ 2) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ x in Iic (q ^ 2), exponentialPDF 1 x ≤ _
    rw [lintegral_exponentialPDF_eq_antiDeriv one_pos, ite_eq_left (sq_nonneg q)]
    apply ENNReal.ofReal_le_ofReal
    simpa using (show 1 - Real.exp (-(q ^ 2)) ≤ q ^ 2 by
      linarith [Real.add_one_le_exp (-(q ^ 2))])
  rw [← he, Measure.map_apply (by fun_prop) measurableSet_Iic] at H
  refine (measure_mono ?_).trans H
  intro z hz
  change ‖z‖ / Real.sqrt 2 < q at hz
  change ‖z‖ ^ 2 / 2 ≤ q ^ 2
  have h₀ : 0 < Real.sqrt 2 := by positivity
  have h₁ : ‖z‖ < q * Real.sqrt 2 := (div_lt_iff₀ h₀).mp hz
  have h₂ := (sq_lt_sq₀ (norm_nonneg z) (mul_nonneg hq h₀.le)).mpr h₁
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h₂
  linarith

/-- A fixed complex signal of sufficient magnitude produces a small reading with
    probability at most `1/16`, uniformly in that signal. -/
theorem complex_gaussian_reading_small {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℂ (Fin d)} (hx : Real.sqrt d / 2 ≤ ‖x‖) :
    stdGaussian (EuclideanSpace ℂ (Fin d))
      {a | ‖⟪x, a⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8} ≤ ENNReal.ofReal (1 / 16) := by
  let E := EuclideanSpace ℂ (Fin d)
  have hNx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  let v := ((‖x‖ : ℂ)⁻¹) • x
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hNx.le, inv_mul_cancel₀ hNx.ne']
  have H := stdGaussian_complex_smallBall (q := 1 / 4) (by norm_num)
  norm_num at H
  rw [← stdGaussian_map_complex_inner_unit hv, Measure.map_apply (by fun_prop)
    (measurableSet_lt (by fun_prop) measurable_const)] at H
  refine (measure_mono ?_).trans H
  intro a ha
  change ‖⟪x, a⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8 at ha
  change ‖⟪v, a⟫_ℂ‖ / Real.sqrt 2 < 1 / 4
  dsimp only [v]
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv,
    Complex.norm_of_nonneg hNx.le, mul_div_assoc, inv_mul_lt_iff₀ hNx]
  exact ha.trans_le (by linarith)


/-- The complex sensing-map coordinate has the standard circular magnitude normalization. -/
theorem complex_sensing_coordinate_norm {m d : ℕ}
    (a : Fin m → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℂ (Fin d)) (j : Fin m) :
    ‖complexSensingMap a x j‖ = ‖⟪x, a j⟫_ℂ‖ / Real.sqrt 2 := by
  change ‖(Real.sqrt 2 : ℂ)⁻¹ * ⟪a j, x⟫_ℂ‖ = _
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity),
    ← inner_conj_symm, RCLike.norm_conj, div_eq_mul_inv, mul_comm]

/-- Conditional Hoeffding estimate for the circular Gaussian design. -/
theorem complex_gaussian_small_magnitude_conditional {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℂ (Fin d)} (hx : Real.sqrt d / 2 ≤ ‖x‖) :
    (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin d))))
      {a | (d : ℝ) / 4 < countMembers {y | ‖⟪x, y⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8} a} ≤
        ENNReal.ofReal (Real.exp (-2 * d * (3 / 16 : ℝ)^2)) := by
  let E := EuclideanSpace ℂ (Fin d)
  let μ := stdGaussian E
  let B := {y : E | ‖⟪x, y⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have H := product_countMembers_upper_tail μ hd hB (by norm_num)
    (complex_gaussian_reading_small hd hx) (s := 3 / 16) (by norm_num)
  refine (measure_mono ?_).trans H
  intro a ha
  change (d : ℝ) / 4 < countMembers B a at ha
  change (1 / 16 + 3 / 16 : ℝ) * d ≤ countMembers B a
  linarith

set_option maxHeartbeats 1100000 in
/-- Lemma 2(c) for the circular Gaussian law. The raw signal and rows have unit
    real coordinate variance, hence both are normalized by `√2`. -/
theorem complex_gaussian_small_magnitude_unconditional {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℂ (Fin d)
    let x (v : E) := (Real.sqrt 2 : ℂ)⁻¹ • v
    ((stdGaussian E).prod (Measure.pi (fun _ : Fin d => stdGaussian E)))
      {xa | (d : ℝ) / 4 < countMembers {y | ‖⟪x xa.1, y⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8} xa.2} ≤
    ENNReal.ofReal (Real.exp (-((2 * d : ℕ) : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
      ENNReal.ofReal (Real.exp (-2 * d * (3 / 16 : ℝ)^2)) := by
  intro E x
  let μ := stdGaussian E
  let ν := Measure.pi (fun _ : Fin d => μ)
  let B := {v : E | ‖x v‖ < Real.sqrt d / 2}
  let C := {p : E × E | ‖⟪x p.1, p.2⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8}
  have hx : Continuous x := by dsimp [x]; fun_prop
  have hinner : Measurable (fun p : E × E => ⟪x p.1, p.2⟫_ℂ) :=
    continuous_inner.measurable2 (hx.measurable.comp measurable_fst) measurable_snd
  have hC : MeasurableSet C := measurableSet_lt (hinner.norm.div_const _) measurable_const
  let S := {q : E × (Fin d → E) | (d : ℝ) / 4 < countMembers (Prod.mk q.1 ⁻¹' C) q.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_countMembers hC)
  have hB : MeasurableSet B := measurableSet_lt hx.measurable.norm measurable_const
  let t := ENNReal.ofReal (Real.exp (-2 * d * (3 / 16 : ℝ)^2))
  have hbound (v : E) (hv : v ∉ B) : ν (Prod.mk v ⁻¹' S) ≤ t :=
    complex_gaussian_small_magnitude_conditional hd (x := x v) (le_of_not_gt hv)
  change (μ.prod ν) S ≤ _
  refine (product_event_le_bad_add_conditional μ ν hS hB hbound).trans ?_
  apply add_le_add_left
  have hdim : finrank ℝ E = 2 * d := by rw [finrank_real_of_complex]; simp [E]
  have H := stdGaussian_energy_quarter_tail (E := E) (n := 2 * d) (by omega) hdim
  refine (measure_mono (μ := μ) (s := B) (t := {v : E | ‖v‖ ^ 2 ≤ ((2 * d : ℕ) : ℝ) / 4}) ?_).trans H
  intro v hv
  change ‖(Real.sqrt 2 : ℂ)⁻¹ • v‖ < Real.sqrt d / 2 at hv
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)] at hv
  have hs : (Real.sqrt 2 * (Real.sqrt d / 2)) ^ 2 = (d : ℝ) / 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  have hsq := (sq_lt_sq₀ (norm_nonneg v) (by positivity)).mpr hv
  rw [hs] at hsq
  change ‖v‖ ^ 2 ≤ ((2 * d : ℕ) : ℝ) / 4
  push_cast
  linarith

private theorem two_exp_decay_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ENNReal.ofReal (Real.exp (-a * d)) + ENNReal.ofReal (Real.exp (-b * d)) ≤
        ENNReal.ofReal (Real.exp (-c * d)) := by
  let h := min a b
  have hh : 0 < h := lt_min ha hb
  have hc : 0 < h / 2 := by positivity
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge (Real.log 2 / (h / 2))
  refine ⟨h / 2, hc, d₀, fun d hd => ?_⟩
  have hdR : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : Real.log 2 ≤ (h / 2) * d := by
    have H := (div_le_iff₀ hc).mp (hd₀.trans hdR)
    simpa only [mul_comm] using H
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-h * d) + Real.exp (-h * d) := by
      apply add_le_add <;> apply Real.exp_le_exp.mpr
      · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)
    _ = Real.exp (Real.log 2 - h * d) := by
      simp_rw [neg_mul]
      rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg, div_eq_mul_inv, two_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlog])

/-- The real small-magnitude count has an exponential upper tail in the dimension. -/
theorem real_gaussian_small_magnitude_exponential {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (d : ℕ), 1 ≤ d → d₀ ≤ d →
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin d)))))
          {xa | ρ * d / 2 < countMembers {y | |⟪y, xa.1⟫_ℝ| < ρ / 8 * Real.sqrt d} xa.2} ≤
        ENNReal.ofReal (Real.exp (-c * d)) := by
  obtain ⟨c, hc, d₀, H⟩ := two_exp_decay_bound (a := (3 / 4 : ℝ)^2 / 4)
    (b := 2 * (ρ / 4)^2) (by norm_num) (by positivity)
  refine ⟨c, hc, d₀, fun d hd hd₀ => ?_⟩
  have H₀ := H d hd₀
  have h₁ : -((3 / 4 : ℝ)^2 / 4) * d = -(d : ℝ) * (3 / 4 : ℝ)^2 / 4 := by ring
  have h₂ : -(2 * (ρ / 4)^2) * d = -2 * d * (ρ / 4)^2 := by ring
  rw [h₁, h₂] at H₀
  exact (real_gaussian_small_magnitude_unconditional hd hρ).trans H₀

/-- The circular Gaussian small-magnitude count has an exponential upper tail in the dimension. -/
theorem complex_gaussian_small_magnitude_exponential :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (d : ℕ), 1 ≤ d → d₀ ≤ d →
      let E := EuclideanSpace ℂ (Fin d)
      let x (v : E) := (Real.sqrt 2 : ℂ)⁻¹ • v
      ((stdGaussian E).prod (Measure.pi (fun _ : Fin d => stdGaussian E)))
        {xa | (d : ℝ) / 4 < countMembers {y | ‖⟪x xa.1, y⟫_ℂ‖ / Real.sqrt 2 < Real.sqrt d / 8} xa.2} ≤
      ENNReal.ofReal (Real.exp (-c * d)) := by
  obtain ⟨c, hc, d₀, H⟩ := two_exp_decay_bound (a := 2 * (3 / 4 : ℝ)^2 / 4)
    (b := 2 * (3 / 16 : ℝ)^2) (by norm_num) (by norm_num)
  refine ⟨c, hc, d₀, fun d hd hd₀ => ?_⟩
  intro E x
  have H₀ := H d hd₀
  have h₁ : -(2 * (3 / 4 : ℝ)^2 / 4) * d = -((2 * d : ℕ) : ℝ) * (3 / 4 : ℝ)^2 / 4 := by
    push_cast
    ring
  have h₂ : -(2 * (3 / 16 : ℝ)^2) * d = -2 * d * (3 / 16 : ℝ)^2 := by ring
  rw [h₁, h₂] at H₀
  exact (complex_gaussian_small_magnitude_unconditional hd).trans H₀

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
