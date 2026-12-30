import Mathlib

/-!
# Additive Gaussian noise channels: relative entropies and mutual information

`Noise E` packages a standard Gaussian noise law on a finite-dimensional space `E` together with its
inner product.  The channel is `Y = S + Z`.  Mutual information is the relative entropy between the
joint law and the product of the marginals.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Relative entropy of a law given by a positive density with respect to a probability measure. -/
lemma kl_dens {α : Type*} [MeasurableSpace α] {Q P : Measure α} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {ρ : α → ℝ} (hm : Measurable ρ) (hp : ∀ a, 0 < ρ a)
    (hP : P = Q.withDensity fun a => ENNReal.ofReal (ρ a))
    (hi : Integrable (fun a => Real.log (ρ a)) P) :
    klDiv P Q = ENNReal.ofReal (∫ a, Real.log (ρ a) ∂P) ∧ 0 ≤ ∫ a, Real.log (ρ a) ∂P := by
  have hac : P ≪ Q := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hl : llr P Q =ᵐ[P] fun a => Real.log (ρ a) := by
    have h1 : P.rnDeriv Q =ᵐ[Q] fun a => ENNReal.ofReal (ρ a) := by
      rw [hP]; exact Measure.rnDeriv_withDensity Q hm.ennreal_ofReal
    filter_upwards [hac.ae_le h1] with a ha
    rw [llr, ha, ENNReal.toReal_ofReal (hp a).le]
  have hi' : Integrable (llr P Q) P := hi.congr hl.symm
  have h2 := toReal_klDiv_of_measure_eq hac (by simp : P univ = Q univ)
  rw [integral_congr_ae hl] at h2
  refine ⟨?_, h2 ▸ ENNReal.toReal_nonneg⟩
  rw [← h2, ENNReal.ofReal_toReal (klDiv_ne_top hac hi')]

/-- Standard Gaussian noise on a finite-dimensional space. -/
structure Noise (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] where
  /-- the noise law -/
  γ : Measure E
  /-- the inner product -/
  ip : E →L[ℝ] E →L[ℝ] ℝ
  prob : IsProbabilityMeasure γ
  symm : ∀ x y, ip x y = ip y x
  pos : ∀ x, x ≠ 0 → 0 < ip x x
  shift : ∀ s, γ.map (s + ·) = γ.withDensity fun y => ENNReal.ofReal (Real.exp (ip s y - ip s s / 2))
  mean : ∀ s, ∫ y, ip s y ∂γ = 0
  moment : ∀ R : ℝ, Integrable (fun y => Real.exp (R * ‖y‖)) γ
  char : ∀ L : StrongDual ℝ E, charFunDual γ L ≠ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Noise

variable (N : Noise E)

instance : IsProbabilityMeasure N.γ := N.prob

/-- Law of the output when the noiseless signal is `s`. -/
noncomputable def awgn (s : E) : Measure E := N.γ.map (s + ·)

/-- Output law of the input `μ`. -/
noncomputable def out (μ : Measure E) : Measure E := (μ.prod N.γ).map fun p => p.1 + p.2

/-- Joint law of signal and output. -/
noncomputable def joint (μ : Measure E) : Measure (E × E) :=
  (μ.prod N.γ).map fun p => (p.1, p.1 + p.2)

/-- Mutual information `I(S;S+Z)`. -/
noncomputable def mi (μ : Measure E) : ℝ≥0∞ := klDiv (N.joint μ) (μ.prod (N.out μ))

/-- The gap `F_μ(s) = D(φ(·-s) ‖ q_μ) - I_μ`. -/
noncomputable def gap (μ : Measure E) (s : E) : ℝ :=
  (klDiv (N.awgn s) (N.out μ)).toReal - (N.mi μ).toReal

/-- `μ` is a capacity-achieving law for signals in `K`. -/
structure IsOpt (K : Set E) (μ : Measure E) : Prop where
  prob : IsProbabilityMeasure μ
  supp : μ Kᶜ = 0
  max : ∀ ν : Measure E, IsProbabilityMeasure ν → ν Kᶜ = 0 → N.mi ν ≤ N.mi μ

/-- The contact set `𝓔_K` of a law `μ`. -/
def contacts (K : Set E) (μ : Measure E) : Set E := {s ∈ K | N.gap μ s = 0}

/-! ### Densities -/

/-- log likelihood -/
noncomputable def den (x y : E) : ℝ := N.ip x y - N.ip x x / 2

/-- Moment transform, the density of the output with respect to the noise. -/
noncomputable def Mn (μ : Measure E) (y : E) : ℝ := ∫ x, Real.exp (N.den x y) ∂μ

noncomputable def lg (μ : Measure E) (y : E) : ℝ := Real.log (N.Mn μ y)

/-- `D(φ(·-s) ‖ q_μ)` as a real integral. -/
noncomputable def Dv (μ : Measure E) (s : E) : ℝ := N.ip s s / 2 - ∫ z, N.lg μ (s + z) ∂N.γ

lemma continuous_den : Continuous fun p : E × E => N.den p.1 p.2 := by
  unfold den
  have h : Continuous fun p : E × E => N.ip p.1 p.2 :=
    (N.ip.continuous.comp continuous_fst).clm_apply continuous_snd
  have h2 : Continuous fun p : E × E => N.ip p.1 p.1 :=
    (N.ip.continuous.comp continuous_fst).clm_apply continuous_fst
  fun_prop

lemma ip_le (x y : E) : |N.ip x y| ≤ ‖N.ip‖ * ‖x‖ * ‖y‖ := by
  rw [← Real.norm_eq_abs]; exact N.ip.le_opNorm₂ x y

lemma ip_nonneg (x : E) : 0 ≤ N.ip x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (N.pos x h).le

lemma den_le_quad (x y : E) : N.den x y ≤ N.ip y y / 2 := by
  have h := N.ip_nonneg (x - y)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at h
  unfold den
  rw [N.symm y x] at h
  linarith

/-- growth constant -/
noncomputable def gr (R : ℝ) (y : E) : ℝ := ‖N.ip‖ * R * ‖y‖ + ‖N.ip‖ * R ^ 2 / 2

lemma abs_den_le {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) (y : E) : |N.den x y| ≤ N.gr R y := by
  have h1 := N.ip_le x y
  have h2 := N.ip_le x x
  have h0 := norm_nonneg N.ip
  have hR := (norm_nonneg x).trans hx
  have h3 : ‖N.ip‖ * ‖x‖ * ‖y‖ ≤ ‖N.ip‖ * R * ‖y‖ := by gcongr
  have h4 : ‖N.ip‖ * ‖x‖ * ‖x‖ ≤ ‖N.ip‖ * R * R := by gcongr
  unfold den gr
  calc _ ≤ |N.ip x y| + |N.ip x x / 2| := abs_sub _ _
    _ ≤ _ := by rw [abs_div, abs_two]; nlinarith

/-- The law is supported in the ball of radius `R`. -/
def Bal (μ : Measure E) (R : ℝ) : Prop := ∀ᵐ x ∂μ, ‖x‖ ≤ R

variable {N} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ}

lemma cont_exp (y : E) : Continuous fun x => Real.exp (N.den x y) :=
  Real.continuous_exp.comp (N.continuous_den.comp (by fun_prop : Continuous fun x : E => (x, y)))

lemma cont_exp' (x : E) : Continuous fun y => Real.exp (N.den x y) :=
  Real.continuous_exp.comp (N.continuous_den.comp (by fun_prop : Continuous fun y : E => (x, y)))

lemma mn_int (hμ : Bal μ R) (y : E) : Integrable (fun x => Real.exp (N.den x y)) μ := by
  refine (integrable_const (Real.exp (N.gr R y))).mono' (cont_exp y).aestronglyMeasurable ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (N.abs_den_le hx y))

lemma mn_bounds (hμ : Bal μ R) (y : E) :
    Real.exp (-N.gr R y) ≤ N.Mn μ y ∧ N.Mn μ y ≤ Real.exp (N.gr R y) := by
  constructor
  · have h : ∫ _x : E, Real.exp (-N.gr R y) ∂μ ≤ N.Mn μ y := by
      refine integral_mono_ae (integrable_const _) (mn_int hμ y) ?_
      filter_upwards [hμ] with x hx
      exact Real.exp_le_exp.mpr (neg_le_of_abs_le (N.abs_den_le hx y))
    simpa using h
  · have h : N.Mn μ y ≤ ∫ _x : E, Real.exp (N.gr R y) ∂μ := by
      refine integral_mono_ae (mn_int hμ y) (integrable_const _) ?_
      filter_upwards [hμ] with x hx
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (N.abs_den_le hx y))
    simpa using h

lemma mn_pos (hμ : Bal μ R) (y : E) : 0 < N.Mn μ y := (Real.exp_pos _).trans_le (mn_bounds hμ y).1

lemma abs_lg_le (hμ : Bal μ R) (y : E) : |N.lg μ y| ≤ N.gr R y := by
  obtain ⟨h1, h2⟩ := mn_bounds (N := N) hμ y
  have hp := mn_pos (N := N) hμ y
  rw [abs_le]
  constructor
  · rw [lg, Real.le_log_iff_exp_le hp]; exact h1
  · rw [lg, Real.log_le_iff_le_exp hp]; exact h2

lemma mn_cont (hμ : Bal μ R) : Continuous (N.Mn μ) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  refine continuousAt_of_dominated (bound := fun _ => Real.exp (N.gr R 0 + ‖N.ip‖ * R * (‖y₀‖ + 1)))
    (Eventually.of_forall fun y => (cont_exp y).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [ball_mem_nhds y₀ one_pos] with y hy
    filter_upwards [hμ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr (((le_abs_self _).trans (N.abs_den_le hx y)).trans ?_)
    have h1 : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y y₀
      rw [mem_ball_iff_norm] at hy; linarith
    have hR := (norm_nonneg x).trans hx
    have h2 : ‖N.ip‖ * R * ‖y‖ ≤ ‖N.ip‖ * R * (‖y₀‖ + 1) := by gcongr
    unfold gr; simp only [norm_zero, mul_zero]; linarith
  · exact Eventually.of_forall fun x => (Real.continuous_exp.comp (N.continuous_den.comp
      (by fun_prop : Continuous fun y : E => (x, y)))).continuousAt

lemma lg_cont (hμ : Bal μ R) : Continuous (N.lg μ) :=
  (mn_cont hμ).log fun y => (mn_pos hμ y).ne'

lemma bal_nonneg (hμ : Bal μ R) : 0 ≤ R := by
  obtain ⟨x, hx⟩ := hμ.exists
  exact (norm_nonneg x).trans hx

lemma gr_le_exp (hR : 0 ≤ R) (y : E) :
    N.gr R y ≤ Real.exp (‖N.ip‖ * R ^ 2 / 2) * Real.exp (‖N.ip‖ * R * ‖y‖) := by
  rw [← Real.exp_add]
  unfold gr
  linarith [Real.add_one_le_exp (‖N.ip‖ * R ^ 2 / 2 + ‖N.ip‖ * R * ‖y‖)]

/-- Exponential growth is integrable against translated noise. -/
lemma int_shift {f : E → ℝ} (hf : Continuous f) {A a : ℝ} (h : ∀ y, |f y| ≤ A * Real.exp (a * ‖y‖))
    (ha : 0 ≤ a) (hA : 0 ≤ A) (s : E) : Integrable (fun z => f (s + z)) N.γ := by
  refine ((N.moment a).const_mul (A * Real.exp (a * ‖s‖))).mono'
    (hf.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add, ← mul_add]
  exact (h _).trans (by gcongr; exact norm_add_le s z)

lemma lg_growth (hμ : Bal μ R) (y : E) :
    |N.lg μ y| ≤ Real.exp (‖N.ip‖ * R ^ 2 / 2) * Real.exp (‖N.ip‖ * R * ‖y‖) :=
  (abs_lg_le hμ y).trans (gr_le_exp (bal_nonneg hμ) y)

lemma lg_shift_int (hμ : Bal μ R) (s : E) : Integrable (fun z => N.lg μ (s + z)) N.γ :=
  int_shift (lg_cont hμ) (lg_growth hμ)
    (mul_nonneg (norm_nonneg N.ip) (bal_nonneg hμ)) (Real.exp_nonneg _) s

lemma ip_int (s : E) : Integrable (fun z => N.ip s z) N.γ := by
  have h := int_shift (N := N) (f := fun z => N.ip s z) (N.ip s).continuous (A := ‖N.ip s‖) (a := 1)
    (fun y => by
      rw [← Real.norm_eq_abs]
      refine ((N.ip s).le_opNorm y).trans ?_
      gcongr
      linarith [Real.add_one_le_exp (1 * ‖y‖)]) zero_le_one (norm_nonneg _) 0
  simpa using h

/-! ### Laws as densities -/

lemma meas_den : Measurable fun p : E × E => Real.exp (N.den p.1 p.2) :=
  (Real.continuous_exp.comp N.continuous_den).measurable

lemma joint_eq : N.joint μ =
    (μ.prod N.γ).withDensity fun p => ENNReal.ofReal (Real.exp (N.den p.1 p.2)) := by
  ext A hA
  have hm : Measurable fun p : E × E => (p.1, p.1 + p.2) := by fun_prop
  rw [joint, Measure.map_apply hm hA, withDensity_apply _ hA, Measure.prod_apply (hm hA),
    ← lintegral_indicator hA, lintegral_prod _
      ((meas_den.ennreal_ofReal.indicator hA).aemeasurable)]
  refine lintegral_congr fun x => ?_
  have hA' : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
  have h1 : Prod.mk x ⁻¹' ((fun p : E × E => (p.1, p.1 + p.2)) ⁻¹' A) =
      (x + ·) ⁻¹' (Prod.mk x ⁻¹' A) := rfl
  rw [h1, ← Measure.map_apply (by fun_prop) hA', N.shift x, withDensity_apply _ hA',
    ← lintegral_indicator hA']
  rfl

lemma out_eq (hμ : Bal μ R) : N.out μ = N.γ.withDensity fun y => ENNReal.ofReal (N.Mn μ y) := by
  have h0 : N.out μ = (N.joint μ).map Prod.snd := by
    rw [out, joint, Measure.map_map measurable_snd (by fun_prop)]; rfl
  ext A hA
  rw [h0, joint_eq, Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_snd hA), ← lintegral_indicator hA,
    lintegral_prod_symm _ ((meas_den.ennreal_ofReal.indicator (measurable_snd hA)).aemeasurable)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A
  · have h2 : ∀ x : E, (Prod.snd ⁻¹' A).indicator
        (fun p : E × E => ENNReal.ofReal (Real.exp (N.den p.1 p.2))) (x, y) =
        ENNReal.ofReal (Real.exp (N.den x y)) := fun x => indicator_of_mem (by exact hy) _
    simp only [h2]
    rw [indicator_of_mem hy, Mn, ofReal_integral_eq_lintegral_ofReal (mn_int hμ y)
      (Eventually.of_forall fun x => Real.exp_nonneg _)]
  · have h2 : ∀ x : E, (Prod.snd ⁻¹' A).indicator
        (fun p : E × E => ENNReal.ofReal (Real.exp (N.den p.1 p.2))) (x, y) = 0 :=
      fun x => indicator_of_notMem (by exact hy) _
    simp [h2, indicator_of_notMem hy]

instance : IsProbabilityMeasure (N.out μ) :=
  by
  unfold out; infer_instance

instance : IsProbabilityMeasure (N.joint μ) :=
  by
  unfold joint; infer_instance

instance (s : E) : IsProbabilityMeasure (N.awgn s) :=
  by
  unfold awgn; infer_instance

/-- change of reference density -/
lemma dens_ratio {α : Type*} [MeasurableSpace α] (Q : Measure α) {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hg0 : ∀ a, 0 < g a) :
    (Q.withDensity fun a => ENNReal.ofReal (f a)) =
      (Q.withDensity fun a => ENNReal.ofReal (g a)).withDensity
        fun a => ENNReal.ofReal (f a / g a) := by
  rw [← withDensity_mul Q hg.ennreal_ofReal
    (by exact (hf.div hg).ennreal_ofReal : Measurable fun a => ENNReal.ofReal (f a / g a))]
  congr 1
  funext a
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hg0 a).le, mul_div_cancel₀ _ (hg0 a).ne']

lemma den_add (x z : E) : N.den x (x + z) = N.ip x x / 2 + N.ip x z := by
  simp only [den, map_add]; ring

lemma den_add_int (hμ : Bal μ R) (x : E) :
    Integrable (fun z => N.den x (x + z) - N.lg μ (x + z)) N.γ := by
  simp only [den_add]
  exact ((integrable_const (N.ip x x / 2)).add (ip_int x)).sub (lg_shift_int hμ x)

lemma dv_eq (hμ : Bal μ R) (x : E) :
    ∫ z, (N.den x (x + z) - N.lg μ (x + z)) ∂N.γ = N.Dv μ x := by
  simp only [den_add]
  have h1 : Integrable (fun z => N.ip x x / 2 + N.ip x z) N.γ :=
    (integrable_const _).add (ip_int x)
  rw [integral_sub h1 (lg_shift_int hμ x),
    integral_add (integrable_const _) (ip_int x), N.mean x, Dv]
  simp

/-- **The relative entropy of a shifted noise law**, first half of (eq:F). -/
theorem kl_awgn (hμ : Bal μ R) (s : E) :
    klDiv (N.awgn s) (N.out μ) = ENNReal.ofReal (N.Dv μ s) ∧ 0 ≤ N.Dv μ s := by
  have hc := N.continuous_den.comp (by fun_prop : Continuous fun y : E => (s, y))
  have hM := mn_cont (N := N) hμ
  have hd : ∀ y, Real.log (Real.exp (N.den s y) / N.Mn μ y) = N.den s y - N.lg μ y := fun y => by
    rw [Real.log_div (Real.exp_pos _).ne' (mn_pos hμ y).ne', Real.log_exp, lg]
  have hP : N.awgn s = (N.out μ).withDensity
      fun y => ENNReal.ofReal (Real.exp (N.den s y) / N.Mn μ y) := by
    rw [awgn, N.shift s, out_eq hμ]
    exact dens_ratio _ (cont_exp' s).measurable hM.measurable (mn_pos hμ)
  have hcD : Continuous fun y => N.den s y - N.lg μ y := hc.sub (lg_cont hμ)
  have hi : Integrable (fun y => Real.log (Real.exp (N.den s y) / N.Mn μ y)) (N.awgn s) := by
    simp only [hd]
    exact (integrable_map_measure hcD.aestronglyMeasurable (by fun_prop)).mpr (den_add_int hμ s)
  have h := kl_dens (ρ := fun y => Real.exp (N.den s y) / N.Mn μ y) (((cont_exp' s).div hM fun y => (mn_pos hμ y).ne').measurable)
    (fun y => div_pos (Real.exp_pos _) (mn_pos hμ y)) hP hi
  have e : ∫ y, Real.log (Real.exp (N.den s y) / N.Mn μ y) ∂(N.awgn s) = N.Dv μ s := by
    simp only [hd]
    rw [awgn, integral_map (by fun_prop) hcD.aestronglyMeasurable]
    exact dv_eq hμ s
  rwa [e] at h

/-- Integrability over signal and noise. -/
lemma int_joint {f : E × E → ℝ} (hf : Continuous f) (hμ : Bal μ R) {A a : ℝ}
    (h : ∀ x y, ‖x‖ ≤ R → |f (x, y)| ≤ A * Real.exp (a * ‖y‖)) : Integrable f (μ.prod N.γ) := by
  have h1 : Integrable (fun p : E × E => (1 : ℝ) * (A * Real.exp (a * ‖p.2‖))) (μ.prod N.γ) :=
    (integrable_const (1 : ℝ)).mul_prod ((N.moment a).const_mul A)
  refine h1.mono' hf.aestronglyMeasurable ?_
  have h2 : ∀ᵐ p ∂(μ.prod N.γ), ‖p.1‖ ≤ R := by
    exact Measure.quasiMeasurePreserving_fst.ae hμ
  filter_upwards [h2] with p hp
  rw [one_mul]; exact h p.1 p.2 hp

lemma lg_add_growth {κ : Measure E} [IsProbabilityMeasure κ] (hκ : Bal κ R) {x : E} (hx : ‖x‖ ≤ R)
    (z : E) : |N.lg κ (x + z)| ≤ Real.exp (‖N.ip‖ * R ^ 2 / 2) * Real.exp (‖N.ip‖ * R * R) *
      Real.exp (‖N.ip‖ * R * ‖z‖) := by
  have hR := bal_nonneg hκ
  refine (lg_growth hκ _).trans ?_
  rw [mul_assoc (Real.exp _), ← Real.exp_add (‖N.ip‖ * R * R), ← mul_add]
  have := norm_nonneg N.ip
  gcongr
  exact (norm_add_le _ _).trans (by gcongr)

lemma den_add_growth (hR : 0 ≤ R) {x : E} (hx : ‖x‖ ≤ R) (z : E) :
    |N.den x (x + z)| ≤ (‖N.ip‖ * R ^ 2 / 2 + ‖N.ip‖ * R) * Real.exp (1 * ‖z‖) := by
  have h0 := norm_nonneg N.ip
  have hz := norm_nonneg z
  have h1 : |N.den x (x + z)| ≤ ‖N.ip‖ * R ^ 2 / 2 + ‖N.ip‖ * R * ‖z‖ := by
    rw [den_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]
      have h2 := N.ip_le x x
      have h3 : ‖N.ip‖ * ‖x‖ * ‖x‖ ≤ ‖N.ip‖ * R * R := by gcongr
      nlinarith
    · exact (N.ip_le x z).trans (by gcongr)
  have h4 : 1 ≤ Real.exp (1 * ‖z‖) := Real.one_le_exp (by positivity)
  have h5 : ‖z‖ ≤ Real.exp (1 * ‖z‖) := by linarith [Real.add_one_le_exp (1 * ‖z‖)]
  refine h1.trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) h4) (by gcongr)

/-- **Mutual information as an average of relative entropies.** -/
theorem mi_eq (hμ : Bal μ R) :
    N.mi μ = ENNReal.ofReal (∫ x, N.Dv μ x ∂μ) ∧ 0 ≤ ∫ x, N.Dv μ x ∂μ ∧
      Integrable (N.Dv μ) μ := by
  have hR := bal_nonneg hμ
  have hM := mn_cont (N := N) hμ
  have hM2 : Continuous fun p : E × E => N.Mn μ p.2 := hM.comp continuous_snd
  have hE : Continuous fun p : E × E => Real.exp (N.den p.1 p.2) :=
    Real.continuous_exp.comp N.continuous_den
  have hd : ∀ p : E × E, Real.log (Real.exp (N.den p.1 p.2) / N.Mn μ p.2) =
      N.den p.1 p.2 - N.lg μ p.2 := fun p => by
    rw [Real.log_div (Real.exp_pos _).ne' (mn_pos hμ _).ne', Real.log_exp, lg]
  have hP : N.joint μ = (μ.prod (N.out μ)).withDensity
      fun p => ENNReal.ofReal (Real.exp (N.den p.1 p.2) / N.Mn μ p.2) := by
    have h1 : μ.prod (N.out μ) =
        (μ.prod N.γ).withDensity fun p => ENNReal.ofReal (N.Mn μ p.2) := by
      rw [out_eq hμ]; exact prod_withDensity_right hM.measurable.ennreal_ofReal
    rw [h1, joint_eq]
    exact dens_ratio _ hE.measurable hM2.measurable fun p => mn_pos hμ p.2
  have hcD : Continuous fun p : E × E => N.den p.1 p.2 - N.lg μ p.2 :=
    N.continuous_den.sub ((lg_cont hμ).comp continuous_snd)
  have hT : Continuous fun p : E × E => (p.1, p.1 + p.2) := by fun_prop
  have hi0 : Integrable (fun p : E × E => N.den p.1 (p.1 + p.2) - N.lg μ (p.1 + p.2))
      (μ.prod N.γ) := by
    have hadd : Continuous fun p : E × E => p.1 + p.2 := by fun_prop
    exact (int_joint (N.continuous_den.comp hT) hμ fun x z hx => den_add_growth hR hx z).sub
      (int_joint ((lg_cont hμ).comp hadd) hμ fun x z hx => lg_add_growth hμ hx z)
  have hi : Integrable (fun p : E × E => Real.log (Real.exp (N.den p.1 p.2) / N.Mn μ p.2))
      (N.joint μ) := by
    simp only [hd]
    exact (integrable_map_measure hcD.aestronglyMeasurable (by fun_prop)).mpr hi0
  have h := kl_dens (ρ := fun p : E × E => Real.exp (N.den p.1 p.2) / N.Mn μ p.2) ((hE.div hM2 fun p => (mn_pos hμ _).ne').measurable)
    (fun p => div_pos (Real.exp_pos _) (mn_pos hμ _)) hP hi
  have e : ∫ p, Real.log (Real.exp (N.den p.1 p.2) / N.Mn μ p.2) ∂(N.joint μ) =
      ∫ x, N.Dv μ x ∂μ := by
    simp only [hd]
    rw [joint, integral_map (by fun_prop) hcD.aestronglyMeasurable, integral_prod _ hi0]
    exact integral_congr_ae (Eventually.of_forall fun x => dv_eq hμ x)
  rw [e] at h
  refine ⟨h.1, h.2, ?_⟩
  exact hi0.integral_prod_left.congr (Eventually.of_forall fun x => dv_eq hμ x)

/-- **Golden formula**: averaging the relative entropies to a foreign output law. -/
theorem golden (hμ : Bal μ R) (hν : Bal ν R) :
    Integrable (N.Dv μ) ν ∧ ∫ x, N.Dv ν x ∂ν ≤ ∫ x, N.Dv μ x ∂ν ∧
      (∫ x, N.Dv ν x ∂ν = ∫ x, N.Dv μ x ∂ν → N.out ν = N.out μ) := by
  have hM := mn_cont (N := N) hμ
  have hM' := mn_cont (N := N) hν
  have hP : N.out ν = (N.out μ).withDensity
      fun y => ENNReal.ofReal (N.Mn ν y / N.Mn μ y) := by
    rw [out_eq hν, out_eq hμ]
    exact dens_ratio _ hM'.measurable hM.measurable (mn_pos hμ)
  have hd : ∀ y, Real.log (N.Mn ν y / N.Mn μ y) = N.lg ν y - N.lg μ y := fun y => by
    rw [Real.log_div (mn_pos hν y).ne' (mn_pos hμ y).ne']; rfl
  have hc : Continuous fun y => N.lg ν y - N.lg μ y := (lg_cont hν).sub (lg_cont hμ)
  have hadd : Continuous fun p : E × E => p.1 + p.2 := by fun_prop
  have hi0 : Integrable (fun p : E × E => N.lg ν (p.1 + p.2) - N.lg μ (p.1 + p.2))
      (ν.prod N.γ) :=
    (int_joint ((lg_cont hν).comp hadd) hν fun x z hx => lg_add_growth hν hx z).sub
      (int_joint ((lg_cont hμ).comp hadd) hν fun x z hx => lg_add_growth hμ hx z)
  have hi : Integrable (fun y => Real.log (N.Mn ν y / N.Mn μ y)) (N.out ν) := by
    simp only [hd]
    exact (integrable_map_measure hc.aestronglyMeasurable (by fun_prop)).mpr hi0
  have h := kl_dens (ρ := fun y => N.Mn ν y / N.Mn μ y) ((hM'.div hM fun y => (mn_pos hμ y).ne').measurable)
    (fun y => div_pos (mn_pos hν y) (mn_pos hμ y)) hP hi
  have hin : ∀ x, ∫ z, (N.lg ν (x + z) - N.lg μ (x + z)) ∂N.γ = N.Dv μ x - N.Dv ν x := fun x => by
    rw [integral_sub (lg_shift_int hν x) (lg_shift_int hμ x), Dv, Dv]; ring
  have hid : Integrable (fun x => N.Dv μ x - N.Dv ν x) ν :=
    hi0.integral_prod_left.congr (Eventually.of_forall hin)
  obtain ⟨-, -, hν2⟩ := mi_eq (N := N) hν
  have hμi : Integrable (N.Dv μ) ν :=
    (hid.add hν2).congr (Eventually.of_forall fun x => by simp)
  have e : ∫ y, Real.log (N.Mn ν y / N.Mn μ y) ∂(N.out ν) =
      ∫ x, N.Dv μ x ∂ν - ∫ x, N.Dv ν x ∂ν := by
    simp only [hd]
    rw [out, integral_map (by fun_prop) hc.aestronglyMeasurable, integral_prod _ hi0,
      ← integral_sub hμi hν2]
    exact integral_congr_ae (Eventually.of_forall hin)
  rw [e] at h
  refine ⟨hμi, by linarith [h.2], fun h0 => ?_⟩
  rw [h0, sub_self, ENNReal.ofReal_zero] at h
  exact klDiv_eq_zero_iff.mp h.1

/-- (eq:F): the gap as a real integral. -/
theorem gap_eq (hμ : Bal μ R) (s : E) : N.gap μ s = N.Dv μ s - ∫ x, N.Dv μ x ∂μ := by
  obtain ⟨h1, h2⟩ := kl_awgn (N := N) hμ s
  obtain ⟨h3, h4, -⟩ := mi_eq (N := N) hμ
  rw [gap, h1, h3, ENNReal.toReal_ofReal h2, ENNReal.toReal_ofReal h4]

/-- Distinct inputs have distinct output laws. -/
theorem out_inj (h : N.out μ = N.out ν) : μ = ν := by
  refine Measure.ext_of_charFunDual ?_
  funext L
  have e : ∀ κ : Measure E, [IsProbabilityMeasure κ] → charFunDual (N.out κ) L =
      charFunDual κ L * charFunDual N.γ L := fun κ _ => by
    have : N.out κ = κ.conv N.γ := rfl
    rw [this, charFunDual_conv]
  have h1 : charFunDual μ L * charFunDual N.γ L = charFunDual ν L * charFunDual N.γ L := by
    rw [← e μ, ← e ν, h]
  exact mul_right_cancel₀ (N.char L) h1

end Noise

end InfoTheory.PaperProofs.PolygonalGaussianSupport
