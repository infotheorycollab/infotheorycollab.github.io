import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Defs

/-! # Sampling in the Paley--Wiener space, via Parseval on the circle -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsPaleyWiener

variable {x y : ℝ → ℝ}

lemma integrable_of_band {φ : ℝ → ℂ} (h : MemLp φ 2 volume)
    (h0 : ∀ ξ, ξ ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → φ ξ = 0) : Integrable φ := by
  have h1 : IntegrableOn φ (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    (h.restrict _).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset
    (fun ξ hξ => by by_contra hc; exact hξ (h0 ξ hc))).1 h1

lemma norm_char (ξ t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * ξ * t)‖ = 1 := by
  have : (2 * Real.pi * Complex.I * ξ * t : ℂ) = ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma integrable_char {φ : ℝ → ℂ} (h : Integrable φ) (t : ℝ) :
    Integrable fun ξ : ℝ => φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * t) := by
  refine h.mono (h.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_char, mul_one]

lemma continuous (hx : IsPaleyWiener x) : Continuous x := by
  obtain ⟨φ, h2, h0, hrep⟩ := hx
  have hi := integrable_of_band h2 h0
  have hc : Continuous fun t : ℝ =>
      ∫ ξ : ℝ, φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * t) := by
    refine continuous_of_dominated (bound := fun ξ => ‖φ ξ‖) ?_ ?_ hi.norm ?_
    · intro t
      exact (integrable_char hi t).aestronglyMeasurable
    · intro t
      exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_char, mul_one]
    · exact Eventually.of_forall fun ξ => by fun_prop
  have : x = fun t : ℝ => (∫ ξ : ℝ, φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * t)).re := by
    funext t; rw [← hrep t, Complex.ofReal_re]
  rw [this]
  exact Complex.continuous_re.comp hc

lemma add (hx : IsPaleyWiener x) (hy : IsPaleyWiener y) : IsPaleyWiener (fun t => x t + y t) := by
  obtain ⟨φ, h2, h0, hrep⟩ := hx
  obtain ⟨ψ, g2, g0, grep⟩ := hy
  refine ⟨fun ξ => φ ξ + ψ ξ, h2.add g2, fun ξ hξ => by simp [h0 ξ hξ, g0 ξ hξ], fun t => ?_⟩
  push_cast
  rw [hrep t, grep t, ← integral_add (integrable_char (integrable_of_band h2 h0) t)
    (integrable_char (integrable_of_band g2 g0) t)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by simp [add_mul])

lemma zero : IsPaleyWiener (fun _ => 0) :=
  ⟨fun _ => 0, MemLp.zero, fun _ _ => rfl, fun t => by simp⟩

/-- Parseval for the samples on any shifted integer lattice. -/
lemma exists_energy (hx : IsPaleyWiener x) :
    ∃ E : ℝ, ∀ θ : ℝ, HasSum (fun k : ℤ => x (k + θ) ^ 2) E := by
  obtain ⟨φ, h2, h0, hrep⟩ := hx
  have hab : (-(1 / 2) : ℝ) < 1 / 2 := by norm_num
  refine ⟨∫ ξ in (-(1 / 2) : ℝ)..(1 / 2), ‖φ ξ‖ ^ 2, fun θ => ?_⟩
  set f : ℝ → ℂ := fun ξ => φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * θ) with hf
  have hfm : MemLp f 2 (volume.restrict (Ioc (-(1 / 2) : ℝ) (1 / 2))) := by
    refine (h2.restrict _).of_le
      ((h2.restrict _).aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun ξ => ?_)
    rw [hf]; simp only [norm_mul, norm_char, mul_one]; exact le_rfl
  have key := hasSum_sq_fourierCoeffOn hab hfm
  have hco : ∀ n : ℤ, fourierCoeffOn hab f n = (x (((-n : ℤ) : ℝ) + θ) : ℂ) := by
    intro n
    rw [fourierCoeffOn_eq_integral, hrep]
    have e1 : ∫ ξ : ℝ, φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * (((-n : ℤ) : ℝ) + θ : ℝ))
        = ∫ ξ in (-(1 / 2) : ℝ)..(1 / 2),
          φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * (((-n : ℤ) : ℝ) + θ : ℝ)) := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
      rw [h0 ξ hξ, zero_mul]
    rw [e1]
    norm_num
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    simp only [hf]
    have ec : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * n * ξ))
        = Complex.exp (-(2 * Real.pi * Complex.I * n * ξ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        show (starRingEnd ℂ) 2 = 2 from Complex.conj_eq_iff_real.2 ⟨2, by norm_num⟩]
      ring
    rw [ec, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have key2 : HasSum (fun n : ℤ => x (((-n : ℤ) : ℝ) + θ) ^ 2)
      (∫ ξ in (-(1 / 2) : ℝ)..(1 / 2), ‖φ ξ‖ ^ 2) := by
    convert key using 1
    · funext n; rw [hco n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · norm_num
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      simp only [hf, norm_mul, norm_char, mul_one]
  have := (Equiv.neg ℤ).hasSum_iff.2 key2
  convert this using 1
  funext n; simp

lemma lintegral_sq (hx : IsPaleyWiener x) {E : ℝ}
    (hE : ∀ θ : ℝ, HasSum (fun k : ℤ => x (k + θ) ^ 2) E) :
    ∫⁻ t, ENNReal.ofReal (x t ^ 2) = ENNReal.ofReal E := by
  have hm : Measurable fun t => ENNReal.ofReal (x t ^ 2) :=
    (hx.continuous.pow 2).measurable.ennreal_ofReal
  have h1 := (isAddFundamentalDomain_Ioc (one_pos : (0 : ℝ) < 1) 0).lintegral_eq_tsum''
    (fun t => ENNReal.ofReal (x t ^ 2))
  have h2 : ∫⁻ t, ENNReal.ofReal (x t ^ 2)
      = ∑' k : ℤ, ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (x (k + θ) ^ 2) := by
    rw [h1, zero_add]
    let e : ℤ ≃ AddSubgroup.zmultiples (1 : ℝ) :=
      Equiv.ofBijective (fun k => ⟨(k : ℝ), ⟨k, by simp⟩⟩) ⟨fun a b h => by
        have h' : (a : ℝ) = b := congrArg Subtype.val h
        exact_mod_cast h', fun ⟨r, k, hk⟩ => ⟨k, by
          apply Subtype.ext; simpa using hk⟩⟩
    rw [← e.tsum_eq]
    rfl
  have hm2 : ∀ k : ℤ, AEMeasurable (fun θ : ℝ => ENNReal.ofReal (x (k + θ) ^ 2))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun k =>
    (hm.comp (measurable_const_add (k : ℝ))).aemeasurable
  rw [h2, ← lintegral_tsum hm2]
  have : ∀ θ : ℝ, ∑' k : ℤ, ENNReal.ofReal (x (k + θ) ^ 2) = ENNReal.ofReal E := fun θ => by
    rw [← (hE θ).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hE θ).summable]
  simp_rw [this]
  simp

lemma memLp (hx : IsPaleyWiener x) : MemLp x 2 volume := by
  obtain ⟨E, hE⟩ := hx.exists_energy
  rw [memLp_two_iff_integrable_sq hx.continuous.aestronglyMeasurable]
  refine ⟨(hx.continuous.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _),
    lintegral_sq hx hE]
  exact ENNReal.ofReal_lt_top

lemma integrable_sq (hx : IsPaleyWiener x) : Integrable fun t => x t ^ 2 :=
  (memLp_two_iff_integrable_sq hx.continuous.aestronglyMeasurable).1 hx.memLp

/-- Parseval: `∑ₖ x(k+θ)² = ∫ x²` for every shift `θ`. -/
lemma hasSum_sq (hx : IsPaleyWiener x) (θ : ℝ) :
    HasSum (fun k : ℤ => x (k + θ) ^ 2) (∫ t, x t ^ 2) := by
  obtain ⟨E, hE⟩ := hx.exists_energy
  have h0 : 0 ≤ E := (hE 0).nonneg fun _ => sq_nonneg _
  have : ∫ t, x t ^ 2 = E := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg _)
      (hx.continuous.pow 2).aestronglyMeasurable, lintegral_sq hx hE, ENNReal.toReal_ofReal h0]
  rw [this]; exact hE θ

lemma integrable_mul (hx : IsPaleyWiener x) (hy : IsPaleyWiener y) :
    Integrable fun t => x t * y t := hx.memLp.integrable_mul hy.memLp

/-- Polarized Parseval identity. -/
lemma hasSum_mul (hx : IsPaleyWiener x) (hy : IsPaleyWiener y) (θ : ℝ) :
    HasSum (fun k : ℤ => x (k + θ) * y (k + θ)) (∫ t, x t * y t) := by
  have h1 := (((hx.add hy).hasSum_sq θ).sub (hx.hasSum_sq θ)).sub (hy.hasSum_sq θ)
  have h2 := h1.mul_left (1 / 2)
  convert h2 using 1
  · funext k; ring
  · have e : ∀ t, (x t + y t) ^ 2 = x t ^ 2 + y t ^ 2 + 2 * (x t * y t) := fun t => by ring
    simp_rw [e]
    have e1 : ∫ t, (x t ^ 2 + y t ^ 2 + 2 * (x t * y t))
        = (∫ t, (x t ^ 2 + y t ^ 2)) + ∫ t, 2 * (x t * y t) :=
      integral_add (hx.integrable_sq.add hy.integrable_sq) ((hx.integrable_mul hy).const_mul 2)
    have e2 : ∫ t, (x t ^ 2 + y t ^ 2) = (∫ t, x t ^ 2) + ∫ t, y t ^ 2 :=
      integral_add hx.integrable_sq hy.integrable_sq
    rw [e1, e2, integral_const_mul]
    ring

end IsPaleyWiener

/-! ### Sinc translates -/

/-- The sinc translate centered at `τ`, normalized so that integer translates are orthonormal. -/
noncomputable def snc (τ t : ℝ) : ℝ := Real.sinc (Real.pi * (t - τ))

lemma integral_char (a : ℝ) :
    ∫ ξ in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * ξ * a)
      = (Real.sinc (Real.pi * a) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · norm_num
  have hc : (2 * Real.pi * Complex.I * a : ℂ) ≠ 0 := by
    simp [ha, Real.pi_ne_zero]
  have e : ∀ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * a)
      = Complex.exp ((2 * Real.pi * Complex.I * a) * ξ) := fun ξ => by congr 1; ring
  simp_rw [e]
  rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha)]
  push_cast
  rw [Complex.sin]
  have e1 : (2 * Real.pi * Complex.I * a * (1 / 2) : ℂ) = Real.pi * a * Complex.I := by ring
  have e2 : (2 * Real.pi * Complex.I * a * -(1 / 2) : ℂ) = -(Real.pi * a) * Complex.I := by ring
  rw [e1, e2]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

lemma snc_paleyWiener (τ : ℝ) : IsPaleyWiener (snc τ) := by
  refine ⟨(Icc (-(1 / 2) : ℝ) (1 / 2)).indicator
    fun ξ => Complex.exp (2 * Real.pi * Complex.I * ξ * (-τ : ℝ)), ?_, ?_, ?_⟩
  · rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    have hc : Continuous fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ * (-τ : ℝ)) := by
      fun_prop
    refine MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun ξ => ?_)
    rw [IsPaleyWiener.norm_char]
  · intro ξ hξ; exact indicator_of_notMem hξ _
  · intro t
    rw [snc, ← integral_char, intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [indicator]
    split_ifs
    · rw [← Complex.exp_add]; congr 1; push_cast; ring
    · simp

lemma snc_int (τ : ℝ) (k : ℤ) : snc τ (k + τ) = if k = 0 then 1 else 0 := by
  rw [snc]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h : Real.pi * ((k : ℝ) + τ - τ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      simp [this, Real.pi_ne_zero]
    rw [Real.sinc_of_ne_zero h, ite_eq_right hk]
    have : Real.pi * ((k : ℝ) + τ - τ) = k * Real.pi := by ring
    rw [this, Real.sin_int_mul_pi, zero_div]

/-- The reproducing property of the sinc translates. -/
lemma IsPaleyWiener.integral_mul_snc {x : ℝ → ℝ} (hx : IsPaleyWiener x) (τ : ℝ) :
    ∫ t, x t * snc τ t = x τ := by
  have h := hx.hasSum_mul (snc_paleyWiener τ) τ
  have h2 : HasSum (fun k : ℤ => x (k + τ) * snc τ (k + τ)) (x τ) := by
    convert hasSum_ite_eq (0 : ℤ) (x τ) using 1
    funext k; rw [snc_int]
    split_ifs with hk <;> simp [hk]
  exact h.unique h2

/-- The sinc translate as an element of `L²(ℝ)`. -/
noncomputable def sncLp (τ : ℝ) : Sig := (snc_paleyWiener τ).memLp.toLp _

lemma IsPaleyWiener.integral_mul_sncLp {x : ℝ → ℝ} (hx : IsPaleyWiener x) (τ : ℝ) :
    ∫ t, x t * sncLp τ t = x τ := by
  rw [← hx.integral_mul_snc τ]
  refine integral_congr_ae ?_
  filter_upwards [(snc_paleyWiener τ).memLp.coeFn_toLp] with t ht
  rw [sncLp, ht]

lemma sncLp_inner (θ : ℝ) (j k : ℤ) :
    inner ℝ (sncLp (j + θ)) (sncLp (k + θ)) = if j = k then (1 : ℝ) else 0 := by
  have h1 : inner ℝ (sncLp (j + θ)) (sncLp (k + θ)) = ∫ t, snc (k + θ) t * sncLp (j + θ) t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(snc_paleyWiener (k + θ)).memLp.coeFn_toLp] with t ht
    simp only [sncLp] at ht ⊢
    rw [ht]; simp
  rw [h1, (snc_paleyWiener _).integral_mul_sncLp]
  have := snc_int (k + θ) (j - k)
  rw [show (((j - k : ℤ) : ℝ) + (k + θ)) = j + θ by push_cast; ring] at this
  rw [this]
  simp [sub_eq_zero]

lemma sncLp_orthonormal (θ : ℝ) : Orthonormal ℝ fun k : ℤ => sncLp (k + θ) := by
  classical
  rw [orthonormal_iff_ite]
  exact fun j k => sncLp_inner θ j k

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
