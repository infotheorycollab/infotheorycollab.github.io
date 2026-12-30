import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Optimality
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.TheoremTwo

/-!
# The planar channel

Standard Gaussian noise on `ℝ × ℝ`, and the identity `∇F_μ(s) = s - G(s)` linking the channel gap to
the averaged posterior mean of the analytic part.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- One-dimensional standard Gaussian law. -/
noncomputable abbrev ga : Measure ℝ := gaussianReal 0 1

lemma ga_shift (s : ℝ) : ga.map (s + ·) =
    ga.withDensity fun y => ENNReal.ofReal (Real.exp (s * y - s * s / 2)) := by
  have h : ga = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [ga, gaussianReal_map_const_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    show gaussianReal 0 1 = _ from h, ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext y
  simp only [gaussianPDF, Pi.mul_apply, zero_add]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma ga_moment (a : ℝ) : Integrable (fun x => Real.exp (a * |x|)) ga := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-a)
  refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [Real.exp_pos (-a * x)]
  · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (a * x)]

/-- Euclidean inner product of the plane. -/
noncomputable def ip2 : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma ip2_apply (x y : ℝ × ℝ) : ip2 x y = x.1 * y.1 + x.2 * y.2 := by simp [ip2]

/-- **The planar noise** `Z ~ N(0, I₂)`. -/
noncomputable def pl : Noise (ℝ × ℝ) where
  γ := ga.prod ga
  ip := ip2
  prob := inferInstance
  symm x y := by simp; ring
  pos x hx := by
    simp only [ip2_apply]
    by_contra h
    push Not at h
    have h1 : x.1 = 0 := by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2]
    have h2 : x.2 = 0 := by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2]
    exact hx (Prod.ext h1 h2)
  shift s := by
    have h0 : (fun y : ℝ × ℝ => s + y) = Prod.map (s.1 + ·) (s.2 + ·) := rfl
    rw [h0, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ga_shift, ga_shift,
      prod_withDensity (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp only [ip2_apply]
    congr 2; ring
  mean s := by
    simp only [ip2_apply]
    have hi : Integrable (fun x : ℝ => x) ga := by
      exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have h0 : ∫ x, x ∂ga = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := 1)
    have i1 : Integrable (fun y : ℝ × ℝ => y.1) (ga.prod ga) := hi.comp_fst ga
    have i2 : Integrable (fun y : ℝ × ℝ => y.2) (ga.prod ga) := hi.comp_snd ga
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_fun_fst (fun x => x), integral_fun_snd (fun x => x), h0]
    simp
  moment R := by
    refine ((ga_moment |R|).mul_prod (ga_moment |R|)).mono' (by fun_prop)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ‖y‖ ≤ |y.1| + |y.2| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by linarith [abs_nonneg y.2]) (by linarith [abs_nonneg y.1])
    calc R * ‖y‖ ≤ |R| * ‖y‖ := mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg y)
      _ ≤ |R| * (|y.1| + |y.2|) := by gcongr
      _ = _ := by ring
  char L := by rw [IsGaussian.charFunDual_eq]; exact Complex.exp_ne_zero _

lemma pl_ip (x y : ℝ × ℝ) : pl.ip x y = dot x y := ip2_apply x y

open Noise

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

lemma bdd_of_bal (hμ : Bal μ R) : Bdd μ (2 * R) := hμ.mono fun x hx => by
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := norm_snd_le x
  linarith

lemma mn_eq (y : ℝ × ℝ) : pl.Mn μ y = Mr μ y := by
  unfold Mn Mr
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [den, pl_ip, dot, gw]
  rw [← Real.exp_add]; congr 1; ring

/-- Posterior mean on real outputs. -/
noncomputable def pm (μ : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((qq μ (fun x => (x.1 : ℂ)) (rc y)).re, (qq μ (fun x => (x.2 : ℂ)) (rc y)).re)

lemma qq_real {g : ℝ × ℝ → ℝ} (y : ℝ × ℝ) :
    (((qq μ (fun x => (g x : ℂ)) (rc y)).re : ℝ) : ℂ) = qq μ (fun x => (g x : ℂ)) (rc y) := by
  refine (Complex.conj_eq_iff_re).mp ?_
  have h : star (rc y) = rc y := by simp [rc, Prod.ext_iff]
  have := qq_conj (μ := μ) (g := g) (rc y)
  rw [h] at this
  exact this.symm

lemma rc_pm (y : ℝ × ℝ) : rc (pm μ y) =
    (qq μ (fun x => (x.1 : ℂ)) (rc y), qq μ (fun x => (x.2 : ℂ)) (rc y)) :=
  Prod.ext (qq_real (g := fun x => x.1) y) (qq_real (g := fun x => x.2) y)

lemma pm_cont (hμ : Bal μ R) : Continuous (pm μ) := by
  have hb := bdd_of_bal hμ
  have h : ∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ 2 * R → |g x| ≤ 2 * R) →
      Continuous fun y => (qq μ (fun x => (g x : ℂ)) (rc y)).re := fun g hg hC =>
    Complex.continuous_re.comp (continuousOn_univ.mp
      ((qq_contOn hb (Complex.continuous_ofReal.comp hg) (C := 2 * R) fun x hx => by
        rw [Function.comp_apply, Complex.norm_real]; exact hC x hx).comp
        continuous_rc.continuousOn fun y _ => (good_rc hb y).ne hb))
  exact (h _ continuous_fst fun x hx => by linarith [abs_nonneg x.2]).prodMk
    (h _ continuous_snd fun x hx => by linarith [abs_nonneg x.1])

lemma pm_le (hμ : Bal μ R) (y : ℝ × ℝ) : ‖pm μ y‖ ≤ 4 * R := by
  have hb := bdd_of_bal hμ
  have hR := bdd_nonneg hb
  have h : ∀ g : ℝ × ℝ → ℝ, (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ 2 * R → |g x| ≤ 2 * R) →
      ‖(qq μ (fun x => (g x : ℂ)) (rc y)).re‖ ≤ 4 * R := fun g hC => by
    refine (Complex.abs_re_le_norm _).trans ((qq_le hb (good_rc hb y) (fun x hx => by
      rw [Complex.norm_real]; exact hC x hx) hR).trans (by linarith))
  exact max_le (h _ fun x hx => by linarith [abs_nonneg x.2])
    (h _ fun x hx => by linarith [abs_nonneg x.1])

/-- `∇ log M = m` on real outputs. -/
lemma lg_deriv (hμ : Bal μ R) (y : ℝ × ℝ) : HasFDerivAt (pl.lg μ) (ip2 (pm μ y)) y := by
  have hb := bdd_of_bal hμ
  have h1 := (mm_deriv hb (rc y)).restrictScalars ℝ
  have h2 : HasFDerivAt rc ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).hasFDerivAt
  have h3 := (Complex.reCLM.hasFDerivAt).comp y (h1.comp y h2)
  have e : pl.lg μ = fun y => Real.log ((Complex.reCLM ∘ MM μ ∘ rc) y) := by
    funext y
    simp only [Noise.lg, Function.comp, Complex.reCLM_apply]
    rw [mm_rc, Complex.ofReal_re, mn_eq]
  have hp := mr_pos hb y
  have hv : (Complex.reCLM ∘ MM μ ∘ rc) y = Mr μ y := by simp [mm_rc]
  have hv' : (MM μ (rc y)).re = Mr μ y := hv
  rw [e]
  refine (h3.log (by rw [hv]; exact hp.ne')).congr_fderiv ?_
  have q1 : ∀ g : ℝ × ℝ → ℂ, (qq μ g (rc y)).re = (Mr μ y)⁻¹ * (Mg μ g (rc y)).re := fun g => by
    rw [qq, mm_rc, Complex.div_ofReal_re]; field_simp
  ext
  · simp [hv', pm, q1]
  · simp [hv', pm, q1]

/-- Real averaged posterior mean. -/
noncomputable def Gr (μ : Measure (ℝ × ℝ)) (s : ℝ × ℝ) : ℝ × ℝ := ∫ z, pm μ (s + z) ∂pl.γ

lemma pm_int (hμ : Bal μ R) (s : ℝ × ℝ) : Integrable (fun z => pm μ (s + z)) pl.γ :=
  (integrable_const (4 * R)).mono' ((pm_cont hμ).comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun z => pm_le hμ _)

/-- **(eq:gradient)**: `∇F_μ(s) = s - G(s)`. -/
theorem gap_deriv (hμ : Bal μ R) (s : ℝ × ℝ) : HasFDerivAt (pl.gap μ) (ip2 (s - Gr μ s)) s := by
  have h1 : HasFDerivAt (fun s => ∫ z, pl.lg μ (s + z) ∂pl.γ)
      (∫ z, ip2 (pm μ (s + z)) ∂pl.γ) s := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le 
      (F' := fun x z => ip2 (pm μ (x + z))) (bound := fun _ => ‖ip2‖ * (4 * R))
      (s := univ) univ_mem
      (Eventually.of_forall fun x => ((lg_cont (N := pl) hμ).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => x + z)).aestronglyMeasurable)
      (lg_shift_int hμ s)
      ((ip2.continuous.comp ((pm_cont hμ).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => s + z))).aestronglyMeasurable)
      (Eventually.of_forall fun z x _ => ?_) (integrable_const _)
      (Eventually.of_forall fun z x _ => ?_)
    · exact (ip2.le_opNorm _).trans (by gcongr; exact pm_le hμ _)
    · exact ((lg_deriv hμ (x + z)).comp x ((hasFDerivAt_id x).add_const z)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  rw [ip2.integral_comp_comm (pm_int hμ s)] at h1
  have h2 : HasFDerivAt (fun s : ℝ × ℝ => pl.ip s s / 2) (ip2 s) s := by
    have h3 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := s)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := s)).pow 2)).mul_const ((2:ℝ)⁻¹)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [pl_ip, dot]; ring
    · ext <;> simp
  have e : pl.gap μ = fun s => pl.ip s s / 2 - (∫ z, pl.lg μ (s + z) ∂pl.γ) - pl.Iv μ :=
    funext fun s => gap_eq hμ s
  rw [e, map_sub]
  exact (h2.sub h1).sub_const _

/-- The planar noise law has density `(2π)⁻¹ e^{-|y|²/2}`. -/
lemma pl_dens : pl.γ = (volume : Measure (ℝ × ℝ)).withDensity
    fun y => ENNReal.ofReal ((2 * Real.pi)⁻¹ * g2 y) := by
  have h : ga = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  show ga.prod ga = _
  rw [h, prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    ← Measure.volume_eq_prod]
  congr 1
  funext y
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, g2]
  have hs : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hs, show -(y.1 ^ 2 + y.2 ^ 2) / 2 = -y.1 ^ 2 / 2 + -y.2 ^ 2 / 2 by ring, Real.exp_add]
  ring

/-- `G` on real signals is the real averaged posterior mean. -/
lemma avg_rc {g : ℝ × ℝ → ℝ} (s : ℝ × ℝ) :
    avg μ (fun x => (g x : ℂ)) (rc s) =
      ((∫ z, (qq μ (fun x => (g x : ℂ)) (rc (s + z))).re ∂pl.γ : ℝ) : ℂ) := by
  have h1 : ∫ z, (qq μ (fun x => (g x : ℂ)) (rc (s + z))).re ∂pl.γ =
      ∫ z, (2 * Real.pi)⁻¹ * g2 z * (qq μ (fun x => (g x : ℂ)) (rc (s + z))).re := by
    have hm : Measurable fun y : ℝ × ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * g2 y) :=
      (continuous_const.mul continuous_g2).measurable.ennreal_ofReal
    rw [pl_dens, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (g2_pos y).le)]
  have h2 : ∫ z, (2 * Real.pi)⁻¹ * g2 z * (qq μ (fun x => (g x : ℂ)) (rc (s + z))).re =
      ∫ y, (2 * Real.pi)⁻¹ * g2 (y - s) * (qq μ (fun x => (g x : ℂ)) (rc y)).re := by
    rw [← integral_add_left_eq_self (fun y : ℝ × ℝ => (2 * Real.pi)⁻¹ * g2 (y - s) *
      (qq μ (fun x => (g x : ℂ)) (rc y)).re) s]
    simp only [add_sub_cancel_left]
  rw [h1, h2, avg, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hk : gk2 (rc s) (rc y) = ((g2 (y - s) : ℝ) : ℂ) := by
    simp [gk2, rc, g2]
  simp only []
  rw [hk, Complex.ofReal_mul, qq_real]
  push_cast; ring

lemma rc_Gr (hμ : Bal μ R) (s : ℝ × ℝ) : rc (Gr μ s) = GG μ (rc s) := by
  have hi := pm_int hμ s
  have e1 : (Gr μ s).1 = ∫ z, (qq μ (fun x => (x.1 : ℂ)) (rc (s + z))).re ∂pl.γ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi).symm
  have e2 : (Gr μ s).2 = ∫ z, (qq μ (fun x => (x.2 : ℂ)) (rc (s + z))).re ∂pl.γ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi).symm
  refine Prod.ext ?_ ?_
  · show ((Gr μ s).1 : ℂ) = _
    rw [e1]; exact (avg_rc (g := fun x => x.1) s).symm
  · show ((Gr μ s).2 : ℂ) = _
    rw [e2]; exact (avg_rc (g := fun x => x.2) s).symm

/-- An interior contact of an optimal law is stationary: `s = G(s)`. -/
lemma stationary_of_interior {K : Set (ℝ × ℝ)} (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hKm : MeasurableSet K)
    (h : pl.IsOpt K μ) {s : ℝ × ℝ} (hs : s ∈ interior K) (h0 : pl.gap μ s = 0) : s = Gr μ s := by
  have hμ := bal_of_supp hK h.supp
  have hmax : IsLocalMax (pl.gap μ) s := by
    filter_upwards [isOpen_interior.mem_nhds hs] with x hx
    rw [h0]; exact gap_nonpos_of_opt hKm hK h (interior_subset hx)
  have := hmax.hasFDerivAt_eq_zero (gap_deriv hμ s)
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (s - Gr μ s)) this
  by_contra hne
  have := pl.pos (s - Gr μ s) (sub_ne_zero.mpr hne)
  exact this.ne' h1

/-- The posterior mean, hence its average, lies strictly inside every nontrivial supporting
half-plane of the support. -/
lemma Gr_strict (hμ : Bal μ R) {v : ℝ × ℝ} {c : ℝ} (h : ∀ x ∈ μ.support, dot v x ≤ c)
    (h' : ∃ x ∈ μ.support, dot v x < c) (s : ℝ × ℝ) : dot v (Gr μ s) < c := by
  have hb := bdd_of_bal hμ
  have hpm : ∀ y, dot v (pm μ y) < c := by
    intro y
    set w : ℝ × ℝ → ℝ := fun x => gw x * Real.exp (y.1 * x.1 + y.2 * x.2) with hw
    have hw0 : ∀ x, 0 < w x := fun x => mul_pos (gw_pos x) (Real.exp_pos _)
    have hwi : Integrable w μ := mr_integrable hb y
    have hwc : Continuous w := by unfold w; have := continuous_gw; fun_prop
    have hvi : Integrable (fun x => dot v x * w x) μ := by
      refine (hwi.const_mul (l1 v * (2 * R))).mono' (by
        have : Continuous fun x => dot v x := by unfold dot; fun_prop
        exact (this.mul hwc).aestronglyMeasurable) ?_
      filter_upwards [hb] with x hx
      rw [norm_mul, Real.norm_of_nonneg (hw0 x).le, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_dot_le v x).trans ?_) (hw0 x).le
      exact mul_le_mul_of_nonneg_left hx (l1_nonneg v)
    have hpos : 0 < ∫ x, (c - dot v x) * w x ∂μ := by
      have hnn : 0 ≤ᵐ[μ] fun x => (c - dot v x) * w x := by
        filter_upwards [Measure.support_mem_ae] with x hx
        exact mul_nonneg (by linarith [h x hx]) (hw0 x).le
      have hi : Integrable (fun x => (c - dot v x) * w x) μ :=
        ((hwi.const_mul c).sub hvi).congr (Eventually.of_forall fun x => by simp; ring)
      rw [integral_pos_iff_support_of_nonneg_ae hnn hi]
      obtain ⟨x₀, hx₀, hx₀'⟩ := h'
      have hU : {x | dot v x < c} ∈ 𝓝 x₀ :=
        (isOpen_lt (by unfold dot; fun_prop) continuous_const).mem_nhds hx₀'
      refine ((Measure.mem_support_iff_forall x₀).mp hx₀ _ hU).trans_le (measure_mono ?_)
      intro x hx
      exact (mul_pos (sub_pos.mpr hx) (hw0 x)).ne'
    have e : ∫ x, (c - dot v x) * w x ∂μ = (c - dot v (pm μ y)) * Mr μ y := by
      have e1 : ∀ g : ℝ × ℝ → ℝ, Integrable (fun x => g x * w x) μ →
          (qq μ (fun x => (g x : ℂ)) (rc y)).re * Mr μ y = ∫ x, g x * w x ∂μ := fun g _ => by
        rw [qq, mm_rc, Complex.div_ofReal_re, div_mul_cancel₀ _ (mr_pos hb y).ne']
        unfold Mg Lap
        rw [← Complex.ofReal_re (∫ x, g x * w x ∂μ), ← integral_complex_ofReal]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hw, rc]; push_cast; ring
      have i1 : Integrable (fun x : ℝ × ℝ => x.1 * w x) μ := by
        refine (hwi.const_mul (2 * R)).mono' ((continuous_fst.mul hwc).aestronglyMeasurable) ?_
        filter_upwards [hb] with x hx
        rw [norm_mul, Real.norm_of_nonneg (hw0 x).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x.2]) (hw0 x).le
      have i2 : Integrable (fun x : ℝ × ℝ => x.2 * w x) μ := by
        refine (hwi.const_mul (2 * R)).mono' ((continuous_snd.mul hwc).aestronglyMeasurable) ?_
        filter_upwards [hb] with x hx
        rw [norm_mul, Real.norm_of_nonneg (hw0 x).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x.1]) (hw0 x).le
      have e2 := e1 (fun x => x.1) i1
      have e3 := e1 (fun x => x.2) i2
      have e4 : ∀ x : ℝ × ℝ, (c - dot v x) * w x =
          c * w x - (v.1 * (x.1 * w x) + v.2 * (x.2 * w x)) := fun x => by unfold dot; ring
      simp only [e4]
      have i3 : Integrable (fun x : ℝ × ℝ => v.1 * (x.1 * w x) + v.2 * (x.2 * w x)) μ :=
        (i1.const_mul _).add (i2.const_mul _)
      rw [integral_sub (hwi.const_mul c) i3,
        integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, ← e2, ← e3]
      have e5 : ∫ x, w x ∂μ = Mr μ y := rfl
      rw [e5]; simp only [dot, pm]; ring
    rw [e] at hpos
    linarith [pos_of_mul_pos_left hpos (mr_pos hb y).le]
  have hc : Continuous fun z => dot v (pm μ (s + z)) := by
    have := (pm_cont hμ).comp (by fun_prop : Continuous fun z : ℝ × ℝ => s + z)
    exact (ip2 v).continuous.comp this |>.congr fun z => by simp [dot]
  have hi := pm_int hμ s
  have hi1 : Integrable (fun z => dot v (pm μ (s + z))) pl.γ :=
    ((ip2 v).integrable_comp hi).congr (Eventually.of_forall fun z => by simp [dot])
  have e : dot v (Gr μ s) = ∫ z, dot v (pm μ (s + z)) ∂pl.γ := by
    have := (ip2 v).integral_comp_comm hi
    simp only [ip2_apply] at this
    simp only [dot]
    exact this.symm
  have hpos : 0 < ∫ z, (c - dot v (pm μ (s + z))) ∂pl.γ := by
    have hi2 : Integrable (fun z => c - dot v (pm μ (s + z))) pl.γ :=
      (integrable_const c).sub hi1
    rw [integral_pos_iff_support_of_nonneg (fun z => by
      show 0 ≤ c - dot v (pm μ (s + z)); linarith [hpm (s + z)]) hi2]
    have : Function.support (fun z => c - dot v (pm μ (s + z))) = univ :=
      eq_univ_of_forall fun z => (sub_pos.mpr (hpm _)).ne'
    rw [this]; simp
  rw [integral_sub (integrable_const c) hi1, ← e] at hpos
  simp at hpos; linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
