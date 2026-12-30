import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.LowerStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The mean cost of one step of the lower bound is `1/2 + O(A^{-1/2})`, with explicit constants. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- `log (1 + w²) ≤ 2 w arctan w` for `w ≥ 0`. -/
lemma log_le_arctan {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w ^ 2) ≤ 2 * w * Real.arctan w := by
  have hd : ∀ x : ℝ, HasDerivAt (fun w => 2 * w * Real.arctan w - Real.log (1 + w ^ 2))
      (2 * Real.arctan x) x := by
    intro x
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 := ((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_arctan x)
    have h2 : HasDerivAt (fun w : ℝ => 1 + w ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    refine (h1.sub (h2.log hpos.ne')).congr_deriv ?_
    simp only [id]; field_simp; ring
  have hmono : MonotoneOn (fun w => 2 * w * Real.arctan w - Real.log (1 + w ^ 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    have : 0 ≤ Real.arctan x := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (interior_subset hx)
    linarith
  have := hmono self_mem_Ici hw hw
  simp at this; linarith

/-- `∫₀¹ u^{-1/2} log (1 + a/u) du ≤ 2 π √a`. -/
lemma log_cost {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun u => (Real.sqrt u)⁻¹ * Real.log (1 + a / u)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹ * Real.log (1 + a / u) ≤ 2 * Real.pi * Real.sqrt a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  set G : ℝ → ℝ := fun u => 2 * Real.sqrt u * Real.log (u + a) -
    4 * (Real.sqrt u * Real.log (Real.sqrt u)) +
      4 * Real.sqrt a * Real.arctan (Real.sqrt u / Real.sqrt a) with hG
  have hsa := Real.sqrt_pos.mpr ha
  have hc : ContinuousOn G (Icc 0 1) := by
    have h1 : Continuous fun u : ℝ => Real.sqrt u * Real.log (Real.sqrt u) :=
      Real.continuous_mul_log.comp Real.continuous_sqrt
    have h2 : ContinuousOn (fun u : ℝ => Real.log (u + a)) (Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun u hu => by have := hu.1; positivity
    have h3 : Continuous fun u : ℝ => Real.arctan (Real.sqrt u / Real.sqrt a) :=
      Real.continuous_arctan.comp (by fun_prop)
    exact (((continuous_const.mul Real.continuous_sqrt).continuousOn.mul h2).sub
      (h1.continuousOn.const_smul (4 : ℝ))).add (h3.continuousOn.const_smul (4 * Real.sqrt a))
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G ((Real.sqrt u)⁻¹ * Real.log (1 + a / u)) u := by
    intro u hu
    have hu0 := hu.1
    have hsu := Real.sqrt_pos.mpr hu0
    have hs := Real.hasDerivAt_sqrt hu0.ne'
    have h1 : HasDerivAt (fun u : ℝ => Real.log (u + a)) (1 / (u + a)) u :=
      ((hasDerivAt_id u).add_const a).log (show u + a ≠ 0 by positivity)
    have h2 := (Real.hasDerivAt_mul_log hsu.ne').comp u hs
    have h3 := (Real.hasDerivAt_arctan (Real.sqrt u / Real.sqrt a)).comp u
      (hs.div_const (Real.sqrt a))
    refine ((((hs.const_mul 2).mul h1).sub (h2.const_mul 4)).add
      (h3.const_mul (4 * Real.sqrt a))).congr_deriv ?_
    have e1 : 1 + a / u = (u + a) / u := by field_simp
    have e2 : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu0.le
    have e3 : (1 + (Real.sqrt u / Real.sqrt a) ^ 2) = (u + a) / a := by
      rw [div_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt ha.le]; field_simp; ring
    rw [e1, Real.log_div (by positivity) hu0.ne', e2, e3]
    have h5 := Real.sq_sqrt hu0.le
    have h6 := Real.sq_sqrt ha.le
    have h7 : u + a ≠ 0 := by positivity
    set x := Real.sqrt u
    set z := Real.sqrt a
    rw [← h5, ← h6] at h7 ⊢
    field_simp
    ring
  have hi : IntervalIntegrable (fun u => (Real.sqrt u)⁻¹ * Real.log (1 + a / u)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun u hu => ?_
    have hu0 := hu.1
    have : 0 ≤ Real.log (1 + a / u) := Real.log_nonneg (by
      linarith [show 0 ≤ a / u by positivity])
    positivity
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  have h1 := log_le_arctan hsa.le
  rw [Real.sq_sqrt ha.le] at h1
  have h2 := Real.arctan_inv_of_pos hsa
  simp only [hG, Real.sqrt_one, Real.sqrt_zero, Real.log_one, one_div, h2]
  simp
  nlinarith

/-- `∫₀¹ u^{-1/2} min(3, b/u) du ≤ 4 √(3b)`. -/
lemma min_cost {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun u => (Real.sqrt u)⁻¹ * min 3 (b / u)) volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹ * min 3 (b / u) ≤ 4 * Real.sqrt (3 * b) := by
  have base : ∀ v : ℝ, 0 ≤ v → IntervalIntegrable (fun u => (Real.sqrt u)⁻¹) volume 0 v ∧
      ∫ u in (0 : ℝ)..v, (Real.sqrt u)⁻¹ = 2 * Real.sqrt v := by
    intro v hv
    have := ker_integral (a := 1) (s := 0) one_pos hv (by simp)
    simpa using this
  have hm : Measurable fun u : ℝ => (Real.sqrt u)⁻¹ * min 3 (b / u) := by fun_prop
  have hle3 : ∀ u : ℝ, (Real.sqrt u)⁻¹ * min 3 (b / u) ≤ 3 * (Real.sqrt u)⁻¹ := fun u => by
    rw [mul_comm 3]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hint : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      IntervalIntegrable (fun u => (Real.sqrt u)⁻¹ * min 3 (b / u)) volume 0 v := by
    intro v hv _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
    refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mp
      (base v hv).1).const_mul 3) hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_))
    have hu0 := hu.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle3 u
  have hpart : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ∫ u in (0 : ℝ)..v, (Real.sqrt u)⁻¹ * min 3 (b / u) ≤ 6 * Real.sqrt v := by
    intro v hv hv1
    refine (intervalIntegral.integral_mono_on hv (hint v hv hv1)
      ((base v hv).1.const_mul 3) fun u _ => hle3 u).trans ?_
    rw [intervalIntegral.integral_const_mul, (base v hv).2]; linarith
  refine ⟨hint 1 zero_le_one le_rfl, ?_⟩
  have h3b : 0 < 3 * b := by positivity
  rcases le_total 1 (b / 3) with hb3 | hb3
  · refine (hpart 1 zero_le_one le_rfl).trans ?_
    have : (3 : ℝ) ≤ Real.sqrt (3 * b) := Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.sqrt_one]; linarith
  · set v := b / 3 with hv
    have hv0 : 0 < v := by positivity
    have hsv := Real.sqrt_pos.mpr hv0
    have hcont : ContinuousOn (fun u : ℝ => -(2 * b) * (Real.sqrt u)⁻¹) (Icc v 1) :=
      continuousOn_const.mul (Real.continuous_sqrt.continuousOn.inv₀ fun u hu =>
        (Real.sqrt_pos.mpr (hv0.trans_le hu.1)).ne')
    have hder : ∀ u ∈ Ioo v 1, HasDerivAt (fun u : ℝ => -(2 * b) * (Real.sqrt u)⁻¹)
        ((Real.sqrt u)⁻¹ * (b / u)) u := by
      intro u hu
      have hu0 := hv0.trans hu.1
      have hsu := Real.sqrt_pos.mpr hu0
      refine (((Real.hasDerivAt_sqrt hu0.ne').inv hsu.ne').const_mul (-(2 * b))).congr_deriv ?_
      have := Real.sq_sqrt hu0.le
      rw [show b / u = b / Real.sqrt u ^ 2 by rw [this]]
      field_simp
    have hi2 : IntervalIntegrable (fun u : ℝ => (Real.sqrt u)⁻¹ * (b / u)) volume v 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb3]
      refine intervalIntegral.integrableOn_deriv_of_nonneg hcont hder fun u hu => ?_
      have := hv0.trans hu.1
      positivity
    have hi1 : IntervalIntegrable (fun u => (Real.sqrt u)⁻¹ * min 3 (b / u)) volume v 1 :=
      (hint 1 zero_le_one le_rfl).mono_set (by
        rw [uIcc_of_le hb3, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hv0.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint v hv0.le hb3) hi1]
    have h2 : ∫ u in v..1, (Real.sqrt u)⁻¹ * min 3 (b / u) ≤ 2 * b * (Real.sqrt v)⁻¹ := by
      refine (intervalIntegral.integral_mono_on hb3 hi1 hi2 fun u _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb3 hcont hder hi2]
      simp only [Real.sqrt_one, inv_one]; linarith
    have h4 := hpart v hv0.le hb3
    have hs : Real.sqrt (3 * b) = 3 * Real.sqrt v := by
      rw [show 3 * b = 3 ^ 2 * v by rw [hv]; ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hb' : 2 * b * (Real.sqrt v)⁻¹ = 6 * Real.sqrt v := by
      have h5 := Real.sq_sqrt hv0.le
      have : b = 3 * Real.sqrt v ^ 2 := by rw [h5, hv]; ring
      rw [this]; field_simp; ring
    rw [hs]; rw [hb'] at h2; linarith

/-- Mean loss of one step given the two inputs. -/
def meanLoss (l0 p0 p1 A s u : ℝ) : ℝ :=
  1 / 2 * Real.log (1 + l0 / (A * |p0 * u + p1 * s|)) +
    1 / 2 * sqrtError (l0 + p0 * (A * u) + p1 * (A * s))

/-- The explicit constant in the lower bound. -/
def lowConst (l0 p0 : ℝ) : ℝ := (2 * Real.sqrt 24 + Real.pi * Real.sqrt l0) / p0

variable {p0 p1 r l0 A : ℝ} {psi : ℝ → ℝ}

lemma sqrtError_nonneg (m : ℝ) : 0 ≤ sqrtError m := integral_nonneg fun _ => by positivity

lemma lintegral_loss (hl : 0 ≤ l0) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hA : 0 < A) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    ∫⁻ y, ENNReal.ofReal (loss l0 p0 p1 A s u y)
      ∂poissonMeasure (l0 + p0 * (A * u) + p1 * (A * s)).toNNReal =
      ENNReal.ofReal (meanLoss l0 p0 p1 A s u) := by
  have hm : 0 ≤ l0 + p0 * (A * u) + p1 * (A * s) := by positivity
  have hi := (sqrtError_integrable hm).const_mul (1 / 2 : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => loss l0 p0 p1 A s u y)
    ((integrable_const _).add hi)
    (Filter.Eventually.of_forall fun y => loss_nonneg hl hA s u y)]
  congr 1
  unfold loss meanLoss sqrtError
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- **Mean cost of one step.** -/
lemma step_cost (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ u, ENNReal.ofReal (meanLoss l0 p0 p1 A s u) ∂stepK p0 p1 r psi s ≤
      ENNReal.ofReal (1 / 2 + psi 0 / (r * psi 1) * lowConst l0 p0 / Real.sqrt A) := by
  haveI := stepK_markov h h0 h1
  have hr := h.r_pos
  have hp1 := h.pos 1
  have hp0 := h.pos 0
  have hsp := Real.sqrt_pos.mpr h0
  have hsA := Real.sqrt_pos.mpr hA
  set C := psi 0 / (r * psi 1) with hC
  have hC0 : 0 < C := by positivity
  set a := l0 / (A * p0) with ha
  set b := 8 / (A * p0) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 < b := by positivity
  set f : ℝ → ℝ := fun u => 1 / 2 * Real.log (1 + a / u) + 1 / 2 * min 3 (b / u) with hf
  have hfm : Measurable f := by fun_prop
  -- pointwise bound of the mean loss
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1, meanLoss l0 p0 p1 A s u ≤ 1 / 2 + f u := by
    intro u hu
    have hu0 := hu.1
    have hs0 := hs.1
    have hS : p0 * u ≤ p0 * u + p1 * s := by nlinarith [mul_nonneg h1 hs0]
    have hSp : 0 < p0 * u + p1 * s := lt_of_lt_of_le (by positivity) hS
    have hm : A * (p0 * u) ≤ l0 + p0 * (A * u) + p1 * (A * s) := by
      nlinarith [mul_nonneg h1 (mul_nonneg hA.le hs0)]
    have hmp : 0 < A * (p0 * u) := by positivity
    have e1 : Real.log (1 + l0 / (A * |p0 * u + p1 * s|)) ≤ Real.log (1 + a / u) := by
      refine Real.log_le_log (by positivity) ?_
      rw [abs_of_pos hSp, ha, div_div]
      have h9 : A * p0 * u ≤ A * (p0 * u + p1 * s) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS hA.le
      have := div_le_div_of_nonneg_left hl (by positivity : 0 < A * p0 * u) h9
      linarith
    have e2 : sqrtError (l0 + p0 * (A * u) + p1 * (A * s)) ≤ 1 + min 3 (b / u) := by
      refine (sqrtError_le (hmp.trans_le hm)).trans ?_
      have h9 : A * p0 * u ≤ l0 + p0 * (A * u) + p1 * (A * s) := by rw [mul_assoc]; exact hm
      have h10 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8)
        (by positivity : 0 < A * p0 * u) h9
      rw [hb, div_div]
      exact add_le_add le_rfl (min_le_min le_rfl h10)
    unfold meanLoss; simp only [hf]; linarith
  -- density bound
  have hdens : ∀ u ∈ Ioc (0 : ℝ) 1, dens p0 p1 r psi s u ≤
      C * (Real.sqrt p0)⁻¹ * (Real.sqrt u)⁻¹ := by
    intro u hu
    have hu0 := hu.1
    have hsu := Real.sqrt_pos.mpr hu0
    have hx : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    unfold dens
    rw [clip_of_mem hs]
    have h2 : (r * psi s)⁻¹ ≤ (r * psi 1)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (h.one_le h0 h1 hs) hr.le)
    have h3 : (Real.sqrt (p0 * u + p1 * s))⁻¹ ≤ (Real.sqrt p0)⁻¹ * (Real.sqrt u)⁻¹ := by
      rw [← mul_inv, ← Real.sqrt_mul h0.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h1 hs.1]))
    calc _ ≤ (r * psi 1)⁻¹ * (((Real.sqrt p0)⁻¹ * (Real.sqrt u)⁻¹) * psi 0) := by
          have := h.pos u
          have := h.le_zero h0 h1 hx
          gcongr
      _ = _ := by rw [hC]; field_simp
  obtain ⟨il, hl'⟩ := log_cost ha0
  obtain ⟨im, hm'⟩ := min_cost hb0
  have hfi : IntegrableOn (fun u => (Real.sqrt u)⁻¹ * f u) (Ioc 0 1) := by
    have := ((il.const_mul (1 / 2)).add (im.const_mul (1 / 2)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine this.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [hf, Pi.add_apply]; ring
  have hfv : ∫ u in Ioc (0 : ℝ) 1, (Real.sqrt u)⁻¹ * f u ≤
      Real.pi * Real.sqrt a + 2 * Real.sqrt (3 * b) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have e : ∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹ * f u =
        1 / 2 * (∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹ * Real.log (1 + a / u)) +
        1 / 2 * ∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹ * min 3 (b / u) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (il.const_mul _) (im.const_mul _)]
      congr 1; ext u; simp only [hf]; ring
    rw [e]; linarith
  have hfnn : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ f u := fun u hu => by
    have hu0 := hu.1
    have : 0 ≤ Real.log (1 + a / u) := Real.log_nonneg (by
      linarith [show 0 ≤ a / u by positivity])
    have : 0 ≤ min 3 (b / u) := by positivity
    simp only [hf]; positivity
  have hfin : C * (Real.sqrt p0)⁻¹ * (Real.pi * Real.sqrt a + 2 * Real.sqrt (3 * b)) =
      C * lowConst l0 p0 / Real.sqrt A := by
    have e1 : Real.sqrt a = Real.sqrt l0 / (Real.sqrt A * Real.sqrt p0) := by
      rw [ha, Real.sqrt_div hl, Real.sqrt_mul hA.le]
    have e2 : Real.sqrt (3 * b) = Real.sqrt 24 / (Real.sqrt A * Real.sqrt p0) := by
      rw [hb, show 3 * (8 / (A * p0)) = 24 / (A * p0) by ring, Real.sqrt_div (by norm_num),
        Real.sqrt_mul hA.le]
    rw [e1, e2, lowConst]
    have h5 := Real.sq_sqrt h0.le
    conv_rhs => rw [← h5]
    field_simp
    ring
  calc _ ≤ ∫⁻ u, (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (f u)) ∂stepK p0 p1 r psi s := by
        refine lintegral_mono_ae ?_
        filter_upwards [stepK_mem h.cont s] with u hu
        rw [← ENNReal.ofReal_add (by norm_num) (hfnn u hu)]
        exact ENNReal.ofReal_le_ofReal (hpt u hu)
    _ = ENNReal.ofReal (1 / 2) + ∫⁻ u, ENNReal.ofReal (f u) ∂stepK p0 p1 r psi s := by
        rw [lintegral_add_left measurable_const]; simp
    _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (C * lowConst l0 p0 / Real.sqrt A) := by
        gcongr
        rw [lintegral_stepK h.cont s hfm.ennreal_ofReal, ← hfin]
        calc _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
              (C * (Real.sqrt p0)⁻¹ * ((Real.sqrt u)⁻¹ * f u)) := by
              refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
              have hd0 : 0 ≤ dens p0 p1 r psi s u := by
                have := h.pos u; have := h.pos (clip s); unfold dens; positivity
              rw [← ENNReal.ofReal_mul hd0]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hdens u hu) (hfnn u hu)
          _ = ENNReal.ofReal (∫ u in Ioc (0 : ℝ) 1,
              C * (Real.sqrt p0)⁻¹ * ((Real.sqrt u)⁻¹ * f u)) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)]
              refine (ae_restrict_iff' measurableSet_Ioc).mpr
                (Filter.Eventually.of_forall fun u hu => ?_)
              have := hfnn u hu
              simp only [Pi.zero_apply]; positivity
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left hfv (by positivity)
    _ = _ := by
        have : 0 ≤ lowConst l0 p0 := by unfold lowConst; positivity
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
