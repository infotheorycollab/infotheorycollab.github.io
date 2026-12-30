import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.PerronShape
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Poisson
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! One step of the capacity lower bound: the Markov input kernel, the Gaussian test density in
the square-root coordinate, and the cost of one step. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Transition density of the input chain. -/
def dens (p0 p1 r : ℝ) (psi : ℝ → ℝ) (s u : ℝ) : ℝ :=
  (r * psi (clip s))⁻¹ * ((Real.sqrt (p0 * u + p1 * clip s))⁻¹ * psi u)

variable {p0 p1 r l0 A : ℝ} {psi : ℝ → ℝ}

lemma measurable_dens (hc : Continuous psi) :
    Measurable (Function.uncurry fun s u => ENNReal.ofReal (dens p0 p1 r psi s u)) := by
  have h1 := hc.measurable
  have h2 := continuous_clip.measurable
  unfold dens Function.uncurry
  fun_prop

/-- The Markov kernel of the input chain on `[0,1]`. -/
def stepK (p0 p1 r : ℝ) (psi : ℝ → ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume.restrict (Ioc (0 : ℝ) 1)))
    fun s u => ENNReal.ofReal (dens p0 p1 r psi s u)

lemma lintegral_stepK (hc : Continuous psi) (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂stepK p0 p1 r psi s =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (dens p0 p1 r psi s u) * g u := by
  unfold stepK
  rw [Kernel.lintegral_withDensity _ (measurable_dens hc) s hg, Kernel.const_apply]

lemma stepK_markov (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    IsMarkovKernel (stepK p0 p1 r psi) := by
  refine ⟨fun s => ⟨?_⟩⟩
  have hs := clip_mem s
  have hp := h.pos (clip s)
  have hr := h.r_pos
  obtain ⟨B, hB⟩ := h.bdd
  have hi := ker_mul_integrable h0 h1 hs.1 h.cont.measurable hB
  rw [← lintegral_one, lintegral_stepK h.cont s measurable_const]
  simp only [mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · unfold dens
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    have := h.eig (clip s) hs
    unfold Kop at this
    rw [this, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul _
  · refine Filter.Eventually.of_forall fun u => ?_
    have := h.pos u
    unfold dens; positivity

lemma stepK_mem (hc : Continuous psi) (s : ℝ) :
    ∀ᵐ u ∂stepK p0 p1 r psi s, u ∈ Ioc (0 : ℝ) 1 := by
  unfold stepK
  rw [Kernel.withDensity_apply _ (measurable_dens hc), Kernel.const_apply]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- The Gaussian density in the coordinate `v = 2√(a u + b)` integrates to at most one. -/
lemma gauss_change {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (m : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (a / Real.sqrt (a * u + b)) *
      gaussianPDF m 1 (2 * Real.sqrt (a * u + b)) ≤ 1 := by
  have hpos : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < a * u + b := fun u hu => by nlinarith [mul_pos ha hu.1]
  have hd : ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (fun u => 2 * Real.sqrt (a * u + b))
      (a / Real.sqrt (a * u + b)) (Ioc 0 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => a * u + b) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).add_const b
    refine (((h1.sqrt (hpos u hu).ne').const_mul 2).congr_deriv ?_).hasDerivWithinAt
    have := Real.sqrt_pos.mpr (hpos u hu)
    field_simp
  have hinj : InjOn (fun u => 2 * Real.sqrt (a * u + b)) (Ioc 0 1) := by
    intro u hu v hv huv
    have h2 : Real.sqrt (a * u + b) = Real.sqrt (a * v + b) := by simpa using huv
    rw [Real.sqrt_inj (hpos u hu).le (hpos v hv).le] at h2
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hd hinj
    (gaussianPDF m 1)
  calc _ = ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal |a / Real.sqrt (a * u + b)| *
        gaussianPDF m 1 (2 * Real.sqrt (a * u + b)) := by
        refine lintegral_congr fun u => ?_
        rw [abs_of_nonneg (by positivity)]
    _ = _ := h.symm
    _ ≤ ∫⁻ x, gaussianPDF m 1 x := setLIntegral_le_lintegral _ _
    _ = 1 := lintegral_gaussianPDF_eq_one m one_ne_zero

/-- The gain of one step, `(1/2) log A + log (p0 ρ) - (1/2) log (2π)`. -/
def gain (p0 r A : ℝ) : ℝ :=
  1 / 2 * Real.log A + Real.log (p0 * r) - 1 / 2 * Real.log (2 * Real.pi)

/-- The loss of one step. -/
def loss (l0 p0 p1 A s u : ℝ) (y : ℕ) : ℝ :=
  1 / 2 * Real.log (1 + l0 / (A * |p0 * u + p1 * s|)) +
    1 / 2 * (2 * Real.sqrt y - 2 * Real.sqrt (l0 + p0 * (A * u) + p1 * (A * s))) ^ 2

lemma loss_nonneg (hl : 0 ≤ l0) (hA : 0 < A) (s u : ℝ) (y : ℕ) : 0 ≤ loss l0 p0 p1 A s u y := by
  have : 0 ≤ Real.log (1 + l0 / (A * |p0 * u + p1 * s|)) :=
    Real.log_nonneg (by linarith [show 0 ≤ l0 / (A * |p0 * u + p1 * s|) by positivity])
  unfold loss; positivity

lemma exp_half_log {x : ℝ} (hx : 0 < x) : Real.exp (1 / 2 * Real.log x) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

lemma step_identity (h0 : 0 < p0) (hr : 0 < r) (hl : 0 ≤ l0) (hA : 0 < A) {s u : ℝ}
    (hS : 0 < p0 * u + p1 * s) (y : ℕ) :
    r⁻¹ * (Real.sqrt (p0 * u + p1 * s))⁻¹ * Real.exp (gain p0 r A - loss l0 p0 p1 A s u y) =
      (A * p0) / Real.sqrt ((A * p0) * u + (l0 + A * p1 * s)) *
        gaussianPDFReal (2 * Real.sqrt y) 1 (2 * Real.sqrt ((A * p0) * u + (l0 + A * p1 * s))) := by
  set S := p0 * u + p1 * s with hSdef
  have hm : (A * p0) * u + (l0 + A * p1 * s) = A * S * (1 + l0 / (A * S)) := by
    have : A * S ≠ 0 := by positivity
    field_simp; rw [hSdef]; ring
  have hm' : l0 + p0 * (A * u) + p1 * (A * s) = (A * p0) * u + (l0 + A * p1 * s) := by ring
  have hq : 0 < 1 + l0 / (A * S) := by positivity
  have hpi := Real.pi_pos
  unfold gain loss gaussianPDFReal
  rw [hm', abs_of_pos hS]
  set v := Real.sqrt ((A * p0) * u + (l0 + A * p1 * s)) with hv
  have hve : v = Real.sqrt A * Real.sqrt S * Real.sqrt (1 + l0 / (A * S)) := by
    rw [hv, hm, Real.sqrt_mul (by positivity), Real.sqrt_mul hA.le]
  have e : 1 / 2 * Real.log A + Real.log (p0 * r) - 1 / 2 * Real.log (2 * Real.pi) -
      (1 / 2 * Real.log (1 + l0 / (A * S)) + 1 / 2 * (2 * Real.sqrt y - 2 * v) ^ 2) =
      1 / 2 * Real.log A + Real.log (p0 * r) + -(1 / 2 * Real.log (2 * Real.pi)) +
        -(1 / 2 * Real.log (1 + l0 / (A * S))) + -(2 * v - 2 * Real.sqrt y) ^ 2 / (2 * 1) := by ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    exp_half_log hA, exp_half_log (by positivity), exp_half_log hq, Real.exp_log (by positivity),
    hve]
  have h1 := Real.sqrt_pos.mpr hA
  have h2 := Real.sqrt_pos.mpr hS
  have h3 := Real.sqrt_pos.mpr hq
  have h4 := Real.sqrt_pos.mpr (show 0 < 2 * Real.pi by positivity)
  have h5 := Real.sq_sqrt hA.le
  simp only [NNReal.coe_one, mul_one]
  field_simp
  rw [h5]

/-- **One step of the test-channel bound.** -/
lemma step_test (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hFb : ∀ u ∈ Ioc (0 : ℝ) 1, F u ≤ ENNReal.ofReal (psi 0 / psi u)) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (gain p0 r A - loss l0 p0 p1 A s u y)) * F u
      ∂stepK p0 p1 r psi s ≤ ENNReal.ofReal (psi 0 / psi s) := by
  have hr := h.r_pos
  have hps := h.pos s
  have hp0 := h.pos 0
  have hmeas : Measurable fun u =>
      ENNReal.ofReal (Real.exp (gain p0 r A - loss l0 p0 p1 A s u y)) := by
    unfold loss; fun_prop
  rw [lintegral_stepK h.cont s (g := fun u =>
    ENNReal.ofReal (Real.exp (gain p0 r A - loss l0 p0 p1 A s u y)) * F u) (hmeas.mul hF)]
  have hb : 0 ≤ l0 + A * p1 * s := by have := hs.1; positivity
  calc _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (psi 0 / psi s) *
        (ENNReal.ofReal ((A * p0) / Real.sqrt ((A * p0) * u + (l0 + A * p1 * s))) *
          gaussianPDF (2 * Real.sqrt y) 1
            (2 * Real.sqrt ((A * p0) * u + (l0 + A * p1 * s)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        have hS : 0 < p0 * u + p1 * s := by nlinarith [mul_pos h0 hu.1, mul_nonneg h1 hs.1]
        have hpu := h.pos u
        have hdens : 0 ≤ dens p0 p1 r psi s u := by
          have := h.pos (clip s)
          unfold dens; positivity
        have hstep : ENNReal.ofReal (dens p0 p1 r psi s u) *
            (ENNReal.ofReal (Real.exp (gain p0 r A - loss l0 p0 p1 A s u y)) * F u) ≤
            ENNReal.ofReal (dens p0 p1 r psi s u) *
            (ENNReal.ofReal (Real.exp (gain p0 r A - loss l0 p0 p1 A s u y)) *
              ENNReal.ofReal (psi 0 / psi u)) := by
          gcongr; exact hFb u hu
        refine hstep.trans ?_
        unfold gaussianPDF
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hdens,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← step_identity h0 hr hl hA hS y]
        refine le_of_eq (congrArg _ ?_)
        unfold dens
        rw [clip_of_mem hs]
        field_simp
    _ ≤ ENNReal.ofReal (psi 0 / psi s) * 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact gauss_change (by positivity) hb _
    _ = _ := mul_one _

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
