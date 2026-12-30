import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Channel
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Ramp

/-! # Countable Gaussian mixtures as reference output laws -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

lemma log_normalPdf (z : ℝ) :
    Real.log (normalPdf z) = -(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2 := by
  rw [normalPdf_formula, Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
    (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

lemma integrable_noise_id : Integrable (fun z : ℝ => z) noise := by
  have h : MemLp (id : ℝ → ℝ) 1 noise := memLp_id_gaussianReal 1
  exact memLp_one_iff_integrable.mp h

lemma integral_noise_id : ∫ z, z ∂noise = 0 := by
  simpa using integral_id_gaussianReal (μ := 0) (v := 1)

lemma integrable_noise_sq : Integrable (fun z : ℝ => z ^ 2) noise :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma integrable_noise_quad (a b d : ℝ) :
    Integrable (fun z : ℝ => a + b * z + d * z ^ 2) noise :=
  ((integrable_const a).add (integrable_noise_id.const_mul b)).add (integrable_noise_sq.const_mul d)

lemma integrable_noise_ramp (v : ℝ) : Integrable (fun z : ℝ => max (v + z) 0) noise :=
  ((integrable_const v).add integrable_noise_id).pos_part

/-- The density of the output for atoms `X n` with probabilities `q n`. -/
def mix (q X : ℕ → ℝ) (y : ℝ) : ℝ := ∑' n, q n * normalPdf (y - X n)

variable {q X : ℕ → ℝ}

lemma mix_summable (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (y : ℝ) :
    Summable fun n => q n * normalPdf (y - X n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hq n).le (normalPdf_pos _).le)
    (fun n => mul_le_mul_of_nonneg_left (normalPdf_le _) (hq n).le) (h1.summable.mul_right _)

lemma term_le_mix (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (n : ℕ) (y : ℝ) :
    q n * normalPdf (y - X n) ≤ mix q X y :=
  (mix_summable hq h1 y).le_tsum n fun m _ => mul_nonneg (hq m).le (normalPdf_pos _).le

lemma mix_pos (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (y : ℝ) : 0 < mix q X y :=
  (mul_pos (hq 0) (normalPdf_pos _)).trans_le (term_le_mix hq h1 0 y)

lemma mix_le (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (y : ℝ) : mix q X y ≤ peakDensity := by
  have h := (mix_summable (X := X) hq h1 y).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (normalPdf_le (y - X n)) (hq n).le)
    (h1.summable.mul_right _)
  rwa [tsum_mul_right, h1.tsum_eq, one_mul] at h

lemma mix_continuous (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) : Continuous (mix q X) := by
  refine continuous_tsum (u := fun n => q n * peakDensity)
    (fun n => continuous_const.mul (continuous_normalPdf.comp (continuous_id.sub continuous_const)))
    (h1.summable.mul_right _) fun n y => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hq n).le (normalPdf_pos _).le)]
  exact mul_le_mul_of_nonneg_left (normalPdf_le _) (hq n).le

lemma mix_prob (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) : IsProbabilityMeasure (law (mix q X)) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h2 : ∀ y, ENNReal.ofReal (mix q X y) =
      ∑' n, ENNReal.ofReal (q n * normalPdf (y - X n)) := fun y =>
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hq n).le (normalPdf_pos _).le)
      (mix_summable hq h1 y)
  simp_rw [h2]
  have hmt : ∀ n, AEMeasurable (fun y => ENNReal.ofReal (q n * normalPdf (y - X n))) volume := by
    intro n
    have hmp : Measurable normalPdf := continuous_normalPdf.measurable
    exact Measurable.aemeasurable (by fun_prop)
  rw [lintegral_tsum hmt]
  have h3 : ∀ n, ∫⁻ y, ENNReal.ofReal (q n * normalPdf (y - X n)) = ENNReal.ofReal (q n) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_normalPdf.comp_sub_right _).const_mul _)
      (ae_of_all _ fun y => mul_nonneg (hq n).le (normalPdf_pos _).le), integral_const_mul,
      integral_sub_right_eq_self (fun y => normalPdf y), integral_normalPdf, mul_one]
  simp_rw [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hq n).le) h1.summable, h1.tsum_eq,
    ENNReal.ofReal_one]

lemma log_mix_integrable (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (x : ℝ) :
    Integrable (fun z => Real.log (mix q X (x + z))) noise := by
  let g := fun z : ℝ => Real.log (q 0) + Real.log (normalPdf (x + z - X 0))
  have hg : Integrable g noise := by
    refine (integrable_noise_quad (Real.log (q 0) - Real.log (2 * Real.pi) / 2 - (x - X 0) ^ 2 / 2)
      (-(x - X 0)) (-1 / 2)).congr (ae_of_all _ fun z => ?_)
    simp only [g, log_normalPdf]; ring
  refine Integrable.mono' ((integrable_const |Real.log peakDensity|).add hg.abs) ?_
    (ae_of_all _ fun z => ?_)
  · exact ((mix_continuous hq h1).measurable.comp
      (measurable_const_add x)).log.aestronglyMeasurable
  · have hl : g z ≤ Real.log (mix q X (x + z)) := by
      simp only [g]
      rw [← Real.log_mul (hq 0).ne' (normalPdf_pos _).ne']
      exact Real.log_le_log (mul_pos (hq 0) (normalPdf_pos _)) (term_le_mix hq h1 0 _)
    have hu : Real.log (mix q X (x + z)) ≤ Real.log peakDensity :=
      Real.log_le_log (mix_pos hq h1 _) (mix_le hq h1 _)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (g z), abs_nonneg (Real.log peakDensity)]
    · linarith [le_abs_self (Real.log peakDensity), abs_nonneg (g z)]

/-- Keeping two atoms `X i < X j` that balance at `s` bounds the divergence by a ramp. -/
theorem divergence_mix_le (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) (i j : ℕ) {s : ℝ}
    (hs : (X j - X i) * s = (X j ^ 2 - X i ^ 2) / 2 - (Real.log (q j) - Real.log (q i))) (x : ℝ) :
    divergence (mix q X) x ≤
      -Real.log (q i) + (x - X i) ^ 2 / 2 - (X j - X i) * ramp (x - s) := by
  let F := fun z : ℝ => (-Real.log (q i) + (x - X i) ^ 2 / 2 + (x - X i) * z + 0 * z ^ 2) -
    (X j - X i) * max (x - s + z) 0
  have hF : Integrable F noise :=
    (integrable_noise_quad _ _ _).sub ((integrable_noise_ramp _).const_mul _)
  have hv : ∫ z, F z ∂noise =
      -Real.log (q i) + (x - X i) ^ 2 / 2 - (X j - X i) * ramp (x - s) := by
    have e1 : ∫ z, F z ∂noise =
        ∫ z, (-Real.log (q i) + (x - X i) ^ 2 / 2 + (x - X i) * z + 0 * z ^ 2) ∂noise -
          ∫ z, (X j - X i) * max (x - s + z) 0 ∂noise :=
      integral_sub (integrable_noise_quad _ _ _) ((integrable_noise_ramp _).const_mul _)
    rw [e1, integral_const_mul, integral_ramp]
    congr 1
    have e2 : (fun z : ℝ => -Real.log (q i) + (x - X i) ^ 2 / 2 + (x - X i) * z + 0 * z ^ 2) =
        fun z => (-Real.log (q i) + (x - X i) ^ 2 / 2) + (x - X i) * z := by funext z; ring
    rw [e2, integral_add (integrable_const _) (integrable_noise_id.const_mul _),
      integral_const_mul, integral_noise_id]
    simp
  rw [← hv]
  refine integral_mono (integrable_log_normalPdf.sub (log_mix_integrable hq h1 x)) hF fun z => ?_
  have hterm : ∀ n, Real.log (q n) + Real.log (normalPdf (x + z - X n)) ≤
      Real.log (mix q X (x + z)) := fun n => by
    rw [← Real.log_mul (hq n).ne' (normalPdf_pos _).ne']
    exact Real.log_le_log (mul_pos (hq n) (normalPdf_pos _)) (term_le_mix hq h1 n _)
  have hi := hterm i
  have hj := hterm j
  simp only [log_normalPdf] at hi hj
  simp only [F, log_normalPdf]
  rcases le_total (x - s + z) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- Affine bounds on the divergence to a mixture bound capacity. -/
theorem capacityOn_le_mix (hq : ∀ n, 0 < q n) (h1 : HasSum q 1) {S : Set ℝ} (hS : S ⊆ Ici 0)
    {m a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (h : ∀ x ∈ S, divergence (mix q X) x ≤ a + l * x) :
    capacityOn S m ≤ ENNReal.ofReal (a + l * m) := by
  have := mix_prob (X := X) hq h1
  refine capacityOn_le_of_affine hS ha hl (law (mix q X)) fun x hx => ?_
  rw [klDiv_gaussian_law (mix_continuous hq h1).measurable (mix_pos hq h1) x
    (log_mix_integrable hq h1 x)]
  exact ENNReal.ofReal_le_ofReal (h x hx)

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
