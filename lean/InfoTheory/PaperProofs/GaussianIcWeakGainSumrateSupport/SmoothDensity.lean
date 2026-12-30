import InfoTheory.Bridge.GaussianConverse
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Gaussian-smoothed laws of arbitrary finite-second-moment vectors

`out μ t` is the law of `U + √t Z` for `U ∼ μ` on `ℝⁿ` and an independent standard Gaussian `Z`,
`dens μ t` is its density and `H μ t` its differential entropy in nats.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge
open scoped ENNReal NNReal

/-- Real `n`-vectors. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- Squared Euclidean norm. -/
def sqn (x : Vec n) : ℝ := ∑ i, x i ^ 2

lemma sqn_nonneg (x : Vec n) : 0 ≤ sqn x := Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop] lemma continuous_sqn : Continuous (sqn (n := n)) := by unfold sqn; fun_prop

@[fun_prop] lemma measurable_sqn : Measurable (sqn (n := n)) := continuous_sqn.measurable

lemma sqn_add_le (x y : Vec n) : sqn (x + y) ≤ 2 * sqn x + 2 * sqn y := by
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x i - y i)]

lemma sqn_neg (x : Vec n) : sqn (-x) = sqn x := by simp [sqn]

lemma sqn_sub_le (x y : Vec n) : sqn (x - y) ≤ 2 * sqn x + 2 * sqn y := by
  rw [sub_eq_add_neg, ← sqn_neg y]; exact sqn_add_le x (-y)

lemma sqn_smul (c : ℝ) (x : Vec n) : sqn (c • x) = c ^ 2 * sqn x := by
  simp [sqn, mul_pow, Finset.mul_sum]

/-- Density of `N(0, t I)`. -/
def gd (t : ℝ) (z : Vec n) : ℝ := ∏ i, gaussianPdf1D t (z i)

/-- Logarithm of the peak of the density of `N(0, t I)`. -/
def pk (n : ℕ) (t : ℝ) : ℝ := -((n : ℝ) / 2 * log (2 * π * t))

lemma gd_eq {t : ℝ} (ht : 0 < t) (z : Vec n) : gd t z = exp (pk n t - sqn z / (2 * t)) := by
  have h2 : 0 < 2 * π * t := by positivity
  have h (x : ℝ) : gaussianPdf1D t x = exp (-(1 / 2 * log (2 * π * t)) + -(x ^ 2) / (2 * t)) := by
    rw [gaussianPdf1D, exp_add, one_div, sqrt_eq_rpow, ← rpow_neg h2.le, rpow_def_of_pos h2]
    ring_nf
  unfold gd pk sqn
  simp_rw [h]
  rw [← exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [neg_div]
  ring

lemma gd_pos {t : ℝ} (ht : 0 < t) (z : Vec n) : 0 < gd t z := by rw [gd_eq ht]; exact exp_pos _

lemma gd_le {t : ℝ} (ht : 0 < t) (z : Vec n) : gd t z ≤ exp (pk n t) := by
  rw [gd_eq ht]
  have : 0 ≤ sqn z / (2 * t) := div_nonneg (sqn_nonneg z) (by positivity)
  exact exp_le_exp.mpr (by linarith)

lemma continuous_gd (t : ℝ) : Continuous (gd (n := n) t) := by
  unfold gd gaussianPdf1D; fun_prop

@[fun_prop] lemma measurable_gd (t : ℝ) : Measurable (gd (n := n) t) := (continuous_gd t).measurable

lemma noise_eq {t : ℝ} (ht : 0 < t) :
    awgnNoise n t = volume.withDensity fun z => ENNReal.ofReal (gd t z) :=
  awgnNoise_eq_withDensity_gaussianPdf1D ht

/-- Law of `U + √t Z`. -/
def out (μ : Measure (Vec n)) (t : ℝ) : Measure (Vec n) := μ ∗ awgnNoise n t

instance (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (t : ℝ) : IsProbabilityMeasure (out μ t) := by
  unfold out; infer_instance

/-- Density of `U + √t Z`. -/
def dens (μ : Measure (Vec n)) (t : ℝ) (y : Vec n) : ℝ := ∫ x, gd t (y - x) ∂μ

/-- Differential entropy, in nats, of `U + √t Z` for `U ∼ μ`. -/
def H (μ : Measure (Vec n)) (t : ℝ) : ℝ := -∫ y, log (dens μ t y) ∂(out μ t)

variable {μ ν : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma integrable_gd {t : ℝ} (ht : 0 < t) (y : Vec n) : Integrable (fun x => gd t (y - x)) μ :=
  Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable (exp (pk n t))
    (ae_of_all _ fun x => by rw [norm_of_nonneg (gd_pos ht _).le]; exact gd_le ht _)

@[fun_prop] lemma measurable_dens (t : ℝ) : Measurable (dens μ t) := by
  have h : StronglyMeasurable (Function.uncurry fun (y x : Vec n) => gd t (y - x)) :=
    Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop)
  exact h.integral_prod_right.measurable

lemma dens_le {t : ℝ} (ht : 0 < t) (y : Vec n) : dens μ t y ≤ exp (pk n t) := by
  refine (integral_mono (integrable_gd ht y) (integrable_const _) fun x => gd_le ht _).trans ?_
  simp

lemma dens_ge {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) (y : Vec n) :
    exp (pk n t - (sqn y + ∫ x, sqn x ∂μ) / t) ≤ dens μ t y := by
  have hi : Integrable (fun x => pk n t - sqn (y - x) / (2 * t)) μ := by
    refine (integrable_const _).sub (Integrable.div_const ?_ _)
    refine Integrable.mono' (f := fun x => sqn (y - x)) ((integrable_const (2 * sqn y)).add (h.const_mul 2))
      (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_of_nonneg (sqn_nonneg _)]
    exact sqn_sub_le y x
  have hj := convexOn_exp.map_integral_le (μ := μ) continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun x => Set.mem_univ (pk n t - sqn (y - x) / (2 * t))) hi
    ((integrable_gd ht y).congr (ae_of_all _ fun x => gd_eq ht _))
  have he : (∫ x, exp (pk n t - sqn (y - x) / (2 * t)) ∂μ) = dens μ t y :=
    integral_congr_ae (ae_of_all _ fun x => (gd_eq ht _).symm)
  rw [he] at hj
  refine le_trans (exp_le_exp.mpr ?_) hj
  have hc : Integrable (fun x => pk n t - (sqn y + sqn x) / t) μ :=
    (integrable_const _).sub (((integrable_const _).add h).div_const _)
  have h1 : ∫ x, (pk n t - (sqn y + sqn x) / t) ∂μ = pk n t - (sqn y + ∫ x, sqn x ∂μ) / t := by
    have hd : Integrable (fun x => (sqn y + sqn x) / t) μ :=
      ((integrable_const (sqn y)).add h).div_const t
    rw [integral_sub (integrable_const _) hd, integral_div, integral_add (integrable_const _) h]
    simp
  rw [← h1]
  refine integral_mono hc hi fun x => ?_
  have : sqn (y - x) / (2 * t) ≤ (sqn y + sqn x) / t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith [sqn_sub_le y x]
  simp only
  linarith

lemma dens_pos {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) (y : Vec n) : 0 < dens μ t y :=
  (exp_pos _).trans_le (dens_ge ht h y)

/-- Positive measurable densities whose logarithm grows at most quadratically. -/
structure Nice (q : Vec n → ℝ) : Prop where
  meas : Measurable q
  pos : ∀ y, 0 < q y
  bound : ∃ C, ∀ y, |log (q y)| ≤ C * (1 + sqn y)

lemma dens_nice {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) : Nice (dens μ t) := by
  refine ⟨by fun_prop, dens_pos ht h, ?_⟩
  set m := ∫ x, sqn x ∂μ
  have hm : 0 ≤ m := integral_nonneg sqn_nonneg
  refine ⟨|pk n t| + (1 + m) / t, fun y => ?_⟩
  have hy := sqn_nonneg y
  have h1 : log (dens μ t y) ≤ pk n t := by
    rw [log_le_iff_le_exp (dens_pos ht h y)]; exact dens_le ht y
  have h2 : pk n t - (sqn y + m) / t ≤ log (dens μ t y) := by
    rw [le_log_iff_exp_le (dens_pos ht h y)]; exact dens_ge ht h y
  have h3 : (sqn y + m) / t ≤ (1 + m) / t * (1 + sqn y) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) ht.le
  have h4 : |pk n t| ≤ |pk n t| * (1 + sqn y) := by nlinarith [abs_nonneg (pk n t)]
  have h5 : 0 ≤ (1 + m) / t * (1 + sqn y) := by positivity
  rw [abs_le, add_mul]
  constructor
  · linarith [neg_abs_le (pk n t)]
  · linarith [le_abs_self (pk n t)]

lemma Nice.integrable {q : Vec n → ℝ} (hq : Nice q) {P : Measure (Vec n)} [IsProbabilityMeasure P]
    (h : Integrable sqn P) : Integrable (fun y => log (q y)) P := by
  obtain ⟨C, hC⟩ := hq.bound
  exact Integrable.mono' (((integrable_const (1 : ℝ)).add h).const_mul C)
    (hq.meas.log).aestronglyMeasurable (ae_of_all _ fun y => hC y)

lemma noise_sqn (t : ℝ) : Integrable sqn (awgnNoise n t) := by
  unfold sqn
  exact integrable_finsetSum _ fun i _ => integrable_sq_coord_awgnNoise t i

lemma conv_sqn (h : Integrable sqn μ) (k : Integrable sqn ν) : Integrable sqn (μ ∗ ν) := by
  unfold Measure.conv
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine Integrable.mono' (((h.comp_fst ν).const_mul 2).add ((k.comp_snd μ).const_mul 2))
    (by fun_prop) (ae_of_all _ fun p => ?_)
  simp only [Function.comp]
  rw [norm_of_nonneg (sqn_nonneg _)]
  exact sqn_add_le _ _

lemma out_sqn (h : Integrable sqn μ) (t : ℝ) : Integrable sqn (out μ t) := conv_sqn h (noise_sqn t)

lemma ofReal_dens {t : ℝ} (ht : 0 < t) (y : Vec n) :
    ENNReal.ofReal (dens μ t y) = ∫⁻ x, ENNReal.ofReal (gd t (y - x)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_gd ht y) (ae_of_all _ fun _ => (gd_pos ht _).le)

lemma out_eq {t : ℝ} (ht : 0 < t) :
    out μ t = volume.withDensity fun y => ENNReal.ofReal (dens μ t y) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [out, Measure.lintegral_conv hf, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  have h1 (x : Vec n) : ∫⁻ z, f (x + z) ∂(awgnNoise n t) =
      ∫⁻ y, ENNReal.ofReal (gd t (y - x)) * f y := by
    rw [noise_eq ht, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_add_left_eq_self _ (-x)]
    refine lintegral_congr fun y => ?_
    simp [sub_eq_add_neg, add_comm]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const _ (by fun_prop), Pi.mul_apply, ofReal_dens ht]

lemma noise_conv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    awgnNoise n s ∗ awgnNoise n t = awgnNoise n (s + t) := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => (gaussianReal 0 s.toNNReal).prod
    (gaussianReal 0 t.toNNReal)) (f := fun _ (p : ℝ × ℝ) => p.1 + p.2) (fun _ => by fun_prop)
  unfold awgnNoise Measure.conv
  have e := (measurePreserving_arrowProdEquivProdArrow n (gaussianReal 0 s.toNNReal)
    (gaussianReal 0 t.toNNReal)).map_eq
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  have g : Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
      ((gaussianReal 0 s.toNNReal).prod (gaussianReal 0 t.toNNReal)) =
      gaussianReal 0 (s + t).toNNReal := by
    change gaussianReal 0 s.toNNReal ∗ gaussianReal 0 t.toNNReal = _
    rw [gaussianReal_conv_gaussianReal, Real.toNNReal_add hs ht, add_zero]
  rw [show (fun _ : Fin n => gaussianReal 0 (s + t).toNNReal) = fun _ => Measure.map
    (fun p : ℝ × ℝ => p.1 + p.2) ((gaussianReal 0 s.toNNReal).prod (gaussianReal 0 t.toNNReal))
    from funext fun _ => g.symm, ← h]
  rfl

lemma out_noise {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    out μ s ∗ awgnNoise n t = out μ (s + t) := by
  rw [out, Measure.conv_assoc, noise_conv hs ht, out]

lemma conv_out (t : ℝ) : μ ∗ out ν t = out (μ ∗ ν) t := by
  unfold out; rw [Measure.conv_assoc]

lemma out_conv_out {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    out μ s ∗ out ν t = out (μ ∗ ν) (s + t) := by
  unfold out
  rw [← noise_conv hs ht, Measure.conv_assoc μ, ← Measure.conv_assoc (awgnNoise n s),
    Measure.conv_comm (awgnNoise n s) ν, Measure.conv_assoc ν, Measure.conv_assoc μ]

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
