import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.EntropyCalculus

/-!
# Scaling, degradedness and Gaussian maximum entropy for smoothed laws
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory
open scoped ENNReal NNReal

variable {n : ℕ} {μ ν μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Law of `c X`. -/
def scl (c : ℝ) (μ : Measure (Vec n)) : Measure (Vec n) := μ.map fun x => c • x

instance (c : ℝ) : IsProbabilityMeasure (scl c μ) := by unfold scl; infer_instance

lemma scl_sqn (c : ℝ) (h : Integrable sqn μ) : Integrable sqn (scl c μ) := by
  unfold scl
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (h.const_mul (c ^ 2)).congr (ae_of_all _ fun x => (sqn_smul c x).symm)

lemma scl_second (c : ℝ) : ∫ x, sqn x ∂(scl c μ) = c ^ 2 * ∫ x, sqn x ∂μ := by
  unfold scl
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [sqn_smul]

lemma scl_scl (c d : ℝ) : scl c (scl d μ) = scl (c * d) μ := by
  unfold scl
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp [mul_smul]

lemma scl_one : scl 1 μ = μ := by simp [scl]

lemma scl_conv (c : ℝ) : scl c (μ ∗ ν) = scl c μ ∗ scl c ν := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  unfold scl
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_conv (by fun_prop),
    Measure.lintegral_conv hf, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp

lemma scl_out (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : scl c (out μ t) = out (scl c μ) (c ^ 2 * t) := by
  unfold out
  rw [scl_conv, scl, scl, noise_scale c ht]

lemma pk_scale {c t : ℝ} (hc : c ≠ 0) (ht : 0 < t) :
    pk n (c ^ 2 * t) = pk n t - n * log |c| := by
  have hc2 : 0 < c ^ 2 := by positivity
  unfold pk
  rw [show 2 * π * (c ^ 2 * t) = c ^ 2 * (2 * π * t) by ring,
    log_mul hc2.ne' (by positivity), ← sq_abs, log_pow]
  push_cast; ring

lemma dens_scale {c t : ℝ} (hc : c ≠ 0) (ht : 0 < t) (y : Vec n) :
    dens (scl c μ) (c ^ 2 * t) (c • y) = exp (-(n * log |c|)) * dens μ t y := by
  have hc2 : 0 < c ^ 2 := by positivity
  unfold dens scl
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [gd_eq (mul_pos hc2 ht), gd_eq ht, ← exp_add, pk_scale hc ht, ← smul_sub, sqn_smul]
  congr 1
  field_simp
  ring

/-- `h(cX + |c|√t Z) = h(X + √t Z) + n log |c|`. -/
theorem H_scale {c t : ℝ} (hc : c ≠ 0) (ht : 0 < t) (h : Integrable sqn μ) :
    H (scl c μ) (c ^ 2 * t) = H μ t + n * log |c| := by
  unfold H
  rw [← scl_out c ht.le]
  conv_lhs => rw [scl]
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [dens_scale hc ht, log_mul (exp_pos _).ne' (dens_pos ht h _).ne', log_exp]
  rw [integral_add (integrable_const _) ((dens_nice ht h).integrable (out_sqn h t))]
  simp

lemma HasDens.ae_unique {Ω : Type*} [MeasurableSpace Ω] {ρ P : Measure Ω} [SigmaFinite ρ]
    [IsProbabilityMeasure P] {p q : Ω → ℝ} (hp : HasDens ρ P p) (hq : HasDens ρ P q) :
    p =ᵐ[P] q := by
  have hm := hp.meas
  have hn := hq.meas
  have fin : ∫⁻ ω, ENNReal.ofReal (p ω) ∂ρ ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hp.eq]
    simp
  have h := (withDensity_eq_iff (by fun_prop) (by fun_prop) fin).mp (hp.eq.symm.trans hq.eq)
  have ac : P ≪ ρ := by rw [hp.eq]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [ac.ae_le h] with ω hω
  exact (ENNReal.ofReal_eq_ofReal_iff (hp.pos ω).le (hq.pos ω).le).mp hω

/-- The entropy only depends on the law. -/
lemma H_congr {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : Integrable sqn μ) (k : Integrable sqn ν)
    (e : out μ s = out ν t) : H μ s = H ν t := by
  have dt := out_dens ht k
  rw [← e] at dt
  have a := (out_dens hs h).ae_unique dt
  unfold H
  have c : ∫ y, log (dens μ s y) ∂(out μ s) = ∫ y, log (dens ν t y) ∂(out μ s) :=
    integral_congr_ae (a.mono fun y hy => by simp only [hy])
  rw [← e, c]

lemma H_out {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (h : Integrable sqn μ) :
    H (out μ s) t = H μ (s + t) :=
  H_congr ht (by positivity) (out_sqn h s) h (out_noise hs ht.le)

lemma coord_int (h : Integrable sqn μ) (i : Fin n) : Integrable (fun x : Vec n => x i) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h)
    (measurable_pi_apply i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 : x i ^ 2 ≤ sqn x := Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i), abs_nonneg (x i)]

/-- Mean vector. -/
def mean (μ : Measure (Vec n)) : Vec n := fun i => ∫ x, x i ∂μ

/-- Trace of the covariance matrix. -/
def trCov (μ : Measure (Vec n)) : ℝ := ∫ x, sqn (x - mean μ) ∂μ

lemma trCov_nonneg : 0 ≤ trCov μ := integral_nonneg fun _ => sqn_nonneg _

lemma sqn_sub_int (h : Integrable sqn μ) (m : Vec n) : Integrable (fun x => sqn (x - m)) μ := by
  refine Integrable.mono' ((h.const_mul 2).add (integrable_const (2 * sqn m))) (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (sqn_nonneg _)]
  exact sqn_sub_le x m

lemma sqn_add (x y : Vec n) : sqn (x + y) = sqn x + sqn y + 2 * ∑ i, x i * y i := by
  unfold sqn
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- `E‖X - m‖² = tr Cov X + ‖E X - m‖²`. -/
lemma second_shift (h : Integrable sqn μ) (m : Vec n) :
    ∫ x, sqn (x - m) ∂μ = trCov μ + sqn (mean μ - m) := by
  have e (x : Vec n) : sqn (x - m) = sqn (x - mean μ) + sqn (mean μ - m) +
      2 * ∑ i, (x i - mean μ i) * (mean μ i - m i) := by
    rw [show x - m = (x - mean μ) + (mean μ - m) by abel, sqn_add]; rfl
  have ii (i : Fin n) : Integrable (fun x : Vec n => (x i - mean μ i) * (mean μ i - m i)) μ :=
    ((coord_int h i).sub (integrable_const _)).mul_const _
  have z (i : Fin n) : ∫ x : Vec n, (x i - mean μ i) * (mean μ i - m i) ∂μ = 0 := by
    rw [integral_mul_const, integral_sub (coord_int h i) (integrable_const _),
      show ∫ x : Vec n, x i ∂μ = mean μ i from rfl]
    simp
  have E : ∫ x, sqn (x - m) ∂μ = ∫ x, (sqn (x - mean μ) + sqn (mean μ - m) +
      2 * ∑ i, (x i - mean μ i) * (mean μ i - m i)) ∂μ := integral_congr_ae (ae_of_all _ e)
  have a : Integrable (fun x : Vec n => sqn (x - mean μ) + sqn (mean μ - m)) μ :=
    (sqn_sub_int h _).add (integrable_const _)
  rw [E, integral_add a ((integrable_finsetSum _ fun i _ => ii i).const_mul 2),
    integral_add (sqn_sub_int h _) (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun i _ => ii i]
  simp [z, trCov]

lemma trCov_le (h : Integrable sqn μ) : trCov μ ≤ ∫ x, sqn x ∂μ := by
  have k := second_shift h 0
  simp only [sub_zero] at k
  linarith [sqn_nonneg (mean μ)]

lemma mean_conv (h : Integrable sqn μ) (k : Integrable sqn ν) :
    mean (μ ∗ ν) = mean μ + mean ν := by
  funext i
  unfold mean Measure.conv
  rw [integral_map (φ := fun x : Vec n × Vec n => x.1 + x.2) (f := fun x : Vec n => x i)
    (by fun_prop) (measurable_pi_apply i).aestronglyMeasurable]
  simp only [Pi.add_apply]
  rw [integral_add ((coord_int h i).comp_fst ν) ((coord_int k i).comp_snd μ),
    integral_fun_fst (fun x : Vec n => x i), integral_fun_snd (fun x : Vec n => x i)]
  simp

lemma trCov_conv (h : Integrable sqn μ) (k : Integrable sqn ν) :
    trCov (μ ∗ ν) = trCov μ + trCov ν := by
  unfold trCov
  rw [mean_conv h k]
  unfold Measure.conv
  rw [integral_map (by fun_prop) (by fun_prop)]
  have e (p : Vec n × Vec n) : sqn (p.1 + p.2 - (mean μ + mean ν)) =
      sqn (p.1 - mean μ) + sqn (p.2 - mean ν) +
      2 * ∑ i, (p.1 i - mean μ i) * (p.2 i - mean ν i) := by
    rw [show p.1 + p.2 - (mean μ + mean ν) = (p.1 - mean μ) + (p.2 - mean ν) by abel, sqn_add]
    rfl
  have ii (i : Fin n) : Integrable (fun p : Vec n × Vec n =>
      (p.1 i - mean μ i) * (p.2 i - mean ν i)) (μ.prod ν) :=
    ((coord_int h i).sub (integrable_const _)).mul_prod ((coord_int k i).sub (integrable_const _))
  have z (i : Fin n) : ∫ p : Vec n × Vec n, (p.1 i - mean μ i) * (p.2 i - mean ν i) ∂(μ.prod ν)
      = 0 := by
    rw [integral_prod_mul (fun x : Vec n => x i - mean μ i) (fun x : Vec n => x i - mean ν i),
      integral_sub (coord_int h i) (integrable_const _),
      show ∫ x : Vec n, x i ∂μ = mean μ i from rfl]
    simp
  simp_rw [e]
  have a := (sqn_sub_int h (mean μ)).comp_fst ν
  have b := (sqn_sub_int k (mean ν)).comp_snd μ
  have ab : Integrable (fun p : Vec n × Vec n => sqn (p.1 - mean μ) + sqn (p.2 - mean ν))
    (μ.prod ν) := a.add b
  rw [integral_add ab ((integrable_finsetSum _ fun i _ => ii i).const_mul 2),
    integral_add a b, integral_const_mul, integral_finsetSum _ fun i _ => ii i,
    integral_fun_fst (fun x : Vec n => sqn (x - mean μ)),
    integral_fun_snd (fun x : Vec n => sqn (x - mean ν))]
  simp [z]

lemma trCov_noise {t : ℝ} (ht : 0 ≤ t) : trCov (awgnNoise n t) = n * t := by
  have m : mean (awgnNoise n t) = 0 := by
    funext i
    unfold mean awgnNoise
    rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 t.toNNReal) (f := fun x => x)
      (by fun_prop)]
    simp [integral_id_gaussianReal]
  unfold trCov
  rw [m]
  simp [noise_second ht]

/-- Gaussian maximum entropy under a trace constraint on the covariance. -/
theorem H_le {t M : ℝ} (ht : 0 < t) (h : Integrable sqn μ) (hM : 0 ≤ M)
    (hc : trCov μ ≤ n * M) : H μ t ≤ h0 n (t + M) := by
  have hs : 0 < t + M := by positivity
  set m := mean (out μ t) with hm
  have ho := out_sqn h t
  have dq : HasDens volume ((awgnNoise n (t + M)).map (· + m)) fun y => gd (t + M) (y - m) := by
    refine ⟨by fun_prop, fun _ => gd_pos hs _, ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop), noise_eq hs,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
    simp only [Pi.mul_apply]
    rw [← lintegral_add_right_eq_self
      (fun y : Vec n => ENNReal.ofReal (gd (t + M) (y - m)) * f y) m]
    simp
  have e (y : Vec n) : log (gd (t + M) (y - m)) = pk n (t + M) - sqn (y - m) / (2 * (t + M)) := by
    rw [gd_eq hs, log_exp]
  have i := sqn_sub_int ho m
  have g := gibbs (out_dens ht h) dq ((dens_nice ht h).integrable ho)
    (by simp_rw [e]; exact (integrable_const _).sub (i.div_const _))
  simp_rw [e] at g
  rw [integral_sub (integrable_const _) (i.div_const _), integral_div, out_int ht h] at g
  have tc : ∫ y, sqn (y - m) ∂(out μ t) = trCov μ + n * t := by
    rw [← trCov_noise ht.le, ← trCov_conv h (noise_sqn t)]; rfl
  rw [tc] at g
  simp only [integral_const, probReal_univ, one_smul] at g
  have b : (trCov μ + n * t) / (2 * (t + M)) ≤ n / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold pk at g
  unfold h0
  linarith

lemma h0_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    h0 n t - h0 n s = n / 2 * log (t / s) := by
  unfold h0
  rw [log_mul (by positivity) ht.ne', log_mul (by positivity) hs.ne', log_div ht.ne' hs.ne']
  ring

/-- Monotonicity and degradedness of `t ↦ h(X + √t Z)`. -/
theorem H_mono_degraded {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (h : Integrable sqn μ) :
    0 ≤ H μ t - H μ s ∧ H μ t - H μ s ≤ n / 2 * log (t / s) := by
  have ht := hs.trans_le hst
  have hd : 0 ≤ t - s := by linarith
  have e : H (awgnNoise n (t - s) ∗ μ) s = H μ t := by
    rw [Measure.conv_comm]
    exact (H_out hd hs h).trans (by rw [sub_add_cancel])
  have z : H (awgnNoise n (t - s)) s ≤ h0 n t := by
    refine (H_le hs (noise_sqn _) hd (trCov_noise hd).le).trans_eq (by rw [add_sub_cancel])
  constructor
  · linarith [H_conv_ge hs (noise_sqn (t - s)) h, e]
  · have k := H_submodular hs (noise_sqn (t - s)) h
    rw [e] at k
    linarith [h0_scale (n := n) hs ht]

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
