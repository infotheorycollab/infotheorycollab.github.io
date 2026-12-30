import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Transport
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.ScalarBounds

/-! # `L¹` sharpness and commuting `L¹` stability (Theorem 4, parts (a) and (b)) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

theorem integral_sub_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f g h : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    ∫ x, (f x - g x - h x) ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ - ∫ x, h x ∂μ := by
  have a : ∫ x, (f x - g x) ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub hf hg
  rw [← a]
  exact integral_sub (hf.sub hg) hh

/-! ### Bounded perturbations of the Gaussian -/

section Perturb
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The law `(1 + t b) γ`. -/
def perturb (b : V → ℝ) (t : ℝ) : Measure V :=
  (stdGaussian V).withDensity fun x => ENNReal.ofReal (1 + t * b x)

variable {b : V → ℝ} {t : ℝ} (hb : Measurable b) (ht : ∀ x, |t * b x| ≤ 1 / 2)
include hb ht

theorem integral_perturb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V → E}
    (hg : Integrable g (stdGaussian V)) (hgb : Integrable (fun x => b x • g x) (stdGaussian V)) :
    ∫ x, g x ∂(perturb b t) =
      ∫ x, g x ∂(stdGaussian V) + t • ∫ x, b x • g x ∂(stdGaussian V) := by
  unfold perturb
  have a1 : ∫ x, (g x + t • b x • g x) ∂(stdGaussian V) =
      ∫ x, g x ∂(stdGaussian V) + ∫ x, t • b x • g x ∂(stdGaussian V) :=
    integral_add hg (hgb.smul t)
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_smul, ← a1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 := (abs_le.mp (ht x)).1
  simp only [ENNReal.toReal_ofReal (show 0 ≤ 1 + t * b x by linarith), add_smul, one_smul, mul_smul]

theorem perturb_prob (hbi : Integrable b (stdGaussian V)) (h0 : ∫ x, b x ∂(stdGaussian V) = 0) :
    IsProbabilityMeasure (perturb b t) := by
  constructor
  unfold perturb
  have hi : Integrable (fun x => 1 + t * b x) (stdGaussian V) :=
    (integrable_const 1).add (hbi.const_mul t)
  have a1 : ∫ x, (1 + t * b x) ∂(stdGaussian V) =
      ∫ _x, (1 : ℝ) ∂(stdGaussian V) + ∫ x, t * b x ∂(stdGaussian V) :=
    integral_add (integrable_const 1) (hbi.const_mul t)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by
        have := (abs_le.mp (ht x)).1
        change (0 : ℝ) ≤ 1 + t * b x; linarith), a1, integral_const_mul, h0]
  simp

/-- `D((1 + t b) γ ‖ γ) ≤ t² E b²`. -/
theorem klDiv_perturb_le (hbi : Integrable b (stdGaussian V))
    (h0 : ∫ x, b x ∂(stdGaussian V) = 0) (hb2 : Integrable (fun x => b x ^ 2) (stdGaussian V)) :
    klDiv (perturb b t) (stdGaussian V) ≤
      ENNReal.ofReal (t ^ 2 * ∫ x, b x ^ 2 ∂(stdGaussian V)) := by
  have := perturb_prob hb ht hbi h0
  have hd : (perturb b t).rnDeriv (stdGaussian V) =ᵐ[stdGaussian V]
      fun x => ENNReal.ofReal (1 + t * b x) := Measure.rnDeriv_withDensity _ (by fun_prop)
  rw [klDiv_eq_lintegral_klFun, if_pos (show perturb b t ≪ stdGaussian V from
    withDensity_absolutelyContinuous _ _),
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hb2.const_mul _)
      (ae_of_all _ fun x => by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [hd] with x hx
  have h1 := (abs_le.mp (ht x)).1
  rw [hx, ENNReal.toReal_ofReal (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have h2 := one_add_mul_log_le_add_sq (show -1 < t * b x by linarith)
  unfold klFun
  nlinarith

theorem isAdm_perturb (hbi : Integrable b (stdGaussian V))
    (h0 : ∫ x, b x ∂(stdGaussian V) = 0) (hb2 : Integrable (fun x => b x ^ 2) (stdGaussian V)) :
    IsAdm (perturb b t) := by
  have := perturb_prob hb ht hbi h0
  have hle : perturb b t ≤ (2 : ℝ≥0∞) • stdGaussian V := by
    unfold perturb
    rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    have := (abs_le.mp (ht x)).2
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine isAdm_of_kl ?_ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_perturb_le hb ht hbi h0 hb2))
  exact ((isAdm_stdGaussian (V := V)).sq.smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mono_measure hle

end Perturb

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

/-- The bookkeeping common to the two regimes: a bounded mean-zero perturbation with variance `s²`
whose `L¹` distance to the extremizers is at least `k s² t`. -/
theorem IsGeom.l1_family (hG : D.IsGeom) {b : V → ℝ} (hb : Measurable b) {M s k : ℝ} (hM : 0 < M)
    (hbM : ∀ x, |b x| ≤ M) (h0 : ∫ x, b x ∂(stdGaussian V) = 0) (hs : 0 < s) (hk : 0 < k)
    (h2 : ∫ x, b x ^ 2 ∂(stdGaussian V) = s ^ 2)
    (hlow : ∀ t ∈ Set.Ioo 0 (1 / (2 * M)), ∀ ν ∈ D.extremizers,
      ENNReal.ofReal (k * (t * s ^ 2)) ≤ l1Dist (perturb b t) ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ p : ℝ → Measure V,
      (∀ t ∈ Set.Ioo 0 t₀, IsAdm (p t) ∧ 0 < D.deficit (p t) ∧
        ENNReal.ofReal (k * s * √(D.deficit (p t))) ≤ D.l1E (p t)) ∧
      Tendsto (fun t => D.deficit (p t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hbi : Integrable b (stdGaussian V) :=
    Integrable.of_bound hb.aestronglyMeasurable M (ae_of_all _ hbM)
  have hb2 : Integrable (fun x => b x ^ 2) (stdGaussian V) :=
    Integrable.of_bound (hb.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbM x) 2)
  have hsm : ∀ t ∈ Set.Ioo 0 (1 / (2 * M)), ∀ x, |t * b x| ≤ 1 / 2 := fun t ht x => by
    rw [abs_mul, abs_of_pos ht.1]
    have h3 := mul_le_mul ht.2.le (hbM x) (abs_nonneg _) (by positivity)
    rwa [show 1 / (2 * M) * M = 1 / 2 by field_simp] at h3
  have hadm : ∀ t ∈ Set.Ioo 0 (1 / (2 * M)), IsAdm (perturb b t) := fun t ht =>
    isAdm_perturb hb (hsm t ht) hbi h0 hb2
  have hδ : ∀ t ∈ Set.Ioo 0 (1 / (2 * M)), D.deficit (perturb b t) ≤ (t * s) ^ 2 := fun t ht => by
    refine (hG.deficit_le_gkl (hadm t ht)).trans ?_
    have h3 := klDiv_perturb_le hb (hsm t ht) hbi h0 hb2
    rw [h2, ← mul_pow] at h3
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h3
  have hnn : ∀ t ∈ Set.Ioo 0 (1 / (2 * M)), 0 ≤ D.deficit (perturb b t) := fun t ht =>
    deficit_nonneg (hadm t ht) hG.BL_ne_top
  refine ⟨1 / (2 * M), by positivity, perturb b, fun t ht => ⟨hadm t ht, ?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (hnn t ht) fun h => ?_
    have h3 := hlow t ht _ ⟨hadm t ht, h.symm⟩
    rw [l1Dist_self] at h3
    have h4 : 0 < k * (t * s ^ 2) := by have := ht.1; positivity
    exact (ENNReal.ofReal_pos.mpr h4).not_ge h3
  · refine le_iInf₂ fun ν hν => le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow t ht ν hν)
    have h3 : √(D.deficit (perturb b t)) ≤ t * s :=
      Real.sqrt_le_iff.mpr ⟨(mul_pos ht.1 hs).le, hδ t ht⟩
    calc k * s * √(D.deficit (perturb b t)) ≤ k * s * (t * s) := by gcongr
      _ = _ := by ring
  · have h3 : Tendsto (fun t : ℝ => (t * s) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have : ContinuousAt (fun t : ℝ => (t * s) ^ 2) 0 := by fun_prop
      have h4 : Tendsto (fun t : ℝ => (t * s) ^ 2) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using this
      exact h4.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 (1 / (2 * M)) :=
      Ioo_mem_nhdsGT (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [hev] with t ht using hnn t ht
    · filter_upwards [hev] with t ht using hδ t ht

end Datum

/-! ### Case `U ≠ 0`: a characteristic-function functional -/

/-- The residual of `cos 2s` after projection onto `span (1, cos s)` in `L²(γ₁)`. -/
def cosRes (s : ℝ) : ℝ := cos (2 * s) - c0CosResidual - c1CosResidual * cos s

theorem abs_cosRes_le (s : ℝ) : |cosRes s| ≤ 1 + |c0CosResidual| + |c1CosResidual| := by
  unfold cosRes
  have h1 := abs_cos_le_one (2 * s)
  have h2 : |c1CosResidual * cos s| ≤ |c1CosResidual| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)
  calc |cos (2 * s) - c0CosResidual - c1CosResidual * cos s|
      ≤ |cos (2 * s) - c0CosResidual| + |c1CosResidual * cos s| := abs_sub _ _
    _ ≤ (|cos (2 * s)| + |c0CosResidual|) + |c1CosResidual * cos s| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by linarith

theorem measurable_cosRes : Measurable cosRes := by unfold cosRes; fun_prop

/-- `E e^{ikG} = e^{-k²/2}`. -/
theorem integral_cexp_gaussian (k : ℝ) :
    ∫ s : ℝ, Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1) = (exp (-k ^ 2 / 2) : ℝ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) k
  rw [charFun_apply_real] at h
  rw [h]
  push_cast
  congr 1
  ring

theorem integrable_cexp (k : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun s : ℝ => Complex.exp (k * s * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun s => ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The Fourier coefficients of the residual against the Gaussian. -/
theorem integral_cosRes_cexp (k : ℝ) :
    ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1) =
      ((exp (-(k + 2) ^ 2 / 2) + exp (-(k - 2) ^ 2 / 2)) / 2 - c0CosResidual * exp (-k ^ 2 / 2) -
        c1CosResidual * ((exp (-(k + 1) ^ 2 / 2) + exp (-(k - 1) ^ 2 / 2)) / 2) : ℝ) := by
  have h1 : ∀ s : ℝ, (cosRes s : ℂ) * Complex.exp (k * s * Complex.I) =
      (Complex.exp ((k + 2 : ℝ) * s * Complex.I) + Complex.exp ((k - 2 : ℝ) * s * Complex.I)) / 2 -
        c0CosResidual * Complex.exp (k * s * Complex.I) -
        c1CosResidual * ((Complex.exp ((k + 1 : ℝ) * s * Complex.I) +
          Complex.exp ((k - 1 : ℝ) * s * Complex.I)) / 2) := fun s => by
    have e : ∀ a : ℝ, Complex.exp ((k + a : ℝ) * s * Complex.I) =
        Complex.exp (k * s * Complex.I) * Complex.exp (a * s * Complex.I) := fun a => by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e' : ∀ a : ℝ, Complex.exp ((k - a : ℝ) * s * Complex.I) =
        Complex.exp (k * s * Complex.I) * Complex.exp (-(a * s) * Complex.I) := fun a => by
      rw [← Complex.exp_add]; push_cast; ring_nf
    unfold cosRes
    rw [e 2, e' 2, e 1, e' 1]
    push_cast
    rw [Complex.cos, Complex.cos]
    push_cast
    ring_nf
  simp_rw [h1]
  have i := fun k => integrable_cexp k (μ := gaussianReal 0 1)
  have i2 : Integrable (fun s : ℝ => (Complex.exp ((k + 2 : ℝ) * s * Complex.I) +
      Complex.exp ((k - 2 : ℝ) * s * Complex.I)) / 2) (gaussianReal 0 1) :=
    ((i (k + 2)).add (i (k - 2))).div_const 2
  have i1 : Integrable (fun s : ℝ => (c1CosResidual : ℂ) * ((Complex.exp ((k + 1 : ℝ) * s * Complex.I) +
      Complex.exp ((k - 1 : ℝ) * s * Complex.I)) / 2)) (gaussianReal 0 1) :=
    (((i (k + 1)).add (i (k - 1))).div_const 2).const_mul _
  rw [integral_sub_sub i2 ((i k).const_mul _) i1,
    integral_div, integral_add (i _) (i _), integral_const_mul, integral_const_mul, integral_div,
    integral_add (i _) (i _), integral_cexp_gaussian, integral_cexp_gaussian,
    integral_cexp_gaussian, integral_cexp_gaussian, integral_cexp_gaussian]
  push_cast
  ring

theorem exp_pow_half (n : ℕ) {x : ℝ} (h : x = -(n : ℝ) / 2) : exp x = exp (-(1 / 2)) ^ n := by
  rw [← exp_nat_mul, h]; congr 1; ring

theorem cosRes_coeffs :
    ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp ((0 : ℝ) * s * Complex.I) ∂(gaussianReal 0 1) = 0 ∧
    ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp ((1 : ℝ) * s * Complex.I) ∂(gaussianReal 0 1) = 0 ∧
    ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp ((2 : ℝ) * s * Complex.I) ∂(gaussianReal 0 1) =
      (sigmaBSq : ℝ) := by
  have e1 : exp (-1) = exp (-(1 / 2)) ^ 2 := exp_pow_half 2 (by norm_num)
  have e2 : exp (-2) = exp (-(1 / 2)) ^ 4 := exp_pow_half 4 (by norm_num)
  have e3 : exp (-3) = exp (-(1 / 2)) ^ 6 := exp_pow_half 6 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_cosRes_cexp, ← Complex.ofReal_zero]
    congr 1
    rw [exp_pow_half 4 (x := -(0 + 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 4 (x := -(0 - 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 0 (x := -(0 : ℝ) ^ 2 / 2) (by norm_num),
      exp_pow_half 1 (x := -(0 + 1) ^ 2 / 2) (by norm_num),
      exp_pow_half 1 (x := -(0 - 1) ^ 2 / 2) (by norm_num), c0CosResidual, c1CosResidual, e1, e2, e3]
    ring
  · rw [integral_cosRes_cexp, ← Complex.ofReal_zero]
    congr 1
    rw [exp_pow_half 9 (x := -(1 + 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 1 (x := -(1 - 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 1 (x := -(1 : ℝ) ^ 2 / 2) (by norm_num),
      exp_pow_half 4 (x := -(1 + 1) ^ 2 / 2) (by norm_num),
      exp_pow_half 0 (x := -(1 - 1) ^ 2 / 2) (by norm_num), c0CosResidual, c1CosResidual, e1, e2, e3]
    ring
  · rw [integral_cosRes_cexp]
    congr 1
    rw [exp_pow_half 16 (x := -(2 + 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 0 (x := -(2 - 2) ^ 2 / 2) (by norm_num),
      exp_pow_half 4 (x := -(2 : ℝ) ^ 2 / 2) (by norm_num),
      exp_pow_half 9 (x := -(2 + 1) ^ 2 / 2) (by norm_num),
      exp_pow_half 1 (x := -(2 - 1) ^ 2 / 2) (by norm_num), c0CosResidual, c1CosResidual, sigmaBSq,
      e1, e2, e3]
    ring

theorem integral_cosRes_mul_cos (k : ℝ) :
    ∫ s, cosRes s * cos (k * s) ∂(gaussianReal 0 1) =
      (∫ s : ℝ, (cosRes s : ℂ) * Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1)).re := by
  have hi : Integrable (fun s : ℝ => (cosRes s : ℂ) * Complex.exp (k * s * Complex.I))
      (gaussianReal 0 1) := by
    refine Integrable.of_bound ?_ (1 + |c0CosResidual| + |c1CosResidual|) (ae_of_all _ fun s => ?_)
    · have := measurable_cosRes; fun_prop
    · rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real]
      exact abs_cosRes_le s
  have h := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem integral_cosRes : ∫ s, cosRes s ∂(gaussianReal 0 1) = 0 := by
  have h := integral_cosRes_mul_cos 0
  rw [cosRes_coeffs.1] at h
  simpa using h

theorem integral_cosRes_sq : ∫ s, cosRes s ^ 2 ∂(gaussianReal 0 1) = sigmaBSq := by
  have h1 := integral_cosRes_mul_cos 1
  have h2 := integral_cosRes_mul_cos 2
  rw [cosRes_coeffs.2.1, Complex.zero_re] at h1
  rw [cosRes_coeffs.2.2, Complex.ofReal_re] at h2
  have hbd : ∀ k : ℝ, Integrable (fun s => cosRes s * cos (k * s)) (gaussianReal 0 1) := fun k => by
    refine Integrable.of_bound ?_ (1 + |c0CosResidual| + |c1CosResidual|) (ae_of_all _ fun s => ?_)
    · have := measurable_cosRes; fun_prop
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans (abs_cosRes_le s)
  have hi : Integrable cosRes (gaussianReal 0 1) :=
    Integrable.of_bound measurable_cosRes.aestronglyMeasurable _ (ae_of_all _ abs_cosRes_le)
  have h3 : ∀ s, cosRes s ^ 2 = cosRes s * cos (2 * s) - c0CosResidual * cosRes s -
      c1CosResidual * (cosRes s * cos (1 * s)) := fun s => by
    rw [one_mul]
    conv_lhs => rw [sq]
    nth_rewrite 2 [cosRes]
    ring
  simp_rw [h3]
  rw [integral_sub_sub (hbd 2) (hi.const_mul _) ((hbd 1).const_mul _),
    integral_const_mul, integral_const_mul, h1, h2,
    integral_cosRes]
  ring

theorem sigmaBSq_pos : 0 < sigmaBSq := lt_trans (by norm_num) sigmaBSq_gt

/-- `|u⁴ - v⁴| ≤ 4 |u - v|` on `[0, 1]`. -/
theorem abs_pow_four_sub_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u ^ 4 - v ^ 4| ≤ 4 * |u - v| := by
  have h : u ^ 4 - v ^ 4 = (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) * (u - v) := by ring
  have h1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have h2 : v ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
  have h3 : u ^ 2 * v ≤ 1 := mul_le_one₀ (pow_le_one₀ hu0 hu1) hv0 hv1
  have h4 : u * v ^ 2 ≤ 1 := mul_le_one₀ hu1 (by positivity) (pow_le_one₀ hv0 hv1)
  rw [h, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

section Functionals
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `Φ(μ) = |φ(2)| - |φ(1)|⁴`, `φ` the characteristic function of `⟨e, X⟩`. -/
def charFunc (e : V) (μ : Measure V) : ℝ :=
  ‖∫ x, Complex.exp ((2 : ℝ) * ⟪e, x⟫ * Complex.I) ∂μ‖ -
    ‖∫ x, Complex.exp ((1 : ℝ) * ⟪e, x⟫ * Complex.I) ∂μ‖ ^ 4

theorem norm_cexp_inner (e : V) (k : ℝ) (x : V) :
    ‖Complex.exp (k * ⟪e, x⟫ * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem norm_integral_cexp_le_one (e : V) (k : ℝ) (μ : Measure V) [IsProbabilityMeasure μ] :
    ‖∫ x, Complex.exp (k * ⟪e, x⟫ * Complex.I) ∂μ‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun x => (norm_cexp_inner e k x).le)).trans ?_
  simp

theorem measurable_cexp_inner (e : V) (k : ℝ) :
    Measurable (fun x : V => Complex.exp (k * ⟪e, x⟫ * Complex.I)) := by fun_prop

theorem norm_integral_sub_le_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) (hL : l1Dist μ ν ≠ ∞) {g : V → E}
    (hg : StronglyMeasurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ ≤ (l1Dist μ ν).toReal := by
  have h := ENNReal.toReal_mono hL (enorm_integral_sub_le hμ hν hg hb)
  rwa [toReal_enorm] at h

/-- `Φ` is `5`-Lipschitz for the `L¹` distance. -/
theorem charFunc_lipschitz (e : V) {μ ν : Measure V} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ ≪ volume) (hν : ν ≪ volume) (hL : l1Dist μ ν ≠ ∞) :
    |charFunc e μ - charFunc e ν| ≤ 5 * (l1Dist μ ν).toReal := by
  have k2 := norm_integral_sub_le_toReal hμ hν hL
    (measurable_cexp_inner e 2).stronglyMeasurable fun x => (norm_cexp_inner e 2 x).le
  have k1 := norm_integral_sub_le_toReal hμ hν hL
    (measurable_cexp_inner e 1).stronglyMeasurable fun x => (norm_cexp_inner e 1 x).le
  unfold charFunc
  have a2 := (abs_norm_sub_norm_le (∫ x, Complex.exp ((2 : ℝ) * ⟪e, x⟫ * Complex.I) ∂μ)
    (∫ x, Complex.exp ((2 : ℝ) * ⟪e, x⟫ * Complex.I) ∂ν)).trans k2
  have a1 := (abs_norm_sub_norm_le (∫ x, Complex.exp ((1 : ℝ) * ⟪e, x⟫ * Complex.I) ∂μ)
    (∫ x, Complex.exp ((1 : ℝ) * ⟪e, x⟫ * Complex.I) ∂ν)).trans k1
  have a3 := abs_pow_four_sub_le (norm_nonneg _) (norm_integral_cexp_le_one e 1 μ)
    (norm_nonneg _) (norm_integral_cexp_le_one e 1 ν)
  rw [abs_le] at a2 a3 ⊢
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]

theorem charFunc_gaussian {e : V} {ν : Measure V} {m : ℝ} {v : NNReal}
    (h : ν.map (fun x => ⟪e, x⟫) = gaussianReal m v) : charFunc e ν = 0 := by
  have key : ∀ k : ℝ, ‖∫ x, Complex.exp (k * ⟪e, x⟫ * Complex.I) ∂ν‖ = exp (-v * k ^ 2 / 2) := by
    intro k
    have h1 : ∫ x, Complex.exp (k * ⟪e, x⟫ * Complex.I) ∂ν = charFun (gaussianReal m v) k := by
      rw [charFun_apply_real, ← h, integral_map (by fun_prop) (by fun_prop)]
    rw [h1, charFun_gaussianReal, Complex.norm_exp]
    congr 1
    have : (k * m * Complex.I - v * k ^ 2 / 2 : ℂ) =
        ((-v * k ^ 2 / 2 : ℝ) : ℂ) + ((k * m : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  unfold charFunc
  rw [key, key, ← exp_nat_mul, sub_eq_zero]
  congr 1
  push_cast
  ring

theorem map_inner_unit {e : V} (he : ‖e‖ = 1) :
    (stdGaussian V).map (fun x => ⟪e, x⟫) = gaussianReal 0 1 := by
  rw [stdGaussian_map_inner, he]; simp

theorem charFunc_perturb {e : V} (he : ‖e‖ = 1) {t : ℝ} (ht0 : 0 < t)
    (ht : ∀ s, |t * cosRes s| ≤ 1 / 2) :
    charFunc e (perturb (fun x => cosRes ⟪e, x⟫) t) = t * sigmaBSq := by
  have hm : Measurable (fun x : V => cosRes ⟪e, x⟫) :=
    measurable_cosRes.comp (by fun_prop)
  have key : ∀ k : ℝ, ∫ x, Complex.exp (k * ⟪e, x⟫ * Complex.I)
      ∂(perturb (fun x => cosRes ⟪e, x⟫) t) = (exp (-k ^ 2 / 2) : ℝ) +
        t * ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1) := by
    intro k
    have hmk := measurable_cexp_inner e k
    rw [integral_perturb hm (fun x => ht _)
      (Integrable.of_bound hmk.aestronglyMeasurable 1
        (ae_of_all _ fun x => (norm_cexp_inner e k x).le))
      (Integrable.of_bound (by fun_prop) (1 + |c0CosResidual| + |c1CosResidual|)
        (ae_of_all _ fun x => by
          rw [norm_smul, norm_cexp_inner, mul_one]; exact abs_cosRes_le _))]
    have h1 : ∫ x : V, Complex.exp (k * ⟪e, x⟫ * Complex.I) ∂(stdGaussian V) =
        ∫ s : ℝ, Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1) := by
      rw [← map_inner_unit he, integral_map (by fun_prop) (by fun_prop)]
    have h2 : ∫ x : V, cosRes ⟪e, x⟫ • Complex.exp (k * ⟪e, x⟫ * Complex.I) ∂(stdGaussian V) =
        ∫ s : ℝ, (cosRes s : ℂ) * Complex.exp (k * s * Complex.I) ∂(gaussianReal 0 1) := by
      have := measurable_cosRes
      rw [← map_inner_unit he, integral_map (by fun_prop) (by fun_prop)]
      simp only [Complex.real_smul]
    rw [h1, h2, integral_cexp_gaussian, Complex.real_smul]
  have hσ := sigmaBSq_pos
  unfold charFunc
  rw [key, key, cosRes_coeffs.2.1, cosRes_coeffs.2.2, mul_zero, add_zero, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, norm_of_nonneg (by positivity),
    norm_of_nonneg (by positivity), ← exp_nat_mul]
  have : exp (-2 ^ 2 / 2 : ℝ) = exp ((4 : ℕ) * (-1 ^ 2 / 2) : ℝ) := by congr 1; norm_num
  rw [this]
  ring

/-! ### Case `U = 0`: a sign covariance -/

/-- The sign function with `sgn 0 = 0`. -/
def sgn (s : ℝ) : ℝ := if 0 < s then 1 else if s < 0 then -1 else 0

theorem measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem abs_sgn_le (s : ℝ) : |sgn s| ≤ 1 := by unfold sgn; split_ifs <;> norm_num

theorem sgn_neg (s : ℝ) : sgn (-s) = -sgn s := by
  unfold sgn
  rcases lt_trichotomy s 0 with h | h | h
  · simp [h, h.le, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

theorem sgn_sq {s : ℝ} (h : s ≠ 0) : sgn s ^ 2 = 1 := by
  unfold sgn
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]

/-- `Ψ(μ) = Cov(sgn⟨e₁, X⟩, sgn⟨e₂, X⟩)`. -/
def signCov (e₁ e₂ : V) (μ : Measure V) : ℝ :=
  ∫ x, sgn ⟪e₁, x⟫ * sgn ⟪e₂, x⟫ ∂μ - (∫ x, sgn ⟪e₁, x⟫ ∂μ) * ∫ x, sgn ⟪e₂, x⟫ ∂μ

theorem measurable_sgn_inner (e : V) : Measurable (fun x : V => sgn ⟪e, x⟫) :=
  measurable_sgn.comp (by fun_prop)

theorem abs_integral_sgn_le (e : V) (μ : Measure V) [IsProbabilityMeasure μ] :
    |∫ x, sgn ⟪e, x⟫ ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x => sgn ⟪e, x⟫) (ae_of_all _ fun x => abs_sgn_le ⟪e, x⟫)
  simpa using this

theorem signCov_lipschitz (e₁ e₂ : V) {μ ν : Measure V} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ ≪ volume) (hν : ν ≪ volume) (hL : l1Dist μ ν ≠ ∞) :
    |signCov e₁ e₂ μ - signCov e₁ e₂ ν| ≤ 3 * (l1Dist μ ν).toReal := by
  have k1 := norm_integral_sub_le_toReal hμ hν hL (measurable_sgn_inner e₁).stronglyMeasurable
    fun x => abs_sgn_le _
  have k2 := norm_integral_sub_le_toReal hμ hν hL (measurable_sgn_inner e₂).stronglyMeasurable
    fun x => abs_sgn_le _
  have k12 := norm_integral_sub_le_toReal hμ hν hL
    ((measurable_sgn_inner e₁).mul (measurable_sgn_inner e₂)).stronglyMeasurable fun x => by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_one₀ (abs_sgn_le _) (norm_nonneg _) (abs_sgn_le _)
  simp only [Pi.mul_apply, norm_eq_abs] at k1 k2 k12
  have b1 := abs_integral_sgn_le e₁ μ
  have b2 := abs_integral_sgn_le e₂ ν
  set L := (l1Dist μ ν).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  unfold signCov
  set A := ∫ x, sgn ⟪e₁, x⟫ * sgn ⟪e₂, x⟫ ∂μ
  set A' := ∫ x, sgn ⟪e₁, x⟫ * sgn ⟪e₂, x⟫ ∂ν
  set B := ∫ x, sgn ⟪e₁, x⟫ ∂μ
  set B' := ∫ x, sgn ⟪e₁, x⟫ ∂ν
  set C := ∫ x, sgn ⟪e₂, x⟫ ∂μ
  set C' := ∫ x, sgn ⟪e₂, x⟫ ∂ν
  have h1 : |B * (C - C')| ≤ L := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans k2
  have h2 : |C' * (B - B')| ≤ L := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b2).trans k1
  have h3 : A - B * C - (A' - B' * C') = (A - A') - B * (C - C') - C' * (B - B') := by ring
  rw [h3]
  rw [abs_le] at *
  constructor <;> linarith [k12.1, k12.2, h1.1, h1.2, h2.1, h2.2]

theorem signCov_indep {e₁ e₂ : V} {ν : Measure V}
    (h : IndepFun (fun x => ⟪e₁, x⟫) (fun x => ⟪e₂, x⟫) ν) : signCov e₁ e₂ ν = 0 := by
  have h1 := (h.comp measurable_sgn measurable_sgn).integral_fun_mul_eq_mul_integral
    (measurable_sgn_inner e₁).aestronglyMeasurable (measurable_sgn_inner e₂).aestronglyMeasurable
  simp only [Function.comp_apply] at h1
  rw [signCov, h1, sub_self]

theorem integral_sgn_gaussian (e : V) : ∫ x, sgn ⟪e, x⟫ ∂(stdGaussian V) = 0 := by
  have h1 : ∫ x, sgn ⟪e, x⟫ ∂(stdGaussian V) = ∫ y, sgn y ∂(gaussianReal 0 (‖e‖ ^ 2).toNNReal) := by
    rw [← stdGaussian_map_inner, integral_map (by fun_prop) measurable_sgn.aestronglyMeasurable]
  have h2 : ∫ y, sgn y ∂(gaussianReal 0 (‖e‖ ^ 2).toNNReal) =
      -∫ y, sgn y ∂(gaussianReal 0 (‖e‖ ^ 2).toNNReal) := by
    have h3 := gaussianReal_map_neg (μ := 0) (v := (‖e‖ ^ 2).toNNReal)
    rw [neg_zero] at h3
    conv_lhs => rw [← h3]
    rw [integral_map (by fun_prop) measurable_sgn.aestronglyMeasurable]
    simp_rw [sgn_neg]
    rw [integral_neg]
  rw [h1]
  linarith

theorem ae_inner_ne_zero {e : V} (he : ‖e‖ = 1) : ∀ᵐ x ∂(stdGaussian V), ⟪e, x⟫ ≠ 0 := by
  have h : ∀ᵐ y ∂((stdGaussian V).map fun x => ⟪e, x⟫), y ≠ 0 := by
    rw [map_inner_unit he]
    have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    refine ae_iff.mpr ?_
    simpa only [ne_eq, not_not, Set.setOf_eq_eq_singleton] using h0
  exact ae_of_ae_map (f := fun x : V => ⟪e, x⟫) (p := fun y : ℝ => y ≠ 0) (by fun_prop) h

/-- The sign product perturbation. -/
def sgnProd (e₁ e₂ : V) (x : V) : ℝ := sgn ⟪e₁, x⟫ * sgn ⟪e₂, x⟫

theorem measurable_sgnProd (e₁ e₂ : V) : Measurable (sgnProd e₁ e₂) :=
  (measurable_sgn_inner e₁).mul (measurable_sgn_inner e₂)

theorem abs_sgnProd_le (e₁ e₂ x : V) : |sgnProd e₁ e₂ x| ≤ 1 := by
  unfold sgnProd
  rw [abs_mul]; exact mul_le_one₀ (abs_sgn_le _) (abs_nonneg _) (abs_sgn_le _)

theorem gaussian_indep_inner {e₁ e₂ : V} (h12 : ⟪e₁, e₂⟫ = 0) :
    IndepFun (fun x => ⟪e₁, x⟫) (fun x => ⟪e₂, x⟫) (stdGaussian V) := by
  have hadj : ∀ (e : V) (t : ℝ),
      ContinuousLinearMap.adjoint (innerSL ℝ e : V →L[ℝ] ℝ) t = t • e := by
    intro e t
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    simp [mul_comm]
  refine gaussian_indep (innerSL ℝ e₁ : V →L[ℝ] ℝ) (innerSL ℝ e₂ : V →L[ℝ] ℝ) fun x y => ?_
  rw [hadj, hadj, real_inner_smul_left, real_inner_smul_right, h12]
  ring

theorem integral_sgnProd {e₁ e₂ : V} (h12 : ⟪e₁, e₂⟫ = 0) :
    ∫ x, sgnProd e₁ e₂ x ∂(stdGaussian V) = 0 := by
  have h := signCov_indep (gaussian_indep_inner h12)
  rw [signCov, integral_sgn_gaussian, zero_mul, sub_zero] at h
  exact h

theorem integral_sgnProd_sq {e₁ e₂ : V} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) :
    ∫ x, sgnProd e₁ e₂ x ^ 2 ∂(stdGaussian V) = 1 := by
  have h : (fun x => sgnProd e₁ e₂ x ^ 2) =ᵐ[stdGaussian V] fun _ => 1 := by
    filter_upwards [ae_inner_ne_zero h1, ae_inner_ne_zero h2] with x a b
    rw [sgnProd, mul_pow, sgn_sq a, sgn_sq b, one_mul]
  rw [integral_congr_ae h]; simp

theorem signCov_perturb {e₁ e₂ : V} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) {t : ℝ}
    (ht : ∀ x, |t * sgnProd e₁ e₂ x| ≤ 1 / 2) :
    signCov e₁ e₂ (perturb (sgnProd e₁ e₂) t) = t := by
  have hm := measurable_sgnProd e₁ e₂
  have hbd : ∀ {g : V → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) → Integrable g (stdGaussian V) :=
    fun hg h => Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ h)
  have hbd2 : ∀ {g : V → ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      Integrable (fun x => sgnProd e₁ e₂ x • g x) (stdGaussian V) := fun hg h =>
    hbd (hm.mul hg) fun x => by
      rw [smul_eq_mul, abs_mul]
      exact mul_le_one₀ (abs_sgnProd_le _ _ _) (abs_nonneg _) (h x)
  have s1 := measurable_sgn_inner e₁
  have s2 := measurable_sgn_inner e₂
  have a1 : ∫ x, sgnProd e₁ e₂ x • sgn ⟪e₁, x⟫ ∂(stdGaussian V) = 0 := by
    rw [← integral_sgn_gaussian e₂]
    refine integral_congr_ae ?_
    filter_upwards [ae_inner_ne_zero h1] with x a
    have := sgn_sq a
    simp only [sgnProd, smul_eq_mul]
    linear_combination sgn ⟪e₂, x⟫ * this
  have a2 : ∫ x, sgnProd e₁ e₂ x • sgn ⟪e₂, x⟫ ∂(stdGaussian V) = 0 := by
    rw [← integral_sgn_gaussian e₁]
    refine integral_congr_ae ?_
    filter_upwards [ae_inner_ne_zero h2] with x a
    have := sgn_sq a
    simp only [sgnProd, smul_eq_mul]
    linear_combination sgn ⟪e₁, x⟫ * this
  have a12 : ∫ x, sgnProd e₁ e₂ x • sgnProd e₁ e₂ x ∂(stdGaussian V) = 1 := by
    rw [← integral_sgnProd_sq h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
  unfold signCov
  change ∫ x, sgnProd e₁ e₂ x ∂_ - _ = t
  rw [integral_perturb hm ht (hbd hm (abs_sgnProd_le _ _)) (hbd2 hm (abs_sgnProd_le _ _)),
    integral_perturb hm ht (hbd s1 fun x => abs_sgn_le _) (hbd2 s1 fun x => abs_sgn_le _),
    integral_perturb hm ht (hbd s2 fun x => abs_sgn_le _) (hbd2 s2 fun x => abs_sgn_le _),
    a1, a2, a12, integral_sgnProd h12, integral_sgn_gaussian, integral_sgn_gaussian]
  simp

end Functionals

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

/-- **Theorem 4(a), non-commuting case**, with constant `σ_b / 5 > 0.0947`. -/
theorem IsGeom.l1_sharp_noncommuting (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ p : ℝ → Measure V,
      (∀ t ∈ Set.Ioo 0 t₀, IsAdm (p t) ∧ 0 < D.deficit (p t) ∧
        ENNReal.ofReal (1 / 5 * √sigmaBSq * √(D.deficit (p t))) ≤ D.l1E (p t)) ∧
      Tendsto (fun t => D.deficit (p t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  obtain ⟨e, he, hn⟩ := exists_unit_mem hU
  have hσ := sigmaBSq_pos
  set M := 1 + |c0CosResidual| + |c1CosResidual|
  have hM : 0 < M := by positivity
  have hm : Measurable (fun x : V => cosRes ⟪e, x⟫) := measurable_cosRes.comp (by fun_prop)
  have hpull : ∀ {f : ℝ → ℝ}, Measurable f →
      ∫ x, f ⟪e, x⟫ ∂(stdGaussian V) = ∫ s, f s ∂(gaussianReal 0 1) := fun hf => by
    rw [← map_inner_unit hn, integral_map (by fun_prop) hf.aestronglyMeasurable]
  refine hG.l1_family hm hM (fun x => abs_cosRes_le _)
    ((hpull measurable_cosRes).trans integral_cosRes) (Real.sqrt_pos.mpr hσ) (by norm_num)
    ?_ fun t ht ν hν => ?_
  · rw [Real.sq_sqrt hσ.le]
    exact (hpull (measurable_cosRes.pow_const 2)).trans integral_cosRes_sq
  · rw [Real.sq_sqrt hσ.le]
    by_cases hL : l1Dist (perturb (fun x => cosRes ⟪e, x⟫) t) ν = ∞
    · rw [hL]; exact le_top
    have hts : ∀ s, |t * cosRes s| ≤ 1 / 2 := fun s => by
      rw [abs_mul, abs_of_pos ht.1]
      have h3 := mul_le_mul ht.2.le (abs_cosRes_le s) (abs_nonneg _) (by positivity)
      rwa [show 1 / (2 * M) * M = 1 / 2 by field_simp] at h3
    have := perturb_prob hm (fun x => hts _)
      (Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => abs_cosRes_le _))
      ((hpull measurable_cosRes).trans integral_cosRes)
    have := hν.1.prob
    obtain ⟨m, v, _, hν'⟩ := hG.extremizer_marginal_gaussian hV he (ne_zero_of_norm_one hn) hν
    have h1 := charFunc_lipschitz e (μ := perturb (fun x => cosRes ⟪e, x⟫) t)
      ((withDensity_absolutelyContinuous _ _).trans stdGaussian_ac) hν.1.ac hL
    rw [charFunc_perturb hn ht.1 hts, charFunc_gaussian hν', sub_zero,
      abs_of_nonneg (mul_nonneg ht.1.le hσ.le)] at h1
    rw [← ENNReal.ofReal_toReal hL]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 4(a), commuting case**, with constant `1/3`. -/
theorem IsGeom.l1_sharp_commuting (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ p : ℝ → Measure V,
      (∀ t ∈ Set.Ioo 0 t₀, IsAdm (p t) ∧ 0 < D.deficit (p t) ∧
        ENNReal.ofReal (1 / 3 * √(D.deficit (p t))) ≤ D.l1E (p t)) ∧
      Tendsto (fun t => D.deficit (p t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  obtain ⟨e₁, e₂, h1, h2, h12, hind⟩ := hG.exists_indep_pair hU hr
  have hm := measurable_sgnProd e₁ e₂
  have key := hG.l1_family hm one_pos (abs_sgnProd_le e₁ e₂) (integral_sgnProd h12) one_pos
    (show (0 : ℝ) < 1 / 3 by norm_num) (by rw [integral_sgnProd_sq h1 h2, one_pow])
    fun t ht ν hν => ?_
  · simpa only [mul_one] using key
  · by_cases hL : l1Dist (perturb (sgnProd e₁ e₂) t) ν = ∞
    · rw [hL]; exact le_top
    have hts : ∀ x, |t * sgnProd e₁ e₂ x| ≤ 1 / 2 := fun x => by
      rw [abs_mul, abs_of_pos ht.1]
      have h3 := mul_le_mul ht.2.le (abs_sgnProd_le e₁ e₂ x) (abs_nonneg _) (by positivity)
      linarith
    have := perturb_prob hm hts
      (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (abs_sgnProd_le e₁ e₂)))
      (integral_sgnProd h12)
    have := hν.1.prob
    have h3 := signCov_lipschitz e₁ e₂ (μ := perturb (sgnProd e₁ e₂) t)
      ((withDensity_absolutelyContinuous _ _).trans stdGaussian_ac) hν.1.ac hL
    rw [signCov_perturb h1 h2 h12 hts, signCov_indep (hind ν hν), sub_zero,
      abs_of_pos ht.1] at h3
    rw [← ENNReal.ofReal_toReal hL]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 4(a), exponent.** `α_{L¹} ≤ 1/2` for every nontrivial geometric datum.
Valdimarsson's theorem is used only when `U ≠ 0`. -/
theorem IsGeom.stabExp_l1_le (hV : D.dep ≠ ⊥ → ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hnt : D.dep ≠ ⊥ ∨ 2 ≤ D.r) : D.stabExp D.l1E ≤ ENNReal.ofReal (1 / 2) := by
  have key : ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ p : ℝ → Measure V,
      (∀ t ∈ Set.Ioo 0 t₀, IsAdm (p t) ∧ 0 < D.deficit (p t) ∧
        ENNReal.ofReal (c * √(D.deficit (p t))) ≤ D.l1E (p t)) ∧
      Tendsto (fun t => D.deficit (p t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    by_cases hU : D.dep = ⊥
    · exact ⟨1 / 3, by norm_num, hG.l1_sharp_commuting hU (hnt.resolve_left fun h => h hU)⟩
    · exact ⟨1 / 5 * √sigmaBSq, mul_pos (by norm_num) (Real.sqrt_pos.mpr sigmaBSq_pos),
        hG.l1_sharp_noncommuting (hV hU) hU⟩
  obtain ⟨c, hc, t₀, ht₀, p, hp, hlim⟩ := key
  refine stabExp_le (by norm_num) hc ht₀ p (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2.1)
    hlim fun t ht => ?_
  rw [← Real.sqrt_eq_rpow]
  exact (hp t ht).2.2

/-- **Theorem 4(b).** `d_{L¹}(X, E) ≤ √(2 K_* δ(X))` for commuting data. -/
theorem IsGeom.l1E_le (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) {μ : Measure V}
    (h : IsAdm μ) : D.l1E μ ≤ ENNReal.ofReal √(2 * D.Kstar hr * D.deficit μ) := by
  have := h.prob
  have hK := (hG.Kstar_pos hr).le
  have hδ := deficit_nonneg h hG.BL_ne_top
  have h1 : D.l1E μ ^ (2 : ℝ) ≤ 2 * D.klE μ := by
    unfold klE
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun ν => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun hν => ?_
    have := hν.1.prob
    calc D.l1E μ ^ (2 : ℝ) ≤ (l1Dist μ ν) ^ (2 : ℝ) := by gcongr; exact iInf₂_le ν hν
      _ ≤ ((2 * klDiv μ ν) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by gcongr; exact l1Dist_le_pinsker hν.1.ac
      _ = 2 * klDiv μ ν := by rw [← ENNReal.rpow_mul]; norm_num
  have h2 : D.l1E μ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * D.Kstar hr * D.deficit μ) := by
    refine h1.trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact hG.klE_le hU hr h
  calc D.l1E μ = (D.l1E μ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ ENNReal.ofReal (2 * D.Kstar hr * D.deficit μ) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]

/-- **Theorem 4(b), exponent.** -/
theorem IsGeom.stabExp_l1_commuting (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) :
    D.stabExp D.l1E = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm (hG.stabExp_l1_le (fun h => absurd hU h) (Or.inr hr)) ?_
  refine le_stabExp ⟨by norm_num, √(2 * D.Kstar hr), Real.sqrt_nonneg _, fun μ hμ _ => ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by have := hG.Kstar_pos hr; positivity)]
  exact hG.l1E_le hU hr hμ

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
