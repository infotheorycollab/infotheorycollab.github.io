import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Defs

/-! # A Fano-type bound for Gaussian codes, with a product Gaussian reference law -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

theorem lintegral_pi_prod {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂(μ i) := by
  have h1 : iIndepFun (fun i (x : ∀ i, α i) => f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi fun i => (hf i).aemeasurable
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ∀ i, α i) => f i (x i)) h1 fun i => (hf i).comp (measurable_pi_apply i)
  rw [h2]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

theorem pi_withDensity {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ x : ∀ i, α i, (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
      ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [this]
  rw [lintegral_pi_prod fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

end Pi

/-- The log-likelihood ratio of `N(b, 1)` against `N(0, v)`. -/
noncomputable def llr (b v y : ℝ) : ℝ :=
  Real.log v / 2 + y ^ 2 / (2 * v) - (y - b) ^ 2 / 2

lemma measurable_llr (b v : ℝ) : Measurable (llr b v) := by unfold llr; fun_prop

lemma gaussian_withDensity (b : ℝ) {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 v.toNNReal).withDensity (fun y => ENNReal.ofReal (Real.exp (llr b v y)))
      = gaussianReal b 1 := by
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  rw [gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      ((measurable_llr b v).exp.ennreal_ofReal)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : Real.exp (llr b v y)
      = Real.sqrt v * Real.exp (y ^ 2 / (2 * v)) * Real.exp (-(y - b) ^ 2 / 2) := by
    have h0 : Real.sqrt v = Real.exp (Real.log v / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv]; congr 1; ring
    rw [h0, ← Real.exp_add, ← Real.exp_add, llr]; congr 1; ring
  rw [h1, Real.coe_toNNReal v hv.le]
  have h2 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) v
  have h3 : Real.exp (-(y - 0) ^ 2 / (2 * v)) * Real.exp (y ^ 2 / (2 * v)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h4 : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have h5 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [h2]
  push_cast
  rw [mul_one, mul_one]
  calc _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(y - 0) ^ 2 / (2 * v))
        * Real.exp (y ^ 2 / (2 * v))) * Real.exp (-(y - b) ^ 2 / 2) := by field_simp
    _ = _ := by rw [h3, mul_one]

lemma integrable_sq_gaussian (b : ℝ) (v : ℝ≥0) : Integrable (fun y => y ^ 2) (gaussianReal b v) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

lemma integral_sq_gaussian (b : ℝ) (v : ℝ≥0) : ∫ y, y ^ 2 ∂(gaussianReal b v) = v + b ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := b) (v := v) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id, integral_id_gaussianReal] at h
  linarith

lemma llr_eq (b v y : ℝ) :
    llr b v y = (Real.log v / 2 - b ^ 2 / 2) + ((1 / (2 * v) - 1 / 2) * y ^ 2 + b * y) := by
  unfold llr; ring

lemma integrable_llr (b v : ℝ) : Integrable (llr b v) (gaussianReal b 1) := by
  have h1 := integrable_sq_gaussian b 1
  have h2 : Integrable (fun y : ℝ => y) (gaussianReal b 1) :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  have : llr b v = fun y => (Real.log v / 2 - b ^ 2 / 2)
      + ((1 / (2 * v) - 1 / 2) * y ^ 2 + b * y) := funext (llr_eq b v)
  rw [this]
  exact (integrable_const _).add ((h1.const_mul _).add (h2.const_mul _))

lemma integral_llr (b v : ℝ) :
    ∫ y, llr b v y ∂(gaussianReal b 1) = Real.log v / 2 + (1 + b ^ 2) / (2 * v) - 1 / 2 := by
  have h1 := integrable_sq_gaussian b 1
  have h2 : Integrable (fun y : ℝ => y) (gaussianReal b 1) :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  have e3 : ∫ y : ℝ, y ∂(gaussianReal b 1) = b := integral_id_gaussianReal
  simp_rw [llr_eq]
  have s1 : ∫ y : ℝ, ((Real.log v / 2 - b ^ 2 / 2) + ((1 / (2 * v) - 1 / 2) * y ^ 2 + b * y))
        ∂(gaussianReal b 1) = (∫ _ : ℝ, (Real.log v / 2 - b ^ 2 / 2) ∂(gaussianReal b 1))
        + ∫ y : ℝ, ((1 / (2 * v) - 1 / 2) * y ^ 2 + b * y) ∂(gaussianReal b 1) :=
    integral_add (integrable_const _) ((h1.const_mul _).add (h2.const_mul _))
  have s2 : ∫ y : ℝ, ((1 / (2 * v) - 1 / 2) * y ^ 2 + b * y) ∂(gaussianReal b 1)
      = (∫ y : ℝ, (1 / (2 * v) - 1 / 2) * y ^ 2 ∂(gaussianReal b 1))
        + ∫ y : ℝ, b * y ∂(gaussianReal b 1) :=
    integral_add (h1.const_mul _) (h2.const_mul _)
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_sq_gaussian, e3, integral_const]
  simp
  ring

/-- Gibbs / Donsker--Varadhan for an explicit log-density. -/
lemma change_of_measure {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ℓ : X → ℝ} (hℓ : Measurable ℓ) (hi : Integrable ℓ P)
    (hd : P = Q.withDensity fun x => ENNReal.ofReal (Real.exp (ℓ x))) {f : X → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂P ≤ ∫ x, ℓ x ∂P + Real.log (∫ x, Real.exp (f x) ∂Q) := by
  have hexp : Integrable (fun x => Real.exp (f x)) Q :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp B) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x)))
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall hB)
  set Z := ∫ x, Real.exp (f x) ∂Q with hZ
  have hZpos : 0 < Z := integral_exp_pos hexp
  have hdm : Measurable fun x => ENNReal.ofReal (Real.exp (ℓ x)) := hℓ.exp.ennreal_ofReal
  have hsm : ∀ x, (ENNReal.ofReal (Real.exp (ℓ x))).toReal • Real.exp (f x - ℓ x)
      = Real.exp (f x) := fun x => by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]; congr 1; ring
  have hlt : ∀ᵐ x ∂Q, ENNReal.ofReal (Real.exp (ℓ x)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h1 : Integrable (fun x => Real.exp (f x - ℓ x)) P := by
    rw [hd, integrable_withDensity_iff_integrable_smul₀' hdm.aemeasurable hlt]
    simp_rw [hsm]; exact hexp
  have h2 : ∫ x, Real.exp (f x - ℓ x) ∂P = Z := by
    rw [hd, integral_withDensity_eq_integral_toReal_smul hdm hlt]
    simp_rw [hsm]; rfl
  have h3 : ∀ x, f x - ℓ x - Real.log Z ≤ Real.exp (f x - ℓ x) / Z - 1 := fun x => by
    have := Real.add_one_le_exp (f x - ℓ x - Real.log Z)
    rw [Real.exp_sub, Real.exp_log hZpos] at this
    linarith
  have h4 : ∫ x, (f x - ℓ x - Real.log Z) ∂P ≤ ∫ x, (Real.exp (f x - ℓ x) / Z - 1) ∂P :=
    integral_mono ((hfi.sub hi).sub (integrable_const _)) ((h1.div_const _).sub (integrable_const _))
      h3
  have s1 : ∫ x, (f x - ℓ x - Real.log Z) ∂P = ∫ x, (f x - ℓ x) ∂P - ∫ _, Real.log Z ∂P :=
    integral_sub (hfi.sub hi) (integrable_const _)
  have s2 : ∫ x, (f x - ℓ x) ∂P = ∫ x, f x ∂P - ∫ x, ℓ x ∂P := integral_sub hfi hi
  have s3 : ∫ x, (Real.exp (f x - ℓ x) / Z - 1) ∂P
      = ∫ x, Real.exp (f x - ℓ x) / Z ∂P - ∫ _, (1 : ℝ) ∂P :=
    integral_sub (h1.div_const _) (integrable_const _)
  rw [s1, s2, s3, integral_div, h2, div_self hZpos.ne'] at h4
  simp at h4
  linarith

variable {ι : Type*} [Fintype ι]

lemma integrable_comp_coord {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {g : ℝ → ℝ}
    (i : ι) (hg : Integrable g (μ i)) : Integrable (fun y : ι → ℝ => g (y i)) (Measure.pi μ) := by
  have h := (measurePreserving_eval μ i).map_eq
  rw [← h] at hg
  exact hg.comp_measurable (measurable_pi_apply i)

lemma integral_comp_coord {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {g : ℝ → ℝ}
    (i : ι) (hg : Measurable g) : ∫ y : ι → ℝ, g (y i) ∂(Measure.pi μ) = ∫ y, g y ∂(μ i) := by
  have h := (measurePreserving_eval μ i).map_eq
  conv_rhs => rw [← h]
  exact (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm

/-- A shifted standard Gaussian vector has a density with respect to the reference law. -/
lemma pi_gaussian_eq_withDensity (b : ι → ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (Measure.pi fun i => gaussianReal (b i) 1)
      = (Measure.pi fun i => gaussianReal 0 (v i).toNNReal).withDensity
        fun y => ENNReal.ofReal (Real.exp (∑ i, llr (b i) (v i) (y i))) := by
  have h1 : (fun i => gaussianReal (b i) 1) = fun i => (gaussianReal 0 (v i).toNNReal).withDensity
      (fun y => ENNReal.ofReal (Real.exp (llr (b i) (v i) y))) :=
    funext fun i => (gaussian_withDensity (b i) (hv i)).symm
  have h2 : ∀ i, SigmaFinite ((gaussianReal 0 (v i).toNNReal).withDensity
      (fun y => ENNReal.ofReal (Real.exp (llr (b i) (v i) y)))) := fun i => by
    rw [gaussian_withDensity (b i) (hv i)]; infer_instance
  rw [h1, pi_withDensity (μ := fun i => gaussianReal 0 (v i).toNNReal)
    (f := fun i y => ENNReal.ofReal (Real.exp (llr (b i) (v i) y)))
    fun i => (measurable_llr _ _).exp.ennreal_ofReal]
  congr 1
  funext y
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

/-- Fano-type bound: `M` disjoint decision regions for shifted standard Gaussian vectors. -/
theorem fano_gaussian {M : ℕ} (hM : 0 < M) (b : Fin M → ι → ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (D : Fin M → Set (ι → ℝ)) (hD : ∀ w, MeasurableSet (D w))
    (hdis : Pairwise fun w w' => Disjoint (D w) (D w')) {ε : ℝ} (herr : ∀ w, (Measure.pi fun i => gaussianReal (b w i) 1).real (D w)ᶜ ≤ ε) :
    (1 - ε) * Real.log M ≤ Real.log 2 + (∑ w, ∑ i,
      (Real.log (v i) / 2 + (1 + b w i ^ 2) / (2 * v i) - 1 / 2)) / M := by
  classical
  set Q : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal 0 (v i).toNNReal with hQ
  set t : ℝ := Real.log M with ht
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ht0 : 0 ≤ t := Real.log_nonneg hM1
  have hexpt : Real.exp t = M := Real.exp_log (by linarith)
  have main : ∀ w, (1 - ε) * t ≤ ∑ i, (Real.log (v i) / 2 + (1 + b w i ^ 2) / (2 * v i) - 1 / 2)
      + (Real.log 2 + ((M - 1) * Q.real (D w) - 1) / 2) := by
    intro w
    set Pw : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (b w i) 1 with hPw
    set ℓ : (ι → ℝ) → ℝ := fun y => ∑ i, llr (b w i) (v i) (y i) with hℓ
    have hℓm : Measurable ℓ :=
      Finset.measurable_sum _ fun i _ => (measurable_llr _ _).comp (measurable_pi_apply i)
    have hci : ∀ i, Integrable (fun y : ι → ℝ => llr (b w i) (v i) (y i)) Pw := fun i =>
      integrable_comp_coord (μ := fun i => gaussianReal (b w i) 1) i (integrable_llr (b w i) (v i))
    have hint : ∫ y, ℓ y ∂Pw
        = ∑ i, (Real.log (v i) / 2 + (1 + b w i ^ 2) / (2 * v i) - 1 / 2) := by
      refine (integral_finsetSum _ fun i _ => hci i).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_llr]
      exact integral_comp_coord (μ := fun i => gaussianReal (b w i) 1) i (measurable_llr _ _)
    have hdens : Pw = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ℓ y)) :=
      pi_gaussian_eq_withDensity (b w) hv
    set f : (ι → ℝ) → ℝ := (D w).indicator fun _ => t with hf
    have hfm : Measurable f := measurable_const.indicator (hD w)
    have hfb : ∀ y, |f y| ≤ t := fun y => by
      rw [hf]; by_cases hy : y ∈ D w
      · rw [indicator_of_mem hy, abs_of_nonneg ht0]
      · rw [indicator_of_notMem hy, abs_zero]; exact ht0
    have hcm := change_of_measure hℓm (integrable_finsetSum _ fun i _ => hci i) hdens hfm hfb
    have e1 : ∫ y, f y ∂Pw = Pw.real (D w) * t := by
      rw [hf, integral_indicator_const _ (hD w), smul_eq_mul]
    have e2 : ∫ y, Real.exp (f y) ∂Q = 1 + (M - 1) * Q.real (D w) := by
      have : ∀ y, Real.exp (f y) = 1 + (D w).indicator (fun _ => (M : ℝ) - 1) y := fun y => by
        rw [hf]; by_cases hy : y ∈ D w
        · rw [indicator_of_mem hy, indicator_of_mem hy, hexpt]; ring
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, Real.exp_zero, add_zero]
      simp_rw [this]
      have s1 : ∫ y, (1 + (D w).indicator (fun _ => (M : ℝ) - 1) y) ∂Q
          = (∫ _, (1 : ℝ) ∂Q) + ∫ y, (D w).indicator (fun _ => (M : ℝ) - 1) y ∂Q :=
        integral_add (integrable_const _) ((integrable_const _).indicator (hD w))
      rw [s1, integral_indicator_const _ (hD w)]
      simp [mul_comm]
    have e3 : 1 - ε ≤ Pw.real (D w) := by
      have := herr w
      rw [probReal_compl_eq_one_sub (hD w)] at this
      linarith
    have hq0 : 0 ≤ Q.real (D w) := measureReal_nonneg
    have e4 : Real.log (1 + (M - 1) * Q.real (D w))
        ≤ Real.log 2 + ((M - 1) * Q.real (D w) - 1) / 2 := by
      have hp : 0 < 1 + (M - 1) * Q.real (D w) := by nlinarith
      have := Real.log_le_sub_one_of_pos (div_pos hp two_pos)
      rw [Real.log_div hp.ne' two_ne_zero] at this
      linarith
    rw [e1, e2, hint] at hcm
    have : (1 - ε) * t ≤ Pw.real (D w) * t := mul_le_mul_of_nonneg_right e3 ht0
    linarith
  have hsumQ : ∑ w, Q.real (D w) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab => hdis hab) fun w _ => hD w]
    exact measureReal_le_one
  have hs := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => main w
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hMpos : (0 : ℝ) < M := by linarith
  have h6 : (M - 1) * ∑ w, Q.real (D w) ≤ M - 1 :=
    mul_le_of_le_one_right (by linarith) hsumQ
  rw [← mul_le_mul_iff_right₀ hMpos, mul_add, mul_div_cancel₀ _ hMpos.ne']
  linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
