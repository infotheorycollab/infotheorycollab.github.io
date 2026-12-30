import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.MinimaxMain
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian laws `N(m, S)`: affine images, sums, shift densities
-/

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Gaussian law on `ℝ^ι` with mean `m` and covariance `S`. -/
noncomputable def gN (m : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (toLp 2 m) S

instance (m : ι → ℝ) (S : Matrix ι ι ℝ) : IsProbabilityMeasure (gN m S) := by
  unfold gN; infer_instance

lemma inner_eq_dot (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma charFun_gN {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : ι → ℝ) (t : EuclideanSpace ℝ ι) :
    charFun (gN m S) t = Complex.exp ((t.ofLp ⬝ᵥ m : ℝ) * Complex.I -
      (t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) / 2) := by
  rw [gN, charFun_multivariateGaussian hS, inner_eq_dot]

/-- Affine image plus independent Gaussian noise. -/
theorem gN_sim {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef)
    (h₂ : S₂.PosSemidef) (B : Matrix κ ι ℝ) (m : ι → ℝ) (c : κ → ℝ) :
    ((gN m S₁).prod (gN 0 S₂)).map
      (fun p => (toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ)) =
      gN (B *ᵥ m + c) (B * S₁ * Bᵀ + S₂) := by
  have hT : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ)) := by
    have : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ)) := by fun_prop
    exact this.measurable
  haveI : IsProbabilityMeasure (((gN m S₁).prod (gN 0 S₂)).map
      (fun p => (toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ))) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  have hS : (B * S₁ * Bᵀ + S₂).PosSemidef := by
    have := h₁.mul_mul_conjTranspose_same B
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.add h₂
  rw [charFun_gN hS, charFun_apply, integral_map hT.aemeasurable (by fun_prop)]
  have hsplit : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      Complex.exp (((⟪(toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ), t⟫ : ℝ) : ℂ) *
        Complex.I) = Complex.exp ((c ⬝ᵥ t.ofLp : ℝ) * Complex.I) *
        (Complex.exp ((⟪p.1, (toLp 2 (Bᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι)⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪p.2, t⟫ : ℝ) * Complex.I)) := by
    intro p
    rw [← Complex.exp_add, ← Complex.exp_add, inner_eq_dot, inner_eq_dot, inner_eq_dot]
    congr 1
    have : (B *ᵥ p.1.ofLp) ⬝ᵥ t.ofLp = p.1.ofLp ⬝ᵥ (Bᵀ *ᵥ t.ofLp) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    simp only [add_dotProduct, this]
    push_cast; ring
  simp_rw [hsplit]
  rw [integral_const_mul, integral_prod_mul (fun x : EuclideanSpace ℝ ι =>
    Complex.exp ((⟪x, (toLp 2 (Bᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι)⟫ : ℝ) * Complex.I))
    (fun y : EuclideanSpace ℝ κ => Complex.exp ((⟪y, t⟫ : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_gN h₁, charFun_gN h₂, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  have e1 : (Bᵀ *ᵥ t.ofLp) ⬝ᵥ m = t.ofLp ⬝ᵥ B *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have e2 : (Bᵀ *ᵥ t.ofLp) ⬝ᵥ S₁ *ᵥ (Bᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (B * S₁ * Bᵀ) *ᵥ t.ofLp := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t.ofLp B, ← mulVec_transpose]
  simp only [e1, e2, add_mulVec, dotProduct_add, dotProduct_zero, dotProduct_comm c]
  push_cast; ring

lemma gN_zero_cov (m : ι → ℝ) : gN m (0 : Matrix ι ι ℝ) = Measure.dirac (toLp 2 m) := by
  haveI : IsProbabilityMeasure (Measure.dirac (toLp 2 m : EuclideanSpace ℝ ι)) := inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_gN PosSemidef.zero, charFun_dirac, inner_eq_dot]
  simp [dotProduct_comm]

theorem gN_map {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix κ ι ℝ) (m : ι → ℝ)
    (c : κ → ℝ) :
    (gN m S).map (fun x => (toLp 2 (B *ᵥ x.ofLp + c) : EuclideanSpace ℝ κ)) =
      gN (B *ᵥ m + c) (B * S * Bᵀ) := by
  have h := gN_sim hS (PosSemidef.zero : (0 : Matrix κ κ ℝ).PosSemidef) B m c
  rw [add_zero, gN_zero_cov, Measure.prod_dirac, Measure.map_map] at h
  · rw [← h]
    congr 1
    ext x i; simp
  · have : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ =>
      (toLp 2 (B *ᵥ p.1.ofLp + c + p.2.ofLp) : EuclideanSpace ℝ κ)) := by fun_prop
    exact this.measurable
  · exact measurable_id.prodMk measurable_const

/-! ### Densities -/

section Pi

variable {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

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
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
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

lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (fun x => g (f x))).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

lemma measurable_ratio (m : ℝ) (v : ℝ≥0) : Measurable fun x =>
    ENNReal.ofReal (gaussianPDFReal m v x / gaussianPDFReal 0 1 x) :=
  ((measurable_gaussianPDFReal m v).div (measurable_gaussianPDFReal 0 1)).ennreal_ofReal

/-- Density of `N(m, v)` with respect to `N(0,1)`. -/
lemma gaussianReal_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = (gaussianReal 0 1).withDensity fun x =>
      ENNReal.ofReal (gaussianPDFReal m v x / gaussianPDFReal 0 1 x) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero 0 h1,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (measurable_ratio m v)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 x h1).ne']

lemma gaussianPDF_ratio_shift (a x : ℝ) :
    gaussianPDFReal a 1 x / gaussianPDFReal 0 1 x = Real.exp (a * x - a ^ 2 / 2) := by
  simp only [gaussianPDFReal]
  rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1; simp; ring

/-- Standard Gaussian product measure on functions. -/
noncomputable def stdPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

instance : IsProbabilityMeasure (stdPi ι) := by unfold stdPi; infer_instance

lemma stdPi_map_toLp : (stdPi ι).map (toLp 2) = gN (0 : ι → ℝ) 1 := by
  rw [stdPi, map_pi_eq_stdGaussian, gN]; exact multivariateGaussian_zero_one.symm

lemma stdPi_shift (a : ι → ℝ) :
    (stdPi ι).map (fun z => a + z) =
      (stdPi ι).withDensity fun z => ENNReal.ofReal (Real.exp (a ⬝ᵥ z - a ⬝ᵥ a / 2)) := by
  have h1 : (stdPi ι).map (fun z => a + z) = Measure.pi fun i => gaussianReal (a i) 1 := by
    have := (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun i x => a i + x)
      fun i => by fun_prop)
    simp only [gaussianReal_map_const_add, zero_add] at this
    rw [← this]; rfl
  rw [h1]
  have h2 : ∀ i, gaussianReal (a i) 1 = (gaussianReal 0 1).withDensity fun x =>
      ENNReal.ofReal (gaussianPDFReal (a i) 1 x / gaussianPDFReal 0 1 x) := fun i =>
    gaussianReal_withDensity (a i) one_ne_zero
  haveI : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity fun x =>
      ENNReal.ofReal (gaussianPDFReal (a i) 1 x / gaussianPDFReal 0 1 x)) := fun i => by
    rw [← h2 i]; infer_instance
  simp_rw [h2]
  rw [pi_withDensity (μ := fun _ : ι => gaussianReal 0 1) (fun i => measurable_ratio (a i) 1)]
  unfold stdPi
  congr 1
  ext z
  simp_rw [gaussianPDF_ratio_shift]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Gaussian law as image of the standard product law under any square root. -/
lemma gN_eq_map {S : Matrix ι ι ℝ} (R : Matrix ι κ ℝ) (hR : R * Rᵀ = S) (m : ι → ℝ) :
    gN m S = (stdPi κ).map fun z => (toLp 2 (R *ᵥ z + m) : EuclideanSpace ℝ ι) := by
  have h := gN_map (PosSemidef.one : (1 : Matrix κ κ ℝ).PosSemidef) R 0 m
  rw [mulVec_zero, zero_add, Matrix.mul_one, hR] at h
  rw [← h, ← stdPi_map_toLp, Measure.map_map]
  · rfl
  · have : Continuous fun x : EuclideanSpace ℝ κ =>
      (toLp 2 (R *ᵥ x.ofLp + m) : EuclideanSpace ℝ ι) := by fun_prop
    exact this.measurable
  · fun_prop

/-- Every positive definite matrix has an invertible square root factor. -/
lemma exists_root {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ R : Matrix ι ι ℝ, R * Rᵀ = S ∧ IsUnit R.det := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have h2 : ∃ R : Matrix ι ι ℝ, Rᵀ = R ∧ R * R = S := by
    refine ⟨CFC.sqrt S, ?_, CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg⟩
    have := (CFC.sqrt_nonneg S).isSelfAdjoint
    rwa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨R, hRt, hR⟩ := h2
  refine ⟨R, by rw [hRt, hR], ?_⟩
  have h1 : S.det ≠ 0 := hS.det_pos.ne'
  rw [← hR, det_mul] at h1
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)

/-- Gaussian likelihood ratio of `N(h,S)` relative to `N(0,S)`. -/
noncomputable def gLR (S : Matrix ι ι ℝ) (h : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (h ⬝ᵥ S⁻¹ *ᵥ x.ofLp - h ⬝ᵥ S⁻¹ *ᵥ h / 2)

lemma continuous_gLR (S : Matrix ι ι ℝ) (h : ι → ℝ) : Continuous (gLR S h) := by
  unfold gLR; fun_prop

theorem gN_withDensity {S : Matrix ι ι ℝ} (hS : S.PosDef) (h : ι → ℝ) :
    gN h S = (gN 0 S).withDensity fun x => ENNReal.ofReal (gLR S h x) := by
  obtain ⟨R, hR, hu⟩ := exists_root hS
  have hRi : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hRi' : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hSi : S⁻¹ = (R⁻¹)ᵀ * R⁻¹ := by
    rw [← hR, Matrix.mul_inv_rev, transpose_nonsing_inv]
  have hm0 : Continuous fun z : ι → ℝ => (toLp 2 (R *ᵥ z + 0) : EuclideanSpace ℝ ι) := by fun_prop
  rw [gN_eq_map R hR 0, ← map_withDensity_comp hm0.measurable
    (continuous_gLR S h).measurable.ennreal_ofReal]
  have h1 : (fun z : ι → ℝ => ENNReal.ofReal (gLR S h (toLp 2 (R *ᵥ z + 0)))) =
      fun z => ENNReal.ofReal (Real.exp ((R⁻¹ *ᵥ h) ⬝ᵥ z - (R⁻¹ *ᵥ h) ⬝ᵥ (R⁻¹ *ᵥ h) / 2)) := by
    funext z
    unfold gLR
    rw [hSi]
    congr 3
    · simp only [add_zero, ← mulVec_mulVec]
      rw [mulVec_mulVec z R⁻¹ R, hRi', one_mulVec, dotProduct_mulVec, vecMul_transpose]
    · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1, ← stdPi_shift, Measure.map_map hm0.measurable (by fun_prop), gN_eq_map R hR h]
  congr 1
  funext z
  simp only [Function.comp, mulVec_add, mulVec_mulVec, hRi, one_mulVec, add_zero, add_comm]

lemma gN_ac {S : Matrix ι ι ℝ} (hS : S.PosDef) (h : ι → ℝ) : gN h S ≪ gN 0 S := by
  rw [gN_withDensity hS h]; exact withDensity_absolutelyContinuous _ _

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
