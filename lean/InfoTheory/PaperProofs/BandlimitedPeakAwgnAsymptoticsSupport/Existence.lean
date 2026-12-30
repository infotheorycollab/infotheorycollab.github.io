import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Defs

/-! # White noise exists -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

section

variable {ι : Type*}

/-- A sequence of independent standard Gaussian variables. -/
noncomputable abbrev iid (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

lemma memLp_coord (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (iid ι) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  exact h.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i)

/-- Coordinate variables as elements of `L²`. -/
noncomputable def crd (i : ι) : Lp ℝ 2 (iid ι) := (memLp_coord i).toLp _

lemma charFun_coords (s : Finset ι) (c : ι → ℝ) :
    ∫ ω, Complex.exp (((∑ i ∈ s, c i * ω i : ℝ) : ℂ) * Complex.I) ∂(iid ι)
      = Complex.exp (-(((∑ i ∈ s, c i ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 := Measure.infinitePi_map_restrict (μ := fun _ : ι => gaussianReal 0 1) (I := s)
  have h2 : ∫ ω, Complex.exp (((∑ i ∈ s, c i * ω i : ℝ) : ℂ) * Complex.I) ∂(iid ι)
      = ∫ z : s → ℝ, ∏ i : s, Complex.exp ((c i : ℂ) * z i * Complex.I)
          ∂(Measure.pi fun _ : s => gaussianReal 0 1) := by
    rw [← h1, integral_map (by fun_prop)
      (continuous_finsetProd _ fun i _ => by fun_prop).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Finset.restrict]
    rw [← Complex.exp_sum, Finset.sum_coe_sort s (fun i => (c i : ℂ) * ω i * Complex.I),
      ← Finset.sum_mul]
    push_cast; rfl
  rw [h2, integral_fintype_prod_eq_prod (fun (i : s) (x : ℝ) =>
    Complex.exp ((c i : ℂ) * x * Complex.I))]
  have h3 : ∀ i : s, ∫ x, Complex.exp ((c i : ℂ) * x * Complex.I) ∂(gaussianReal 0 1)
      = Complex.exp (-(((c i) ^ 2 / 2 : ℝ) : ℂ)) := fun i => by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [h3]
  rw [← Complex.exp_sum, Finset.sum_coe_sort s (fun i => -(((c i) ^ 2 / 2 : ℝ) : ℂ))]
  congr 1
  rw [Finset.sum_neg_distrib, Finset.sum_div]; push_cast; rfl

lemma crd_inner_self (i : ι) : inner ℝ (crd i) (crd i) = (1 : ℝ) := by
  rw [L2.inner_def]
  have h1 : ∫ ω, inner ℝ (crd i ω) (crd i ω) ∂(iid ι) = ∫ ω : ι → ℝ, (ω i) ^ 2 ∂(iid ι) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coord i).coeFn_toLp] with ω h
    rw [show crd i ω = ω i from h]; simp [sq]
  rw [h1, ← integral_map (φ := fun ω : ι → ℝ => ω i) (f := fun x : ℝ => x ^ 2)
    (measurable_pi_apply i).aemeasurable
    (by fun_prop), Measure.infinitePi_map_eval]
  have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
  simpa using h2

lemma crd_inner_ne {i j : ι} (hij : i ≠ j) : inner ℝ (crd i) (crd j) = (0 : ℝ) := by
  rw [L2.inner_def]
  have h1 : ∫ ω, inner ℝ (crd i ω) (crd j ω) ∂(iid ι) = ∫ ω : ι → ℝ, ω i * ω j ∂(iid ι) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coord i).coeFn_toLp, (memLp_coord j).coeFn_toLp] with ω h h'
    rw [show crd i ω = ω i from h, show crd j ω = ω j from h']; simp [mul_comm]
  have hind : IndepFun (fun ω : ι → ℝ => ω i) (fun ω => ω j) (iid ι) :=
    (iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => measurable_id)).indepFun hij
  have h2 := hind.integral_fun_mul_eq_mul_integral
    (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
  have h3 : ∫ ω : ι → ℝ, ω i ∂(iid ι) = 0 := by
    rw [← integral_map (φ := fun ω : ι → ℝ => ω i) (f := fun x : ℝ => x)
      (measurable_pi_apply i).aemeasurable
      (by fun_prop), Measure.infinitePi_map_eval]
    exact integral_id_gaussianReal
  rw [h1, h2, h3, zero_mul]

lemma crd_orthonormal : Orthonormal ℝ (crd : ι → Lp ℝ 2 (iid ι)) := by
  classical
  refine orthonormal_iff_ite.2 fun i j => ?_
  split_ifs with h
  · subst h; exact crd_inner_self i
  · exact crd_inner_ne h

/-- The isometry sending a Hilbert basis to independent standard Gaussian variables. -/
noncomputable def noiseMap (b : HilbertBasis ι ℝ Sig) : Sig →ₗᵢ[ℝ] Lp ℝ 2 (iid ι) :=
  (crd_orthonormal (ι := ι)).orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

lemma noiseMap_basis (b : HilbertBasis ι ℝ Sig) (i : ι) : noiseMap b (b i) = crd i := by
  classical
  unfold noiseMap
  change (crd_orthonormal (ι := ι)).orthogonalFamily.linearIsometry (b.repr (b i)) = crd i
  rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- The characteristic functional. -/
noncomputable def cf (b : HilbertBasis ι ℝ Sig) (v : Sig) : ℂ :=
  ∫ ω, Complex.exp ((noiseMap b v ω : ℂ) * Complex.I) ∂(iid ι)

lemma exp_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma integrable_cexp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    Integrable (fun x => Complex.exp ((f x : ℂ) * Complex.I)) μ := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun x => ?_)
  · have hc : Continuous fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) := by fun_prop
    exact hc.comp_aestronglyMeasurable hf
  · rw [Complex.norm_exp_ofReal_mul_I]

lemma cf_sub_le (b : HilbertBasis ι ℝ Sig) (v v' : Sig) : ‖cf b v - cf b v'‖ ≤ ‖v - v'‖ := by
  rcases eq_or_ne v v' with rfl | hne
  · simp
  have hd : 0 < ‖v - v'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set d := ‖v - v'‖ with hdd
  have hm := fun u => (Lp.memLp (noiseMap b u)).aestronglyMeasurable
  unfold cf
  rw [← integral_sub (integrable_cexp (hm v)) (integrable_cexp (hm v'))]
  have hsq : ∫ ω, (noiseMap b (v - v') ω) ^ 2 ∂(iid ι) = d ^ 2 := by
    rw [hdd, ← (noiseMap b).norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [sq]
  have hi : Integrable (fun ω => (noiseMap b (v - v') ω) ^ 2) (iid ι) :=
    (Lp.memLp (noiseMap b (v - v'))).integrable_sq
  calc _ ≤ ∫ ω, (d / 2 + (noiseMap b (v - v') ω) ^ 2 / (2 * d)) ∂(iid ι) := by
        refine norm_integral_le_of_norm_le ((integrable_const _).add (hi.div_const _)) ?_
        have h1 : noiseMap b (v - v') = noiseMap b v - noiseMap b v' := map_sub _ _ _
        filter_upwards [Lp.coeFn_sub (noiseMap b v) (noiseMap b v')] with ω h2
        refine (exp_sub_le _ _).trans ?_
        rw [h1, h2, Pi.sub_apply, ← sq_abs (_ - _)]
        set x := |noiseMap b v ω - noiseMap b v' ω|
        have h3 : d / 2 + x ^ 2 / (2 * d) - x = (d - x) ^ 2 / (2 * d) := by field_simp; ring
        have h4 : 0 ≤ (d - x) ^ 2 / (2 * d) := by positivity
        linarith
    _ = d := by
        rw [integral_add (integrable_const _) (hi.div_const _), integral_div (2 * d), hsq]
        simp; field_simp; ring

lemma cf_span (b : HilbertBasis ι ℝ Sig) {v : Sig} (hv : v ∈ Submodule.span ℝ (Set.range b)) :
    cf b v = Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
  have h1 : (c.sum fun i a => a • b i) = ∑ i ∈ c.support, c i • b i := rfl
  rw [h1]
  have h2 : ‖∑ i ∈ c.support, c i • b i‖ ^ 2 = ∑ i ∈ c.support, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp [sq]
  rw [h2, ← charFun_coords]
  unfold cf
  refine integral_congr_ae ?_
  have h3 : noiseMap b (∑ i ∈ c.support, c i • b i) = ∑ i ∈ c.support, c i • crd i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, noiseMap_basis]
  have h4 : ∀ᵐ ω ∂(iid ι), ∀ i ∈ c.support, crd i ω = ω i :=
    (Finset.eventually_all _).2 fun i _ => (memLp_coord i).coeFn_toLp
  have h5 : ∀ᵐ ω ∂(iid ι), ∀ i ∈ c.support, (c i • crd i : Lp ℝ 2 (iid ι)) ω = c i * crd i ω :=
    (Finset.eventually_all _).2 fun i _ => Lp.coeFn_smul (c i) (crd i)
  filter_upwards [Lp.coeFn_finsetSum c.support fun i => c i • crd i, h4, h5] with ω e1 e2 e3
  rw [h3, e1, Finset.sum_apply, Finset.sum_congr rfl fun i hi => by rw [e3 i hi, e2 i hi]]

lemma cf_eq (b : HilbertBasis ι ℝ Sig) (v : Sig) :
    cf b v = Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have hc : Continuous (cf b) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun v v' => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact cf_sub_le b v v').continuous
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set Sig) := by
    have := b.dense_span
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact this
  have h := hc.ext_on hd (g := fun v => Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ))) (by fun_prop)
    fun v hv => cf_span b hv
  exact congrFun h v

end

/-- **White noise exists.** -/
theorem exists_whiteNoise : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : Sig → Ω → ℝ) (P : Measure Ω),
    IsWhiteNoise W P := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ Sig
  refine ⟨w → ℝ, inferInstance, fun h => noiseMap b h, iid w,
    fun h => (Lp.stronglyMeasurable (noiseMap b h)).measurable, fun I c => ?_⟩
  have hm : Measurable fun ω => ∑ h ∈ I, c h * noiseMap b h ω :=
    Finset.measurable_sum _ fun h _ =>
      (Lp.stronglyMeasurable (noiseMap b h)).measurable.const_mul _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  set v := t • ∑ h ∈ I, c h • h with hv
  have h1 : ∫ ω, Complex.exp (t * ((∑ h ∈ I, c h * noiseMap b h ω : ℝ) : ℂ) * Complex.I) ∂(iid w)
      = cf b v := by
    unfold cf
    refine integral_congr_ae ?_
    have h3 : noiseMap b v = t • ∑ h ∈ I, c h • noiseMap b h := by
      rw [hv, map_smul, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun h _ => map_smul _ _ _)
    have h5 : ∀ᵐ ω ∂(iid w), ∀ h ∈ I, (c h • noiseMap b h : Lp ℝ 2 (iid w)) ω
        = c h * noiseMap b h ω :=
      (Finset.eventually_all _).2 fun h _ => Lp.coeFn_smul (c h) (noiseMap b h)
    filter_upwards [Lp.coeFn_smul t (∑ h ∈ I, c h • noiseMap b h),
      Lp.coeFn_finsetSum I fun h => c h • noiseMap b h, h5] with ω e1 e2 e3
    rw [h3, e1, Pi.smul_apply, e2, Finset.sum_apply, Finset.sum_congr rfl e3, smul_eq_mul]
    push_cast; rfl
  rw [h1, cf_eq, hv, norm_smul]
  congr 1
  rw [mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
