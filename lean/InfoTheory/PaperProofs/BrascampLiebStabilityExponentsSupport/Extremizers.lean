import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CitedInputs
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Distances

/-! # Structure of the extremizer set (Proposition 1, part 4) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- First-order comparison at a perturbation of size `s ↓ 0`. -/
theorem le_of_perturbation {a b c : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → 1 + ((1 + s) ^ c - 1) * a ≤ (1 + s * b) ^ c) : a ≤ b := by
  let φ : ℝ → ℝ := fun s => (1 + s * b) ^ c - ((1 + s) ^ c - 1) * a
  have h1 : HasDerivAt (fun s : ℝ => (1 + s * b) ^ c) (b * c * (1 + 0 * b) ^ (c - 1)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => 1 + s * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add 1
    exact h0.rpow_const (Or.inl (by norm_num))
  have h2 : HasDerivAt (fun s : ℝ => ((1 + s) ^ c - 1) * a) ((1 * c * (1 + 0) ^ (c - 1)) * a) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    exact ((h0.rpow_const (p := c) (Or.inl (by norm_num))).sub_const 1).mul_const a
  have h3 : HasDerivAt φ (c * (b - a)) 0 := by
    have := h1.sub h2
    simp only [zero_mul, add_zero, one_rpow, mul_one, one_mul] at this
    convert this using 1
    ring
  have h4 := h3.tendsto_slope_zero_right
  have h5 : 0 ≤ c * (b - a) := by
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have h6 := h s hs'
    have h7 : φ 0 = 1 := by simp [φ]
    rw [zero_add, h7, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr hs'.le) ?_
    change 0 ≤ (1 + s * b) ^ c - ((1 + s) ^ c - 1) * a - 1
    linarith
  have := nonneg_of_mul_nonneg_right h5 hc
  linarith

section Translate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Translations preserve admissibility. -/
theorem IsAdm.translate {μ : Measure V} (h : IsAdm μ) (m : V) : IsAdm (μ.map (fun x => x + m)) := by
  have := h.prob
  have hm : Measurable (fun x : V => x + m) := measurable_add_const m
  have he : MeasurableEmbedding (fun x : V => x + m) := measurableEmbedding_addRight m
  have hv : (volume : Measure V).map (fun x => x + m) = volume := map_add_right_eq_self _ m
  have := isProb_map μ hm
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · have := h.ac.map hm
    rwa [hv] at this
  · rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    refine ((h.sq.const_mul 2).add (integrable_const (2 * ‖m‖ ^ 2))).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, norm_pow, norm_norm, Pi.add_apply]
    have h1 := norm_add_le x m
    nlinarith [norm_nonneg (x + m), norm_nonneg x, norm_nonneg m, sq_nonneg (‖x‖ - ‖m‖)]
  · rw [he.integrable_map_iff]
    refine h.ent.congr ?_
    have h1 := h.ac.ae_le (he.rnDeriv_map μ volume)
    rw [hv] at h1
    filter_upwards [h1] with x hx
    simp only [Function.comp_apply, llr_def]
    rw [hx]

/-- A nonzero linear functional of a standard Gaussian is a nondegenerate real Gaussian. -/
theorem stdGaussian_map_inner (w : V) :
    (stdGaussian V).map (fun x => ⟪w, x⟫) = gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian V) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  exact h

end Translate

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

namespace Datum
variable {D : Datum ι V H}

theorem productLaw_prob {g : ∀ j, H j → ℝ≥0∞} (hg : g ∈ D.extTuples) :
    IsProbabilityMeasure (D.productLaw g) := ⟨by
  rw [productLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hg.2.2⟩

/-- **Proposition 1(4), marginals.** The law with density `∏ g_j(P_j x)^{c_j}` built from a
normalized extremizing tuple has `B_k`-marginal density `g_k`. -/
theorem IsGeom.map_productLaw (hG : D.IsGeom) {g : ∀ j, H j → ℝ≥0∞} (hg : g ∈ D.extTuples)
    (k : ι) : (D.productLaw g).map (D.B k) = volume.withDensity (g k) := by
  classical
  have hq := productLaw_prob hg
  have hq' := isProb_map (D.productLaw g) (D.B k).measurable
  have hν : IsProbabilityMeasure (volume.withDensity (g k)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hg.2.1 k]⟩
  have hle : ∀ A : Set (H k), MeasurableSet A →
      ((D.productLaw g).map (D.B k) A).toReal ≤ (volume.withDensity (g k) A).toReal := by
    intro A hA
    refine le_of_perturbation (D.cpos k) ENNReal.toReal_nonneg fun s hs => ?_
    set a := (D.productLaw g).map (D.B k) A with ha
    set b := volume.withDensity (g k) A with hb
    have hat : a ≠ ∞ := measure_ne_top _ _
    have hbt : b ≠ ∞ := measure_ne_top _ _
    let w : H k → ℝ≥0∞ := fun y => 1 + A.indicator (fun _ => ENNReal.ofReal s) y
    have hw : Measurable w := by
      change Measurable fun y : H k => (1 : ℝ≥0∞) + A.indicator (fun _ : H k => ENNReal.ofReal s) y
      exact Measurable.add measurable_const
        (Measurable.indicator (f := fun _ : H k => ENNReal.ofReal s) measurable_const hA)
    let Wt : ∀ j, H j → ℝ≥0∞ := Function.update (fun _ _ => 1) k w
    have hWk : Wt k = w := Function.update_self ..
    have hWj : ∀ j, j ≠ k → Wt j = fun _ => 1 := fun j hj => Function.update_of_ne hj ..
    let f : ∀ j, H j → ℝ≥0∞ := fun j y => g j y * Wt j y
    have hWm : ∀ j, Measurable (Wt j) := fun j => by
      by_cases hj : j = k
      · subst hj; rw [hWk]; exact hw
      · rw [hWj j hj]; exact measurable_const
    have hf : ∀ j, Measurable (f j) := fun j => (hg.1 j).mul (hWm j)
    have hfk : ∫⁻ y, f k y = 1 + ENNReal.ofReal s * b := by
      have h1 : ∀ y, f k y = g k y + ENNReal.ofReal s * A.indicator (g k) y := fun y => by
        simp only [f, hWk, w]
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
      simp_rw [h1]
      rw [lintegral_add_left (hg.1 k), lintegral_const_mul _ ((hg.1 k).indicator hA), hg.2.1 k,
        lintegral_indicator hA, hb, withDensity_apply _ hA]
    have hfj : ∀ j, j ≠ k → ∫⁻ y, f j y = 1 := fun j hj => by
      simp only [f, hWj j hj, mul_one]; exact hg.2.1 j
    have hfin : ∀ j, ∫⁻ y, f j y ≠ ∞ := fun j => by
      by_cases hj : j = k
      · subst hj; rw [hfk]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbt⟩
      · rw [hfj j hj]; exact ENNReal.one_ne_top
    have hv := D.valid_BL hG.BL_ne_top f hf hfin
    rw [hG.bl, one_mul, Finset.prod_eq_single_of_mem k (Finset.mem_univ k)
      (fun j _ hj => by rw [hfj j hj, ENNReal.one_rpow]), hfk] at hv
    have hint : ∀ x, D.integrand f x = D.integrand g x * w (D.B k x) ^ D.c k := fun x => by
      unfold integrand
      simp only [f]
      simp_rw [fun j => ENNReal.mul_rpow_of_nonneg (g j (D.B j x)) (Wt j (D.B j x)) (D.cpos j).le]
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single_of_mem k (Finset.mem_univ k)
        (f := fun j => Wt j (D.B j x) ^ D.c j)
        (fun j _ hj => by rw [hWj j hj, ENNReal.one_rpow]), hWk]
    set T : ℝ≥0∞ := ENNReal.ofReal ((1 + s) ^ D.c k - 1) with hT
    have hT0 : 0 ≤ (1 + s) ^ D.c k - 1 := by
      have := one_le_rpow (show (1 : ℝ) ≤ 1 + s by linarith) (D.cpos k).le
      linarith
    have hwT : ∀ y, w y ^ D.c k = 1 + A.indicator (fun _ => T) y := fun y => by
      simp only [w]
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hT, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one hs.le, ← ENNReal.ofReal_add zero_le_one hT0,
          ENNReal.ofReal_rpow_of_nonneg (by linarith) (D.cpos k).le]
        congr 1; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, add_zero, ENNReal.one_rpow]
    have hform : D.form f = 1 + T * a := by
      have hBA : MeasurableSet (D.B k ⁻¹' A) := (D.B k).measurable hA
      have h1 : ∀ x, D.integrand f x = D.integrand g x +
          T * (D.B k ⁻¹' A).indicator (D.integrand g) x := fun x => by
        rw [hint, hwT]
        by_cases hy : D.B k x ∈ A
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show x ∈ D.B k ⁻¹' A from hy)]; ring
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show x ∉ D.B k ⁻¹' A from hy)]; ring
      have hm := D.measurable_integrand hg.1
      unfold form
      simp_rw [h1]
      rw [lintegral_add_left hm, lintegral_const_mul _ (hm.indicator hBA), lintegral_indicator hBA,
        ha, Measure.map_apply (D.B k).measurable hA, productLaw, withDensity_apply _ hBA]
      congr 1
      exact hg.2.2
    rw [hform] at hv
    have hR : (1 + ENNReal.ofReal s * b) ^ D.c k ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (D.cpos k).le (ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbt⟩)
    have h2 := ENNReal.toReal_mono hR hv
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hT0, ENNReal.toReal_one,
      ← ENNReal.toReal_rpow, ENNReal.toReal_add ENNReal.one_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbt), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hs.le, ENNReal.toReal_one] at h2
    exact h2
  ext A hA
  have h1 := hle A hA
  have h2 := hle Aᶜ hA.compl
  rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (le_antisymm h1 (by linarith))

/-- Almost-everywhere statements pull back along the surjective maps `B_j`. -/
theorem ae_comp_B (j : ι) {p : H j → Prop} (h : ∀ᵐ y, p y) : ∀ᵐ x : V, p (D.B j x) := by
  have h1 := (isAdm_marg (D := D) (isAdm_stdGaussian (V := V)) j).ac.ae_le h
  exact volume_ac_stdGaussian.ae_le (ae_of_ae_map (D.B j).measurable.aemeasurable h1)

/-- The law of an admissible extremizer is the product law of its own marginal densities, which
form a normalized extremizing tuple. -/
theorem IsGeom.extremizer_eq_productLaw (hG : D.IsGeom) {μ : Measure V}
    (hμ : μ ∈ D.extremizers) : D.margDens μ ∈ D.extTuples ∧ D.productLaw (D.margDens μ) = μ := by
  have h := (deficit_identity hμ.1 hG.BL_ne_top).2.2.2.2.2.mp hμ.2
  have hF : D.compF μ = D.integrand (D.margDens μ) := by
    ext x; rw [compF, hG.bl, inv_one, one_mul]
  refine ⟨⟨D.measurable_margDens μ, lintegral_margDens hμ.1, ?_⟩, ?_⟩
  · have := h.1
    rw [compZ, hF] at this
    exact this
  · rw [productLaw, ← hF]; exact h.2.symm

/-- An admissible law built from a normalized extremizing tuple is an extremizer. -/
theorem IsGeom.productLaw_mem (hG : D.IsGeom) {g : ∀ j, H j → ℝ≥0∞} (hg : g ∈ D.extTuples)
    (ha : IsAdm (D.productLaw g)) : D.productLaw g ∈ D.extremizers := by
  refine ⟨ha, (deficit_identity ha hG.BL_ne_top).2.2.2.2.2.mpr ?_⟩
  have hd : ∀ j, D.margDens (D.productLaw g) j =ᵐ[volume] g j := fun j => by
    unfold margDens
    rw [hG.map_productLaw hg]
    exact Measure.rnDeriv_withDensity _ (hg.1 j)
  have hF : D.compF (D.productLaw g) =ᵐ[volume] D.integrand g := by
    have h1 : ∀ᵐ x : V, ∀ j, D.margDens (D.productLaw g) j (D.B j x) = g j (D.B j x) :=
      ae_all_iff.mpr fun j =>
        ae_comp_B (D := D) (p := fun y => D.margDens (D.productLaw g) j y = g j y) j (hd j)
    filter_upwards [h1] with x hx
    rw [compF, hG.bl, inv_one, one_mul]
    unfold integrand
    exact Finset.prod_congr rfl fun j _ => by rw [hx j]
  constructor
  · unfold compZ
    rw [lintegral_congr_ae hF]
    exact hg.2.2
  · conv_lhs => rw [productLaw]
    exact (withDensity_congr_ae hF).symm

theorem isDecomp_comps (D : Datum ι V H) : IsDecomp D.comps where
  ortho i k h := by
    have h0 : ∀ i, D.dep ⟂ D.Vb i := fun i => by
      rw [dep, ← iSup_Vb]
      exact (Submodule.isOrtho_orthogonal_left _).mono_right (le_iSup D.Vb i)
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact absurd rfl h
      | succ k => exact h0 k
    | succ i =>
      induction k using Fin.cases with
      | zero => exact (h0 i).symm
      | succ k => exact Vb_ortho fun h' => h (congrArg Fin.succ h')
  span := by
    rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := ⨆ J, D.blockSpace J)]
    refine sup_le ?_ (le_iSup D.comps 0)
    rw [← iSup_Vb]
    exact iSup_le fun i => le_iSup D.comps i.succ

/-- The Gaussian component is admissible. -/
theorem HasGaussianDep.isAdm {q : Measure V} (h : D.HasGaussianDep q) :
    IsAdm (q.map D.dep.orthogonalProjectionOnto) := by
  obtain ⟨A, m, h1, _⟩ := h
  obtain ⟨s, hs, hA⟩ := exists_volume_map A
  have h2 := ((isAdm_stdGaussian (V := D.dep)).map_equiv A hs hA).1.translate m
  rw [Measure.map_map (measurable_add_const m) A.continuous.measurable] at h2
  rw [h1]
  exact h2

/-- Along a unit vector of `U` the law is a nondegenerate real Gaussian. -/
theorem HasGaussianDep.map_inner {q : Measure V} (h : D.HasGaussianDep q) {e : V}
    (he : e ∈ D.dep) (he0 : e ≠ 0) :
    ∃ (m : ℝ) (v : NNReal), v ≠ 0 ∧ q.map (fun x => ⟪e, x⟫) = gaussianReal m v := by
  obtain ⟨A, m, h1, _⟩ := h
  let e' : D.dep := ⟨e, he⟩
  let w := ContinuousLinearMap.adjoint (A : D.dep →L[ℝ] D.dep) e'
  have hw : w ≠ 0 := by
    intro h0
    have h2 : ⟪w, A.symm e'⟫ = ⟪e', e'⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; simp
    rw [h0, inner_zero_left] at h2
    have h3 : e' = 0 := inner_self_eq_zero.mp h2.symm
    exact he0 (congrArg Subtype.val h3)
  refine ⟨0 + ⟪e', m⟫, (‖w‖ ^ 2).toNNReal, ?_, ?_⟩
  · have : 0 < ‖w‖ := norm_pos_iff.mpr hw
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  · have hf : (fun x : V => ⟪e, x⟫) = (fun y : D.dep => ⟪e', y⟫) ∘ D.dep.orthogonalProjectionOnto := by
      ext x
      change ⟪e, x⟫ = ⟪e, D.dep.starProjection x⟫
      rw [← D.dep.inner_starProjection_left_eq_right, starProj_of_mem he]
    have hm1 : Measurable (fun y : D.dep => ⟪e', y⟫) := by fun_prop
    have hm2 : Measurable (fun x : D.dep => A x + m) := by fun_prop
    have hm3 : Measurable (fun y : D.dep => ⟪w, y⟫) := by fun_prop
    rw [hf, ← Measure.map_map hm1 D.dep.orthogonalProjectionOnto.measurable, h1,
      Measure.map_map hm1 hm2, ← gaussianReal_map_add_const, ← stdGaussian_map_inner,
      Measure.map_map (measurable_add_const _) hm3]
    congr 1
    ext y
    change ⟪e', A y + m⟫ = ⟪w, y⟫ + ⟪e', m⟫
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]
    rfl

section Val
variable (hV : ValdimarssonCharacterization ι V H)
include hV

/-- **Proposition 1(4), factorization.** Every admissible extremizer of a geometric datum is a
block-form law (given Valdimarsson's theorem). -/
theorem IsGeom.blockForm (hG : D.IsGeom) {μ : Measure V} (hμ : μ ∈ D.extremizers) :
    D.IsBlockForm μ := by
  obtain ⟨a, b⟩ := hG.extremizer_eq_productLaw hμ
  have := (hV D hG).1 _ a
  rwa [b] at this

/-- **Proposition 1(4), converse.** A block-form law is an extremizer exactly when each of its
`V_i`-components is admissible. -/
theorem IsGeom.blockForm_mem_iff (hG : D.IsGeom) {q : Measure V} (hq : D.IsBlockForm q) :
    q ∈ D.extremizers ↔ ∀ i, IsAdm (q.map (D.Vb i).orthogonalProjectionOnto) := by
  constructor
  · exact fun h i => isAdm_proj h.1 _
  · intro h
    have := hq.prob
    have ha : IsAdm q := by
      rw [eq_compMarg_of_iIndep (isDecomp_comps D) hq.indep]
      refine isAdm_compProd _ fun i => ?_
      induction i using Fin.cases with
      | zero => exact hq.gauss.isAdm
      | succ i => exact h i
    obtain ⟨g, hg, he⟩ := (hV D hG).2 q hq
    rw [← he] at ha ⊢
    exact hG.productLaw_mem hg ha

end Val

/-! ### Truncation -/

section Trunc
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Truncation event: bounded argument and density bounded above and away from zero. -/
def truncSet (u : Measure W) (k : ℕ) : Set W :=
  {x | ‖x‖ ≤ k ∧ ((k : ℝ) + 1)⁻¹ ≤ dens u x ∧ dens u x ≤ k}

theorem measurableSet_truncSet (u : Measure W) (k : ℕ) : MeasurableSet (truncSet u k) :=
  (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const (measurable_dens u)).inter
      (measurableSet_le (measurable_dens u) measurable_const))

theorem tendsto_truncSet {u : Measure W} [IsProbabilityMeasure u] (hu : u ≪ volume) :
    Tendsto (fun k => u (truncSet u k)ᶜ) atTop (𝓝 0) := by
  have hmono : Monotone (truncSet u) := by
    intro k l hkl x hx
    have h1 : (k : ℝ) ≤ l := by exact_mod_cast hkl
    refine ⟨hx.1.trans h1, le_trans ?_ hx.2.1, hx.2.2.trans h1⟩
    exact inv_anti₀ (by positivity) (by linarith)
  have hun : u (⋃ k, truncSet u k) = 1 := by
    refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun k => measurableSet_truncSet u k)).mp ?_
    have h1 : ∀ᵐ x ∂u, x ∈ ⋃ k, truncSet u k := by
      filter_upwards [Measure.rnDeriv_pos hu, hu.ae_le (Measure.rnDeriv_lt_top u volume)] with x h1 h2
      have h3 : 0 < dens u x := ENNReal.toReal_pos h1.ne' h2.ne
      obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ (max (dens u x) (dens u x)⁻¹))
      refine Set.mem_iUnion.mpr ⟨k, (le_max_left _ _).trans hk, ?_,
        ((le_max_left _ _).trans (le_max_right _ _)).trans hk⟩
      have h4 : (dens u x)⁻¹ ≤ (k : ℝ) + 1 :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans hk).trans (by linarith)
      exact inv_le_of_inv_le₀ h3 h4
    exact h1
  have h2 := tendsto_measure_iUnion_atTop (μ := u) hmono
  rw [hun] at h2
  have h3 : ∀ k, u (truncSet u k)ᶜ = 1 - u (truncSet u k) := fun k =>
    prob_compl_eq_one_sub (measurableSet_truncSet u k)
  simp_rw [h3]
  have h4 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h2 (Or.inl ENNReal.one_ne_top)
  rwa [tsub_self] at h4

/-- A truncated law is admissible. -/
theorem isAdm_trunc {u : Measure W} [IsProbabilityMeasure u] (hu : u ≪ volume) {k : ℕ}
    (h0 : u (truncSet u k) ≠ 0) : IsAdm (u[|truncSet u k]) := by
  set T := truncSet u k with hT
  have hTm : MeasurableSet T := measurableSet_truncSet u k
  have hp : IsProbabilityMeasure (u[|T]) := cond_isProbabilityMeasure h0
  have hcu : u[|T] ≪ u := cond_absolutelyContinuous
  have hmem : ∀ᵐ x ∂(u[|T]), x ∈ T := ae_cond_mem hTm
  have hi : (u T)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h0
  refine ⟨hp, hcu.trans hu, ?_, ?_⟩
  · refine Integrable.of_bound (by fun_prop) ((k : ℝ) ^ 2) ?_
    filter_upwards [hmem] with x hx
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hx.1 2
  · have h1 := Measure.rnDeriv_smul_left_of_ne_top (u.restrict T) (volume : Measure W) hi
    have h2 := Measure.rnDeriv_restrict u (volume : Measure W) hTm
    have hc0 : 0 < ((u T)⁻¹).toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hi
    refine Integrable.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.log.aestronglyMeasurable
      (|log ((u T)⁻¹).toReal| + (|log ((k : ℝ) + 1)⁻¹| + |log (k : ℝ)|)) ?_
    filter_upwards [(hcu.trans hu).ae_le h1, (hcu.trans hu).ae_le h2, hmem] with x h1 h2 hx
    change ‖log ((((u T)⁻¹ • u.restrict T).rnDeriv volume x)).toReal‖ ≤ _
    rw [h1, Pi.smul_apply, h2, Set.indicator_of_mem hx, smul_eq_mul, ENNReal.toReal_mul]
    change ‖log (((u T)⁻¹).toReal * dens u x)‖ ≤ _
    have h5 : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have h3 : 0 < dens u x := h5.trans_le hx.2.1
    rw [log_mul hc0.ne' h3.ne']
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have h6 := log_le_log h5 hx.2.1
    have h7 := log_le_log h3 hx.2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le (log ((k : ℝ) + 1)⁻¹); have := abs_nonneg (log (k : ℝ)); linarith
    · have := le_abs_self (log (k : ℝ)); have := abs_nonneg (log ((k : ℝ) + 1)⁻¹); linarith

end Trunc

/-- **Proposition 1(4), truncation.** Every block-form law, admissible or not, is a limit of
admissible extremizers in `L¹` and in Hellinger distance (given Valdimarsson's theorem). -/
theorem IsGeom.blockForm_limit (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    {q : Measure V} (hq : D.IsBlockForm q) :
    ∃ Q : ℕ → Measure V, (∀ k, Q k ∈ D.extremizers) ∧
      Tendsto (fun k => l1Dist q (Q k)) atTop (𝓝 0) ∧
      Tendsto (fun k => hellDist q (Q k)) atTop (𝓝 0) := by
  have := hq.prob
  let h := isDecomp_comps D
  let ρ : ∀ i, Measure (D.comps i) := fun i => q.map (D.comps i).orthogonalProjectionOnto
  have hρ : ∀ i, IsProbabilityMeasure (ρ i) := fun i =>
    isProb_map q (D.comps i).orthogonalProjectionOnto.measurable
  have hqρ : q = compProd h ρ := eq_compMarg_of_iIndep h hq.indep
  let T : ℕ → ∀ i, Set (D.comps i) := fun k =>
    Fin.cons Set.univ fun i => truncSet (q.map (D.Vb i).orthogonalProjectionOnto) k
  have hTm : ∀ k i, MeasurableSet (T k i) := fun k i => by
    induction i using Fin.cases with
    | zero => exact MeasurableSet.univ
    | succ i => exact measurableSet_truncSet _ k
  have hTt : ∀ i, Tendsto (fun k => ρ i (T k i)ᶜ) atTop (𝓝 0) := fun i => by
    induction i using Fin.cases with
    | zero =>
      have : ∀ k, ρ 0 (T k 0)ᶜ = 0 := fun k => by
        change ρ 0 Set.univᶜ = 0; simp
      simp_rw [this]; exact tendsto_const_nhds
    | succ i =>
      have := isProb_map q (D.Vb i).orthogonalProjectionOnto.measurable
      exact tendsto_truncSet (hq.block_ac i)
  have hev : ∀ᶠ k in atTop, ∀ i, ρ i (T k i) ≠ 0 := by
    rw [eventually_all]
    intro i
    filter_upwards [(hTt i).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))] with k hk h0
    rw [prob_compl_eq_one_sub (hTm k i), h0, tsub_zero] at hk
    exact lt_irrefl _ hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let A : ℕ → Set V := fun k => ⋂ i, (D.comps i).orthogonalProjectionOnto ⁻¹' (T k i)
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    MeasurableSet.iInter fun i => (D.comps i).orthogonalProjectionOnto.measurable (hTm k i)
  have hAt : Tendsto (fun k => q (A k)ᶜ) atTop (𝓝 0) := by
    have hle : ∀ k, q (A k)ᶜ ≤ ∑ i, ρ i (T k i)ᶜ := fun k => by
      simp only [A, Set.compl_iInter]
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Set.preimage_compl]
      exact (Measure.map_apply (D.comps i).orthogonalProjectionOnto.measurable (hTm k i).compl).ge
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin (D.r + 1))) fun i _ => hTt i
    rw [Finset.sum_const_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle
  have hqac : q ≪ volume := by
    obtain ⟨g, _, he⟩ := (hV D hG).2 q hq
    rw [← he]; exact withDensity_absolutelyContinuous _ _
  have hc : ∀ k, N ≤ k → q[|A k] = compProd h fun i => (ρ i)[|T k i] := fun k hk => by
    conv_lhs => rw [hqρ]
    exact cond_compProd h ρ (T k) (hTm k) (hN k hk)
  have hcp : ∀ k, N ≤ k → ∀ i, IsProbabilityMeasure ((ρ i)[|T k i]) := fun k hk i =>
    cond_isProbabilityMeasure (hN k hk i)
  have hA0 : ∀ k, N ≤ k → q (A k) ≠ 0 := fun k hk h0 => by
    have h1 := hc k hk
    have := hcp k hk
    have h2 := compProd_prob h fun i => (ρ i)[|T k i]
    rw [← h1, cond_eq_zero_of_meas_eq_zero h0] at h2
    simpa using h2.measure_univ
  have hmem : ∀ k, N ≤ k → q[|A k] ∈ D.extremizers := fun k hk => by
    have := hcp k hk
    have hform : D.IsBlockForm (q[|A k]) := by
      rw [hc k hk]
      refine ⟨compProd_prob h _, iIndep_compProd h _, fun i => ?_, ?_⟩
      · have h1 := map_proj_compProd h (fun i => (ρ i)[|T k i]) i.succ
        change (compProd h _).map (D.comps i.succ).orthogonalProjectionOnto ≪ _
        rw [h1]
        exact (cond_absolutelyContinuous).trans (hq.block_ac i)
      · obtain ⟨M, m, h1, h2⟩ := hq.gauss
        refine ⟨M, m, ?_, h2⟩
        have h3 := map_proj_compProd h (fun i => (ρ i)[|T k i]) 0
        change (compProd h _).map (D.comps 0).orthogonalProjectionOnto = _
        rw [h3]
        have : (ρ 0)[|T k 0] = ρ 0 := by change (ρ 0)[|Set.univ] = ρ 0; exact cond_univ _
        rw [this]
        exact h1
    refine (hG.blockForm_mem_iff hV hform).mpr fun i => ?_
    rw [hc k hk]
    have h1 := map_proj_compProd h (fun i => (ρ i)[|T k i]) i.succ
    change IsAdm ((compProd h _).map (D.comps i.succ).orthogonalProjectionOnto)
    rw [h1]
    have := isProb_map q (D.Vb i).orthogonalProjectionOnto.measurable
    exact isAdm_trunc (hq.block_ac i) (hN k hk i.succ)
  have hl1 : Tendsto (fun k => l1Dist q (q[|A (k + N)])) atTop (𝓝 0) := by
    have h1 := (hAt.comp (tendsto_add_atTop_nat N))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (show (2 : ℝ≥0∞) ≠ ∞ by norm_num))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) ?_
    exact fun k => l1Dist_cond_le hqac (hAm _) (hA0 _ (by omega))
  refine ⟨fun k => q[|A (k + N)], fun k => hmem _ (by omega), hl1, ?_⟩
  have h2 := hl1.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => hellDist_le_sqrt_l1Dist _ _

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
