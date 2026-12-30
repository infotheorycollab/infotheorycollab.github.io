import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Classification
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.ThreeLineExample

/-! # Instances: the identity datum satisfies each cited statement, and the three-line datum -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

section Identity
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- One identity map with weight one. -/
def idDatum : Datum Unit V (fun _ => V) where
  B _ := ContinuousLinearMap.id ℝ V
  c _ := 1
  surj _ := fun x => ⟨x, rfl⟩
  cpos _ := one_pos

theorem idDatum_integrand (f : Unit → V → ℝ≥0∞) : (idDatum V).integrand f = f () := by
  ext x; simp [Datum.integrand, idDatum]

theorem idDatum_BL : (idDatum V).BL = 1 := by
  refine le_antisymm (sInf_le fun f _ _ => ?_) (le_sInf fun K hK => ?_)
  · rw [Datum.form, idDatum_integrand]; simp [idDatum]
  · have h1 : ∫⁻ x : V, ENNReal.ofReal (gaussPdf x) = 1 := by
      have h2 := measure_univ (μ := stdGaussian V)
      rwa [stdGaussian_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h2
    have h := hK (fun _ x => ENNReal.ofReal (gaussPdf x))
      (fun _ => measurable_gaussPdf.ennreal_ofReal) (fun _ => by rw [h1]; exact ENNReal.one_ne_top)
    rw [Datum.form, idDatum_integrand] at h
    simpa [h1] using h

theorem adjoint_id_apply (x : V) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ V) x = x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

/-- The geometric Brascamp–Lieb inequality holds for the identity datum. -/
theorem idDatum_geom : (idDatum V).IsGeom where
  coisom _ := by
    ext x; simp [idDatum, adjoint_id_apply]
  resolve := by
    ext x; simp [idDatum, adjoint_id_apply]
  bl := idDatum_BL V

/-- The reduction to geometric form holds for the identity datum. -/
theorem idDatum_reduction :
    ∃ D' : Datum Unit V (fun _ => V), D'.IsGeom ∧ Nonempty ((idDatum V).GLEquiv D') :=
  ⟨idDatum V, idDatum_geom V, ⟨⟨ContinuousLinearEquiv.refl ℝ V,
    fun _ => ContinuousLinearEquiv.refl ℝ V, rfl, fun _ _ => rfl⟩⟩⟩

theorem hellSq_self {W : Type*} [MeasureSpace W] (f : W → ℝ≥0∞) : hellSq f f = 0 := by
  simp [hellSq]

/-- Functional Hellinger stability holds for the identity datum, with any constant. -/
theorem idDatum_hellingerStable (a : ℝ) : (idDatum V).HellingerStable a := by
  intro f hf h1 _
  have hform : (idDatum V).form f = 1 := by
    rw [Datum.form, idDatum_integrand]; exact h1 ()
  refine (iInf₂_le f ⟨hf, h1, hform⟩).trans ?_
  simp [hellSq_self]

theorem idDatum_P (j : Unit) (x : V) : (idDatum V).P j x = x := by
  simp [Datum.P, idDatum, adjoint_id_apply]

theorem idDatum_blockSpace : (idDatum V).blockSpace Finset.univ = ⊤ := by
  rw [eq_top_iff]
  intro x _ j
  exact ⟨fun _ => idDatum_P V j x, fun h => absurd (Finset.mem_univ j) h⟩

theorem idDatum_dep : (idDatum V).dep = ⊥ := by
  rw [Datum.dep, Submodule.orthogonal_eq_bot_iff, eq_top_iff, ← idDatum_blockSpace V]
  exact le_iSup (idDatum V).blockSpace Finset.univ

theorem idDatum_pat (i : Fin (idDatum V).r) : (idDatum V).pat i = Finset.univ := by
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, j ∉ (idDatum V).pat i := by
    by_contra hc
    push Not at hc
    exact h (Finset.eq_univ_iff_forall.mpr hc)
  refine Datum.Vb_ne_bot i ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
  rw [← idDatum_P V j v]; exact (hv j).2 hj

theorem idDatum_Vb (i : Fin (idDatum V).r) : (idDatum V).Vb i = ⊤ := by
  rw [Datum.Vb, idDatum_pat, idDatum_blockSpace]

theorem idDatum_subsingleton : Subsingleton (Fin (idDatum V).r) :=
  ⟨fun i k => Datum.pat_injective (by rw [idDatum_pat, idDatum_pat])⟩

theorem subsingleton_of_eq_bot {K : Submodule ℝ V} (h : K = ⊥) : Subsingleton K := by
  subst h; infer_instance

/-- Functions of which all but one are constant are independent. -/
theorem iIndepFun_of_constant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    {f : ∀ i, Ω → E i} (i₀ : Fin n) (h : ∀ i, i ≠ i₀ → Subsingleton (E i)) :
    iIndepFun f μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have htriv : ∀ i, i ≠ i₀ → f i ⁻¹' s i = ∅ ∨ f i ⁻¹' s i = Set.univ := fun i hi => by
    have := h i hi
    rcases Set.eq_empty_or_nonempty (s i) with h0 | ⟨y, hy⟩
    · left; rw [h0, Set.preimage_empty]
    · right; ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      rwa [Subsingleton.elim (f i ω) y]
  by_cases he : ∃ i ∈ S, f i ⁻¹' s i = ∅
  · obtain ⟨i, hi, h0⟩ := he
    rw [Finset.prod_eq_zero hi (by rw [h0, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [h0, measure_empty])
  · push Not at he
    have hu : ∀ i ∈ S, i ≠ i₀ → f i ⁻¹' s i = Set.univ := fun i hi hne =>
      (htriv i hne).resolve_left (he i hi).ne_empty
    by_cases hm : i₀ ∈ S
    · rw [Finset.prod_eq_single_of_mem i₀ hm fun i hi hne => by rw [hu i hi hne, measure_univ]]
      congr 1
      refine Set.Subset.antisymm (Set.biInter_subset_of_mem hm) fun ω hω => ?_
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      by_cases hne : i = i₀
      · subst hne; exact hω
      · rw [hu i hi hne]; trivial
    · have hall : ∀ i ∈ S, f i ⁻¹' s i = Set.univ := fun i hi =>
        hu i hi fun h' => hm (h' ▸ hi)
      rw [Finset.prod_eq_one fun i hi => by rw [hall i hi, measure_univ]]
      rw [Set.iInter₂_congr hall]
      simp

/-- Valdimarsson's characterization holds for the identity datum. -/
theorem idDatum_valdimarsson [Nontrivial V] :
    (∀ g ∈ (idDatum V).extTuples, (idDatum V).IsBlockForm ((idDatum V).productLaw g)) ∧
    ∀ q, (idDatum V).IsBlockForm q → ∃ g ∈ (idDatum V).extTuples, (idDatum V).productLaw g = q := by
  have hs := idDatum_subsingleton V
  have hdep : Subsingleton (idDatum V).dep := subsingleton_of_eq_bot V (idDatum_dep V)
  obtain ⟨i₁⟩ : Nonempty (Fin (idDatum V).r) := by
    by_contra hc
    have he : IsEmpty (Fin (idDatum V).r) := not_nonempty_iff.mp hc
    have h1 := (Datum.dep_eq_bot_iff (D := idDatum V)).mp (idDatum_dep V)
    rw [iSup_of_empty] at h1
    exact bot_ne_top h1
  constructor
  · intro g hg
    have hp := Datum.productLaw_prob hg
    refine ⟨hp, ?_, fun i => ?_, ?_⟩
    · refine iIndepFun_of_constant i₁.succ fun i hi => ?_
      induction i using Fin.cases with
      | zero => exact hdep
      | succ i => exact absurd (congrArg Fin.succ (Subsingleton.elim i i₁)) hi
    · have h1 : (idDatum V).productLaw g ≪ stdGaussian V :=
        (withDensity_absolutelyContinuous _ _).trans volume_ac_stdGaussian
      have h2 := h1.map ((idDatum V).Vb i).orthogonalProjectionOnto.measurable
      rw [stdGaussian_map_coisometry _ (coisometry_proj _)] at h2
      exact h2.trans stdGaussian_ac
    · refine ⟨ContinuousLinearEquiv.refl ℝ _, 0, ?_, fun j u => ?_⟩
      · have : IsProbabilityMeasure (((idDatum V).productLaw g).map
            (idDatum V).dep.orthogonalProjectionOnto) :=
          isProb_map _ (idDatum V).dep.orthogonalProjectionOnto.measurable
        have h3 : IsProbabilityMeasure ((stdGaussian (idDatum V).dep).map
            (fun x => (ContinuousLinearEquiv.refl ℝ (idDatum V).dep) x + 0)) :=
          isProb_map _ (by fun_prop)
        ext s _
        rcases Set.eq_empty_or_nonempty s with h | h
        · rw [h, measure_empty, measure_empty]
        · rw [show s = Set.univ from Set.eq_univ_of_forall fun x => by
              obtain ⟨y, hy⟩ := h; rwa [Subsingleton.elim x y],
            measure_univ, measure_univ]
      · rw [idDatum_P]
        congr 1
        exact Subsingleton.elim _ _
  · intro q hq
    have hp := hq.prob
    have hac : q ≪ volume := by
      intro s hs0
      obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null hs0
      refine measure_mono_null hst ?_
      let K := (idDatum V).Vb i₁
      have hK : K = ⊤ := idDatum_Vb V i₁
      have hpre : K.orthogonalProjectionOnto ⁻¹' ((fun y : K => (y : V)) ⁻¹' t) = t := by
        ext x
        have : ((K.orthogonalProjectionOnto x : K) : V) = x :=
          starProj_of_mem (K := K) (by rw [hK]; trivial)
        simp only [Set.mem_preimage, this]
      have hm : MeasurableSet ((fun y : K => (y : V)) ⁻¹' t) := measurable_subtype_coe ht
      have h1 : stdGaussian K ((fun y : K => (y : V)) ⁻¹' t) = 0 := by
        rw [← stdGaussian_map_coisometry _ (coisometry_proj K),
          Measure.map_apply K.orthogonalProjectionOnto.measurable hm, hpre]
        exact stdGaussian_ac ht0
      have h2 := (hq.block_ac i₁).trans volume_ac_stdGaussian h1
      rwa [Measure.map_apply K.orthogonalProjectionOnto.measurable hm, hpre] at h2
    refine ⟨fun _ => q.rnDeriv volume, ⟨fun _ => Measure.measurable_rnDeriv _ _, fun _ => ?_, ?_⟩, ?_⟩
    · rw [Measure.lintegral_rnDeriv hac, measure_univ]
    · rw [Datum.form, idDatum_integrand, Measure.lintegral_rnDeriv hac, measure_univ]
    · rw [Datum.productLaw, idDatum_integrand, Measure.withDensity_rnDeriv_eq _ _ hac]

end Identity

/-! ### Example 1 -/

/-- The three-line datum in the plane. -/
def threeLineDatum : Datum (Fin 3) Vec2 (fun _ => ℝ) where
  B j := innerSL ℝ (threeLineDir j)
  c := threeLineWeight
  surj j := fun t => ⟨t • threeLineDir j, by
    rw [innerSL_apply_apply, inner_smul_right, threeLineDir_norm_sq, mul_one]⟩
  cpos j := by unfold threeLineWeight; norm_num

theorem threeLineDir_norm (j : Fin 3) : ‖threeLineDir j‖ = 1 := by
  have h := threeLineDir_norm_sq j
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (threeLineDir j)]

theorem threeLineDatum_P (j : Fin 3) (x : Vec2) : threeLineDatum.P j x = threeLineProj j x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [Datum.P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  simp only [threeLineDatum, threeLineProj, LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply,
    real_inner_smul_left]
  simp [mul_comm]

theorem threeLineDatum_blockSpace (J : Finset (Fin 3)) : threeLineDatum.blockSpace J = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  by_contra hne
  refine threeLine_no_simultaneous_eigenvector hne fun j => ?_
  rw [← threeLineDatum_P]
  by_cases hj : j ∈ J
  · exact Or.inl ((hv j).1 hj)
  · exact Or.inr ((hv j).2 hj)

theorem threeLineDatum_dep : threeLineDatum.dep = ⊤ := by
  rw [Datum.dep]; simp [threeLineDatum_blockSpace]

theorem threeLineDatum_r : threeLineDatum.r = 0 := by
  by_contra h
  exact Datum.Vb_ne_bot (D := threeLineDatum) ⟨0, Nat.pos_of_ne_zero h⟩
    (threeLineDatum_blockSpace _)

/-- The three-line datum is geometric, given the geometric Brascamp–Lieb inequality. -/
theorem threeLineDatum_geom (hBL : GeometricBrascampLieb (Fin 3) Vec2 (fun _ => ℝ)) :
    threeLineDatum.IsGeom := by
  have h1 : ∀ j, threeLineDatum.B j ∘L (ContinuousLinearMap.adjoint (threeLineDatum.B j)) =
      ContinuousLinearMap.id ℝ ℝ := fun j => coisometry_inner (threeLineDir_norm j)
  have h2 : ∑ j, threeLineDatum.c j • ((ContinuousLinearMap.adjoint (threeLineDatum.B j)) ∘L
      threeLineDatum.B j) = ContinuousLinearMap.id ℝ Vec2 := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (threeLine_geometric x)
    exact congrArg (threeLineWeight j • ·) (threeLineDatum_P j x)
  exact ⟨h1, h2, hBL _ h1 h2⟩

/-- **Example 1.** For three lines at mutual angles `π/3` with weights `2/3`: `C = 2`,
`U = ℝ²`, `r = 0`, and at fixed covariance the deficit tends to zero while the relative entropy
to the extremizers diverges. In particular `α_KL = 0`. -/
theorem threeLine_example (hBL : GeometricBrascampLieb (Fin 3) Vec2 (fun _ => ℝ))
    (hV : ValdimarssonCharacterization (Fin 3) Vec2 (fun _ => ℝ)) :
    ∑ j, threeLineDatum.c j = 2 ∧ threeLineDatum.dep = ⊤ ∧ threeLineDatum.r = 0 ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), threeLineDatum.deficit (twoScale Vec2 ε) ≤ binEntropy ε) ∧
    Tendsto (fun ε => threeLineDatum.klE (twoScale Vec2 ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ∞) ∧
    threeLineDatum.stabExp threeLineDatum.klE = 0 := by
  have hG := threeLineDatum_geom hBL
  have hU : threeLineDatum.dep ≠ ⊥ := by rw [threeLineDatum_dep]; exact top_ne_bot
  have hC : ∑ j, threeLineDatum.c j = 2 := threeLineWeight_sum
  refine ⟨hC, threeLineDatum_dep, threeLineDatum_r, fun ε hε => ?_,
    hG.tendsto_klE_twoScale hV hU, hG.stabExp_kl_noncommuting hV hU⟩
  have h := hG.deficit_twoScale_le (by rw [hC]; norm_num) hε.1 hε.2
  rw [hC] at h
  linarith

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
