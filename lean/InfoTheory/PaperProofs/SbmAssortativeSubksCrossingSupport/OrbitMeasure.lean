import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Orbit

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
variable {q : ℕ}

theorem continuous_coord (i : Fin q) : Continuous (fun p : Posterior q => p.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_sqNorm : Continuous (sqNorm (q := q)) := by
  exact continuous_finsetSum _ fun i _ => (continuous_coord i).pow 2
theorem continuous_overlap :
    Continuous (fun z : Posterior q × Posterior q => overlap z.1 z.2) := by
  exact continuous_finsetSum _ fun i _ => ((continuous_coord i).comp continuous_fst).mul
    ((continuous_coord i).comp continuous_snd)

theorem measurable_jointPost :
    Measurable (fun z : Posterior q × Posterior q => jointPost z.1 z.2) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  have e (z : Posterior q × Posterior q) :
      (jointPost z.1 z.2).val i = if 0 < overlap z.1 z.2 then
        z.1.val i * z.2.val i / overlap z.1 z.2 else z.1.val i := by
    unfold jointPost; split <;> rfl
  change Measurable (fun z : Posterior q × Posterior q => (jointPost z.1 z.2).val i)
  simp only [e]
  exact Measurable.ite (measurableSet_lt measurable_const continuous_overlap.measurable)
    (Measurable.div (((continuous_coord i).comp continuous_fst).measurable.mul
      ((continuous_coord i).comp continuous_snd).measurable) continuous_overlap.measurable)
    ((continuous_coord i).comp continuous_fst).measurable

theorem integral_jointLaw (μ ν : Measure (Posterior q)) (f : Posterior q → ℝ)
    (hf : Measurable f) :
    (∫ p, f p ∂jointLaw μ ν) =
      ∫ z, (q : ℝ) * overlap z.1 z.2 * f (jointPost z.1 z.2) ∂μ.prod ν := by
  unfold jointLaw
  rw [integral_map measurable_jointPost.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun z : Posterior q × Posterior q => ENNReal.ofReal (q * overlap z.1 z.2))
      (Measurable.ennreal_ofReal (Measurable.mul measurable_const continuous_overlap.measurable))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (overlap_nonneg _ _))]
    rfl)

theorem overlap_jointPost (p r : Posterior q) (i : Fin q) :
    overlap p r * (jointPost p r).val i = p.val i * r.val i := by
  rcases (overlap_nonneg p r).eq_or_lt with hz | h
  · rw [← hz, zero_mul]
    exact le_antisymm (mul_nonneg (p.property.1 _) (r.property.1 _))
      ((coord_le_overlap p r i).trans hz.ge)
  · simp only [jointPost, dif_pos h]
    field_simp

theorem overlap_sqNorm_jointPost (p r : Posterior q) :
    overlap p r * sqNorm (jointPost p r) = orbitRatio p r := by
  unfold orbitRatio sqNorm
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_pow, ← overlap_jointPost]
  by_cases h : overlap p r = 0
  · simp [h]
  field_simp

variable {μ ν : Measure (Posterior q)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem uniformMean_jointLaw (hq : 0 < q) (hμ : UniformMean μ) (hν : UniformMean ν) :
    UniformMean (jointLaw μ ν) := by
  intro i
  rw [integral_jointLaw μ ν _ (continuous_coord i).measurable]
  simp only [mul_assoc, overlap_jointPost]
  rw [integral_const_mul, integral_prod_mul (fun p : Posterior q => p.val i)
    (fun p : Posterior q => p.val i), hμ, hν]
  field_simp

theorem isProbabilityMeasure_jointLaw (hq : 0 < q) (hμ : UniformMean μ) (hν : UniformMean ν) :
    IsProbabilityMeasure (jointLaw μ ν) := by
  have h := integral_jointLaw μ ν (fun _ => 1) measurable_const
  simp only [integral_const, smul_eq_mul, mul_one, integral_const_mul, overlap] at h
  rw [integral_finsetSum (f := fun (i : Fin q) (z : Posterior q × Posterior q) => z.1.val i * z.2.val i) _ (fun i _ => Continuous.integrable_of_hasCompactSupport
    (((continuous_coord i).comp continuous_fst).mul ((continuous_coord i).comp continuous_snd))
    (HasCompactSupport.of_compactSpace _))] at h
  apply isProbabilityMeasure_iff_real.mpr
  rw [h]
  have e (i : Fin q) : (∫ z, z.1.val i * z.2.val i ∂μ.prod ν) = 1 / (q:ℝ) * (1 / q) := by
    rw [integral_prod_mul (fun p : Posterior q => p.val i) (fun p : Posterior q => p.val i),
      hμ, hν]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sqNorm_le_one (p : Posterior q) : sqNorm p ≤ 1 := by
  refine le_trans (sum_le_sum (g := p.val) ?_) p.property.2.le
  intro i _
  have h : p.val i ≤ 1 :=
    (single_le_sum (f := p.val) (fun j _ => p.property.1 j) (mem_univ i)).trans p.property.2.le
  rw [pow_two]; exact mul_le_of_le_one_right (p.property.1 _) h

theorem measurable_orbitRatio :
    Measurable (fun z : Posterior q × Posterior q => orbitRatio z.1 z.2) := by
  simp only [← overlap_sqNorm_jointPost]
  exact continuous_overlap.measurable.mul (continuous_sqNorm.measurable.comp measurable_jointPost)

theorem integrable_orbitRatio :
    Integrable (fun z => orbitRatio z.1 z.2) (μ.prod ν) := by
  refine (continuous_overlap.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mono' measurable_orbitRatio.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hn : 0 ≤ sqNorm (jointPost z.1 z.2) := sum_nonneg fun i _ => sq_nonneg _
  rw [← overlap_sqNorm_jointPost, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (overlap_nonneg _ _) hn)]
  exact mul_le_of_le_one_right (overlap_nonneg _ _) (sqNorm_le_one _)

theorem orbit_integral_le (hs : ColorSymmetric ν) :
    (∫ z, orbitRatio z.1 z.2 ∂μ.prod ν) ≤ (∫ p, sqNorm p ∂μ) * (∫ r, sqNorm r ∂ν) := by
  let T (π : Equiv.Perm (Fin q)) := Prod.map (id : Posterior q → _) (permute π)
  have ht (π) : MeasurePreserving (T π) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (hs π)
  let g (π : Equiv.Perm (Fin q)) (z : Posterior q × Posterior q) :=
    orbitRatio z.1 (permute π z.2)
  have hi (π) : Integrable (g π) (μ.prod ν) :=
    (ht π).integrable_comp_of_integrable integrable_orbitRatio
  have he (π) : (∫ z, g π z ∂μ.prod ν) = ∫ z, orbitRatio z.1 z.2 ∂μ.prod ν := by
    exact (integral_map (ht π).measurable.aemeasurable
      measurable_orbitRatio.aestronglyMeasurable).symm.trans (by rw [(ht π).map_eq])
  have hc : Continuous (fun z : Posterior q × Posterior q => sqNorm z.1 * sqNorm z.2) :=
    (continuous_sqNorm.comp continuous_fst).mul (continuous_sqNorm.comp continuous_snd)
  have hj := hc.integrable_of_hasCompactSupport (μ := μ.prod ν) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono
    (integrable_finsetSum univ fun π _ => hi π)
    (integrable_finsetSum (univ : Finset (Equiv.Perm (Fin q))) fun _ _ => hj)
    (fun z => orbit_sum_le z.1 z.2)
  rw [integral_finsetSum _ (fun π _ => hi π), integral_finsetSum _ (fun _ _ => hj)] at h
  simp only [he, integral_prod_mul sqNorm sqNorm, sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast (card_pos.mpr (univ_nonempty : (univ : Finset (Equiv.Perm (Fin q))).Nonempty)))

theorem channel_submult (hs : ColorSymmetric ν) :
    (q : ℝ) * (∫ p, sqNorm p ∂jointLaw μ ν) ≤
      (q * ∫ p, sqNorm p ∂μ) * (q * ∫ r, sqNorm r ∂ν) := by
  rw [integral_jointLaw μ ν sqNorm continuous_sqNorm.measurable]
  simp only [mul_assoc, overlap_sqNorm_jointPost, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (orbit_integral_le (μ := μ) hs)
    (sq_nonneg (q : ℝ))
  linarith only [h]

run_cmd do
  for result in #[``channel_submult, ``uniformMean_jointLaw, ``isProbabilityMeasure_jointLaw, ``integral_jointLaw, ``overlap_jointPost, ``overlap_sqNorm_jointPost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

