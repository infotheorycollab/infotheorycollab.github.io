import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Data

/-! # The deficit identity (Proposition 1, part 1) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

/-- Splitting a log-density through an intermediate measure with density `F`. -/
theorem llr_withDensity_split {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [SigmaFinite ν] (hac : μ ≪ ν) {F : Ω → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∫⁻ x, F x ∂ν ≠ ∞) (hpos : ∀ᵐ x ∂μ, F x ≠ 0) :
    μ ≪ ν.withDensity F ∧
      llr μ ν =ᵐ[μ] fun x => llr μ (ν.withDensity F) x + log (F x).toReal := by
  have : IsFiniteMeasure (ν.withDensity F) := isFiniteMeasure_withDensity hfin
  have h1 : μ ≪ ν.withDensity F := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hF] at h0
    have h2 := hac.ae_le h0
    have h3 : ∀ᵐ x ∂μ, x ∉ s := by
      filter_upwards [h2, hpos] with x hx hp hxs using hp (hx hxs)
    simpa [ae_iff] using h3
  refine ⟨h1, ?_⟩
  have hac2 : ν.withDensity F ≪ ν := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ν) h1),
    Measure.rnDeriv_pos h1, h1.ae_le (Measure.rnDeriv_lt_top μ (ν.withDensity F)),
    hac.ae_le (Measure.rnDeriv_withDensity ν hF), hpos,
    hac.ae_le (ae_lt_top hF hfin)] with x hx p1 t1 hr hp ht
  simp only [llr_def]
  rw [← hx, Pi.mul_apply, hr, ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_pos p1.ne' t1.ne).ne' (ENNReal.toReal_pos hp ht.ne).ne']

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

namespace Datum
variable (D : Datum ι V H)

/-- The marginal densities `f_j` of `B_j X`. -/
def margDens (μ : Measure V) (j : ι) : H j → ℝ≥0∞ := (μ.map (D.B j)).rnDeriv volume

/-- The unnormalized comparison density `F = BL⁻¹ ∏ f_j(B_j x)^{c_j}`. -/
def compF (μ : Measure V) (x : V) : ℝ≥0∞ := D.BL⁻¹ * D.integrand (D.margDens μ) x

/-- Its total mass `Z`. -/
def compZ (μ : Measure V) : ℝ≥0∞ := ∫⁻ x, D.compF μ x

theorem measurable_margDens (μ : Measure V) (j : ι) : Measurable (D.margDens μ j) :=
  Measure.measurable_rnDeriv _ _

theorem measurable_compF (μ : Measure V) : Measurable (D.compF μ) :=
  (D.measurable_integrand (D.measurable_margDens μ)).const_mul _

variable {D}

theorem isAdm_marg {μ : Measure V} (h : IsAdm μ) (j : ι) : IsAdm (μ.map (D.B j)) :=
  h.map_surjective _ (D.surj j)

theorem lintegral_margDens {μ : Measure V} (h : IsAdm μ) (j : ι) :
    ∫⁻ y, D.margDens μ j y = 1 := by
  have := (isAdm_marg (D := D) h j).prob
  unfold margDens
  rw [Measure.lintegral_rnDeriv (isAdm_marg (D := D) h j).ac, measure_univ]

theorem margDens_pos {μ : Measure V} (h : IsAdm μ) :
    ∀ᵐ x ∂μ, ∀ j, D.margDens μ j (D.B j x) ≠ 0 ∧ D.margDens μ j (D.B j x) ≠ ∞ := by
  have := h.prob
  rw [ae_all_iff]
  intro j
  have := (isAdm_marg (D := D) h j).prob
  have h1 := Measure.rnDeriv_pos (isAdm_marg (D := D) h j).ac
  have h2 := (isAdm_marg (D := D) h j).ac.ae_le
    (Measure.rnDeriv_lt_top (μ.map (D.B j)) volume)
  filter_upwards [ae_of_ae_map (D.B j).measurable.aemeasurable h1,
    ae_of_ae_map (D.B j).measurable.aemeasurable h2] with x a b using ⟨a.ne', b.ne⟩

theorem compF_ae {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) :
    ∀ᵐ x ∂μ, D.compF μ x ≠ 0 ∧ log (D.compF μ x).toReal =
      -log D.BL.toReal + ∑ j, D.c j * llr (μ.map (D.B j)) volume (D.B j x) := by
  filter_upwards [margDens_pos (D := D) h] with x hx
  have hne : ∀ j, D.margDens μ j (D.B j x) ^ D.c j ≠ 0 := fun j => by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (a | a)
    · exact (hx j).1 a.1
    · exact (hx j).2 a.1
  refine ⟨mul_ne_zero (ENNReal.inv_ne_zero.mpr hBL) (Finset.prod_ne_zero_iff.mpr fun j _ => hne j),
    ?_⟩
  have hB : 0 < D.BL.toReal := ENNReal.toReal_pos D.BL_ne_zero hBL
  have hj : ∀ j, 0 < (D.margDens μ j (D.B j x)).toReal := fun j =>
    ENNReal.toReal_pos (hx j).1 (hx j).2
  rw [compF, integrand, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod,
    log_mul (inv_pos.mpr hB).ne' (Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [← ENNReal.toReal_rpow]; exact (rpow_pos_of_pos (hj j) _).ne'), log_inv,
    log_prod fun j _ => by rw [← ENNReal.toReal_rpow]; exact (rpow_pos_of_pos (hj j) _).ne']
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ENNReal.toReal_rpow, log_rpow (hj j)]
  rfl

theorem compZ_le_one {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) : D.compZ μ ≤ 1 := by
  have hv := D.valid_BL hBL (D.margDens μ) (D.measurable_margDens μ)
    (fun j => by rw [lintegral_margDens h j]; exact ENNReal.one_ne_top)
  simp only [lintegral_margDens h, ENNReal.one_rpow, Finset.prod_const_one, mul_one] at hv
  unfold compZ compF
  rw [lintegral_const_mul _ (D.measurable_integrand (D.measurable_margDens μ))]
  calc D.BL⁻¹ * D.form (D.margDens μ) ≤ D.BL⁻¹ * D.BL := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel D.BL_ne_zero hBL

/-- The deficit is the integral of the log-ratio of the density to `F`. -/
theorem deficit_eq_integral {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) :
    μ ≪ volume.withDensity (D.compF μ) ∧
    Integrable (llr μ (volume.withDensity (D.compF μ))) μ ∧
    D.deficit μ = ∫ x, llr μ (volume.withDensity (D.compF μ)) x ∂μ := by
  have := h.prob
  have hfin : ∫⁻ x, D.compF μ x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (compZ_le_one h hBL)
  obtain ⟨hac, hsp⟩ := llr_withDensity_split h.ac (D.measurable_compF μ) hfin
    ((compF_ae (D := D) h hBL).mono fun x hx => hx.1)
  have hj : ∀ j, Integrable (fun x => D.c j * llr (μ.map (D.B j)) volume (D.B j x)) μ := fun j =>
    ((isAdm_marg (D := D) h j).ent.comp_measurable (D.B j).measurable).const_mul _
  have hs : Integrable (fun x => -log D.BL.toReal +
      ∑ j, D.c j * llr (μ.map (D.B j)) volume (D.B j x)) μ :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ => hj j)
  have he : llr μ (volume.withDensity (D.compF μ)) =ᵐ[μ] fun x => llr μ volume x -
      (-log D.BL.toReal + ∑ j, D.c j * llr (μ.map (D.B j)) volume (D.B j x)) := by
    filter_upwards [hsp, compF_ae (D := D) h hBL] with x a b
    rw [a, b.2]; ring
  refine ⟨hac, (h.ent.sub hs).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub h.ent hs, integral_add (integrable_const _)
    (integrable_finsetSum _ fun j _ => hj j), integral_finsetSum _ fun j _ => hj j]
  have hm : ∀ j, ∫ x, D.c j * llr (μ.map (D.B j)) volume (D.B j x) ∂μ =
      -(D.c j * dEnt (μ.map (D.B j))) := fun j => by
    rw [integral_const_mul, dEnt, integral_map (D.B j).measurable.aemeasurable
      (isAdm_marg (D := D) h j).ent.aestronglyMeasurable]
    ring
  simp_rw [hm]
  rw [Finset.sum_neg_distrib]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold deficit dEnt
  ring

theorem compZ_ne_zero {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) : D.compZ μ ≠ 0 := by
  have := h.prob
  intro h0
  have h1 := (deficit_eq_integral h hBL).1
  have h2 : volume.withDensity (D.compF μ) Set.univ = 0 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact h0
  simpa using h1 h2

/-- **Proposition 1(1).** With `F = BL⁻¹ ∏ f_j(B_j x)^{c_j}` and `Z = ∫ F`, one has
`0 < Z ≤ 1` and `δ(X) = D(p ‖ F/Z) + log (1/Z) ≥ 0`, with equality exactly when `Z = 1` and
`p = F` almost everywhere. -/
theorem deficit_identity {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) :
    0 < D.compZ μ ∧ D.compZ μ ≤ 1 ∧
    klDiv μ ((D.compZ μ)⁻¹ • volume.withDensity (D.compF μ)) ≠ ∞ ∧
    D.deficit μ = (klDiv μ ((D.compZ μ)⁻¹ • volume.withDensity (D.compF μ))).toReal +
      log (1 / (D.compZ μ).toReal) ∧
    0 ≤ D.deficit μ ∧
    (D.deficit μ = 0 ↔ D.compZ μ = 1 ∧ μ = volume.withDensity (D.compF μ)) := by
  have := h.prob
  have hZ0 := compZ_ne_zero (D := D) h hBL
  have hZ1 := compZ_le_one (D := D) h hBL
  have hZt : D.compZ μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hZ1
  obtain ⟨hac, hint, hd⟩ := deficit_eq_integral (D := D) h hBL
  set ν := volume.withDensity (D.compF μ) with hν
  have hνuniv : ν Set.univ = D.compZ μ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl
  have : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact hZt.lt_top⟩
  have hprob : IsProbabilityMeasure ((D.compZ μ)⁻¹ • ν) := ⟨by
    rw [Measure.smul_apply, hνuniv, smul_eq_mul, ENNReal.inv_mul_cancel hZ0 hZt]⟩
  have hi0 : (D.compZ μ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZt
  have hit : (D.compZ μ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hZ0
  have hac' : μ ≪ (D.compZ μ)⁻¹ • ν := hac.trans (Measure.absolutelyContinuous_smul hi0)
  have hl := llr_smul_right hac _ hi0 hit
  have hint' : Integrable (llr μ ((D.compZ μ)⁻¹ • ν)) μ :=
    (hint.sub (integrable_const _)).congr hl.symm
  have hkl : (klDiv μ ((D.compZ μ)⁻¹ • ν)).toReal = D.deficit μ - log (1 / (D.compZ μ).toReal) := by
    rw [toReal_klDiv_of_measure_eq hac' (by rw [measure_univ, measure_univ]), integral_congr_ae hl,
      integral_sub hint (integrable_const _), hd]
    simp [ENNReal.toReal_inv]
  have hZr : 0 < (D.compZ μ).toReal := ENNReal.toReal_pos hZ0 hZt
  have hZr1 : (D.compZ μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ1
  have hlog : 0 ≤ log (1 / (D.compZ μ).toReal) := log_nonneg (one_le_one_div hZr hZr1)
  have hk0 : 0 ≤ (klDiv μ ((D.compZ μ)⁻¹ • ν)).toReal := ENNReal.toReal_nonneg
  have hne : klDiv μ ((D.compZ μ)⁻¹ • ν) ≠ ∞ := klDiv_ne_top hac' hint'
  refine ⟨pos_iff_ne_zero.mpr hZ0, hZ1, hne, by linarith, by linarith, ?_, ?_⟩
  · intro h0
    have h1 : log (1 / (D.compZ μ).toReal) = 0 := by linarith
    have h2 : (klDiv μ ((D.compZ μ)⁻¹ • ν)).toReal = 0 := by linarith
    have hZ : D.compZ μ = 1 := by
      rw [one_div, log_inv, neg_eq_zero] at h1
      have := eq_one_of_pos_of_log_eq_zero hZr h1
      rw [← ENNReal.ofReal_toReal hZt, this, ENNReal.ofReal_one]
    refine ⟨hZ, ?_⟩
    have h3 : klDiv μ ((D.compZ μ)⁻¹ • ν) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h2).resolve_right hne
    have h4 := (klDiv_eq_zero_iff.mp h3)
    rwa [hZ, inv_one, one_smul] at h4
  · rintro ⟨hZ, hμ⟩
    have : klDiv μ ((D.compZ μ)⁻¹ • ν) = 0 := by
      rw [hZ, inv_one, one_smul, ← hμ]; exact klDiv_self _
    rw [this, hZ] at hkl
    simp at hkl
    linarith

theorem deficit_nonneg {μ : Measure V} (h : IsAdm μ) (hBL : D.BL ≠ ∞) : 0 ≤ D.deficit μ :=
  (deficit_identity h hBL).2.2.2.2.1

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
