import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.DeficitIdentity

/-! # Invariance under `GL`-equivalence (Proposition 1, part 2) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

section Dist
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem lintegral_comp_equiv (A : V ≃L[ℝ] W) {s : ℝ}
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W))
    (g : W → ℝ≥0∞) : ∫⁻ x, g (A x) = ENNReal.ofReal s * ∫⁻ y, g y := by
  have he : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  rw [← he.lintegral_map, hA, lintegral_smul_measure, smul_eq_mul]

/-- The scaling factor of the inverse map. -/
theorem volume_map_symm (A : V ≃L[ℝ] W) {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W)) :
    (volume : Measure W).map A.symm = ENNReal.ofReal s⁻¹ • (volume : Measure V) := by
  have hm : Measurable A := A.continuous.measurable
  have hm' : Measurable A.symm := A.symm.continuous.measurable
  have h1 : ((volume : Measure V).map A).map A.symm = volume := by
    rw [Measure.map_map hm' hm]
    simp
  rw [hA, Measure.map_smul _ hm'.aemeasurable] at h1
  calc (volume : Measure W).map A.symm
      = ENNReal.ofReal s⁻¹ • (ENNReal.ofReal s • (volume : Measure W).map A.symm) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne',
          ENNReal.ofReal_one, one_smul]
    _ = _ := by rw [h1]

theorem map_symm_map (A : V ≃L[ℝ] W) (μ : Measure V) : (μ.map A).map A.symm = μ := by
  rw [Measure.map_map A.symm.continuous.measurable A.continuous.measurable]
  simp

theorem map_map_symm (A : V ≃L[ℝ] W) (μ : Measure W) : (μ.map A.symm).map A = μ := by
  rw [Measure.map_map A.continuous.measurable A.symm.continuous.measurable]
  simp

/-- Change of variables for densities. -/
theorem dens_map_equiv {μ : Measure V} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (A : V ≃L[ℝ] W) {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W)) :
    ∀ᵐ x, dens (μ.map A) (A x) = s * dens μ x := by
  have hm : Measurable A := A.continuous.measurable
  have he : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have := isProb_map μ hm
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have h1 := Measure.rnDeriv_smul_right_of_ne_top (μ.map A) (volume : Measure W) hs0
    ENNReal.ofReal_ne_top
  have hb : (volume : Measure V).map A ≪ (volume : Measure W) := by
    rw [hA]; exact Measure.smul_absolutelyContinuous
  have h2 := ae_of_ae_map hm.aemeasurable (hb.ae_le h1)
  filter_upwards [h2, he.rnDeriv_map μ volume] with x hx hr
  rw [← hA, hr, Pi.smul_apply, smul_eq_mul] at hx
  unfold dens
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.le, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

/-- The `L¹` distance is invariant under invertible linear maps. -/
theorem l1Dist_map_equiv {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) (A : V ≃L[ℝ] W) :
    l1Dist (μ.map A) (ν.map A) = l1Dist μ ν := by
  obtain ⟨s, hs, hA⟩ := exists_volume_map A
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have h := lintegral_comp_equiv A hA
    (fun y => ENNReal.ofReal |dens (μ.map A) y - dens (ν.map A) y|)
  have h2 : ∫⁻ x, ENNReal.ofReal |dens (μ.map A) (A x) - dens (ν.map A) (A x)| =
      ENNReal.ofReal s * l1Dist μ ν := by
    unfold l1Dist
    rw [← lintegral_const_mul _ (by
      exact (continuous_abs.measurable.comp
        ((measurable_dens μ).sub (measurable_dens ν))).ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [dens_map_equiv hμ A hs hA, dens_map_equiv hν A hs hA] with x a b
    rw [a, b, ← mul_sub, abs_mul, abs_of_pos hs, ENNReal.ofReal_mul hs.le]
  rw [h2] at h
  exact ((ENNReal.mul_right_inj hs0 ENNReal.ofReal_ne_top).mp h).symm

/-- `W₂` grows by at most the operator norm. -/
theorem w2Dist_map_le (μ ν : Measure V) (A : V →L[ℝ] W) (hA0 : A ≠ 0) :
    w2Dist (μ.map A) (ν.map A) ≤ ENNReal.ofReal ‖A‖ * w2Dist μ ν := by
  have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have h0 : ENNReal.ofReal ‖A‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hn).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun κ hκ => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hm : Measurable (Prod.map A A : V × V → W × W) := A.measurable.prodMap A.measurable
  have hmem : κ.map (Prod.map A A) ∈ couplings (μ.map A) (ν.map A) := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hm, ← hκ.1, Measure.fst,
        Measure.map_map A.measurable measurable_fst]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hm, ← hκ.2, Measure.snd,
        Measure.map_map A.measurable measurable_snd]
      rfl
  refine (iInf₂_le _ hmem).trans ?_
  rw [eLpNorm_map_measure (by fun_prop) hm.aemeasurable]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop) (ae_of_all _ fun z => ?_) 2
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, ← map_sub]
  exact A.le_opNorm _

end Dist

section Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
namespace Datum
variable {D D' : Datum ι V H}

/-- `GL`-equivalence is symmetric. -/
def GLEquiv.symm (e : GLEquiv D D') : GLEquiv D' D where
  A := e.A.symm
  Aj j := (e.Aj j).symm
  weights := e.weights.symm
  intertwine j x := by
    have h := e.intertwine j (e.A.symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h, ContinuousLinearEquiv.symm_apply_apply]

/-- A valid constant for `D` gives the transformed valid constant for `D'`. -/
theorem GLEquiv.valid (e : GLEquiv D D') {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map e.A = ENNReal.ofReal s • (volume : Measure V))
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    (hAj : ∀ j, (volume : Measure (H j)).map (e.Aj j) =
      ENNReal.ofReal (σ j) • (volume : Measure (H j)))
    {K : ℝ≥0∞} (hK : D.Valid K) :
    D'.Valid ((ENNReal.ofReal s)⁻¹ * (K * ∏ j, ENNReal.ofReal (σ j) ^ D.c j)) := by
  intro f hf hfin
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hj : ∀ j, ∫⁻ y, f j (e.Aj j y) = ENNReal.ofReal (σ j) * ∫⁻ y, f j y := fun j =>
    lintegral_comp_equiv (e.Aj j) (hAj j) (f j)
  have h1 := hK (fun j y => f j (e.Aj j y)) (fun j => (hf j).comp (e.Aj j).continuous.measurable)
    (fun j => by rw [hj j]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j))
  have h2 : D.form (fun j y => f j (e.Aj j y)) = ENNReal.ofReal s * D'.form f := by
    unfold form
    rw [← lintegral_comp_equiv e.A hA]
    refine lintegral_congr fun x => ?_
    unfold integrand
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [e.intertwine j x, e.weights]
  rw [h2] at h1
  simp_rw [hj] at h1
  have h3 : ∏ j, (ENNReal.ofReal (σ j) * ∫⁻ y, f j y) ^ D.c j =
      (∏ j, ENNReal.ofReal (σ j) ^ D.c j) * ∏ j, (∫⁻ y, f j y) ^ D'.c j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (D.cpos j).le, e.weights]
  rw [h3] at h1
  calc D'.form f = (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal s * D'.form f) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal s)⁻¹ * (K * ((∏ j, ENNReal.ofReal (σ j) ^ D.c j) *
          ∏ j, (∫⁻ y, f j y) ^ D'.c j)) := by gcongr
    _ = _ := by ring

theorem prodScale_pos (D : Datum ι V H) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) :
    (∏ j, ENNReal.ofReal (σ j) ^ D.c j) ≠ 0 ∧ (∏ j, ENNReal.ofReal (σ j) ^ D.c j) ≠ ∞ := by
  constructor
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hσ j)) ENNReal.ofReal_ne_top).ne'
  · exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.rpow_ne_top_of_nonneg (D.cpos j).le ENNReal.ofReal_ne_top

theorem GLEquiv.BL_le (e : GLEquiv D D') {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map e.A = ENNReal.ofReal s • (volume : Measure V))
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    (hAj : ∀ j, (volume : Measure (H j)).map (e.Aj j) =
      ENNReal.ofReal (σ j) • (volume : Measure (H j))) (h : D.BL ≠ ∞) :
    D'.BL ≤ (ENNReal.ofReal s)⁻¹ * (D.BL * ∏ j, ENNReal.ofReal (σ j) ^ D.c j) :=
  sInf_le (e.valid hs hA hσ hAj (D.valid_BL h))

theorem GLEquiv.BL_ne_top (e : GLEquiv D D') (h : D.BL ≠ ∞) : D'.BL ≠ ∞ := by
  obtain ⟨s, hs, hA⟩ := exists_volume_map e.A
  choose σ hσ hAj using fun j => exists_volume_map (e.Aj j)
  refine ne_top_of_le_ne_top ?_ (e.BL_le hs hA hσ hAj h)
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')
    (ENNReal.mul_ne_top h (D.prodScale_pos hσ).2)

/-- The transformation law of the Brascamp–Lieb constant, in logarithmic form. -/
theorem GLEquiv.log_BL (e : GLEquiv D D') {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map e.A = ENNReal.ofReal s • (volume : Measure V))
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    (hAj : ∀ j, (volume : Measure (H j)).map (e.Aj j) =
      ENNReal.ofReal (σ j) • (volume : Measure (H j))) (h : D.BL ≠ ∞) :
    log D'.BL.toReal = log D.BL.toReal - log s + ∑ j, D.c j * log (σ j) := by
  have key : ∀ {D D' : Datum ι V H} (e : GLEquiv D D') {s : ℝ} (_ : 0 < s)
      (_ : (volume : Measure V).map e.A = ENNReal.ofReal s • (volume : Measure V))
      {σ : ι → ℝ} (_ : ∀ j, 0 < σ j)
      (_ : ∀ j, (volume : Measure (H j)).map (e.Aj j) =
        ENNReal.ofReal (σ j) • (volume : Measure (H j))) (_ : D.BL ≠ ∞),
      log D'.BL.toReal ≤ log D.BL.toReal - log s + ∑ j, D.c j * log (σ j) := by
    intro D D' e s hs hA σ hσ hAj h
    have hr : ((ENNReal.ofReal s)⁻¹ * (D.BL * ∏ j, ENNReal.ofReal (σ j) ^ D.c j)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')
        (ENNReal.mul_ne_top h (D.prodScale_pos hσ).2)
    have h1 := ENNReal.toReal_mono hr (e.BL_le hs hA hσ hAj h)
    have h2 := log_le_log (ENNReal.toReal_pos D'.BL_ne_zero (e.BL_ne_top h)) h1
    refine h2.trans_eq ?_
    have hBp : 0 < D.BL.toReal := ENNReal.toReal_pos D.BL_ne_zero h
    have hterm : ∀ j, (ENNReal.ofReal (σ j) ^ D.c j).toReal = σ j ^ D.c j := fun j => by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hσ j).le]
    have hpp : ∏ j, σ j ^ D.c j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (rpow_pos_of_pos (hσ j) _).ne'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_prod]
    simp_rw [hterm]
    rw [log_mul (inv_pos.mpr hs).ne' (mul_ne_zero hBp.ne' hpp), log_inv, log_mul hBp.ne' hpp,
      log_prod fun j _ => (rpow_pos_of_pos (hσ j) _).ne']
    simp_rw [fun j => log_rpow (hσ j) (D.c j)]
    ring
  refine le_antisymm (key e hs hA hσ hAj h) ?_
  have h2 := key e.symm (inv_pos.mpr hs) (volume_map_symm e.A hs hA)
    (σ := fun j => (σ j)⁻¹) (fun j => inv_pos.mpr (hσ j))
    (fun j => volume_map_symm (e.Aj j) (hσ j) (hAj j)) (e.BL_ne_top h)
  rw [log_inv, e.weights] at h2
  simp_rw [log_inv, mul_neg, Finset.sum_neg_distrib] at h2
  linarith

/-- **Proposition 1(2), deficit.** The deficit is invariant under `GL`-equivalence. -/
theorem GLEquiv.deficit_map (e : GLEquiv D D') (h : D.BL ≠ ∞) {μ : Measure V} (hμ : IsAdm μ) :
    IsAdm (μ.map e.A) ∧ D'.deficit (μ.map e.A) = D.deficit μ := by
  obtain ⟨s, hs, hA⟩ := exists_volume_map e.A
  choose σ hσ hAj using fun j => exists_volume_map (e.Aj j)
  obtain ⟨ha, hh⟩ := hμ.map_equiv e.A hs hA
  refine ⟨ha, ?_⟩
  have hj : ∀ j, dEnt ((μ.map e.A).map (D'.B j)) = dEnt (μ.map (D.B j)) - log (σ j) := fun j => by
    rw [← ((isAdm_marg (D := D) hμ j).map_equiv (e.Aj j) (hσ j) (hAj j)).2,
      Measure.map_map (D'.B j).measurable e.A.continuous.measurable,
      Measure.map_map (e.Aj j).continuous.measurable (D.B j).measurable]
    congr 2
    ext x
    exact e.intertwine j x
  unfold deficit
  simp_rw [hj]
  rw [hh, e.log_BL hs hA hσ hAj h, e.weights]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

theorem GLEquiv.mem_extremizers (e : GLEquiv D D') (h : D.BL ≠ ∞) {μ : Measure V}
    (hμ : μ ∈ D.extremizers) : μ.map e.A ∈ D'.extremizers := by
  obtain ⟨a, b⟩ := e.deficit_map h hμ.1
  exact ⟨a, b.trans hμ.2⟩

/-- Transfer of an infimum over extremizers. -/
theorem GLEquiv.iInf_le (e : GLEquiv D D') (h : D.BL ≠ ∞) {d : Measure V → Measure V → ℝ≥0∞}
    {C : ℝ} (hC : 0 < C) {μ : Measure V}
    (hd : ∀ ν ∈ D.extremizers, d (μ.map e.A) (ν.map e.A) ≤ ENNReal.ofReal C * d μ ν) :
    ⨅ ν ∈ D'.extremizers, d (μ.map e.A) ν ≤ ENNReal.ofReal C * ⨅ ν ∈ D.extremizers, d μ ν := by
  have h0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun ν hν => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (iInf₂_le _ (e.mem_extremizers h hν)).trans (hd ν hν)

theorem GLEquiv.klE_map (e : GLEquiv D D') (h : D.BL ≠ ∞) {μ : Measure V} (hμ : IsAdm μ) :
    D'.klE (μ.map e.A) = D.klE μ := by
  have key : ∀ {D D' : Datum ι V H} (e : GLEquiv D D') (_ : D.BL ≠ ∞) {μ : Measure V}
      (_ : IsAdm μ), D'.klE (μ.map e.A) ≤ D.klE μ := by
    intro D D' e h μ hμ
    have := hμ.prob
    have h1 := e.iInf_le h (d := fun μ ν => klDiv μ ν) (C := 1) one_pos (μ := μ) (fun ν hν => by
      have := hν.1.prob
      simpa using klDiv_map_le μ ν e.A.continuous.measurable)
    simpa [klE] using h1
  refine le_antisymm (key e h hμ) ?_
  have h2 := key e.symm (e.BL_ne_top h) (e.deficit_map h hμ).1
  rwa [show (e.symm).A = e.A.symm from rfl, map_symm_map] at h2

theorem GLEquiv.l1E_map (e : GLEquiv D D') (h : D.BL ≠ ∞) {μ : Measure V} (hμ : IsAdm μ) :
    D'.l1E (μ.map e.A) = D.l1E μ := by
  have key : ∀ {D D' : Datum ι V H} (e : GLEquiv D D') (_ : D.BL ≠ ∞) {μ : Measure V}
      (_ : IsAdm μ), D'.l1E (μ.map e.A) ≤ D.l1E μ := by
    intro D D' e h μ hμ
    have := hμ.prob
    have h1 := e.iInf_le h (d := fun μ ν => l1Dist μ ν) (C := 1) one_pos (μ := μ) (fun ν hν => by
      have := hν.1.prob
      simp [l1Dist_map_equiv hμ.ac hν.1.ac e.A])
    simpa [l1E] using h1
  refine le_antisymm (key e h hμ) ?_
  have h2 := key e.symm (e.BL_ne_top h) (e.deficit_map h hμ).1
  rwa [show (e.symm).A = e.A.symm from rfl, map_symm_map] at h2

theorem equiv_ne_zero [Nontrivial V] (A : V ≃L[ℝ] V) : (A : V →L[ℝ] V) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  intro h
  have := DFunLike.congr_fun h x
  simp at this
  exact hx this

/-- `W₂` to the extremizer set changes by at most the factor `‖A‖` in one direction. The
other direction is this bound for the inverse equivalence, with the factor `‖A⁻¹‖`. -/
theorem GLEquiv.w2E_map_le [Nontrivial V] (e : GLEquiv D D') (h : D.BL ≠ ∞) (μ : Measure V) :
    D'.w2E (μ.map e.A) ≤ ENNReal.ofReal ‖(e.A : V →L[ℝ] V)‖ * D.w2E μ := by
  have h0 : (e.A : V →L[ℝ] V) ≠ 0 := equiv_ne_zero e.A
  have hd : ∀ ν ∈ D.extremizers, w2Dist (μ.map e.A) (ν.map e.A) ≤
      ENNReal.ofReal ‖(e.A : V →L[ℝ] V)‖ * w2Dist μ ν := by
    intro ν _
    have h1 := w2Dist_map_le μ ν (e.A : V →L[ℝ] V) h0
    simpa only [ContinuousLinearEquiv.coe_coe] using h1
  have h2 := e.iInf_le h (d := w2Dist) (norm_pos_iff.mpr h0) hd
  unfold w2E
  exact h2

/-- Transfer of a stability exponent along a `GL`-equivalence. -/
theorem GLEquiv.stabExp_le (e : GLEquiv D D') (h : D.BL ≠ ∞) {d d' : Measure V → ℝ≥0∞}
    {C : ℝ} (hC : 0 < C)
    (hd : ∀ μ, IsAdm μ → d' (μ.map e.A) ≤ ENNReal.ofReal C * d μ) :
    D.stabExp d ≤ D'.stabExp d' := by
  refine sSup_le ?_
  rintro _ ⟨α, ⟨hα, K, hK, hS⟩, rfl⟩
  refine le_stabExp ⟨hα, C * K, by positivity, fun μ' hμ' hle => ?_⟩
  have hback := e.symm.deficit_map (e.BL_ne_top h) hμ'
  rw [show (e.symm).A = e.A.symm from rfl] at hback
  have h1 := hd _ hback.1
  rw [map_map_symm] at h1
  refine h1.trans ?_
  have h2 := hS _ hback.1 (hback.2.trans_le hle)
  rw [hback.2] at h2
  calc _ ≤ ENNReal.ofReal C * ENNReal.ofReal (K * D'.deficit μ' ^ α) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hC.le, mul_assoc]

/-- **Proposition 1(2), exponents.** All three exponents are `GL`-invariants. -/
theorem GLEquiv.stabExp_kl (e : GLEquiv D D') (h : D.BL ≠ ∞) :
    D'.stabExp D'.klE = D.stabExp D.klE :=
  le_antisymm
    (e.symm.stabExp_le (e.BL_ne_top h) one_pos fun μ hμ => by
      simpa using (e.symm.klE_map (e.BL_ne_top h) hμ).le)
    (e.stabExp_le h one_pos fun μ hμ => by simpa using (e.klE_map h hμ).le)

theorem GLEquiv.stabExp_l1 (e : GLEquiv D D') (h : D.BL ≠ ∞) :
    D'.stabExp D'.l1E = D.stabExp D.l1E :=
  le_antisymm
    (e.symm.stabExp_le (e.BL_ne_top h) one_pos fun μ hμ => by
      simpa using (e.symm.l1E_map (e.BL_ne_top h) hμ).le)
    (e.stabExp_le h one_pos fun μ hμ => by simpa using (e.l1E_map h hμ).le)

theorem GLEquiv.stabExp_w2 [Nontrivial V] (e : GLEquiv D D') (h : D.BL ≠ ∞) :
    D'.stabExp D'.w2E = D.stabExp D.w2E :=
  le_antisymm
    (e.symm.stabExp_le (e.BL_ne_top h) (norm_pos_iff.mpr (equiv_ne_zero e.symm.A)) fun μ _ =>
      e.symm.w2E_map_le (e.BL_ne_top h) μ)
    (e.stabExp_le h (norm_pos_iff.mpr (equiv_ne_zero e.A)) fun μ _ => e.w2E_map_le h μ)

end Datum
end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
