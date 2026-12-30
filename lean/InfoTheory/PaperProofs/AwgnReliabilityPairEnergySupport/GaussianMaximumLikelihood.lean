import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs

/-! Maximum likelihood decoding for finite indexed AWGN constellations. -/

open Finset MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel

private noncomputable def maximizingIndices {Ω : Type*} {M : ℕ}
    (score : Fin M → Ω → ℝ) (z : Ω) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i => ∀ j, score j z ≤ score i z

private theorem maximizingIndices_nonempty {Ω : Type*} {M : ℕ}
    (score : Fin M → Ω → ℝ) (hM : 1 ≤ M) (z : Ω) :
    (maximizingIndices score z).Nonempty := by
  classical
  have h : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => score j z) h
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ j)⟩⟩

private noncomputable def maximumLikelihoodIndex {Ω : Type*} {M : ℕ}
    (score : Fin M → Ω → ℝ) (hM : 1 ≤ M) (z : Ω) : Fin M :=
  (maximizingIndices score z).min' (maximizingIndices_nonempty score hM z)

private theorem maximumLikelihoodIndex_maximizes {Ω : Type*} {M : ℕ}
    (score : Fin M → Ω → ℝ) (hM : 1 ≤ M) (z : Ω) (j : Fin M) :
    score j z ≤ score (maximumLikelihoodIndex score hM z) z := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (maximizingIndices score z) (maximizingIndices_nonempty score hM z))).2 j

private theorem maximumLikelihoodIndex_eq_iff {Ω : Type*} {M : ℕ}
    (score : Fin M → Ω → ℝ) (hM : 1 ≤ M) (z : Ω) (i : Fin M) :
    maximumLikelihoodIndex score hM z = i ↔
      (∀ j, score j z ≤ score i z) ∧ (∀ j, j < i → score j z < score i z) := by
  classical
  unfold maximumLikelihoodIndex
  rw [Finset.min'_eq_iff]
  constructor
  · rintro ⟨hi, hLeast⟩
    have hMax := (Finset.mem_filter.mp hi).2
    refine ⟨hMax, fun j hj => lt_of_not_ge ?_⟩
    intro hScore
    have hMember : j ∈ maximizingIndices score z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (hMax k).trans hScore⟩
    exact (not_le_of_gt hj) (hLeast j hMember)
  · rintro ⟨hMax, hFirst⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMax⟩, fun j hj => ?_⟩
    exact le_of_not_gt fun hj' =>
      (not_le_of_gt (hFirst j hj')) ((Finset.mem_filter.mp hj).2 i)

private theorem measurable_maximumLikelihoodIndex {Ω : Type*} [MeasurableSpace Ω]
    {M : ℕ} (score : Fin M → Ω → ℝ) (hM : 1 ≤ M)
    (hScore : ∀ i, Measurable (score i)) :
    Measurable (maximumLikelihoodIndex score hM) := by
  refine measurable_to_countable' fun i => ?_
  change MeasurableSet {z | maximumLikelihoodIndex score hM z = i}
  simp only [maximumLikelihoodIndex_eq_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurableSet_le (hScore j) (hScore i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : j < i =>
      measurableSet_lt (hScore j) (hScore i))

/-- The density of the unit-noise output law relative to the centered Gaussian law. -/
noncomputable def awgnLikelihood {n : ℕ} (x z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (awgnBlockLLR 1 1 x z))

theorem awgnLikelihood_eq_exp {n : ℕ} (x z : Fin n → ℝ) :
    awgnLikelihood x z = ENNReal.ofReal (Real.exp (innerProd x z - sqNorm x / 2)) := by
  simp only [awgnLikelihood, awgnBlockLLR, innerProd, sqNorm,
    InfoTheory.PaperProofs.AwgnZeroRateConverse.letterLLR_eq, Finset.sum_sub_distrib, Finset.sum_div]

theorem measurable_awgnLikelihood {n : ℕ} (x : Fin n → ℝ) :
    Measurable (awgnLikelihood x) :=
  (measurable_awgnBlockLLR 1 1 x).exp.ennreal_ofReal

theorem awgnBlockLaw_eq_reference_density {n : ℕ} (x : Fin n → ℝ) :
    awgnBlockLaw n 1 x = (awgnRefLaw n 1).withDensity (awgnLikelihood x) := by
  have hNeg : Measurable (fun z => ENNReal.ofReal (Real.exp (-(awgnBlockLLR 1 1 x z)))) :=
    (measurable_awgnBlockLLR 1 1 x).neg.exp.ennreal_ofReal
  rw [awgnRefLaw_eq_withDensity one_pos one_pos x,
    ← withDensity_mul _ hNeg (measurable_awgnLikelihood x)]
  have hProduct : (fun z => ENNReal.ofReal (Real.exp (-awgnBlockLLR 1 1 x z))) *
      awgnLikelihood x = 1 := by
    ext z
    simp only [Pi.mul_apply, awgnLikelihood, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  rw [hProduct, withDensity_one]

private theorem awgn_success_mass_eq_lintegral {n M : ℕ} (C : AwgnCode n M) :
    (∑ i : Fin M, awgnBlockLaw n 1 (C.encoder i) (C.decoder ⁻¹' {i})) =
      ∫⁻ z, awgnLikelihood (C.encoder (C.decoder z)) z ∂awgnRefLaw n 1 := by
  let g (i : Fin M) : (Fin n → ℝ) → ℝ≥0∞ :=
    (C.decoder ⁻¹' {i}).indicator (awgnLikelihood (C.encoder i))
  have hg (i : Fin M) : Measurable (g i) :=
    (measurable_awgnLikelihood (C.encoder i)).indicator (C.measurable_decoder (measurableSet_singleton i))
  have hMass (i : Fin M) :
      awgnBlockLaw n 1 (C.encoder i) (C.decoder ⁻¹' {i}) =
        ∫⁻ z, g i z ∂awgnRefLaw n 1 := by
    rw [awgnBlockLaw_eq_reference_density,
      withDensity_apply _ (C.measurable_decoder (measurableSet_singleton i)),
      ← lintegral_indicator (C.measurable_decoder (measurableSet_singleton i))]
  simp_rw [hMass]
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hg i)]
  apply lintegral_congr
  intro z
  rw [Finset.sum_eq_single (C.decoder z)]
  · simp [g]
  · intro i _ hi
    simp [g, Ne.symm hi]
  · simp

private theorem awgn_error_add_success_lintegral {n M : ℕ} (hM : 1 ≤ M) (C : AwgnCode n M) :
    (awgnAvgErrorProb C 1).toReal +
      (∫⁻ z, awgnLikelihood (C.encoder (C.decoder z)) z ∂awgnRefLaw n 1).toReal / (M : ℝ) = 1 := by
  have hSuccessFinite (i : Fin M) :
      awgnBlockLaw n 1 (C.encoder i) (C.decoder ⁻¹' {i}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hTotal :
      (∑ i : Fin M, (awgnErrorProb C 1 i).toReal) +
        (∑ i : Fin M, (awgnBlockLaw n 1 (C.encoder i) (C.decoder ⁻¹' {i})).toReal) =
        (M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hSum (i : Fin M) : (awgnErrorProb C 1 i).toReal +
        (awgnBlockLaw n 1 (C.encoder i) (C.decoder ⁻¹' {i})).toReal = 1 := by
      rw [← ENNReal.toReal_add
        (ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one C 1 i)) (hSuccessFinite i),
        awgnErrorProb_add_success, ENNReal.toReal_one]
    simp [hSum]
  rw [awgnAvgErrorProb_toReal, ← awgn_success_mass_eq_lintegral,
    ENNReal.toReal_sum (fun i _ => hSuccessFinite i), one_div_mul_eq_div, ← add_div, hTotal]
  exact div_self (by exact_mod_cast (by omega : M ≠ 0))

/-- Every nonempty indexed constellation has a measurable decoder that
maximizes the unit-noise Gaussian likelihood at each output. -/
theorem exists_awgn_likelihood_maximizing_code {n M : ℕ} (hM : 1 ≤ M)
    (x : Fin M → Fin n → ℝ) :
    ∃ C : AwgnCode n M, C.encoder = x ∧
      ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
        awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z := by
  let score (i : Fin M) := awgnBlockLLR 1 1 (x i)
  let C : AwgnCode n M := ⟨x, maximumLikelihoodIndex score hM,
    measurable_maximumLikelihoodIndex score hM (fun i => measurable_awgnBlockLLR 1 1 (x i))⟩
  exact ⟨C, rfl, fun z j => maximumLikelihoodIndex_maximizes score hM z j⟩

/-- The actual minimum average error is attained by a measurable maximum
likelihood decoder. Its success probability is the reference-Gaussian
expectation of the maximum likelihood ratio, normalized by the message count. -/
theorem PeML_eq_reference_likelihood_sup {n M : ℕ} (hM : 1 ≤ M)
    (x : Fin M → Fin n → ℝ) :
    1 - PeML x =
      (∫⁻ z, Finset.univ.sup (fun i => awgnLikelihood (x i) z) ∂awgnRefLaw n 1).toReal / (M : ℝ) := by
  let score (i : Fin M) := awgnBlockLLR 1 1 (x i)
  let C : AwgnCode n M :=
    ⟨x, maximumLikelihoodIndex score hM,
      measurable_maximumLikelihoodIndex score hM (fun i => measurable_awgnBlockLLR 1 1 (x i))⟩
  have hBest (z : Fin n → ℝ) :
      Finset.univ.sup (fun i => awgnLikelihood (x i) z) =
        awgnLikelihood (C.encoder (C.decoder z)) z := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (maximumLikelihoodIndex_maximizes score hM z i))
    · exact Finset.le_sup (f := fun i => awgnLikelihood (x i) z)
        (Finset.mem_univ (C.decoder z))
  have hSuccessFinite :
      (∫⁻ z, awgnLikelihood (C.encoder (C.decoder z)) z ∂awgnRefLaw n 1) ≠ ⊤ := by
    rw [← awgn_success_mass_eq_lintegral]
    exact ENNReal.sum_ne_top.mpr (fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  have hInf : sInf {e : ℝ≥0∞ | ∃ (d : (Fin n → ℝ) → Fin M) (hd : Measurable d),
      e = awgnAvgErrorProb ⟨x, d, hd⟩ 1} = awgnAvgErrorProb C 1 := by
    refine le_antisymm (sInf_le ⟨C.decoder, C.measurable_decoder, rfl⟩) (le_sInf ?_)
    rintro _ ⟨d, hd, rfl⟩
    let D : AwgnCode n M := ⟨x, d, hd⟩
    have hOrder :
        (∫⁻ z, awgnLikelihood (D.encoder (D.decoder z)) z ∂awgnRefLaw n 1) ≤
        ∫⁻ z, awgnLikelihood (C.encoder (C.decoder z)) z ∂awgnRefLaw n 1 :=
      lintegral_mono fun z => (Finset.le_sup (f := fun i => awgnLikelihood (x i) z)
        (Finset.mem_univ (D.decoder z))).trans_eq (hBest z)
    change awgnAvgErrorProb C 1 ≤ awgnAvgErrorProb D 1
    apply (ENNReal.toReal_le_toReal (awgnAvgErrorProb_ne_top hM C 1)
      (awgnAvgErrorProb_ne_top hM D 1)).mp
    have hRealOrder := div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hSuccessFinite hOrder) (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
    linarith only [hRealOrder, awgn_error_add_success_lintegral hM C,
      awgn_error_add_success_lintegral hM D]
  unfold PeML
  rw [hInf]
  simp_rw [hBest]
  linarith only [awgn_error_add_success_lintegral hM C]

/-- Every pointwise likelihood-maximizing decoder attains the operational
ML error for its constellation. -/
theorem awgn_maximizing_code_optimal {n M : ℕ} (hM : 1 ≤ M) (C : AwgnCode n M)
    (hMax : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z) :
    PeML C.encoder = (awgnAvgErrorProb C 1).toReal := by
  have hPoint (z : Fin n → ℝ) :
      Finset.univ.sup (fun i => awgnLikelihood (C.encoder i) z) =
        awgnLikelihood (C.encoder (C.decoder z)) z := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hMax z j))
    · exact Finset.le_sup (f := fun i => awgnLikelihood (C.encoder i) z) (Finset.mem_univ _)
  have hML := PeML_eq_reference_likelihood_sup hM C.encoder
  simp_rw [hPoint] at hML
  linarith [awgn_error_add_success_lintegral hM C]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
