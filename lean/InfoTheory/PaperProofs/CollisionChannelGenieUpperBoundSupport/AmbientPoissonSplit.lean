import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PointProcessConditioning
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Thinning the actual Poisson-count and i.i.d.-position construction. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal unitInterval Nat

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private def markProbability (ν : Measure α) [IsProbabilityMeasure ν] (P : Set α) : I :=
  ⟨ν.real P, ⟨measureReal_nonneg, measureReal_le_one⟩⟩

/-- The coordinates whose positions lie in the inspected subset. -/
def poissonPositionMarks {n : ℕ} (P : Set α) (x : Fin n → α) : Set (Fin n) :=
  {i | x i ∈ P}

private theorem poissonPositionMarks_measurable {n : ℕ} {P : Set α} (hP : MeasurableSet P) :
    Measurable (poissonPositionMarks (n := n) P) :=
  MeasurableEquiv.setOfPred.measurable.comp
    (measurable_pi_iff.mpr (fun i => hP.mem.comp (measurable_pi_apply i)))

private theorem position_mem_map (ν : Measure α) [IsProbabilityMeasure ν] {P : Set α}
    (hP : MeasurableSet P) :
    ν.map (fun x => x ∈ P) = bernoulliMeasure True False (markProbability ν P) := by
  classical
  let indicator := P.indicator (1 : α → ℕ)
  have h := hasLaw_indicator_one_bernoulliMeasure (P := ν) (M := ℕ) hP.nullMeasurableSet
  have hmeas : Measurable indicator := measurable_const.indicator hP
  calc
    _ = (ν.map indicator).map (fun z => z = 1) := by
      rw [Measure.map_map Measurable.of_discrete hmeas]
      congr 1
      ext x
      by_cases hx : x ∈ P <;> simp [indicator, hx]
    _ = _ := by
      have he : ν.map indicator = bernoulliMeasure 1 0 (markProbability ν P) := h.map_eq
      rw [he, map_bernoulliMeasure]
      simp

private theorem poissonPositionMarks_map (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Set α} (hP : MeasurableSet P) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => ν)).map (poissonPositionMarks P) =
      setBernoulli (univ : Set (Fin n)) (markProbability ν P) := by
  let mark := fun (x : Fin n → α) (i : Fin n) => x i ∈ P
  have hmark : Measurable mark := measurable_pi_iff.mpr (fun i => hP.mem.comp (measurable_pi_apply i))
  have hpi : (Measure.pi (fun _ : Fin n => ν)).map mark =
      Measure.pi (fun _ : Fin n => ν.map (fun x => x ∈ P)) :=
    Measure.pi_map_pi (fun _ => hP.mem.aemeasurable)
  calc
    _ = ((Measure.pi (fun _ : Fin n => ν)).map mark).map
        MeasurableEquiv.setOfPred := (Measure.map_map MeasurableEquiv.setOfPred.measurable hmark).symm
    _ = _ := by
      rw [hpi, setBernoulli_eq_map, Measure.infinitePi_eq_pi]
      simp [position_mem_map ν hP]

/-- The counts in `P` and its complement, as a function of the original
ordered sample. The complement count is the total minus the mark count. -/
def poissonConfigurationSplitCount (P : Set α) (z : PoissonCellConfiguration α) : ℕ × ℕ :=
  let k := (poissonPositionMarks P z.2).ncard
  (k, z.1 - k)

theorem poissonConfigurationSplitCount_measurable {P : Set α} (hP : MeasurableSet P) :
    Measurable (poissonConfigurationSplitCount P) := by
  intro E hE
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have hc : Measurable (fun x : Fin n → α => (poissonPositionMarks P x).ncard) :=
    measurable_ncard.comp (poissonPositionMarks_measurable hP)
  exact (Measurable.of_discrete (f := fun k : ℕ => (k, n - k))).comp hc hE

omit [MeasurableSpace α] in
theorem poissonConfigurationSplitCount_sum (P : Set α) (z : PoissonCellConfiguration α) :
    (poissonConfigurationSplitCount P z).1 + (poissonConfigurationSplitCount P z).2 = z.1 := by
  have hle : (poissonPositionMarks P z.2).ncard ≤ z.1 := by
    simpa [Nat.card_eq_fintype_card] using (Set.ncard_le_card (poissonPositionMarks P z.2))
  exact Nat.add_sub_of_le hle

omit [MeasurableSpace α] in
/-- The second coordinate really counts the sample points outside the piece. -/
theorem poissonConfigurationSplitCount_snd (P : Set α) (z : PoissonCellConfiguration α) :
    (poissonConfigurationSplitCount P z).2 = (poissonPositionMarks Pᶜ z.2).ncard := by
  change z.1 - (poissonPositionMarks P z.2).ncard = (poissonPositionMarks Pᶜ z.2).ncard
  have he : poissonPositionMarks Pᶜ z.2 = (poissonPositionMarks P z.2)ᶜ := rfl
  rw [he, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ambientConfiguration_mk_measurable (n : ℕ) :
    Measurable (Sigma.mk (β := fun j : ℕ => Fin j → α) n) := by
  intro B hB
  exact (MeasurableSpace.measurableSet_iInf.mp hB) n

private theorem ambient_split_count_mass (ν : Measure α) [IsProbabilityMeasure ν] (r : ℝ≥0)
    {P : Set α} (hP : MeasurableSet P) (k l : ℕ) :
    poissonConfigurationLaw r ν (poissonConfigurationSplitCount P ⁻¹' {(k, l)}) =
      poissonMeasure r {k + l} * ENNReal.ofReal
        (((k + l).choose k : ℝ) * ν.real P ^ k * (1 - ν.real P) ^ l) := by
  let E := poissonConfigurationSplitCount P ⁻¹' ({(k, l)} : Set (ℕ × ℕ))
  have hE : MeasurableSet E :=
    (poissonConfigurationSplitCount_measurable hP) (measurableSet_singleton _)
  change poissonConfigurationLaw r ν E = _
  rw [poissonConfigurationLaw, Measure.sum_apply _ hE, tsum_eq_single (k + l)]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (ambientConfiguration_mk_measurable _) hE]
    congr 1
    have he : (Sigma.mk (β := fun n : ℕ => Fin n → α) (k + l)) ⁻¹' E =
        (poissonPositionMarks P) ⁻¹' (Set.ncard ⁻¹' {k}) := by
      ext x
      change ((poissonPositionMarks P x).ncard, k + l - (poissonPositionMarks P x).ncard) = (k, l) ↔
        (poissonPositionMarks P x).ncard = k
      simp only [Prod.mk.injEq]
      exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
    rw [he, ← Measure.map_apply (poissonPositionMarks_measurable hP)
      (measurable_ncard (measurableSet_singleton _)), poissonPositionMarks_map ν hP,
      ← Measure.map_apply measurable_ncard (measurableSet_singleton _),
      map_ncard_setBernoulli_singleton (finite_univ (α := Fin (k + l)))]
    simp [markProbability, Nat.card_eq_fintype_card]
  · intro n hn
    rw [smul_apply, smul_eq_mul, Measure.map_apply (ambientConfiguration_mk_measurable _) hE]
    have hempty : (Sigma.mk (β := fun m : ℕ => Fin m → α) n) ⁻¹' E = ∅ := by
      ext x
      constructor
      · intro hx
        change poissonConfigurationSplitCount P (⟨n, x⟩ : PoissonCellConfiguration α) = (k, l) at hx
        have hz := poissonConfigurationSplitCount_sum P (⟨n, x⟩ : PoissonCellConfiguration α)
        rw [hx] at hz
        exact (hn hz.symm).elim
      · simp
    rw [hempty, measure_empty, mul_zero]

private theorem poisson_binomial_mass_factor (r : ℝ≥0) (p : I) (k l : ℕ) :
    (poissonMeasure r).real {k + l} *
        (((k + l).choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ l) =
      (poissonMeasure (r * toNNReal p)).real {k} *
        (poissonMeasure (r * toNNReal (σ p))).real {l} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, Nat.cast_add_choose]
  have he : Real.exp (-(r : ℝ) * (p : ℝ)) * Real.exp (-(r : ℝ) * (1 - p)) =
      Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he, pow_add]
  simp only [neg_mul, mul_pow] at *
  have hk : ((k !) : ℝ) ≠ 0 := by positivity
  have hl : ((l !) : ℝ) ≠ 0 := by positivity
  have hkl : (((k + l)!) : ℝ) ≠ 0 := by positivity
  field_simp [hk, hl, hkl]

/-- The split-count pushforward of the actual Poisson-number i.i.d. sample
is the product of the two thinned Poisson count laws. -/
theorem poisson_configuration_split_count_map (ν : Measure α) [IsProbabilityMeasure ν] (r : ℝ≥0)
    {P : Set α} (hP : MeasurableSet P) :
    (poissonConfigurationLaw r ν).map (poissonConfigurationSplitCount P) =
      (poissonMeasure (r * toNNReal (markProbability ν P))).prod
        (poissonMeasure (r * toNNReal (σ (markProbability ν P)))) := by
  apply Measure.ext_of_measureReal_singleton
  rintro ⟨k, l⟩
  rw [map_measureReal_apply (poissonConfigurationSplitCount_measurable hP)
    (measurableSet_singleton _), measureReal_def, ambient_split_count_mass ν r hP k l,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
      have hp := measureReal_nonneg (μ := ν) (s := P)
      have hp' := sub_nonneg.mpr (measureReal_le_one (μ := ν) (s := P))
      positivity), ← measureReal_def]
  rw [show ({(k, l)} : Set (ℕ × ℕ)) = {k} ×ˢ {l} by ext z; simp [Prod.ext_iff],
    measureReal_prod_prod]
  exact poisson_binomial_mass_factor r (markProbability ν P) k l

/-- For a spatial intensity on a finite positive-mass cell, the two
parameters are exactly the masses of the inspected piece and the remainder.
Either of these two masses may be zero. -/
theorem spatial_poisson_configuration_split_count_map (μ : Measure α) {C P : Set α}
    (hC : MeasurableSet C) (hP : MeasurableSet P) (hPC : P ⊆ C)
    (hC₀ : μ C ≠ 0) (hCfin : μ C ≠ ∞) :
    (spatialPoissonCellLaw μ C).map (poissonConfigurationSplitCount P) =
      (poissonMeasure (μ P).toNNReal).prod (poissonMeasure (μ (C \ P)).toNNReal) := by
  let ν := ProbabilityTheory.cond μ C
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hC₀ hCfin
  let p := markProbability ν P
  have hreal (E : Set α) : ν.real E = (μ (C ∩ E)).toReal / (μ C).toReal := by
    change ((ProbabilityTheory.cond μ C) E).toReal = _
    rw [cond_apply hC, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  have hr (q : ℝ≥0) (E : Set α) (hq : (q : ℝ) = ν.real E) :
      (μ C).toNNReal * q = (μ (C ∩ E)).toNNReal := by
    apply NNReal.eq
    change (μ C).toReal * (q : ℝ) = (μ (C ∩ E)).toReal
    rw [hq, hreal, mul_comm, div_mul_cancel₀ _ (ENNReal.toReal_pos hC₀ hCfin).ne']
  have hp : (μ C).toNNReal * toNNReal p = (μ P).toNNReal := by
    simpa only [Set.inter_eq_right.mpr hPC] using hr (toNNReal p) P rfl
  have hrem : (μ C).toNNReal * toNNReal (σ p) = (μ (C \ P)).toNNReal := by
    refine hr (toNNReal (σ p)) Pᶜ ?_
    simp [p, markProbability, probReal_compl_eq_one_sub hP]
  change (poissonConfigurationLaw (μ C).toNNReal ν).map (poissonConfigurationSplitCount P) = _
  rw [poisson_configuration_split_count_map ν _ hP]
  change (poissonMeasure ((μ C).toNNReal * toNNReal p)).prod
    (poissonMeasure ((μ C).toNNReal * toNNReal (σ p))) = _
  rw [hp, hrem]

open scoped Classical in
/-- Conditional on a fixed mark pattern, the original ordered positions
are independent. Each location has the restriction of the common law to
the region specified by its mark. -/
theorem iid_positions_given_split_marks (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Set α} (hP : MeasurableSet P) (n : ℕ) (u : Set (Fin n)) :
    ProbabilityTheory.cond (Measure.pi (fun _ : Fin n => ν)) ((poissonPositionMarks P) ⁻¹' {u}) =
      Measure.pi (fun i : Fin n => ProbabilityTheory.cond ν (if i ∈ u then P else Pᶜ)) := by
  classical
  have he : ((poissonPositionMarks P) ⁻¹' {u}) = univ.pi (fun i => if i ∈ u then P else Pᶜ) := by
    ext x
    change ({i | x i ∈ P} = u) ↔ x ∈ univ.pi (fun i => if i ∈ u then P else Pᶜ)
    rw [Set.ext_iff]
    simp only [Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ u <;> simp [hi]
  rw [he]
  exact conditional_pi_rectangle (fun _ : Fin n => ν) (fun i => if i ∈ u then P else Pᶜ)
    (fun i => by by_cases hi : i ∈ u <;> simp [hi, hP, hP.compl])

open Lean Elab Command in
run_cmd do
  for n in [``poissonConfigurationSplitCount_measurable, ``poissonConfigurationSplitCount_sum,
      ``poissonConfigurationSplitCount_snd, ``poisson_configuration_split_count_map,
      ``spatial_poisson_configuration_split_count_map, ``iid_positions_given_split_marks] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
