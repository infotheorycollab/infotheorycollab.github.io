import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaReachableBoundary
import Lean.Util.CollectAxioms

/-! Fixed-access inclusion at the boundary of the three-queue
continuous-time model. -/

open MeasureTheory Filter Finset unitInterval
open scoped Topology BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_boundary_silence_range (p : Fin 3 → I) (l : Fin 3) (q : AlohaCTState 3) :
    0 ≤ ordinaryAlohaSilence p q l ∧ ordinaryAlohaSilence p q l ≤ 1 := by
  unfold ordinaryAlohaSilence
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨sub_nonneg.mpr (p l).2.2, sub_le_self _ (p l).2.1⟩

private theorem ct_boundary_silence_busy (p : Fin 3 → I) (q : AlohaCTState 3) (l : Fin 3) :
    alohaBusySilence (fun s => (p s : ℝ)) (alohaQueueBusy q) l = ordinaryAlohaSilence p q l := by
  by_cases h : q l = 0 <;>
    simp [alohaBusySilence, alohaQueueBusy, ordinaryAlohaSilence, h, Nat.pos_iff_ne_zero]

private theorem ct_boundary_three_univ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [hij, hik, hjk]

/-- A permanently empty coordinate has silence factor one. The untilted
pair covariance supplies the product inequality for all access
probabilities in this case. -/
theorem aloha_ct_three_fixed_rate_of_empty_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (hmean : ∀ l, (∫ ω, (A ω l : ℝ) ∂μ) = (rates l : ℝ))
    (π : ProbabilityMeasure (AlohaCTState 3)) (hπ : (π : Measure (AlohaCTState 3)) = μ.map Q)
    (hassoc : alohaCTAssociated π) (hπ₀ : 0 < (π : Measure (AlohaCTState 3)).real {0})
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hEmpty : ∀ᵐ q ∂(π : Measure (AlohaCTState 3)), q k = 0) :
    (fun l => (rates l : ℝ)) ∈ hatLambda (fun l => (p l : ℝ)) ∧
      (fun l => (rates l : ℝ)) ∈ regionM 3 := by
  let M := alohaBusyMoment μ Q (fun l => (p l : ℝ))
  let Y := fun l (q : AlohaCTState 3) => ordinaryAlohaSilence p q l
  let P := (π : Measure (AlohaCTState 3))
  have hM (S : Finset (Fin 3)) : M S = ∫ q, ∏ l ∈ S, Y l q ∂P := by
    have hf : Measurable (fun q : AlohaCTState 3 => ∏ l ∈ S, Y l q) := Measurable.of_discrete
    unfold P
    rw [hπ, integral_map_of_stronglyMeasurable (μ := μ) hQ hf.stronglyMeasurable]
    simp only [M, Y, alohaBusyMoment, ct_boundary_silence_busy]
  have hAddEmpty (S : Finset (Fin 3)) (hk : k ∉ S) : M (insert k S) = M S := by
    rw [hM, hM]
    apply integral_congr_ae
    filter_upwards [hEmpty] with q hq
    rw [Finset.prod_insert hk]
    simp [Y, ordinaryAlohaSilence, hq]
  have hki : M {i, k} = M {i} := by
    rw [Finset.pair_comm]
    exact hAddEmpty {i} (by simp [hik.symm])
  have hkj : M {j, k} = M {j} := by
    rw [Finset.pair_comm]
    exact hAddEmpty {j} (by simp [hjk.symm])
  have hAll : M Finset.univ = M {i, j} := by
    rw [← ct_boundary_three_univ k i j hik.symm hjk.symm hij]
    exact hAddEmpty {i, j} (by simp [hik.symm, hjk.symm])
  have hu : M {i} * M {j} ≤ M {i, j} := by
    let F := fun l (q : AlohaCTState 3) => -Y l q
    have hf (l : Fin 3) : IsCoordIncreasing (F l) := by
      intro q r hqr
      apply neg_le_neg
      by_cases hq : q l = 0
      · simpa only [Y, ordinaryAlohaSilence, ite_eq_left hq] using (ct_boundary_silence_range p l r).2
      · have hr : r l ≠ 0 := fun hz => hq (Nat.eq_zero_of_le_zero (hz ▸ hqr l))
        simp [Y, ordinaryAlohaSilence, hq, hr]
    have hb (l : Fin 3) : ∃ C, ∀ q, |F l q| ≤ C := by
      refine ⟨1, fun q => ?_⟩
      change |-ordinaryAlohaSilence p q l| ≤ 1
      rw [abs_neg, abs_of_nonneg (ct_boundary_silence_range p l q).1]
      exact (ct_boundary_silence_range p l q).2
    rw [hM, hM, hM]
    simpa only [F, integral_neg, neg_mul_neg, Finset.prod_singleton, Finset.prod_pair hij] using
      hassoc (F i) (F j) (hf i) (hf j) (hb i) (hb j)
  have hx : 0 < M Finset.univ := by
    let f := fun q : AlohaCTState 3 => ∏ l, Y l q
    have hf₀ (q : AlohaCTState 3) : 0 ≤ f q :=
      Finset.prod_nonneg fun l _ => (ct_boundary_silence_range p l q).1
    have hf : Integrable f P := Integrable.of_bound AEStronglyMeasurable.of_discrete 1
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ q)]
        exact Finset.prod_le_one₀ (fun l _ => (ct_boundary_silence_range p l q).1)
          (fun l _ => (ct_boundary_silence_range p l q).2))
    rw [hM]
    change 0 < ∫ q, f q ∂P
    apply (integral_pos_iff_support_of_nonneg hf₀ hf).mpr
    have hsub : ({0} : Set (AlohaCTState 3)) ⊆ Function.support f := by
      intro q hq
      have hq₀ : q = 0 := hq
      subst q
      simp [Function.support, f, Y, ordinaryAlohaSilence]
    exact (ENNReal.toReal_pos_iff.mp hπ₀).1.trans_le (measure_mono hsub)
  have hv : M {j, k} * M {i, j} ≤ M Finset.univ * M {j} := by
    rw [hkj, hAll, mul_comm]
  have hw : M {i, k} * M {i, j} ≤ M Finset.univ * M {i} := by
    rw [hki, hAll, mul_comm]
  have hfit := aloha_ct_three_fixed_rate_of_tilt_moments μ p Q A hQ hA hstat hint
    i j k hij hik hjk hx ⟨hv, hw, hu⟩
  simpa only [funext hmean] using hfit

/-- For every three-user access vector, the physical stationary queue
law and its contention-epoch embedding give membership in the
fixed-access persistent region. The cited stationary Harris input
is used on the time-changed generators when all three rates are positive. -/
theorem aloha_ct_three_fixed_rate_on_stationary_class
    (hHarris : AlohaCTCountableStationaryHarrisInput)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (hmean : ∀ l, (∫ ω, (A ω l : ℝ) ∂μ) = (rates l : ℝ))
    (π : ProbabilityMeasure (AlohaCTState 3))
    (hπ : (π : Measure (AlohaCTState 3)) = μ.map Q)
    (hstable : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p)) :
    (fun l => (rates l : ℝ)) ∈ hatLambda (fun l => (p l : ℝ)) ∧
      (fun l => (rates l : ℝ)) ∈ regionM 3 := by
  by_cases hz : ∃ k, rates k = 0
  · obtain ⟨k, hk⟩ := hz
    have hEmpty := aloha_ct_zero_rate_empty_on_stationary_class rates 0 p k hk π hclass
    have hπ₀ : 0 < (π : Measure (AlohaCTState 3)).real {0} :=
      (hclass.1 0).mpr Relation.ReflTransGen.refl
    have hassoc := aloha_ct_stationary_association rates 0 p hstable
    have hothers : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases k
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨i, j, hij, hik, hjk⟩ := hothers
    exact aloha_ct_three_fixed_rate_of_empty_coordinate μ rates p Q A hQ hA hstat hint hmean
      π hπ hassoc hπ₀ i j k hij hik hjk hEmpty
  · have hpos (l : Fin 3) : 0 < rates l :=
      lt_of_le_of_ne zero_le (fun h => hz ⟨l, h.symm⟩)
    have hone {i j : Fin 3} (hij : i ≠ j) (hi : (p i : ℝ) = 1) (hj : (p j : ℝ) = 1) :
        False := aloha_ct_two_unit_positive_rates_incompatible rates 0 p hij hi hj (hpos i) (hpos j) π hclass
    have htwo : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (p i : ℝ) < 1 ∧ (p j : ℝ) < 1 := by
      by_cases h0 : (p 0 : ℝ) < 1
      · by_cases h1 : (p 1 : ℝ) < 1
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩
        · have hu1 : (p 1 : ℝ) = 1 := le_antisymm (p 1).2.2 (le_of_not_gt h1)
          have h2 : (p 2 : ℝ) < 1 := lt_of_le_of_ne (p 2).2.2 (hone (by decide) hu1)
          exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2⟩
      · have hu0 : (p 0 : ℝ) = 1 := le_antisymm (p 0).2.2 (le_of_not_gt h0)
        have h1 : (p 1 : ℝ) < 1 := lt_of_le_of_ne (p 1).2.2 (hone (by decide) hu0)
        have h2 : (p 2 : ℝ) < 1 := lt_of_le_of_ne (p 2).2.2 (hone (by decide) hu0)
        exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2⟩
    obtain ⟨i, j, k, hij, hik, hjk, hip, hjp⟩ := htwo
    exact aloha_ct_three_fixed_rate_of_stationary_flux hHarris μ rates p Q A hQ hA hstat hint hmean
      π hπ hstable hflux hclass i j k hij hik hjk hip hjp

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_three_fixed_rate_of_empty_coordinate, ``aloha_ct_three_fixed_rate_on_stationary_class] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
