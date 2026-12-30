import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarris
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaProduct
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaSilenceTilt
import Lean.Util.CollectAxioms

/-! The fixed-access persistent witness from the actual stationary queue law
and the associated single-user silence tilts. -/

open MeasureTheory Filter Finset unitInterval
open scoped Topology BigOperators NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_silence_range {m : ℕ} (p : Fin m → I) (q : AlohaCTState m) (j : Fin m) :
    1 - (p j : ℝ) ≤ ordinaryAlohaSilence p q j ∧
      0 ≤ ordinaryAlohaSilence p q j ∧ ordinaryAlohaSilence p q j ≤ 1 := by
  unfold ordinaryAlohaSilence
  split_ifs
  · exact ⟨sub_le_self _ (p j).2.1, zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, sub_nonneg.mpr (p j).2.2, sub_le_self _ (p j).2.1⟩

/-- An access probability below one gives a positive mean silence weight. -/
theorem aloha_ct_mean_silence_pos {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) :
    0 < ∫ q, ordinaryAlohaSilence p q j ∂(π : Measure (AlohaCTState m)) := by
  let μ := (π : Measure (AlohaCTState m))
  have hi : Integrable (fun q => ordinaryAlohaSilence p q j) μ :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ct_silence_range p q j).2.1]
      exact (ct_silence_range p q j).2.2)
  calc
    0 < 1 - (p j : ℝ) := sub_pos.mpr hj
    _ = ∫ _q, (1 - (p j : ℝ)) ∂μ := by simp only [integral_const, probReal_univ, one_smul]
    _ ≤ _ := integral_mono (integrable_const _) hi fun q => (ct_silence_range p q j).1

/-- The actual normalized tilt of a queue law by one user's silence
probability is defined whenever that user's access probability is below one. -/
def alohaCTNormalizedSilenceTilt {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1) : ProbabilityMeasure (AlohaCTState m) :=
  ⟨(π : Measure (AlohaCTState m)).withDensity (alohaCTSilenceTiltDensity π p j),
    aloha_ct_silence_tilt_probability π p j (aloha_ct_mean_silence_pos π p j hj)⟩

private theorem ct_silence_busy_eq {m : ℕ} (p : Fin m → I) (q : AlohaCTState m) (j : Fin m) :
    alohaBusySilence (fun l => (p l : ℝ)) (alohaQueueBusy q) j = ordinaryAlohaSilence p q j := by
  by_cases h : q j = 0 <;>
    simp [alohaBusySilence, alohaQueueBusy, ordinaryAlohaSilence, h, Nat.pos_iff_ne_zero]

private theorem ct_empty_atom_idle_pos {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (hπ₀ : 0 < (π : Measure (AlohaCTState m)).real {0}) :
    0 < ∫ q, ∏ j, ordinaryAlohaSilence p q j ∂(π : Measure (AlohaCTState m)) := by
  let μ := (π : Measure (AlohaCTState m))
  let f := fun q : AlohaCTState m => ∏ j, ordinaryAlohaSilence p q j
  have hf₀ (q : AlohaCTState m) : 0 ≤ f q :=
    Finset.prod_nonneg fun j _ => (ct_silence_range p q j).2.1
  have hf₁ (q : AlohaCTState m) : f q ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (ct_silence_range p q j).2.1)
      (fun j _ => (ct_silence_range p q j).2.2)
  have hf : Integrable f μ :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ q)]
      exact hf₁ q)
  calc
    0 < μ.real {0} := hπ₀
    _ = ∫ q, ({0} : Set (AlohaCTState m)).indicator (fun _ => (1 : ℝ)) q ∂μ :=
      (integral_indicator_one (measurableSet_singleton _)).symm
    _ ≤ ∫ q, f q ∂μ := by
      refine integral_mono_of_nonneg ?_ hf ?_
      · exact Eventually.of_forall fun q => Set.indicator_nonneg (fun _ _ => zero_le_one) q
      · refine Eventually.of_forall fun q => ?_
        by_cases hq : q = 0
        · subst q
          simp [Set.indicator, f, ordinaryAlohaSilence]
        · simpa [Set.indicator, hq] using hf₀ q

private theorem ct_untilted_silence_covariance {m : ℕ} (π : ProbabilityMeasure (AlohaCTState m))
    (p : Fin m → I) (hπ : alohaCTAssociated π) (i j : Fin m) :
    (∫ x, ordinaryAlohaSilence p x i ∂(π : Measure (AlohaCTState m))) *
      (∫ x, ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m))) ≤
      ∫ x, ordinaryAlohaSilence p x i * ordinaryAlohaSilence p x j ∂(π : Measure (AlohaCTState m)) := by
  let f := fun l (q : AlohaCTState m) => -ordinaryAlohaSilence p q l
  have hf (l : Fin m) : IsCoordIncreasing (f l) := by
    intro q r hqr
    apply neg_le_neg
    by_cases hq : q l = 0
    · simpa only [ordinaryAlohaSilence, ite_eq_left hq] using (ct_silence_range p r l).2.2
    · have hr : r l ≠ 0 := fun hz => hq (Nat.eq_zero_of_le_zero (hz ▸ hqr l))
      simp [ordinaryAlohaSilence, hq, hr]
  have hb (l : Fin m) : ∃ C, ∀ q, |f l q| ≤ C := by
    refine ⟨1, fun q => ?_⟩
    change |-ordinaryAlohaSilence p q l| ≤ 1
    rw [abs_neg, abs_of_nonneg (ct_silence_range p q l).2.1]
    exact (ct_silence_range p q l).2.2
  simpa only [f, integral_neg, neg_mul_neg] using hπ (f i) (f j) (hf i) (hf j) (hb i) (hb j)

private theorem ct_three_univ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [hij, hik, hjk]

/-- If the embedded three-queue law has the physical CT stationary
marginal, two associated normalized silence tilts give the fixed-access
inclusion at the physical arrival rates. The un-tilted third coordinate
can have unit access probability. -/
theorem aloha_ct_three_fixed_rate_of_normalized_tilts {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (rates : Fin 3 → ℝ≥0) (p : Fin 3 → I)
    (Q A : Ω → Fin 3 → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ 0 p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ l, Integrable (fun ω => (A ω l : ℝ)) μ)
    (hmean : ∀ l, (∫ ω, (A ω l : ℝ) ∂μ) = (rates l : ℝ))
    (π : ProbabilityMeasure (AlohaCTState 3))
    (hπ : (π : Measure (AlohaCTState 3)) = μ.map Q)
    (hstable : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (hπ₀ : 0 < (π : Measure (AlohaCTState 3)).real {0})
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hip : (p i : ℝ) < 1) (hjp : (p j : ℝ) < 1)
    (hiTilt : alohaCTAssociated (alohaCTNormalizedSilenceTilt π p i hip))
    (hjTilt : alohaCTAssociated (alohaCTNormalizedSilenceTilt π p j hjp)) :
    (fun l => (rates l : ℝ)) ∈ hatLambda (fun l => (p l : ℝ)) ∧
      (fun l => (rates l : ℝ)) ∈ regionM 3 := by
  let M := alohaBusyMoment μ Q (fun l => (p l : ℝ))
  let Y := fun l (q : AlohaCTState 3) => ordinaryAlohaSilence p q l
  let P := (π : Measure (AlohaCTState 3))
  have hM (S : Finset (Fin 3)) : M S = ∫ q, ∏ l ∈ S, Y l q ∂P := by
    have hf : Measurable (fun q : AlohaCTState 3 => ∏ l ∈ S, Y l q) := Measurable.of_discrete
    unfold P
    rw [hπ, integral_map_of_stronglyMeasurable (μ := μ) hQ hf.stronglyMeasurable]
    simp only [M, Y, alohaBusyMoment, ct_silence_busy_eq]
  have hone (l : Fin 3) : M {l} = ∫ q, Y l q ∂P := by rw [hM]; simp only [Finset.prod_singleton]
  have hpair (l s : Fin 3) (h : l ≠ s) : M {l, s} = ∫ q, Y l q * Y s q ∂P := by
    rw [hM]
    simp only [Finset.prod_pair h]
  have hthree (l s u : Fin 3) (hls : l ≠ s) (hlu : l ≠ u) (hsu : s ≠ u) :
      M Finset.univ = ∫ q, Y l q * (Y s q * Y u q) ∂P := by
    rw [← ct_three_univ l s u hls hlu hsu, hM]
    have hmem : l ∉ ({s, u} : Finset (Fin 3)) := by simp [hls, hlu]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by
      dsimp only
      rw [Finset.prod_insert hmem, Finset.prod_pair hsu]
  have hx : 0 < M Finset.univ := by
    rw [hM]
    exact ct_empty_atom_idle_pos π p hπ₀
  have hAssoc := aloha_ct_stationary_association rates 0 p hstable
  have hu : M {i} * M {j} ≤ M {i, j} := by
    rw [hone i, hone j, hpair i j hij]
    exact ct_untilted_silence_covariance π p hAssoc i j
  have hv : M {j, k} * M {i, j} ≤ M Finset.univ * M {j} := by
    have hji : M {i, j} = M {j, i} := by simp [Finset.pair_comm]
    rw [hji, hpair j k hjk, hpair j i hij.symm, hthree j k i hjk hij.symm hik.symm, hone j]
    exact aloha_ct_silence_tilt_covariance π (alohaCTNormalizedSilenceTilt π p j hjp)
      p j k i (aloha_ct_mean_silence_pos π p j hjp) rfl hjTilt
  have hw : M {i, k} * M {i, j} ≤ M Finset.univ * M {i} := by
    rw [hpair i k hik, hpair i j hij, hthree i k j hik hij hjk.symm, hone i]
    exact aloha_ct_silence_tilt_covariance π (alohaCTNormalizedSilenceTilt π p i hip)
      p i k j (aloha_ct_mean_silence_pos π p i hip) rfl hiTilt
  have hfit := aloha_ct_three_fixed_rate_of_tilt_moments μ p Q A hQ hA hstat hint
    i j k hij hik hjk hx ⟨hv, hw, hu⟩
  simpa only [funext hmean] using hfit

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_mean_silence_pos, ``alohaCTNormalizedSilenceTilt,
      ``aloha_ct_three_fixed_rate_of_normalized_tilts] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
