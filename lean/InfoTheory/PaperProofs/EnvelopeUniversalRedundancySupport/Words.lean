import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.CountSlice
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.BinPoisson

/-! Merging letters of the alphabet, and the law of one letter count. -/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- Relabelling the letters of an i.i.d. word gives the i.i.d. word of the relabelled source. -/
theorem wordMeasure_map (n : ℕ) (P : PMF ℕ) (φ : ℕ → ℕ) :
    (wordMeasure n P).map (fun x i => φ (x i)) = wordMeasure n (P.map φ) := by
  unfold wordMeasure
  rw [Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)]
  congr 1
  funext i
  rw [PMF.toMeasure_map φ P Measurable.of_discrete]

/-- If every source of the second class is a relabelling of a source of the first class,
then the first class has at least the redundancy of the second. -/
theorem expectedRedundancy_le_of_lift {f g : ℕ → ℝ≥0∞} (n : ℕ) (φ : ℕ → ℕ)
    (h : ∀ P' ∈ envelopeClass g, ∃ P ∈ envelopeClass f, P.map φ = P') :
    expectedRedundancy g n ≤ expectedRedundancy f n := by
  refine le_iInf fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  have hQ' : IsProbabilityMeasure (Q.map fun (x : Fin n → ℕ) i => φ (x i)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine (iInf_le _ ⟨Q.map fun (x : Fin n → ℕ) i => φ (x i), hQ'⟩).trans (iSup_le fun P' => ?_)
  obtain ⟨P, hP, hPP⟩ := h P'.val P'.property
  refine le_trans ?_ (le_iSup _ (⟨P, hP⟩ : envelopeClass f))
  rw [← hPP, ← wordMeasure_map]
  exact klDiv_map_le _ _ Measurable.of_discrete

theorem shtarkovSum_le_of_lift {f g : ℕ → ℝ≥0∞} (n : ℕ) (φ : ℕ → ℕ)
    (h : ∀ P' ∈ envelopeClass g, ∃ P ∈ envelopeClass f, P.map φ = P') :
    shtarkovSum g n ≤ shtarkovSum f n := by
  let ψ : (Fin n → ℕ) → (Fin n → ℕ) := fun x i => φ (x i)
  have hmass (P : PMF ℕ) (y : Fin n → ℕ) :
      wordLaw n (P.map φ) y = ∑' x : ψ ⁻¹' {y}, wordLaw n P x.val := by
    rw [wordLaw, Measure.toPMF_apply, ← wordMeasure_map,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have h := lintegral_countable (μ := wordMeasure n P) (fun _ => 1) (s := ψ ⁻¹' {y})
      (Set.to_countable _)
    rw [lintegral_const, Measure.restrict_apply_univ] at h
    simpa only [one_mul, wordLaw, Measure.toPMF_apply] using h
  unfold shtarkovSum
  rw [← ENNReal.tsum_fiberwise (fun x => ⨆ P : envelopeClass f, wordLaw n P.val x) ψ]
  refine tsum_le_tsum fun y => iSup_le fun P' => ?_
  obtain ⟨P, hP, hPP⟩ := h P'.val P'.property
  rw [← hPP, hmass]
  exact tsum_le_tsum fun x => le_iSup (fun P : envelopeClass f => wordLaw n P.val x.val) ⟨P, hP⟩

theorem expectedRedundancy_mono {f g : ℕ → ℝ≥0∞} (n : ℕ) (h : ∀ j, g j ≤ f j) :
    expectedRedundancy g n ≤ expectedRedundancy f n :=
  expectedRedundancy_le_of_lift n id fun P hP => ⟨P, fun j => (hP j).trans (h j), PMF.map_id P⟩

/-- The number of occurrences of a letter in an i.i.d. word is binomial. -/
theorem count_isBinomialLaw (n : ℕ) (P : PMF ℕ) (j : ℕ) :
    IsBinomialLaw n (P j).toReal ((wordMeasure n P).map fun x => envelopeWordCounts x j) := by
  classical
  intro k
  let E (T : Finset (Fin n)) : Set (Fin n → ℕ) :=
    Set.univ.pi fun i => if i ∈ T then {j} else {j}ᶜ
  have hE (T : Finset (Fin n)) (x : Fin n → ℕ) :
      x ∈ E T ↔ (Finset.univ.filter fun i => x i = j) = T := by
    simp only [E, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  have hset : (fun x : Fin n → ℕ => envelopeWordCounts x j) ⁻¹' {k} =
      ⋃ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), E T := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, hE,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, envelopeWordCounts]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨T, h, h'⟩; rw [h']; exact h⟩
  have hdisj : (Finset.powersetCard k (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))).PairwiseDisjoint E := by
    intro T _ T' _ hT
    refine Set.disjoint_left.mpr fun x hx hx' => hT ?_
    rw [← (hE T x).mp hx, ← (hE T' x).mp hx']
  have hP : P.toMeasure {j} = P j := PMF.toMeasure_apply_singleton P _ (measurableSet_singleton _)
  have hPr : P.toMeasure.real {j} = (P j).toReal := by rw [measureReal_def, hP]
  have hmass (T : Finset (Fin n)) (hT : T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :
      (wordMeasure n P).real (E T) = (P j).toReal ^ k * (1 - (P j).toReal) ^ (n - k) := by
    have hc : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [measureReal_def, wordMeasure, Measure.pi_pi, ENNReal.toReal_prod]
    have : ∀ i, (P.toMeasure (if i ∈ T then {j} else {j}ᶜ)).toReal =
        if i ∈ T then (P j).toReal else 1 - (P j).toReal := by
      intro i
      split_ifs
      · rw [hP]
      · rw [← measureReal_def, measureReal_compl (measurableSet_singleton _), probReal_univ, hPr]
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun i => i ∈ T) = T := by ext; simp
    have h2 : (Finset.univ.filter fun i => i ∉ T).card = n - k := by
      rw [Finset.filter_not, h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), hc]; simp
    rw [h1, h2, hc]
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hset,
    ← measureReal_def, measureReal_biUnion_finset hdisj (fun _ _ => (Set.to_countable _).measurableSet),
    Finset.sum_congr rfl hmass, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The envelope obtained by merging the letters `0, ..., m` into the letter `0`. -/
noncomputable def mergedEnvelope (f : ℕ → ℝ≥0∞) (m : ℕ) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ∑ i ∈ Finset.range (m + 1), f i else f (j + m)

/-- Every source below the merged envelope is the merging of a source below the envelope. -/
theorem mergedEnvelope_lift (f : ℕ → ℝ≥0∞) (hf : ∀ j, f j ≠ ∞) (m : ℕ)
    (h1 : 1 ≤ ∑ i ∈ Finset.range (m + 1), f i) (P' : PMF ℕ)
    (hP' : P' ∈ envelopeClass (mergedEnvelope f m)) :
    ∃ P ∈ envelopeClass f, P.map (fun j => j - m) = P' := by
  classical
  set S := ∑ i ∈ Finset.range (m + 1), f i with hS
  have hS0 : S ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hSt : S ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => hf i
  let q : ℕ → ℝ≥0∞ := fun j => if j < m + 1 then P' 0 * (f j / S) else P' (j - m)
  have hhead : ∑ j ∈ Finset.range (m + 1), q j = P' 0 := by
    calc _ = ∑ j ∈ Finset.range (m + 1), P' 0 * (f j / S) :=
          Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      _ = P' 0 := by
        rw [← Finset.mul_sum]
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [← Finset.mul_sum, ← hS, ENNReal.inv_mul_cancel hS0 hSt, mul_one]
  have htail (i : ℕ) : q (i + (m + 1)) = P' (i + 1) := by
    simp only [q]
    rw [if_neg (by omega)]
    congr 1
    omega
  have hsum : ∑' j, q j = 1 := by
    rw [← Summable.sum_add_tsum_nat_add' (k := m + 1) (f := q) ENNReal.summable, hhead]
    simp_rw [htail]
    exact (tsum_eq_zero_add' ENNReal.summable).symm.trans P'.tsum_coe
  let P : PMF ℕ := ⟨q, hsum ▸ ENNReal.summable.hasSum⟩
  have hPq (j : ℕ) : P j = q j := rfl
  refine ⟨P, fun j => ?_, ?_⟩
  · rw [hPq]
    simp only [q]
    split_ifs with hj
    · have h0 : P' 0 ≤ 1 := P'.coe_le_one 0
      have : f j / S ≤ f j := by
        rw [ENNReal.div_le_iff hS0 hSt]
        exact le_mul_of_one_le_right' h1
      calc _ ≤ 1 * f j := mul_le_mul' h0 this
        _ = _ := one_mul _
    · have := hP' (j - m)
      unfold mergedEnvelope at this
      rw [if_neg (by omega), Nat.sub_add_cancel (by omega)] at this
      exact this
  · ext i
    rw [PMF.map_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [← hhead, tsum_eq_sum (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (by have := Finset.mem_range.mp hj; omega), hPq]
      · intro j hj
        rw [if_neg (by have := Finset.mem_range.not.mp hj; omega)]
    · rw [tsum_eq_single (i + m)]
      · rw [if_pos (by omega), hPq]
        simp only [q]
        rw [if_neg (by omega), Nat.add_sub_cancel]
      · intro j hj
        rw [if_neg (by omega)]

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
