import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianHalfspace
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood

/-! Binary testing between two unit-noise Gaussian laws. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel

/-- The likelihood split minimizes the sum of binary testing errors, under
equal prior weights. Both measures are represented by densities against the
same centered Gaussian measure. -/
theorem awgn_binary_likelihood_split_le {n : ℕ} (x y : Fin n → ℝ)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    let A := {z | awgnBlockLLR 1 1 x z ≤ awgnBlockLLR 1 1 y z}
    awgnBlockLaw n 1 x A + awgnBlockLaw n 1 y Aᶜ ≤
      awgnBlockLaw n 1 x B + awgnBlockLaw n 1 y Bᶜ := by
  let A := {z | awgnBlockLLR 1 1 x z ≤ awgnBlockLLR 1 1 y z}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_awgnBlockLLR 1 1 x) (measurable_awgnBlockLLR 1 1 y)
  change awgnBlockLaw n 1 x A + awgnBlockLaw n 1 y Aᶜ ≤
    awgnBlockLaw n 1 x B + awgnBlockLaw n 1 y Bᶜ
  rw [awgnBlockLaw_eq_reference_density x, awgnBlockLaw_eq_reference_density y,
    withDensity_apply _ hA, withDensity_apply _ hA.compl,
    withDensity_apply _ hB, withDensity_apply _ hB.compl,
    ← lintegral_indicator hA, ← lintegral_indicator hA.compl,
    ← lintegral_indicator hB, ← lintegral_indicator hB.compl,
    ← lintegral_add_left ((measurable_awgnLikelihood x).indicator hA),
    ← lintegral_add_left ((measurable_awgnLikelihood x).indicator hB)]
  apply lintegral_mono
  intro z
  have hOrder {u v : Fin n → ℝ} (h : awgnBlockLLR 1 1 u z ≤ awgnBlockLLR 1 1 v z) :
      awgnLikelihood u z ≤ awgnLikelihood v z :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  by_cases hz : z ∈ A <;> by_cases hw : z ∈ B
  · simp [hz, hw]
  · simpa [hz, hw] using (hOrder hz : awgnLikelihood x z ≤ awgnLikelihood y z)
  · have hz' : awgnBlockLLR 1 1 y z ≤ awgnBlockLLR 1 1 x z := le_of_not_ge hz
    simpa [hz, hw] using hOrder hz'
  · simp [hz, hw]

/-- Two distinct messages with squared distance (D) have a sum of
conditional errors at least (2 Q(sqrt D/2)), for any measurable decoder. -/
theorem awgn_pair_conditional_error_ge_gaussian_tail {n M : ℕ} (C : AwgnCode n M)
    {i j : Fin M} (hij : i ≠ j) :
    2 * Q_tail (Real.sqrt (sqDist (C.encoder i) (C.encoder j)) / 2) ≤
      (awgnErrorProb C 1 i).toReal + (awgnErrorProb C 1 j).toReal := by
  let x := C.encoder i
  let y := C.encoder j
  let B : Set (Fin n → ℝ) := {z | C.decoder z ≠ i}
  have hB : MeasurableSet B := (C.measurable_decoder (measurableSet_singleton i)).compl
  have hComp : Bᶜ ⊆ {z | C.decoder z ≠ j} := by
    intro z hz
    have hi : C.decoder z = i := by simpa [B] using hz
    change C.decoder z ≠ j
    rwa [hi]
  have hErr (k : Fin M) (D : Set (Fin n → ℝ)) (hD : D ⊆ {z | C.decoder z ≠ k}) :
      (awgnBlockLaw n 1 (C.encoder k)).real D ≤ (awgnErrorProb C 1 k).toReal := by
    rw [awgnErrorProb_eq_errorProb, MeasurableBlockCode.errorProb]
    exact measureReal_mono hD
  have hErr₁ : (awgnBlockLaw n 1 x).real B ≤ (awgnErrorProb C 1 i).toReal :=
    hErr i B Set.Subset.rfl
  have hErr₂ : (awgnBlockLaw n 1 y).real Bᶜ ≤ (awgnErrorProb C 1 j).toReal :=
    hErr j Bᶜ hComp
  change 2 * Q_tail (Real.sqrt (sqDist x y) / 2) ≤ _
  by_cases hd : 0 < sqDist x y
  · let A : Set (Fin n → ℝ) := {z | awgnBlockLLR 1 1 x z ≤ awgnBlockLLR 1 1 y z}
    have hA : MeasurableSet A :=
      measurableSet_le (measurable_awgnBlockLLR 1 1 x) (measurable_awgnBlockLLR 1 1 y)
    have hopt : (awgnBlockLaw n 1 x).real A + (awgnBlockLaw n 1 y).real Aᶜ ≤
        (awgnBlockLaw n 1 x).real B + (awgnBlockLaw n 1 y).real Bᶜ := by
      have h := awgn_binary_likelihood_split_le x y hB
      have hn : awgnBlockLaw n 1 x B + awgnBlockLaw n 1 y Bᶜ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
      simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        using ENNReal.toReal_mono hn h
    have hnorm (u v : Fin n → ℝ) : sqNorm (v - u) = sqDist u v := by
      unfold sqNorm sqDist
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
    have hdiv : sqDist x y / 2 / Real.sqrt (sqDist x y) = Real.sqrt (sqDist x y) / 2 := by
      have hPos := Real.sqrt_pos.mpr hd
      field_simp
      nlinarith [Real.sq_sqrt hd.le]
    have hTail₁ : (awgnBlockLaw n 1 x).real A = Q_tail (Real.sqrt (sqDist x y) / 2) := by
      rw [awgnBlockLaw_eq_map, map_measureReal_apply (measurable_const_add x) hA]
      change (awgnRefLaw n 1).real ((fun z => x + z) ⁻¹' A) = _
      have hPre : (fun z => x + z) ⁻¹' A = {z | sqDist x y / 2 ≤ innerProd (y - x) z} :=
        Set.ext (awgn_score_le_iff_innerProd_ge x y)
      have hv : 0 < sqNorm (y - x) := by rwa [hnorm]
      rw [hPre, awgnRefLaw_real_innerProd_ge _ hv, hnorm, hdiv]
    have hTail₂ : (awgnBlockLaw n 1 y).real Aᶜ = Q_tail (Real.sqrt (sqDist x y) / 2) := by
      rw [awgnBlockLaw_eq_map, map_measureReal_apply (measurable_const_add y) hA.compl]
      change (awgnRefLaw n 1).real ((fun z => y + z) ⁻¹' Aᶜ) = _
      have hPre : (fun z => y + z) ⁻¹' Aᶜ = {z | sqDist y x / 2 < innerProd (x - y) z} := by
        ext z
        exact not_le.trans (awgn_score_lt_iff_innerProd_gt y x z)
      have hv : 0 < sqNorm (x - y) := by rwa [hnorm, sqDist_comm y x]
      rw [hPre, awgnRefLaw_real_innerProd_gt _ hv, hnorm, sqDist_comm y x, hdiv]
    linarith [hopt, hTail₁, hTail₂]
  · have hzero : sqDist x y = 0 := le_antisymm (le_of_not_gt hd) (sqDist_nonneg _ _)
    have hxy : x = y := by
      funext k
      have hTerm : (x k - y k) ^ 2 ≤ sqDist x y :=
        Finset.single_le_sum (fun l _ => sq_nonneg (x l - y l)) (Finset.mem_univ k)
      rw [hzero] at hTerm
      nlinarith
    rw [hzero, Real.sqrt_zero, zero_div, Q_tail_zero]
    have hsum := measureReal_add_measureReal_compl (μ := awgnBlockLaw n 1 x) hB
    rw [probReal_univ, hxy] at hsum
    rw [hxy] at hErr₁
    linarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
