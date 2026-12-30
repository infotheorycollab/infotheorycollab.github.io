import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceDerivative

/-! Explicit Gaussian domination for differentiation of the covariance path. -/

noncomputable section

open Finset Filter MeasureTheory Set Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

private theorem continuousAt_sum_real {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {t : ℝ} (h : ∀ j ∈ s, ContinuousAt (f j) t) :
    ContinuousAt (fun x => ∑ j ∈ s, f j x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private def affineScoreSize {n M : ℕ} (b : Fin M → ℝ) (a : Fin M → Fin n → ℝ) : ℝ :=
  ∑ i, (|b i| + ∑ j, |a i j|)

private theorem affineScoreSize_nonneg {n M : ℕ} (b : Fin M → ℝ) (a : Fin M → Fin n → ℝ) :
    0 ≤ affineScoreSize b a := by unfold affineScoreSize; positivity

private theorem continuousAt_affineScoreSize {n M : ℕ} {t : ℝ}
    (b : ℝ → Fin M → ℝ) (a : ℝ → Fin M → Fin n → ℝ)
    (hb : ∀ i, ContinuousAt (fun s => b s i) t)
    (ha : ∀ i j, ContinuousAt (fun s => a s i j) t) :
    ContinuousAt (fun s => affineScoreSize (b s) (a s)) t := by
  unfold affineScoreSize
  exact continuousAt_sum_real fun i _ => (hb i).abs.add (continuousAt_sum_real fun j _ => (ha i j).abs)

private theorem abs_gaussianAffineScores_le {n M : ℕ} (b : Fin M → ℝ)
    (a : Fin M → Fin n → ℝ) (z : Fin n → ℝ) (i : Fin M) :
    |gaussianAffineScores b a z i| ≤ affineScoreSize b a * (1 + ∑ j, |z j|) := by
  let L := ∑ j, |a i j|
  let Z := ∑ j, |z j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hInner : |innerProd (a i) z| ≤ L * Z := by
    unfold innerProd L
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (Finset.mem_univ j)) (abs_nonneg _)
  calc
    |gaussianAffineScores b a z i| ≤ |b i| + |innerProd (a i) z| := abs_add_le _ _
    _ ≤ |b i| + L * Z := by gcongr
    _ ≤ (|b i| + L) * (1 + Z) := by
      nlinarith [mul_nonneg (abs_nonneg (b i)) hZ]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ =>
        add_nonneg (abs_nonneg (b j)) (Finset.sum_nonneg fun k _ => abs_nonneg (a j k)))
        (Finset.mem_univ i)) (by positivity)

private theorem continuousAt_covarianceCoefficientsDeriv {M d₁ d₂ : ℕ}
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (i : Fin M) (j : Fin (d₁ + d₂)) :
    ContinuousAt (fun s => gaussianCovarianceCoefficientsDeriv x y s i j) t := by
  refine Fin.addCases (motive := fun j =>
    ContinuousAt (fun s => gaussianCovarianceCoefficientsDeriv x y s i j) t) ?_ ?_ j
  · intro k
    simp only [gaussianCovarianceCoefficientsDeriv, Fin.addCases_left]
    have hDen : Continuous (fun s : ℝ => 2 * Real.sqrt (1 - s)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
    exact (continuousAt_const.div hDen.continuousAt
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr (sub_pos.mpr ht₁)).ne')).neg
  · intro k
    simp only [gaussianCovarianceCoefficientsDeriv, Fin.addCases_right]
    have hDen : Continuous (fun s : ℝ => 2 * Real.sqrt s) := continuous_const.mul Real.continuous_sqrt
    exact continuousAt_const.div hDen.continuousAt
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr ht₀).ne')

private theorem measurable_covarianceSoftMax {M d₁ d₂ : ℕ} {β : ℝ} (hβ : 0 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) (s : ℝ) :
    Measurable (fun z => gaussianSoftMax β (gaussianCovarianceScores x y s z)) := by
  have hScore (i : Fin M) : Continuous (fun z => gaussianCovarianceScores x y s z i) := by
    change Continuous (fun z : Fin (d₁ + d₂) → ℝ =>
      gaussianCovarianceOffset x y s i + ∑ j, gaussianCovarianceCoefficients x y s i j * z j)
    have hTerm (j : Fin (d₁ + d₂)) : Continuous
        (fun z : Fin (d₁ + d₂) → ℝ => gaussianCovarianceCoefficients x y s i j * z j) :=
      continuous_const.mul (continuous_apply j)
    exact continuous_const.add (continuous_finsetSum Finset.univ fun j _ => hTerm j)
  have hMass : Continuous (fun z => ∑ i, Real.exp (β * gaussianCovarianceScores x y s z i)) :=
    continuous_finsetSum _ fun i _ => Real.continuous_exp.comp (continuous_const.mul (hScore i))
  exact (hMass.rpow_const (p := 1 / β) (fun _ => Or.inr (by positivity))).measurable

/-- The smooth likelihood expectation is differentiable at each interior
point of the Gaussian covariance interpolation. -/
theorem hasDerivAt_gaussianCovarianceExpectation_interior {M d₁ d₂ : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z)
        ∂awgnRefLaw (d₁ + d₂) 1)
      (∫ z, gaussianSoftMax β (gaussianCovarianceScores x y t z) *
        gaussianSoftMaxMean β (gaussianCovarianceScores x y t z)
          (gaussianCovarianceScoresDeriv x y t z) ∂awgnRefLaw (d₁ + d₂) 1) t := by
  let b := gaussianCovarianceOffset x y
  let db (i : Fin M) := -(sqNorm (y i) - sqNorm (x i)) / 2
  let a := gaussianCovarianceCoefficients x y
  let da := gaussianCovarianceCoefficientsDeriv x y
  let data (s : ℝ) := affineScoreSize (b s) (a s) + affineScoreSize db (da s)
  let L := data t + 1
  let U := Ioo (0 : ℝ) 1 ∩ {s | data s < L}
  let P := (M : ℝ) ^ (1 / β) * (M : ℝ)
  let C := P * Real.exp L
  let D := C * ((M : ℝ) * L)
  let size (z : Fin (d₁ + d₂) → ℝ) := ∑ j, |z j|
  have hData₀ (s : ℝ) : 0 ≤ data s :=
    add_nonneg (affineScoreSize_nonneg _ _) (affineScoreSize_nonneg _ _)
  have hData : ContinuousAt data t :=
    (continuousAt_affineScoreSize b a
      (fun i => (hasDerivAt_gaussianCovarianceOffset x y t i).continuousAt)
      (fun i j => (hasDerivAt_gaussianCovarianceCoefficients x y ht₀ ht₁ i j).continuousAt)).add
      (continuousAt_affineScoreSize (fun _ => db) da (fun _ => continuousAt_const)
        (fun i j => continuousAt_covarianceCoefficientsDeriv x y ht₀ ht₁ i j))
  have hL : 0 ≤ L := by dsimp [L]; linarith [hData₀ t]
  have hU : U ∈ 𝓝 t := inter_mem (Ioo_mem_nhds ht₀ ht₁)
    (hData.eventually (gt_mem_nhds (show data t < L by dsimp [L]; linarith)))
  have hC : 0 ≤ C := by dsimp [C, P]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hScores {s : ℝ} (hs : s ∈ U) (z : Fin (d₁ + d₂) → ℝ) (i : Fin M) :
      |gaussianCovarianceScores x y s z i| ≤ L * (1 + size z) ∧
      |gaussianCovarianceScoresDeriv x y s z i| ≤ L * (1 + size z) := by
    have hZ : 0 ≤ size z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hFirst : affineScoreSize (b s) (a s) ≤ L := by
      have h := hs.2
      change affineScoreSize (b s) (a s) + affineScoreSize db (da s) < L at h
      linarith [affineScoreSize_nonneg db (da s)]
    have hSecond : affineScoreSize db (da s) ≤ L := by
      have h := hs.2
      change affineScoreSize (b s) (a s) + affineScoreSize db (da s) < L at h
      linarith [affineScoreSize_nonneg (b s) (a s)]
    refine ⟨(abs_gaussianAffineScores_le (b s) (a s) z i).trans ?_,
      (abs_gaussianAffineScores_le db (da s) z i).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hFirst (by positivity)
    · exact mul_le_mul_of_nonneg_right hSecond (by positivity)
  have hValue {s : ℝ} (hs : s ∈ U) (z : Fin (d₁ + d₂) → ℝ) :
      0 ≤ gaussianSoftMax β (gaussianCovarianceScores x y s z) ∧
      gaussianSoftMax β (gaussianCovarianceScores x y s z) ≤ C * Real.exp (L * size z) := by
    refine ⟨by unfold gaussianSoftMax; positivity,
      (gaussianSoftMax_le_exp_sum hM hβ _).trans ?_⟩
    calc
      (M : ℝ) ^ (1 / β) * ∑ i, Real.exp (gaussianCovarianceScores x y s z i)
          ≤ (M : ℝ) ^ (1 / β) * ∑ _i : Fin M, Real.exp (L * (1 + size z)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
          ((le_abs_self _).trans (hScores hs z i).1)
      _ = C * Real.exp (L * size z) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_add, mul_one, Real.exp_add, C, P]
        ring
  refine hasDerivAt_gaussianCovarianceExpectation hM hβ x y hU inter_subset_left
    (fun z => D * Real.exp ((L + 1) * size z))
    ((integrable_awgnRefLaw_exp_sum_abs _ (L + 1)).const_mul D) ?_ ?_
  · have htU := mem_of_mem_nhds hU
    refine integrable_awgnRefLaw_of_exp_bound (measurable_covarianceSoftMax hβ x y t)
      (C := C) (K := L) hC fun z => ?_
    rw [abs_of_nonneg (hValue htU z).1]
    exact (hValue htU z).2
  · refine Filter.Eventually.of_forall fun z s hs => ?_
    have hMean :
        |gaussianSoftMaxMean β (gaussianCovarianceScores x y s z)
          (gaussianCovarianceScoresDeriv x y s z)| ≤ (M : ℝ) * (L * (1 + size z)) := by
      refine (abs_gaussianSoftMaxMean_le hM β _ _).trans ?_
      calc
        (∑ i, |gaussianCovarianceScoresDeriv x y s z i|) ≤
            ∑ _i : Fin M, L * (1 + size z) := Finset.sum_le_sum fun i _ => (hScores hs z i).2
        _ = _ := by simp
    have hExp : 1 + size z ≤ Real.exp (size z) := by simpa [add_comm] using Real.add_one_le_exp (size z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hValue hs z).1]
    calc
      _ ≤ (C * Real.exp (L * size z)) * ((M : ℝ) * (L * (1 + size z))) :=
        mul_le_mul (hValue hs z).2 hMean (abs_nonneg _) (by positivity)
      _ ≤ (C * Real.exp (L * size z)) * ((M : ℝ) * (L * Real.exp (size z))) := by gcongr
      _ = D * Real.exp ((L + 1) * size z) := by
        have hSplit : Real.exp ((L + 1) * size z) =
            Real.exp (L * size z) * Real.exp (size z) := by
          calc Real.exp ((L + 1) * size z) = Real.exp (L * size z + size z) := by
                 congr 1
                 ring
            _ = _ := Real.exp_add _ _
        rw [hSplit]
        unfold D
        ring

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
