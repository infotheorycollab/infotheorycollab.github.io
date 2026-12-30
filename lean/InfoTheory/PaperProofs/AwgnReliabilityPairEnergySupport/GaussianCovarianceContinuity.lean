import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianCovarianceDomination

/-! Continuity of the Gaussian covariance interpolation at the endpoints. -/

noncomputable section

open Finset Filter MeasureTheory Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

/-- The integrated smooth maximum is continuous through both endpoints of the
Gaussian covariance interpolation. -/
theorem continuousOn_gaussianCovarianceExpectation {M d₁ d₂ : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (x : Fin M → Fin d₁ → ℝ) (y : Fin M → Fin d₂ → ℝ) :
    ContinuousOn (fun s => ∫ z, gaussianSoftMax β (gaussianCovarianceScores x y s z)
      ∂awgnRefLaw (d₁ + d₂) 1) (Set.Icc 0 1) := by
  let μ := awgnRefLaw (d₁ + d₂) 1
  let K := (∑ i, ∑ j, |x i j|) + ∑ i, ∑ j, |y i j|
  let A := (M : ℝ) ^ (1 / β) * (M : ℝ)
  let F (s : ℝ) (z : Fin (d₁ + d₂) → ℝ) := gaussianSoftMax β (gaussianCovarianceScores x y s z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hX (i j) : |x i j| ≤ K := by
    calc
      |x i j| ≤ ∑ k, |x i k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x i k)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, |x i j| :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (x i j))
          (Finset.mem_univ i)
      _ ≤ K := le_add_of_nonneg_right (by positivity)
  have hY (i j) : |y i j| ≤ K := by
    calc
      |y i j| ≤ ∑ k, |y i k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (y i k)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, |y i j| :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (y i j))
          (Finset.mem_univ i)
      _ ≤ K := le_add_of_nonneg_left (by positivity)
  have hCoeff (s : ℝ) (hs : s ∈ Set.Icc 0 1) (i j) :
      |gaussianCovarianceCoefficients x y s i j| ≤ K := by
    refine Fin.addCases (motive := fun j => |gaussianCovarianceCoefficients x y s i j| ≤ K)
      ?_ ?_ j
    · intro k
      simp only [gaussianCovarianceCoefficients, Fin.addCases_left, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hS : Real.sqrt (1 - s) ≤ 1 := by
        calc
          Real.sqrt (1 - s) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [hs.1])
          _ = 1 := Real.sqrt_one
      exact (mul_le_of_le_one_left (abs_nonneg _) hS).trans (hX i k)
    · intro k
      simp only [gaussianCovarianceCoefficients, Fin.addCases_right, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hS : Real.sqrt s ≤ 1 := by
        calc
          Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs.2
          _ = 1 := Real.sqrt_one
      exact (mul_le_of_le_one_left (abs_nonneg _) hS).trans (hY i k)
  have hBound (s : ℝ) (hs : s ∈ Set.Icc 0 1) (z : Fin (d₁ + d₂) → ℝ) :
      ‖F s z‖ ≤ A * Real.exp (K * ∑ j, |z j|) := by
    have hScore (i : Fin M) : gaussianCovarianceScores x y s z i ≤ K * ∑ j, |z j| := by
      unfold gaussianCovarianceScores gaussianAffineScores innerProd
      have hOffset : gaussianCovarianceOffset x y s i ≤ 0 := by
        unfold gaussianCovarianceOffset
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (add_nonneg
            (mul_nonneg (sub_nonneg.mpr hs.2) (sqNorm_nonneg _))
            (mul_nonneg hs.1 (sqNorm_nonneg _)))) (by norm_num)
      have hSum : (∑ j, gaussianCovarianceCoefficients x y s i j * z j) ≤
          K * ∑ j, |z j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          gaussianCovarianceCoefficients x y s i j * z j ≤
            |gaussianCovarianceCoefficients x y s i j * z j| := le_abs_self _
          _ = |gaussianCovarianceCoefficients x y s i j| * |z j| := abs_mul _ _
          _ ≤ K * |z j| := mul_le_mul_of_nonneg_right (hCoeff s hs i j) (abs_nonneg _)
      linarith only [hOffset, hSum]
    have hF₀ : 0 ≤ F s z := by unfold F gaussianSoftMax; positivity
    rw [Real.norm_of_nonneg hF₀]
    refine (gaussianSoftMax_le_exp_sum hM hβ _).trans ?_
    calc
      (M : ℝ) ^ (1 / β) * ∑ i, Real.exp (gaussianCovarianceScores x y s z i) ≤
          (M : ℝ) ^ (1 / β) * ∑ _i : Fin M, Real.exp (K * ∑ j, |z j|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (hScore i))
          (by positivity)
      _ = _ := by simp [A, mul_assoc]
  intro t ht
  refine continuousWithinAt_of_dominated (F := F)
    (bound := fun z => A * Real.exp (K * ∑ j, |z j|)) ?_ ?_
    ((integrable_awgnRefLaw_exp_sum_abs _ K).const_mul A) ?_
  · refine Filter.Eventually.of_forall fun s => ?_
    have hScore (i : Fin M) : Continuous (fun z => gaussianCovarianceScores x y s z i) := by
      change Continuous (fun z : Fin (d₁ + d₂) → ℝ =>
        gaussianCovarianceOffset x y s i + ∑ j, gaussianCovarianceCoefficients x y s i j * z j)
      have hTerm (j : Fin (d₁ + d₂)) :
          Continuous (fun z : Fin (d₁ + d₂) → ℝ => gaussianCovarianceCoefficients x y s i j * z j) :=
        continuous_const.mul (continuous_apply j)
      exact continuous_const.add (continuous_finsetSum Finset.univ fun j _ => hTerm j)
    have hMass : Continuous (fun z => ∑ i, Real.exp (β * gaussianCovarianceScores x y s z i)) :=
      continuous_finsetSum Finset.univ fun i _ => Real.continuous_exp.comp (continuous_const.mul (hScore i))
    exact (hMass.rpow_const (p := 1 / β) (fun _ => Or.inr (by positivity))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Filter.Eventually.of_forall fun z => hBound s hs z
  · refine Filter.Eventually.of_forall fun z => ?_
    have hCoeffCont (i j) : Continuous (fun s => gaussianCovarianceCoefficients x y s i j) := by
      refine Fin.addCases (motive := fun j => Continuous (fun s => gaussianCovarianceCoefficients x y s i j))
        ?_ ?_ j
      · intro k
        simp only [gaussianCovarianceCoefficients, Fin.addCases_left]
        have hSub : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
        exact (Real.continuous_sqrt.comp hSub).mul_const (x i k)
      · intro k
        simp only [gaussianCovarianceCoefficients, Fin.addCases_right]
        exact Real.continuous_sqrt.mul_const (y i k)
    have hScore (i : Fin M) : Continuous (fun s => gaussianCovarianceScores x y s z i) := by
      change Continuous (fun s =>
        -((1 - s) * sqNorm (x i) + s * sqNorm (y i)) / 2 +
          ∑ j, gaussianCovarianceCoefficients x y s i j * z j)
      exact (by fun_prop : Continuous
        (fun s => -((1 - s) * sqNorm (x i) + s * sqNorm (y i)) / 2)).add
        (continuous_finsetSum Finset.univ fun j _ => (hCoeffCont i j).mul_const (z j))
    have hMass : Continuous (fun s => ∑ i, Real.exp (β * gaussianCovarianceScores x y s z i)) :=
      continuous_finsetSum Finset.univ fun i _ => Real.continuous_exp.comp (continuous_const.mul (hScore i))
    exact (hMass.rpow_const (p := 1 / β) (fun _ => Or.inr (by positivity))).continuousWithinAt

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
