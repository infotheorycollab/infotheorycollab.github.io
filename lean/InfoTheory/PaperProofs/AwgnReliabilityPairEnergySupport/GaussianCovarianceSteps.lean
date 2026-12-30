import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSoftMaximum
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianIntegrationByParts

/-! Integration by parts for the smooth likelihood weights in a Gaussian
vector. -/

noncomputable section

open Finset MeasureTheory

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

/-- The likelihood scores with arbitrary offsets and affine coefficients. -/
def gaussianAffineScores {n M : ℕ} (offset : Fin M → ℝ) (coeff : Fin M → Fin n → ℝ)
    (z : Fin n → ℝ) (i : Fin M) : ℝ :=
  offset i + innerProd (coeff i) z

private theorem gaussianAffineScores_insertNth {n M : ℕ} (offset : Fin M → ℝ)
    (coeff : Fin M → Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (z : Fin n → ℝ) (s : ℝ) :
    gaussianAffineScores offset coeff (j.insertNth s z) =
      fun i => gaussianAffineScores offset coeff (j.insertNth 0 z) i + s * coeff i j := by
  funext i
  unfold gaussianAffineScores innerProd
  rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
  ring

/-- Coordinatewise Gaussian integration by parts for a weighted smooth
likelihood maximum. The derivative is the corresponding Hessian action. -/
theorem gaussianAffineScores_weighted_coordinate_data {n M : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (offset : Fin M → ℝ)
    (coeff : Fin M → Fin n → ℝ) (i : Fin M) (j : Fin n) :
    let u := gaussianAffineScores offset coeff
    let F := fun z => gaussianSoftMax β (u z) * gaussianSoftMaxWeight β (u z) i
    let D := fun z => F z * (β * coeff i j + (1 - β) * gaussianSoftMaxMean β (u z) (fun k => coeff k j))
    Integrable F (awgnRefLaw n 1) ∧
      Integrable (fun z => z j * F z) (awgnRefLaw n 1) ∧
      Integrable D (awgnRefLaw n 1) ∧
      (∫ z, z j * F z ∂awgnRefLaw n 1) = ∫ z, D z ∂awgnRefLaw n 1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let u := gaussianAffineScores offset coeff
    let v (k : Fin M) := coeff k j
    let F (z : Fin (n + 1) → ℝ) := gaussianSoftMax β (u z) * gaussianSoftMaxWeight β (u z) i
    let D (z : Fin (n + 1) → ℝ) := F z * (β * v i + (1 - β) * gaussianSoftMaxMean β (u z) v)
    let K := ∑ k : Fin M, ∑ l : Fin (n + 1), |coeff k l|
    let J := ∑ k : Fin M, |v k|
    let A := (M : ℝ) ^ (1 / β) * ∑ k : Fin M, Real.exp (offset k)
    let B := (β + |1 - β|) * J
    let size (z : Fin (n + 1) → ℝ) := ∑ l, |z l|
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B, J]; positivity
    have hScoreCont (k : Fin M) : Continuous (fun z => u z k) := by
      change Continuous (fun z : Fin (n + 1) → ℝ => offset k + ∑ l, coeff k l * z l)
      have hTerm (l : Fin (n + 1)) : Continuous (fun z : Fin (n + 1) → ℝ => coeff k l * z l) :=
        continuous_const.mul (continuous_apply l)
      exact continuous_const.add (continuous_finsetSum Finset.univ fun l _ => hTerm l)
    have hExp (k : Fin M) : Continuous (fun z => Real.exp (β * u z k)) :=
      Real.continuous_exp.comp (continuous_const.mul (hScoreCont k))
    have hMass : Continuous (fun z => ∑ k, Real.exp (β * u z k)) :=
      continuous_finsetSum _ fun k _ => hExp k
    have hSoft : Continuous (fun z => gaussianSoftMax β (u z)) :=
      hMass.rpow_const (fun _ => Or.inr (by positivity))
    have hWeight : Continuous (fun z => gaussianSoftMaxWeight β (u z) i) :=
      (hExp i).div hMass (fun z => (gaussianScoreMass_pos hM β (u z)).ne')
    have hMean : Continuous (fun z => gaussianSoftMaxMean β (u z) v) :=
      (continuous_finsetSum _ fun k _ => (hExp k).mul continuous_const).div hMass
        (fun z => (gaussianScoreMass_pos hM β (u z)).ne')
    have hF : Continuous F := hSoft.mul hWeight
    have hD : Continuous D := hF.mul (continuous_const.add (continuous_const.mul hMean))
    have hCoeff (k l) : |coeff k l| ≤ K := by
      calc
        |coeff k l| ≤ ∑ m, |coeff k m| :=
          Finset.single_le_sum (fun m _ => abs_nonneg (coeff k m)) (Finset.mem_univ l)
        _ ≤ K := Finset.single_le_sum (fun m _ =>
          Finset.sum_nonneg (fun l _ => abs_nonneg (coeff m l))) (Finset.mem_univ k)
    have hFBound (z : Fin (n + 1) → ℝ) : 0 ≤ F z ∧ F z ≤ A * Real.exp (K * size z) := by
      have hSoftNonneg : 0 ≤ gaussianSoftMax β (u z) := by unfold gaussianSoftMax; positivity
      obtain ⟨hb₀, hb₁⟩ := gaussianSoftMaxWeight_bounds hM β (u z) i
      refine ⟨mul_nonneg hSoftNonneg hb₀, ?_⟩
      calc
        F z ≤ gaussianSoftMax β (u z) := mul_le_of_le_one_right hSoftNonneg hb₁
        _ ≤ (M : ℝ) ^ (1 / β) * ∑ k, Real.exp (u z k) :=
          gaussianSoftMax_le_exp_sum hM hβ (u z)
        _ ≤ (M : ℝ) ^ (1 / β) * ∑ k, Real.exp (offset k) * Real.exp (K * size z) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          change offset k + ∑ l, coeff k l * z l ≤ offset k + K * size z
          apply add_le_add le_rfl
          unfold size
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ => ?_
          calc coeff k l * z l ≤ |coeff k l * z l| := le_abs_self _
            _ = |coeff k l| * |z l| := abs_mul _ _
            _ ≤ K * |z l| := mul_le_mul_of_nonneg_right (hCoeff k l) (abs_nonneg _)
        _ = _ := by unfold A; rw [← Finset.sum_mul, mul_assoc]
    have hDInt : Integrable D (awgnRefLaw (n + 1) 1) := by
      refine integrable_awgnRefLaw_of_exp_bound hD.measurable
        (C := A * B) (K := K) (mul_nonneg hA hB) fun z => ?_
      have hDir : |v i| ≤ J := Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ i)
      have hSlope : |β * v i + (1 - β) * gaussianSoftMaxMean β (u z) v| ≤ B := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hβ.le, show B = β * J + |1 - β| * J by dsimp [B]; ring]
        exact add_le_add (mul_le_mul_of_nonneg_left hDir hβ.le)
          (mul_le_mul_of_nonneg_left (abs_gaussianSoftMaxMean_le hM β (u z) v) (abs_nonneg _))
      change |F z * (β * v i + (1 - β) * gaussianSoftMaxMean β (u z) v)| ≤ _
      rw [abs_mul, abs_of_nonneg (hFBound z).1]
      exact (mul_le_mul (hFBound z).2 hSlope (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hMoment : Integrable (fun z => z j * F z) (awgnRefLaw (n + 1) 1) := by
      refine integrable_awgnRefLaw_of_exp_bound ((continuous_apply j).mul hF).measurable
        (C := A) (K := K + 1) hA fun z => ?_
      have hj : |z j| ≤ size z :=
        Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ j)
      have hExpSize : |z j| ≤ Real.exp (size z) :=
        hj.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      rw [abs_mul, abs_of_nonneg (hFBound z).1]
      calc
        |z j| * F z ≤ Real.exp (size z) * (A * Real.exp (K * size z)) :=
          mul_le_mul hExpSize (hFBound z).2 (hFBound z).1 (Real.exp_pos _).le
        _ = _ := by
          change Real.exp (size z) * (A * Real.exp (K * size z)) =
            A * Real.exp ((K + 1) * size z)
          rw [add_mul, one_mul, Real.exp_add]
          ring
    have hFInt : Integrable F (awgnRefLaw (n + 1) 1) := by
      refine integrable_awgnRefLaw_of_exp_bound hF.measurable (C := A) (K := K) hA fun z => ?_
      rw [abs_of_nonneg (hFBound z).1]
      exact (hFBound z).2
    refine ⟨hFInt, hMoment, hDInt, ?_⟩
    change (∫ z, z j * F z ∂awgnRefLaw (n + 1) 1) = ∫ z, D z ∂awgnRefLaw (n + 1) 1
    symm
    refine awgnRefLaw_coordinate_integrationByParts j F D ?_ hDInt hMoment ?_
    · intro z s
      let w := u (j.insertNth 0 z)
      have hScores (t : ℝ) : u (j.insertNth t z) = fun k => w k + t * v k :=
        gaussianAffineScores_insertNth offset coeff j z t
      simpa only [F, D, hScores] using hasDerivAt_gaussianSoftMax_weighted_affine hM hβ w v i s
    · intro z
      let w := u (j.insertNth 0 z)
      have hScores (t : ℝ) : u (j.insertNth t z) = fun k => w k + t * v k :=
        gaussianAffineScores_insertNth offset coeff j z t
      simpa only [F, D, hScores] using gaussianSoftMax_weighted_affine_exp_bound hM hβ w v i

/-- Coordinatewise Gaussian integration by parts for a weighted smooth
likelihood maximum. The derivative is the corresponding Hessian action. -/
theorem gaussianAffineScores_weighted_integrationByParts {n M : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (offset : Fin M → ℝ)
    (coeff : Fin M → Fin (n + 1) → ℝ) (i : Fin M) (j : Fin (n + 1)) :
    let u := gaussianAffineScores offset coeff
    let F := fun z => gaussianSoftMax β (u z) * gaussianSoftMaxWeight β (u z) i
    (∫ z, z j * F z ∂awgnRefLaw (n + 1) 1) =
      ∫ z, F z * (β * coeff i j + (1 - β) * gaussianSoftMaxMean β (u z) (fun k => coeff k j))
        ∂awgnRefLaw (n + 1) 1 := by
  exact (gaussianAffineScores_weighted_coordinate_data hM hβ offset coeff i j).2.2.2

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
