import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CitedHybridCoding
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra

/-! Mix the two optimal roles with a strictly feasible repair state. -/

noncomputable section

open Matrix
open scoped ENNReal Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- A state with rate equalities in its sum constraint can be used with
positive frequency whenever the remaining state has strict slack. -/
theorem mac_hybrid_mixture_bound (hCoding : GaussianHybridCodingAchievable)
    {ρ p q weight ε : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 < p) (hqp : q < p)
    (hWeight : 0 < weight) (hWeightOne : weight < 1) (hε : 0 < ε)
    (role₁ role₂ repair : GaussianHybridParameters)
    (hPowers : ∀ i, (role₁.power ρ i + role₂.power ρ i) / 2 = q ∧ repair.power ρ i = q)
    (hLoss : ∀ i, role₁.distortion ρ i = Φ ρ q ∧ role₂.distortion ρ i = Φ ρ q ∧
      repair.distortion ρ i ≤ 1)
    (hFiniteIndividual : ∀ s ∈ ({role₁, role₂, repair} : Set GaussianHybridParameters),
      ∀ i, s.individualSource ρ i ≠ ⊤ ∧ s.individualChannel ρ i ≠ ⊤)
    (hFiniteSum : ∀ s ∈ ({role₁, role₂, repair} : Set GaussianHybridParameters),
      s.sumSource ρ ≠ ⊤ ∧ s.sumChannel ρ ≠ ⊤)
    (hIndividual : ∀ i,
      (role₁.individualSource ρ i).toReal < (role₁.individualChannel ρ i).toReal ∧
      (role₂.individualSource ρ i).toReal < (role₂.individualChannel ρ i).toReal ∧
      (repair.individualSource ρ i).toReal < (repair.individualChannel ρ i).toReal)
    (hSum₁ : role₁.sumSource ρ = role₁.sumChannel ρ)
    (hSum₂ : role₂.sumSource ρ = role₂.sumChannel ρ)
    (hSumRepair : (repair.sumSource ρ).toReal < (repair.sumChannel ρ).toReal) :
    macOptimalDistortion ρ p ≤ (1 - weight) * Φ ρ q + weight + ε := by
  let states : Fin 3 → GaussianHybridParameters := ![role₁, role₂, repair]
  let halfWeight := (1 - weight) / 2
  let w : Fin 3 → ℝ := ![halfWeight, halfWeight, weight]
  have hLeft : 0 < halfWeight := by dsimp [halfWeight]; linarith
  have hNonneg (j : Fin 3) : 0 ≤ w j := by
    fin_cases j
    exacts [hLeft.le, hLeft.le, hWeight.le]
  have hOne : ∑ j, w j = 1 := by
    simp [Fin.sum_univ_three, w, halfWeight]
  have hStates (j : Fin 3) : states j ∈ ({role₁, role₂, repair} : Set GaussianHybridParameters) := by
    fin_cases j <;> simp [states]
  have hPower (i : Fin 2) : (∑ j, w j * (states j).power ρ i) < p := by
    rw [Fin.sum_univ_three]
    change halfWeight * role₁.power ρ i + halfWeight * role₂.power ρ i + weight * repair.power ρ i < p
    rw [← mul_add, (hPowers i).2]
    have hBoth : role₁.power ρ i + role₂.power ρ i = 2 * q := by linarith [(hPowers i).1]
    rw [hBoth]
    calc
      _ = q := by dsimp [halfWeight]; ring
      _ < p := hqp
  have hInd (i : Fin 2) :
      (∑ j, w j * ((states j).individualSource ρ i).toReal) <
        ∑ j, w j * ((states j).individualChannel ρ i).toReal := by
    simp only [Fin.sum_univ_three, states, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    exact add_lt_add (add_lt_add (mul_lt_mul_of_pos_left (hIndividual i).1 hLeft)
      (mul_lt_mul_of_pos_left (hIndividual i).2.1 hLeft))
      (mul_lt_mul_of_pos_left (hIndividual i).2.2 hWeight)
  have hSum : (∑ j, w j * ((states j).sumSource ρ).toReal) <
      ∑ j, w j * ((states j).sumChannel ρ).toReal := by
    simp only [Fin.sum_univ_three, states, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, hSum₁, hSum₂]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hSumRepair hWeight) _
  have hAch := hCoding states w ρ p hρ hρ₁ hp hNonneg hOne hPower
    (fun j => hFiniteIndividual _ (hStates j))
    (fun j => hFiniteSum _ (hStates j)) hInd hSum ε hε
  apply macOptimalDistortion_le
  refine macDistortionsAchievable_mono_distortion hAch fun i => ?_
  rw [Fin.sum_univ_three]
  change halfWeight * role₁.distortion ρ i + halfWeight * role₂.distortion ρ i + weight * repair.distortion ρ i + ε ≤
    (1 - weight) * Φ ρ q + weight + ε
  rw [(hLoss i).1, (hLoss i).2.1, ← add_mul]
  have hCoeff : halfWeight + halfWeight = 1 - weight := by dsimp [halfWeight]; ring
  rw [hCoeff]
  linarith [mul_le_mul_of_nonneg_left (hLoss i).2.2 hWeight.le]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
