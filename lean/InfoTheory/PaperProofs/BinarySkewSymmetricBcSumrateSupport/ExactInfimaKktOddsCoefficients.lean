import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktKernelCurvature
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktOddsSign
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaExpressionSigns

/-! # The five curvature coefficients of the two-auxiliary kernel -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open scoped BigOperators

private def oddsPairCoefficients {α : Type*} [Add α] [Sub α] [Mul α] [OfNat α 1] (a b : α) : Fin 3 → α :=
  ![a * b, (1 - a) * b + a * (1 - b), (1 - a) * (1 - b)]

private def oddsFourCoefficients {α : Type*} [Add α] [Sub α] [Mul α] [OfNat α 1] (p : Fin 4 → α) : Fin 5 → α :=
  let a := oddsPairCoefficients (p 0) (p 1)
  let b := oddsPairCoefficients (p 2) (p 3)
  ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
    a 1 * b 2 + a 2 * b 1, a 2 * b 2]

private theorem oddsFourCoefficients_expand (p : Fin 4 → ℝ) (t : ℝ) :
    let c := oddsFourCoefficients p
    (∏ i, scalarLikelihood (p i) t) =
      c 0 * (1 - t) ^ 4 + c 1 * t * (1 - t) ^ 3 + c 2 * t ^ 2 * (1 - t) ^ 2 +
        c 3 * t ^ 3 * (1 - t) + c 4 * t ^ 4 := by
  simp [oddsFourCoefficients, oddsPairCoefficients, Fin.prod_univ_succ, scalarLikelihood]
  ring

/-- Coefficient `k` of the sum of four-factor products obtained by clearing
the five positive likelihood denominators. -/
noncomputable def kktOddsCoefficient (p w : Fin 5 → ℝ) (k : Fin 5) : ℝ :=
  ∑ i, w i * (p i * (1 - p i)) * oddsFourCoefficients (fun j => p (i + 1 + j.castSucc)) k

/-- The coefficient expression used to certify signs uniformly over an exact
box of channel and contact parameters. -/
def kktOddsCoefficientExpression {n : ℕ} (p w : Fin 5 → RootExpression n) (k : Fin 5) : RootExpression n :=
  RootExpression.finSum 5 fun i => w i * (p i * (1 - p i)) * oddsFourCoefficients (fun j => p (i + 1 + j.castSucc)) k

private theorem oddsFourCoefficients_value {n : ℕ} (z : Fin n → ℝ) (p : Fin 4 → RootExpression n) (k : Fin 5) :
    (oddsFourCoefficients p k).value z = oddsFourCoefficients (fun i => (p i).value z) k := by
  have hOne : (1 : RootExpression n).value z = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  fin_cases k <;> simp [oddsFourCoefficients, oddsPairCoefficients, hOne]

theorem kktOddsCoefficientExpression_value {n : ℕ} (z : Fin n → ℝ) (p w : Fin 5 → RootExpression n) (k : Fin 5) :
    (kktOddsCoefficientExpression p w k).value z = kktOddsCoefficient (fun i => (p i).value z) (fun i => (w i).value z) k := by
  have hOne : (1 : RootExpression n).value z = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  rw [kktOddsCoefficientExpression, RootExpression.finSum_value, kktOddsCoefficient]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RootExpression.value_mul, RootExpression.value_sub, hOne,
    oddsFourCoefficients_value]

private theorem cyclic_likelihood_product (p : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    scalarLikelihood (p i) t * (∏ j : Fin 4, scalarLikelihood (p (i + 1 + j.castSucc)) t) =
      ∏ j : Fin 5, scalarLikelihood (p j) t := by
  fin_cases i <;> simp [Fin.prod_univ_succ] <;> ring

/-- Multiplication by the product of the five likelihood denominators
recovers the quartic curvature numerator. -/
theorem scalarKktCurvatureSum_eq_oddsNumerator (p w : Fin 5 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    scalarKktCurvatureSum p w t * (∏ i, scalarLikelihood (p i) t) =
      kktOddsNumerator (kktOddsCoefficient p w 0) (kktOddsCoefficient p w 1) (kktOddsCoefficient p w 2)
        (kktOddsCoefficient p w 3) (kktOddsCoefficient p w 4) t * (t ^ 2 * (1 - t) ^ 2) := by
  rw [kktOddsNumerator_mul _ _ _ _ _ ht, scalarKktCurvatureSum, Finset.sum_mul]
  simp only [kktOddsCoefficient, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cyclic_likelihood_product p t i]
  have hq := (scalarLikelihood_pos (hp i) ht).ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hq]
  rw [oddsFourCoefficients_expand]
  ring

/-- The five computed coefficients and three point signs determine the
curvature sign profile of the real two-auxiliary kernel. -/
theorem scalarKktCurvatureSum_sign_switches_of_odds (p w : Fin 5 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : 0 ≤ kktOddsCoefficient p w 0) (h₁ : 0 ≤ kktOddsCoefficient p w 1)
    (h₃ : 0 ≤ kktOddsCoefficient p w 3) (h₄ : 0 ≤ kktOddsCoefficient p w 4) :
    let N := kktOddsNumerator (kktOddsCoefficient p w 0) (kktOddsCoefficient p w 1) (kktOddsCoefficient p w 2)
      (kktOddsCoefficient p w 3) (kktOddsCoefficient p w 4)
    0 < N (1 / 4) → N (1 / 2) < 0 → 0 < N (3 / 4) →
    ∃ a ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∃ b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      (∀ t ∈ Set.Ioo (0 : ℝ) a, 0 < scalarKktCurvatureSum p w t) ∧
      (∀ t ∈ Set.Ioo a b, scalarKktCurvatureSum p w t ≤ 0) ∧
      (∀ t ∈ Set.Ioo b 1, 0 < scalarKktCurvatureSum p w t) := by
  intro N hL hM hR
  obtain ⟨a, ha, b, hb, h₀', h₁', h₂'⟩ := kktOddsNumerator_sign_switches h₀ h₁ h₃ h₄ hL hM hR
  have hSign (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (0 < scalarKktCurvatureSum p w t ↔ 0 < N t) ∧ (scalarKktCurvatureSum p w t ≤ 0 ↔ N t ≤ 0) := by
    have hProd : 0 < ∏ i, scalarLikelihood (p i) t := Finset.prod_pos (fun i _ => scalarLikelihood_pos (hp i) ht)
    have hT : 0 < t ^ 2 * (1 - t) ^ 2 := mul_pos (pow_pos ht.1 2) (pow_pos (sub_pos.mpr ht.2) 2)
    have h := scalarKktCurvatureSum_eq_oddsNumerator p w hp ht
    change scalarKktCurvatureSum p w t * (∏ i, scalarLikelihood (p i) t) = N t * (t ^ 2 * (1 - t) ^ 2) at h
    have hPos : 0 < scalarKktCurvatureSum p w t ↔ 0 < N t := calc
      0 < scalarKktCurvatureSum p w t ↔ 0 < scalarKktCurvatureSum p w t * (∏ i, scalarLikelihood (p i) t) :=
        (mul_pos_iff_of_pos_right hProd).symm
      _ ↔ 0 < N t * (t ^ 2 * (1 - t) ^ 2) := by rw [h]
      _ ↔ 0 < N t := mul_pos_iff_of_pos_right hT
    exact ⟨hPos, by simpa only [not_lt] using not_congr hPos⟩
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · intro t ht
    exact (hSign t ⟨ht.1, by linarith [ht.2, ha.2]⟩).1.mpr (h₀' t ht)
  · intro t ht
    exact (hSign t ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩).2.mpr (h₁' t ht)
  · intro t ht
    exact (hSign t ⟨by linarith [ht.1, hb.1], ht.2⟩).1.mpr (h₂' t ht)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktOddsCoefficientExpression_value,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktCurvatureSum_eq_oddsNumerator,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktCurvatureSum_sign_switches_of_odds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
