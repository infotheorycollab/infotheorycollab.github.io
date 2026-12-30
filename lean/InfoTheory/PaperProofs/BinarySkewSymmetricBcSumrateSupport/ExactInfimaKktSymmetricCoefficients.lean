import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktKernelCurvature
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktSymmetricSign
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaExpressionSigns

/-! # The three curvature coefficients of the symmetric KKT kernel -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open scoped BigOperators

noncomputable def symmetricPriors (p : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![p 0, 1 - p 0, p 1, 1 - p 1, p 2, 1 - p 2]

noncomputable def symmetricWeights (w : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![w 0 / 2, w 0 / 2, w 1 / 2, w 1 / 2, w 2 / 2, w 2 / 2]

private noncomputable def pairedLikelihood (p t : ℝ) : ℝ := scalarLikelihood p t * scalarLikelihood (1 - p) t

private theorem pairedLikelihood_eq (p t : ℝ) :
    pairedLikelihood p t = p * (1 - p) + (1 - 2 * p) ^ 2 * (t * (1 - t)) := by
  unfold pairedLikelihood scalarLikelihood
  ring

private theorem pairedLikelihood_pos {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pairedLikelihood p t := mul_pos (scalarLikelihood_pos hp ht)
  (scalarLikelihood_pos ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩ ht)

private theorem symmetric_curvature_sum (p w : Fin 3 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w) t =
      ∑ i, (w i / 2) * (p i * (1 - p i)) / pairedLikelihood (p i) t := by
  have hPair (i : Fin 3) :
      (w i / 2) * (p i * (1 - p i)) / scalarLikelihood (p i) t +
        (w i / 2) * ((1 - p i) * (1 - (1 - p i))) / scalarLikelihood (1 - p i) t =
        (w i / 2) * (p i * (1 - p i)) / pairedLikelihood (p i) t := by
    unfold pairedLikelihood
    generalize hp' : p i = q
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := hp' ▸ hp i
    have ha := (scalarLikelihood_pos hq ht).ne'
    have hb := (scalarLikelihood_pos ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩ ht).ne'
    generalize hL : scalarLikelihood q t = l at ha ⊢
    generalize hR : scalarLikelihood (1 - q) t = r at hb ⊢
    have hSum : l + r = 1 := by rw [← hL, ← hR]; unfold scalarLikelihood; ring
    rw [sub_sub_cancel, mul_comm (1 - q) q]
    calc
      _ = ((w i / 2) * (q * (1 - q))) * (l + r) / (l * r) := by field_simp [ha, hb] <;> ring
      _ = _ := by rw [hSum, mul_one]
  simp only [scalarKktCurvatureSum, symmetricPriors, symmetricWeights, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  let term := fun i : Fin 3 => w i / 2 * (p i * (1 - p i)) / pairedLikelihood (p i) t
  change _ = term 0 + (term 1 + term 2)
  dsimp only [term]
  linarith only [hPair 0, hPair 1, hPair 2]

private def symmetricProductCoefficient {α : Type*} [Add α] [Mul α] (a b : Fin 3 → α) (i k : Fin 3) : α :=
  (![a (i + 1) * a (i + 2), a (i + 1) * b (i + 2) + b (i + 1) * a (i + 2), b (i + 1) * b (i + 2)] : Fin 3 → α) k

private theorem symmetricProductCoefficient_zero {α : Type*} [Add α] [Mul α] (a b : Fin 3 → α) (i : Fin 3) :
    symmetricProductCoefficient a b i 0 = a (i + 1) * a (i + 2) := rfl
private theorem symmetricProductCoefficient_one {α : Type*} [Add α] [Mul α] (a b : Fin 3 → α) (i : Fin 3) :
    symmetricProductCoefficient a b i 1 = a (i + 1) * b (i + 2) + b (i + 1) * a (i + 2) := rfl
private theorem symmetricProductCoefficient_two {α : Type*} [Add α] [Mul α] (a b : Fin 3 → α) (i : Fin 3) :
    symmetricProductCoefficient a b i 2 = b (i + 1) * b (i + 2) := rfl

/-- Coefficients of the symmetric curvature numerator in the variable
`t (1 - t)`. -/
noncomputable def kktSymmetricCoefficient (p w : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  let a := fun i => p i * (1 - p i)
  let b := fun i => (1 - 2 * p i) ^ 2
  ∑ i, (w i / 2) * a i * symmetricProductCoefficient a b i k

def kktSymmetricCoefficientExpression {n : ℕ} (p w : Fin 3 → RootExpression n) (k : Fin 3) : RootExpression n :=
  let a := fun i => p i * (1 - p i)
  let b := fun i => (1 - 2 * p i) * (1 - 2 * p i)
  RootExpression.finSum 3 fun i => (w i / 2) * a i * symmetricProductCoefficient a b i k

private theorem symmetricProductCoefficient_value {n : ℕ} (z : Fin n → ℝ)
    (a b : Fin 3 → RootExpression n) (i k : Fin 3) : (symmetricProductCoefficient a b i k).value z =
      symmetricProductCoefficient (fun j => (a j).value z) (fun j => (b j).value z) i k := by
  fin_cases k <;> simp [symmetricProductCoefficient]

theorem kktSymmetricCoefficientExpression_value {n : ℕ} (z : Fin n → ℝ)
    (p w : Fin 3 → RootExpression n) (k : Fin 3) :
    (kktSymmetricCoefficientExpression p w k).value z =
      kktSymmetricCoefficient (fun i => (p i).value z) (fun i => (w i).value z) k := by
  have hOne : (1 : RootExpression n).value z = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hTwo : (2 : RootExpression n).value z = 2 := by
    change ((2 : ℚ) : ℝ) = 2
    norm_num
  simp [kktSymmetricCoefficientExpression, kktSymmetricCoefficient, symmetricProductCoefficient_value, pow_two, hOne, hTwo]

theorem scalarKktCurvatureSum_eq_symmetricNumerator (p w : Fin 3 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w) t * (∏ i, pairedLikelihood (p i) t) =
      kktSymmetricNumerator (kktSymmetricCoefficient p w 0) (kktSymmetricCoefficient p w 1)
        (kktSymmetricCoefficient p w 2) t := by
  rw [symmetric_curvature_sum p w hp ht, Finset.sum_mul]
  simp only [kktSymmetricNumerator, kktSymmetricCoefficient, symmetricProductCoefficient_zero,
    symmetricProductCoefficient_one, symmetricProductCoefficient_two,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hProduct : (∏ j, pairedLikelihood (p j) t) =
      pairedLikelihood (p i) t * pairedLikelihood (p (i + 1)) t * pairedLikelihood (p (i + 2)) t := by
    fin_cases i <;> simp [Fin.prod_univ_succ] <;> ring
  rw [hProduct, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (pairedLikelihood_pos (hp i) ht).ne',
    pairedLikelihood_eq, pairedLikelihood_eq]
  ring

/-- The two coefficient inequalities and the two point signs determine the
curvature sign profile of the real symmetric kernel. -/
theorem scalarKktCurvatureSum_sign_switches_of_symmetric (p w : Fin 3 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : kktSymmetricCoefficient p w 1 < 0) (h₂ : kktSymmetricCoefficient p w 2 ≤ 0) :
    let N := kktSymmetricNumerator (kktSymmetricCoefficient p w 0) (kktSymmetricCoefficient p w 1)
      (kktSymmetricCoefficient p w 2)
    0 < N (1 / 4) → N (1 / 2) < 0 →
    ∃ a ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∃ b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      (∀ t ∈ Set.Ioo (0 : ℝ) a, 0 < scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w) t) ∧
      (∀ t ∈ Set.Ioo a b, scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w) t ≤ 0) ∧
      (∀ t ∈ Set.Ioo b 1, 0 < scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w) t) := by
  intro N hL hM
  obtain ⟨a, ha, b, hb, h₀', h₁', h₂'⟩ := kktSymmetricNumerator_sign_switches h₁ h₂ hL hM
  let S := scalarKktCurvatureSum (symmetricPriors p) (symmetricWeights w)
  have hSign (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (0 < S t ↔ 0 < N t) ∧ (S t ≤ 0 ↔ N t ≤ 0) := by
    have hProd : 0 < ∏ i, pairedLikelihood (p i) t := Finset.prod_pos (fun i _ => pairedLikelihood_pos (hp i) ht)
    have h := scalarKktCurvatureSum_eq_symmetricNumerator p w hp ht
    change S t * (∏ i, pairedLikelihood (p i) t) = N t at h
    have hPos : 0 < S t ↔ 0 < N t := calc
      0 < S t ↔ 0 < S t * (∏ i, pairedLikelihood (p i) t) := (mul_pos_iff_of_pos_right hProd).symm
      _ ↔ 0 < N t := by rw [h]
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
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktSymmetricCoefficientExpression_value,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktCurvatureSum_eq_symmetricNumerator,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktCurvatureSum_sign_switches_of_symmetric] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
