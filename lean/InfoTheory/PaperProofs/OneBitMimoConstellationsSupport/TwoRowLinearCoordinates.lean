import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowReflection

/-! The exact received-coordinate change and power quadratic for invertible two-row channels. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set

noncomputable def inputOfMargins (a₁ a₂ : Fin 2 → ℝ) (z : ℝ × ℝ) : Fin 2 → ℝ :=
  ![(a₂ 1 * z.1 - a₁ 1 * z.2) / twoRowDet a₁ a₂,
    (a₁ 0 * z.2 - a₂ 0 * z.1) / twoRowDet a₁ a₂]

noncomputable def marginEquiv (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0) :
    (Fin 2 → ℝ) ≃ (ℝ × ℝ) where
  toFun x := (rowReadout a₁ x, rowReadout a₂ x)
  invFun := inputOfMargins a₁ a₂
  left_inv x := by
    funext i
    fin_cases i
    · change inputOfMargins a₁ a₂ (rowReadout a₁ x, rowReadout a₂ x) 0 = x 0
      simp only [inputOfMargins, Matrix.cons_val_zero, rowReadout, Fin.sum_univ_two]
      field_simp [hd]
      unfold twoRowDet
      ring
    · change inputOfMargins a₁ a₂ (rowReadout a₁ x, rowReadout a₂ x) 1 = x 1
      simp only [inputOfMargins, Matrix.cons_val_zero, Matrix.cons_val_one, rowReadout, Fin.sum_univ_two] <;>
      field_simp [hd] <;> unfold twoRowDet <;> ring
  right_inv z := by
    apply Prod.ext <;>
      simp only [inputOfMargins, Matrix.cons_val_zero, Matrix.cons_val_one, rowReadout, Fin.sum_univ_two] <;>
      field_simp [hd] <;> unfold twoRowDet <;> ring

theorem continuous_marginEquiv (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0) :
    Continuous (marginEquiv a₁ a₂ hd) := by
  change Continuous (fun x : Fin 2 → ℝ => (rowReadout a₁ x, rowReadout a₂ x))
  unfold rowReadout
  fun_prop

noncomputable def firstMarginPrice (a₁ a₂ : Fin 2 → ℝ) (price : ℝ) : ℝ :=
  price * inputPower a₂ / twoRowDet a₁ a₂ ^ 2

noncomputable def secondMarginPrice (a₁ a₂ : Fin 2 → ℝ) (price : ℝ) : ℝ :=
  price * inputPower a₁ / twoRowDet a₁ a₂ ^ 2

noncomputable def mixedMarginPrice (a₁ a₂ : Fin 2 → ℝ) (price : ℝ) : ℝ :=
  2 * price * rowReadout a₁ a₂ / twoRowDet a₁ a₂ ^ 2

theorem price_power_identity (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (price : ℝ) (z : ℝ × ℝ) :
    price * inputPower (inputOfMargins a₁ a₂ z) =
      firstMarginPrice a₁ a₂ price * z.1 ^ 2 + secondMarginPrice a₁ a₂ price * z.2 ^ 2 -
        mixedMarginPrice a₁ a₂ price * z.1 * z.2 := by
  simp only [inputPower, Fin.sum_univ_two, inputOfMargins, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_pow, firstMarginPrice, secondMarginPrice, mixedMarginPrice, rowReadout]
  field_simp [hd]
  ring

theorem marginPrice_posDef (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    {price : ℝ} (hp : 0 < price) :
    mixedMarginPrice a₁ a₂ price ^ 2 < 4 * firstMarginPrice a₁ a₂ price * secondMarginPrice a₁ a₂ price := by
  have h : 0 < 4 * price ^ 2 * twoRowDet a₁ a₂ ^ 2 := by positivity
  have he : 4 * firstMarginPrice a₁ a₂ price * secondMarginPrice a₁ a₂ price -
      mixedMarginPrice a₁ a₂ price ^ 2 = (4 * price ^ 2 * twoRowDet a₁ a₂ ^ 2) / twoRowDet a₁ a₂ ^ 4 := by
    simp only [firstMarginPrice, secondMarginPrice, mixedMarginPrice, rowReadout, inputPower,
      Fin.sum_univ_two, div_pow]
    field_simp [hd]
    unfold twoRowDet
    ring
  have hp₄ : 0 < twoRowDet a₁ a₂ ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact sq_pos_of_pos (sq_pos_of_ne_zero hd)
  exact sub_pos.mp (he.symm ▸ div_pos h hp₄)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``continuous_marginEquiv, ``price_power_identity, ``marginPrice_posDef] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
