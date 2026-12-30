import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Minimum-power preimages for a full-row-rank receive matrix. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Matrix

variable {n r : ℕ}

theorem receive_gram_det_ne_zero (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) : (H * Hᵀ).det ≠ 0 := by
  intro hd
  obtain ⟨y, hy, hzero⟩ := (exists_mulVec_eq_zero_iff (M := H * Hᵀ)).mpr hd
  have hm : H *ᵥ (Hᵀ *ᵥ y) = 0 := by rwa [mulVec_mulVec]
  have hs : (Hᵀ *ᵥ y) ⬝ᵥ (Hᵀ *ᵥ y) = 0 := by
    rw [dotProduct_transpose_mulVec, hm, dotProduct_zero]
  have ht := dotProduct_self_eq_zero.mp hs
  obtain ⟨x, hx⟩ := hH y
  have h := dotProduct_transpose_mulVec H x y
  rw [ht, dotProduct_zero, hx] at h
  exact hy (dotProduct_self_eq_zero.mp h.symm)

/-- The linear map `Hᵀ (H Hᵀ)⁻¹` sends a receive vector to its minimum-power preimage. -/
noncomputable def receiveInverseGram (H : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Hᵀ * (H * Hᵀ)⁻¹

theorem receiveInverseGram_rightInverse (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → ℝ) :
    H *ᵥ (receiveInverseGram H *ᵥ y) = y := by
  have hdet : IsUnit (H * Hᵀ).det := isUnit_iff_ne_zero.mpr (receive_gram_det_ne_zero H hH)
  have hI : (H * Hᵀ) * (H * Hᵀ)⁻¹ = 1 := mul_nonsing_inv (H * Hᵀ) hdet
  rw [mulVec_mulVec, receiveInverseGram, ← Matrix.mul_assoc, hI, one_mulVec]

private theorem inputPower_eq_dotProduct (x : Fin n → ℝ) : inputPower x = x ⬝ᵥ x := by
  simp only [inputPower, dotProduct, pow_two]

/-- The power of the minimum-power preimage equals the inverse-Gram quadratic form. -/
theorem receiveInverseGram_power (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → ℝ) :
    inputPower (receiveInverseGram H *ᵥ y) = y ⬝ᵥ ((H * Hᵀ)⁻¹ *ᵥ y) := by
  let z := receiveInverseGram H *ᵥ y
  have hz : z = Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ y) := (mulVec_mulVec y Hᵀ (H * Hᵀ)⁻¹).symm
  rw [inputPower_eq_dotProduct]
  change z ⬝ᵥ z = _
  calc
    z ⬝ᵥ z = z ⬝ᵥ (Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ y)) := congrArg (fun u => z ⬝ᵥ u) hz
    _ = ((H * Hᵀ)⁻¹ *ᵥ y) ⬝ᵥ (H *ᵥ z) := dotProduct_transpose_mulVec H _ _
    _ = _ := by rw [show H *ᵥ z = y from receiveInverseGram_rightInverse H hH y, dotProduct_comm]

/-- Decomposition of the power of any preimage into its minimum and nullspace power. -/
theorem receiveInverseGram_power_decomposition (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) {x : Fin n → ℝ} {y : Fin r → ℝ}
    (hx : H *ᵥ x = y) :
    let z := receiveInverseGram H *ᵥ y
    inputPower x = inputPower z + inputPower (x - z) := by
  let z := receiveInverseGram H *ᵥ y
  have hz : z = Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ y) := (mulVec_mulVec y Hᵀ (H * Hᵀ)⁻¹).symm
  have hker : H *ᵥ (x - z) = 0 := by
    rw [mulVec_sub, hx, show H *ᵥ z = y from receiveInverseGram_rightInverse H hH y, sub_self]
  have horth : (x - z) ⬝ᵥ z = 0 := by
    calc
      (x - z) ⬝ᵥ z = (x - z) ⬝ᵥ (Hᵀ *ᵥ ((H * Hᵀ)⁻¹ *ᵥ y)) :=
        congrArg (fun u => (x - z) ⬝ᵥ u) hz
      _ = ((H * Hᵀ)⁻¹ *ᵥ y) ⬝ᵥ (H *ᵥ (x - z)) := dotProduct_transpose_mulVec H _ _
      _ = 0 := by rw [hker, dotProduct_zero]
  change inputPower x = inputPower z + inputPower (x - z)
  unfold inputPower
  have he (i : Fin n) : x i ^ 2 = z i ^ 2 + ((x - z) i) ^ 2 + 2 * ((x - z) i * z i) := by
    rw [Pi.sub_apply]
    ring
  have hs : ∑ i, (x - z) i * z i = 0 := horth
  simp_rw [he, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hs, mul_zero, add_zero]

/-- The inverse-Gram input is the unique minimum-power input with the given receive vector. -/
theorem receiveInverseGram_minPower_unique (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) {x : Fin n → ℝ} {y : Fin r → ℝ}
    (hx : H *ᵥ x = y) :
    let z := receiveInverseGram H *ᵥ y
    inputPower z ≤ inputPower x ∧ (inputPower z = inputPower x ↔ x = z) := by
  let z := receiveInverseGram H *ᵥ y
  have h := receiveInverseGram_power_decomposition H hH hx
  change inputPower x = inputPower z + inputPower (x - z) at h
  change inputPower z ≤ inputPower x ∧ (inputPower z = inputPower x ↔ x = z)
  have hnon : 0 ≤ inputPower (x - z) := Finset.sum_nonneg fun i _ => sq_nonneg ((x - z) i)
  refine ⟨by linarith only [h, hnon], ?_⟩
  constructor
  · intro he
    by_contra! hn
    have hpos := inputPower_pos_of_nonzero (sub_ne_zero.mpr hn : x - z ≠ 0)
    linarith only [h, he, hpos]
  · intro he
    rw [he]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``receive_gram_det_ne_zero, ``receiveInverseGram_rightInverse,
      ``receiveInverseGram_power, ``receiveInverseGram_power_decomposition,
      ``receiveInverseGram_minPower_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
