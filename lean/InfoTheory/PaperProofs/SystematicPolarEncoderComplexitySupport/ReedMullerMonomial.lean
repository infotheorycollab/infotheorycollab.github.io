import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.Canonical

/-! Conjugation of a monomial diagonal by the binary zeta transform. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The squarefree monomial with the specified coordinate support. -/
def binaryMonomial {m : ℕ} (S : Finset (Fin m)) (v : Word m) : ZMod 2 :=
  ∏ i, if i ∈ S then (if v i then 1 else 0) else 1

noncomputable def zetaMonomialIndicator {m : ℕ} (S : Finset (Fin m)) (x y : Word m) : ZMod 2 := by
  classical
  exact if ∀ i, if i ∈ S then x i = true else x i = y i then 1 else 0

/-- A monomial survives Boolean Möbius cancellation precisely when the
coordinates outside its support agree and the row contains the support. -/
theorem zeta_monomial_conjugation {m : ℕ} (S : Finset (Fin m)) (x y : Word m) :
    ((zeta m * diagonal (binaryMonomial S) * zeta m) : Matrix (Word m) (Word m) (ZMod 2)) x y =
      zetaMonomialIndicator S x y := by
  classical
  let localEntry (i : Fin m) (b : Bool) : ZMod 2 :=
    ((if b ≤ x i then 1 else 0) * (if i ∈ S then (if b then 1 else 0) else 1)) *
      (if y i ≤ b then 1 else 0)
  have hsplit := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) localEntry
  rw [Fintype.piFinset_univ] at hsplit
  calc
    _ = ∑ w : Word m, ∏ i, localEntry i (w i) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Matrix.mul_diagonal, zeta_entry_prod, binaryMonomial,
        ← Finset.prod_mul_distrib, localEntry]
    _ = ∏ i, ∑ b : Bool, localEntry i b := hsplit
    _ = ∏ i, if (if i ∈ S then x i = true else x i = y i) then (1 : ZMod 2) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      have hbool : ¬ (true ≤ false) := by decide
      have htwo : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases hS : i ∈ S <;> cases hx : x i <;> cases hy : y i <;>
        simp [localEntry, hS, hx, hy, hbool, htwo]
    _ = _ := by
      unfold zetaMonomialIndicator
      by_cases h : ∀ i, if i ∈ S then x i = true else x i = y i
      · rw [ite_eq_left h]
        simp only [h, if_true, Finset.prod_const_one]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The support condition in the monomial identity is the containment
condition used in the Lucas specialization. -/
theorem zeta_monomial_conjugation_subset {m : ℕ} (S : Finset (Fin m)) (x y : Word m) :
    let _ : Decidable (y ≤ x ∧ (∀ i, x i = true → y i = false → i ∈ S) ∧ (∀ i ∈ S, x i = true)) :=
      Classical.propDecidable _
    ((zeta m * diagonal (binaryMonomial S) * zeta m) : Matrix (Word m) (Word m) (ZMod 2)) x y =
      if y ≤ x ∧ (∀ i, x i = true → y i = false → i ∈ S) ∧ (∀ i ∈ S, x i = true)
      then 1 else 0 := by
  classical
  rw [zeta_monomial_conjugation, zetaMonomialIndicator]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hx hy => ?_, fun i hi => ?_⟩
    · by_cases hi : i ∈ S
      · have hx : x i = true := by simpa [hi] using h i
        simp [hx]
      · have hxy : x i = y i := by simpa [hi] using h i
        exact hxy.ge
    · by_contra hi
      have hxy : x i = y i := by simpa [hi] using h i
      simp [hx, hy] at hxy
    · simpa [hi] using h i
  · rintro ⟨horder, hdifference, hsupport⟩ i
    by_cases hi : i ∈ S
    · simpa [hi] using hsupport i hi
    · have hxy : x i = y i := by
        cases hx : x i <;> cases hy : y i
        · rfl
        · exact False.elim ((by decide : ¬ (true ≤ false)) (by simpa [hx, hy] using horder i))
        · exact False.elim (hi (hdifference i hx hy))
        · rfl
      simpa [hi] using hxy

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
