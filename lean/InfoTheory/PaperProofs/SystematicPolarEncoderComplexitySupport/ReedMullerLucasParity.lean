import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerLucasCutoff
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerMonomial
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralReedMullerProjection

/-! The exact binomial expression for the power-of-two Reed--Muller parity map. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def wordOneSet {m : ℕ} (w : Word m) : Finset (Fin m) :=
  Finset.univ.filter fun i => w i = true

private theorem wordOneSet_card {m : ℕ} (w : Word m) : (wordOneSet w).card = wordWeight w := by
  unfold wordOneSet wordWeight
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem wordWeight_le_length {m : ℕ} (w : Word m) : wordWeight w ≤ m := by
  rw [← wordOneSet_card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem wordOneSet_mono {m : ℕ} {x y : Word m} (h : y ≤ x) :
    wordOneSet y ⊆ wordOneSet x := by
  intro i hi
  have hy : y i = true := by simpa [wordOneSet] using hi
  have hx : x i = true := by
    cases hxi : x i
    · exact False.elim ((by decide : ¬ (true ≤ false)) (by simpa [hy, hxi] using h i))
    · rfl
  simpa [wordOneSet] using hx

private theorem binaryMonomial_indicator {m : ℕ} (S : Finset (Fin m)) (w : Word m) :
    binaryMonomial S w = if S ⊆ wordOneSet w then 1 else 0 := by
  classical
  unfold binaryMonomial
  have hterm (i : Fin m) : (if i ∈ S then (if w i then (1 : ZMod 2) else 0) else 1) =
      if i ∈ S → i ∈ wordOneSet w then 1 else 0 := by
    by_cases hi : i ∈ S <;> cases hw : w i <;> simp [hi, hw, wordOneSet]
  simp only [hterm, Fintype.prod_boole]
  split_ifs <;> first | rfl | contradiction

private theorem binaryMonomial_sum {m : ℕ} (w : Word m) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, binaryMonomial S w) =
      ((wordWeight w).choose k : ZMod 2) := by
  classical
  simp_rw [binaryMonomial_indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h :
      ((Finset.univ : Finset (Fin m)).powersetCard k).filter (· ⊆ wordOneSet w) =
        (wordOneSet w).powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard, and_comm]
  rw [h, Finset.card_powersetCard, wordOneSet_card]

private theorem cutoffDiagonal {q m : ℕ} (hm : m < 2 ^ (q + 1)) :
    indicatorDiagonal (fun w : Word m => wordWeight w ≤ 2 ^ q - 1) =
      1 + ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (2 ^ q), diagonal (binaryMonomial S) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [indicatorDiagonal, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.sum_apply, binaryMonomial_sum]
    exact choose_pow_two_cutoff _ q ((wordWeight_le_length x).trans_lt hm)
  · simp [indicatorDiagonal, Matrix.sum_apply, Matrix.diagonal_apply_ne, hxy]

private theorem parityMap_projection_entry {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (x : {w // ¬p w}) (y : {w // p w}) :
    parityMap (zeta m) p x y = canonicalProjection (zeta m) p x.val y.val := by
  unfold canonicalProjection
  rw [dite_eq_left y.property]
  rfl

private theorem count_monomial_conjugation {m : ℕ} (x y : Word m) (k : ℕ) (hxy : y ≤ x) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ((zeta m * diagonal (binaryMonomial S) * zeta m) : Matrix (Word m) (Word m) (ZMod 2)) x y) =
      if wordWeight x - wordWeight y ≤ k then
        (Nat.choose (wordWeight y) (k - (wordWeight x - wordWeight y)) : ZMod 2)
      else 0 := by
  classical
  let X := wordOneSet x
  let Y := wordOneSet y
  let D := X \ Y
  have hY : Y ⊆ X := wordOneSet_mono hxy
  have hD : D.card = wordWeight x - wordWeight y := by
    rw [Finset.card_sdiff_of_subset hY, wordOneSet_card, wordOneSet_card]
  have hDX : X.card - D.card = wordWeight y := by
    rw [Finset.card_sdiff_of_subset hY, Nat.sub_sub_self (Finset.card_le_card hY)]
    exact wordOneSet_card y
  have hes (S : Finset (Fin m)) :
      (y ≤ x ∧ (∀ i, x i = true → y i = false → i ∈ S) ∧ (∀ i ∈ S, x i = true)) ↔
        D ⊆ S ∧ S ⊆ X := by
    simp only [hxy, true_and]
    constructor
    · rintro ⟨hd, hs⟩
      refine ⟨?_, fun i hi => by simpa [X, wordOneSet] using hs i hi⟩
      intro i hi
      have hi' : x i = true ∧ y i = false := by
        simpa [D, X, Y, wordOneSet, Bool.not_eq_true] using hi
      exact hd i hi'.1 hi'.2
    · rintro ⟨hd, hs⟩
      exact ⟨fun i hx hy => hd (by simp [D, X, Y, wordOneSet, hx, hy]),
        fun i hi => by simpa [X, wordOneSet] using hs hi⟩
  simp_rw [zeta_monomial_conjugation_subset, hes]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hD]
  have h :
      ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => D ⊆ S ∧ S ⊆ X) =
        (X.powersetCard k).filter (D ⊆ ·) := by
    ext S
    simp [Finset.mem_powersetCard, and_assoc, and_comm]
  rw [h]
  by_cases hk : D.card ≤ k
  · rw [ite_eq_left hk, Finset.card_filter_powersetCard_subset D X k Finset.sdiff_subset hk, hDX]
  · rw [ite_eq_right hk]
    have hempty : (X.powersetCard k).filter (D ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hm, hsub⟩ := Finset.mem_filter.mp hS
      exact hk ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hm).2)
    simp [hempty]

/-- The printed Lucas parity coefficient, with the binomial set to zero
when the lower index would be negative. -/
theorem rm_powerTwo_parity_entry {q m : ℕ} (hm : m = 2 ^ (q + 1) - 1)
    (x : {w : Word m // ¬wordWeight w ≤ 2 ^ q - 1})
    (y : {w : Word m // wordWeight w ≤ 2 ^ q - 1}) :
    parityMap (zeta m) (fun w => wordWeight w ≤ 2 ^ q - 1) x y =
      if y.val ≤ x.val ∧ wordWeight x.val - wordWeight y.val ≤ 2 ^ q then
        (Nat.choose (wordWeight y.val) (2 ^ q - (wordWeight x.val - wordWeight y.val)) : ZMod 2)
      else 0 := by
  classical
  have hm' : m < 2 ^ (q + 1) := by
    have hp : 0 < (2 : ℕ) ^ (q + 1) := by positivity
    omega
  rw [parityMap_projection_entry]
  rw [lower_canonicalProjection _ (fun _ _ hxy h => (wordWeight_mono hxy).trans h), cutoffDiagonal hm']
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, zeta_involutive, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.add_apply, Matrix.sum_apply]
  have hne : x.val ≠ y.val := fun h => x.property (h.symm ▸ y.property)
  rw [Matrix.one_apply, ite_eq_right hne, zero_add]
  by_cases hxy : y.val ≤ x.val
  · simpa only [hxy, true_and] using count_monomial_conjugation x.val y.val (2 ^ q) hxy
  · simp [zeta_monomial_conjugation_subset, hxy]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
