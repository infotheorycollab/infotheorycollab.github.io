import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.Canonical
import Mathlib.Tactic.LinearCombination

/-! The exact extension-field conjugation in Theorem 6(d). -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The number of one bits in a monomial coordinate. -/
def wordWeight {m : ℕ} (v : Word m) : ℕ :=
  ∑ i, if v i then 1 else 0

/-- The Boolean lower transform with the same zero-one entries over any coefficient field. -/
noncomputable def zetaOver {F : Type*} [Zero F] [One F] (m : ℕ) :
    Matrix (Word m) (Word m) F := by
  classical
  exact fun x y => if y ≤ x then 1 else 0

theorem zetaOver_entry {F : Type*} [CommSemiring F] {m : ℕ} (x y : Word m) :
    zetaOver m x y = ∏ i, (if y i ≤ x i then 1 else 0 : F) := by
  classical
  rw [Fintype.prod_boole]
  rfl

theorem pow_wordWeight {F : Type*} [CommSemiring F] {m : ℕ} (root : F) (v : Word m) :
    root ^ wordWeight v = ∏ i, if v i then root else 1 := by
  rw [wordWeight, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases v i <;> simp

/-- Conjugating the exponential weight diagonal by the Reed--Muller zeta
transform gives the two-sided diagonal scaling of Theorem 6(d). The two
scalar identities hold for either primitive cubic root in the field of four elements. -/
theorem zetaOver_spectral_identity {F : Type*} [CommSemiring F] (root : F)
    (h₂ : 1 + root = root ^ 2) (h₄ : root ^ 4 = root) (m : ℕ) :
    (zetaOver m : Matrix (Word m) (Word m) F) * diagonal (fun v => root ^ wordWeight v) *
      zetaOver m =
    diagonal (fun v => (root ^ 2) ^ wordWeight v) * zetaOver m *
      diagonal (fun v => (root ^ 2) ^ wordWeight v) := by
  classical
  ext x y
  let d : Word m → F := fun v => (root ^ 2) ^ wordWeight v
  have hr : ((diagonal d * zetaOver m * diagonal d) : Matrix (Word m) (Word m) F) x y =
      (d x * zetaOver m x y) * d y := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hr, Matrix.mul_apply]
  dsimp only [d]
  simp only [Matrix.mul_diagonal, zetaOver_entry, pow_wordWeight, ← Finset.prod_mul_distrib]
  have split := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun i : Fin m => fun b => ((if b ≤ x i then 1 else 0 : F) * (if b then root else 1)) *
      (if y i ≤ b then 1 else 0))
  rw [Fintype.piFinset_univ] at split
  rw [split]
  apply Finset.prod_congr rfl
  intro i _
  have hpoly : root ^ 2 * root ^ 2 = root := by rw [← pow_add]; exact h₄
  have hbool : ¬ (true ≤ false) := by decide
  have hsum : root + 1 = root ^ 2 := by rw [add_comm, h₂]
  cases x i <;> cases y i <;> simp [hbool, hpoly, hsum]

theorem zetaOver_spectral_identity_charTwo {F : Type*} [Field F] [CharP F 2]
    (root : F) (h : root ^ 2 + root + 1 = 0) (m : ℕ) :
    (zetaOver m : Matrix (Word m) (Word m) F) * diagonal (fun v => root ^ wordWeight v) *
      zetaOver m =
    diagonal (fun v => root ^ (2 * wordWeight v)) * zetaOver m *
      diagonal (fun v => root ^ (2 * wordWeight v)) := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h₂ : 1 + root = root ^ 2 := by linear_combination -h + (root + 1) * hchar
  have h₃ : root ^ 3 = 1 := by linear_combination (root + 1) * h - (root ^ 2 + root + 1) * hchar
  have h₄ : root ^ 4 = root := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, h₃, one_mul, pow_one]
  simpa only [pow_mul] using zetaOver_spectral_identity root h₂ h₄ m

/-- The value of a sum of weight cutoffs can change across consecutive weights
only if the lower weight belongs to the actual cutoff set. -/
theorem threshold_adjacent {F : Type*} [AddCommMonoid F] (K : Finset ℕ) (c : ℕ → F)
    (j : ℕ) (hj : j ∉ K) :
    (∑ k ∈ K, if j ≤ k then c k else 0) =
      ∑ k ∈ K, if j + 1 ≤ k then c k else 0 := by
  apply Finset.sum_congr rfl
  intro k hk
  have hne : j ≠ k := fun h => hj (h.symm ▸ hk)
  have hle : j ≤ k ↔ j + 1 ≤ k := ⟨fun h => Nat.succ_le_of_lt (lt_of_le_of_ne h hne),
    fun h => Nat.le_trans (Nat.le_succ j) h⟩
  simp [hle]

theorem adjacent_matches_force_threshold {F : Type*} [Field F] (α : F)
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (K : Finset ℕ) (c : ℕ → F) (j : ℕ)
    (h₀ : (∑ k ∈ K, if j ≤ k then c k else 0) = α ^ j)
    (h₁ : (∑ k ∈ K, if j + 1 ≤ k then c k else 0) = α ^ (j + 1)) :
    j ∈ K := by
  by_contra hj
  have he := threshold_adjacent K c j hj
  rw [h₀, h₁, pow_succ] at he
  have hh : α ^ j * 1 = α ^ j * α := by simpa only [mul_one] using he
  exact hα₁ ((mul_left_cancel₀ (pow_ne_zero _ hα₀) hh).symm)

/-- An unmatched weight removes at most two adjacent matched pairs. Each
remaining pair requires its own cutoff. -/
theorem thresholdBand_card_bound {F : Type*} [Field F] [DecidableEq F] (α : F)
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (K : Finset ℕ) (c : ℕ → F) (lo hi : ℕ) :
    let bad := (Finset.Icc lo hi).filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
    hi - lo ≤ K.card + 2 * bad.card := by
  classical
  let bad := (Finset.Icc lo hi).filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
  let back := bad.image fun j => j - 1
  have hs : Finset.Ico lo hi ⊆ K ∪ bad ∪ back := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hj0 : j ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hlo, hhi.le⟩
    have hj1 : j + 1 ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    by_cases hb₀ : j ∈ bad
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb₀)
    · by_cases hb₁ : j + 1 ∈ bad
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, hb₁, by omega⟩)
      · have h₀ : (∑ k ∈ K, if j ≤ k then c k else 0) = α ^ j :=
          not_not.mp (fun h => hb₀ (Finset.mem_filter.mpr ⟨hj0, h⟩))
        have h₁ : (∑ k ∈ K, if j + 1 ≤ k then c k else 0) = α ^ (j + 1) :=
          not_not.mp (fun h => hb₁ (Finset.mem_filter.mpr ⟨hj1, h⟩))
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (adjacent_matches_force_threshold α hα₀ hα₁ K c j h₀ h₁))
  have hback : back.card ≤ bad.card := Finset.card_image_le
  have hu : (K ∪ bad).card ≤ K.card + bad.card := Finset.card_union_le _ _
  have ht : (K ∪ bad ∪ back).card ≤ (K ∪ bad).card + back.card := Finset.card_union_le _ _
  have h := Finset.card_le_card hs
  rw [Nat.card_Ico] at h
  change hi - lo ≤ K.card + 2 * bad.card
  omega

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
