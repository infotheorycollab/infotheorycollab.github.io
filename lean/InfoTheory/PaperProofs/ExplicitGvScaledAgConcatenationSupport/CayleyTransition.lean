import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk
import Lean.Util.CollectAxioms

/-! The Cayley matrix used by the moment bound is a symmetric Markov matrix. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem sum_zmod_index_indicator {N₀ : ℕ} (hN₀ : 0 < N₀) (z : ZMod N₀) :
    ∑ y : Fin N₀, (if (y.val : ZMod N₀) = z then (1 : ℝ) else 0) = 1 := by
  letI : NeZero N₀ := ⟨hN₀.ne'⟩
  let y₀ : Fin N₀ := ⟨z.val, ZMod.val_lt z⟩
  have hEq (y : Fin N₀) : (y.val : ZMod N₀) = z ↔ y = y₀ := by
    constructor
    · intro h
      apply Fin.ext
      have hVal := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt y.isLt] at hVal
      exact hVal
    · intro h
      subst y
      exact ZMod.natCast_zmod_val z
  simp_rw [hEq]
  simp

/-- The normalized symmetric Cayley transition has row sums one and
nonnegative entries, including the case of repeated steps and loops. -/
theorem cayleyMatrix_markov {N₀ ℓ : ℕ} (hN₀ : 0 < N₀) (hℓ : 0 < ℓ) (gs : Fin ℓ → Fin N₀) :
    let P := cayleyMatrix N₀ ℓ gs
    P.transpose = P ∧ (∀ x, ∑ y : Fin N₀, P x y = 1) ∧ ∀ x y, 0 ≤ P x y := by
  intro P
  constructor
  · ext x y
    simp only [P, Matrix.transpose_apply, cayleyMatrix]
    congr 1
    apply sum_congr rfl
    intro j _
    let a : ZMod N₀ := x.val
    let b : ZMod N₀ := y.val
    let g : ZMod N₀ := (gs j).val
    have hAdd : a = b + g ↔ b = a - g := by
      constructor
      · intro h; rw [h, add_sub_cancel_right]
      · intro h; rw [h, sub_add_cancel]
    have hSub : a = b - g ↔ b = a + g := by
      constructor
      · intro h; rw [h, sub_add_cancel]
      · intro h; rw [h, add_sub_cancel_right]
    change (if a = b + g then (1 : ℝ) else 0) + (if a = b - g then 1 else 0) =
      (if b = a + g then 1 else 0) + (if b = a - g then 1 else 0)
    simp only [hAdd, hSub, add_comm]
  · constructor
    · intro x
      simp only [P, cayleyMatrix]
      rw [← mul_sum, sum_comm]
      simp_rw [sum_add_distrib, sum_zmod_index_indicator hN₀]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
      field_simp [hℓR.ne']
      <;> ring
    · intro x y
      unfold P cayleyMatrix
      apply mul_nonneg (by positivity)
      apply sum_nonneg
      intro j _
      split_ifs <;> norm_num

/-- The existence and Fourier bounds give a symmetric stochastic transition
with the required spectral contraction. -/
theorem exists_cayleyMarkov_spectral {N₀ ℓ : ℕ} (hN₀ : 2 ≤ N₀) (hℓ : 0 < ℓ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hSize : 2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 < (ℓ : ℝ)) :
    ∃ gs : Fin ℓ → Fin N₀,
      let P := cayleyMatrix N₀ ℓ gs
      P.transpose = P ∧ (∀ x, ∑ y : Fin N₀, P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
      ∀ v : Fin N₀ → ℝ, (∑ x : Fin N₀, v x = 0) →
        ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2 := by
  obtain ⟨gs, hEigs⟩ := lemma5_cayley_build_eigs hN₀ hlam0 hlam1 hSize
  obtain ⟨hSym, hRow, hNonneg⟩ := cayleyMatrix_markov (zero_lt_two.trans_le hN₀) hℓ gs
  exact ⟨gs, hSym, hRow, hNonneg, cayleyMatrix_spectral_bound hN₀ hℓ gs hlam0.le
    (fun j hj => (hEigs j hj).le)⟩

/-- The next strictly larger power of two loses at most one factor of two,
including the case when the threshold is itself a power of two. -/
theorem exists_powerTwo_between {D : ℝ} (hD : 1 ≤ D) :
    ∃ e : ℕ, D < ((2 : ℕ) ^ e : ℝ) ∧ ((2 : ℕ) ^ e : ℝ) ≤ 2 * D := by
  let d := ⌊D⌋₊
  have hd : 1 ≤ d := (Nat.le_floor_iff (zero_le_one.trans hD)).mpr (by simpa using hD)
  let e := Nat.log 2 d
  have hLower : d < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) d
  have hUpper : 2 ^ e ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hLowerReal : (d : ℝ) + 1 ≤ ((2 : ℕ) ^ (e + 1) : ℝ) := by exact_mod_cast hLower
  have hUpperReal : ((2 : ℕ) ^ e : ℝ) ≤ D := by
    exact (by exact_mod_cast hUpper : ((2 : ℕ) ^ e : ℝ) ≤ d).trans (Nat.floor_le (zero_le_one.trans hD))
  refine ⟨e + 1, (Nat.lt_floor_add_one D).trans_le hLowerReal, ?_⟩
  push_cast at hUpperReal ⊢
  rw [pow_succ]
  nlinarith only [hUpperReal]

/-- The symmetrized generator count is an exact power of two and meets the
spectral threshold with the printed degree bound. -/
theorem exists_cayley_degree {N₀ : ℕ} (hN₀ : 2 ≤ N₀) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ e : ℕ, let ℓ := (2 : ℕ) ^ e
      2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 < (ℓ : ℝ) ∧
      (2 * ℓ : ℝ) ≤ 8 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 ∧ 2 * ℓ = (2 : ℕ) ^ (e + 1) := by
  let D := 2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2
  have hN : (2 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hLog : 1 / 2 ≤ Real.log (4 * (N₀ : ℝ)) := by
    have hBase : (2 : ℝ) ≤ 4 * N₀ := by linarith only [hN]
    have hInv : (4 * (N₀ : ℝ))⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hBase
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 4 * (N₀ : ℝ) by linarith only [hN])
    linarith only [h, hInv]
  have hD : 1 ≤ D := by
    apply (le_div_iff₀ (pow_pos hlam0 2)).mpr
    have hsq : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
    nlinarith only [hLog, hsq]
  obtain ⟨e, hLow, hHi⟩ := exists_powerTwo_between hD
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hLow
  · have h2 : (2 : ℝ) * ((2 : ℕ) ^ e : ℝ) ≤ 2 * (2 * D) := mul_le_mul_of_nonneg_left hHi (by norm_num)
    dsimp only [D] at h2
    have h3 : 2 * (2 * (2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2)) =
        8 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 := by ring
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2.trans_eq h3
  · rw [pow_succ, Nat.mul_comm]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyMatrix_markov, ``exists_cayleyMarkov_spectral,
      ``exists_powerTwo_between, ``exists_cayley_degree] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
