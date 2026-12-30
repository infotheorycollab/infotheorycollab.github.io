import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyTransition

/-! The prescribed Cayley degree and the strict norm bound in Lemma 5. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A degree below twice the threshold is the first power of two exceeding it. -/
private theorem powerTwo_least {D : ℝ} {e : ℕ} (hupper : (2 : ℝ) ^ e ≤ 2 * D)
    (j : ℕ) (hj : D < (2 : ℝ) ^ j) : e ≤ j := by
  by_contra! hlt
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hlt)
  rw [pow_succ] at hpow
  linarith only [hpow, hupper, hj]

/-- At the least admissible power-of-two half-degree, the symmetric Markov
matrix admits a uniform norm bound strictly below the requested threshold. -/
theorem cayley_least_degree_strict_spectral {N₀ : ℕ} (hN : 15 ≤ N₀) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let D := 2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2
    ∃ e : ℕ, D < (2 : ℝ) ^ e ∧ (∀ j : ℕ, D < (2 : ℝ) ^ j → e ≤ j) ∧
      ∃ gs : Fin ((2 : ℕ) ^ e) → Fin N₀,
        let P := cayleyMatrix N₀ ((2 : ℕ) ^ e) gs
        P.transpose = P ∧ (∀ x, ∑ y : Fin N₀, P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ σ < lam ∧
          ∀ v : Fin N₀ → ℝ, (∑ x : Fin N₀, v x = 0) →
            ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ σ ^ 2 * ∑ x : Fin N₀, (v x) ^ 2 := by
  intro D
  have hN2 : 2 ≤ N₀ := by omega
  obtain ⟨e, hlow, hhigh, _⟩ := exists_cayley_degree hN2 hlam0 hlam1
  have he_lo : D < (2 : ℝ) ^ e := by simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using hlow
  have he_hi : (2 : ℝ) ^ e ≤ 2 * D := by
    simp only [D, Nat.cast_pow, Nat.cast_ofNat] at hhigh ⊢
    linarith only [hhigh, show 8 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 =
      4 * (2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2) by ring]
  have hℓ : 0 < (2 : ℕ) ^ e := by positivity
  obtain ⟨gs, heig⟩ := lemma5_cayley_build_eigs hN2 hlam0 hlam1 hlow
  obtain ⟨hSym, hRow, hNonneg⟩ := cayleyMatrix_markov (by omega : 0 < N₀) hℓ gs
  have hIcc : (Icc 1 (N₀ - 1)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun j => |cayleyEig N₀ (2 ^ e) gs j|) hIcc
  have hσ := abs_nonneg (cayleyEig N₀ (2 ^ e) gs j)
  exact ⟨e, he_lo, powerTwo_least he_hi, gs, hSym, hRow, hNonneg, _, hσ, heig j hj,
    cayleyMatrix_spectral_bound hN2 hℓ gs hσ hmax⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``cayley_least_degree_strict_spectral
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for cayley_least_degree_strict_spectral: {axioms}"
