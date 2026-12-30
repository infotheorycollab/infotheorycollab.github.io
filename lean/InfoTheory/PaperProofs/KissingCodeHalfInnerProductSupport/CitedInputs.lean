import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Defs

/-!
# Published results assumed as explicit hypotheses

Only Theorem 4(2) and Theorem 4(3) of the paper use these inputs, both taken from

  I. Balla, F. Dräxler, P. Keevash, B. Sudakov, "Equiangular lines and spherical codes in
  Euclidean space", Invent. Math. 211 (2018) 179–212; version read: arXiv:1606.06620.

They are stated in the published generality (codes in `ℝ^n`, `n` arbitrary) as `Prop`s and enter
the paper's theorems as hypotheses; they are never axioms. For each we prove the instance `n = 1`.
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

/-- **[BDKS18, Theorem 3.1].** Let `β ∈ (0,1]` be fixed and `α ∈ [-1,1)`. Then any
`[-1,-β] ∪ {α}`-code in `ℝ^n` has size at most `2(1 + max(α/β, 0)) n + o(n)`. -/
def BDKS_Thm31 : Prop :=
  ∀ α β : ℝ, 0 < β → β ≤ 1 → -1 ≤ α → α < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Set.Icc (-1) (-β) ∪ {α}) C →
      (C.card : ℝ) ≤ (2 * (1 + max (α / β) 0) + ε) * n

/-- **[BDKS18, Theorem 1.4], first statement.** Let `L = [-1,-β] ∪ {α₁,…,α_k}` for some fixed
`β ∈ (0,1]`. Then there is a constant `c_{β,k}` such that any spherical `L`-code in `ℝ^n` has size
at most `c_{β,k} n^k`. (A set `T` with `|T| ≤ k` is a list `α₁,…,α_k` with repetitions.) -/
def BDKS_Thm14 : Prop :=
  ∀ (β : ℝ) (k : ℕ), 0 < β → β ≤ 1 → ∃ c : ℝ, ∀ (n : ℕ) (T : Finset ℝ), T.card ≤ k →
    (∀ a ∈ T, -1 ≤ a ∧ a < 1) →
    ∀ C : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode (Set.Icc (-1) (-β) ∪ ↑T) C →
      (C.card : ℝ) ≤ c * (n : ℝ) ^ k

/-- In `ℝ^1` every set of unit vectors has at most two points. -/
theorem card_le_two_dim_one (C : Finset (EuclideanSpace ℝ (Fin 1)))
    (hC : ∀ x ∈ C, ‖x‖ = 1) : C.card ≤ 2 := by
  classical
  set b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hsub : C ⊆ {b 0, -b 0} := by
    intro x hx
    have h1 := b.sum_repr' x
    have h2 := b.sum_sq_inner_right x
    rw [Fin.sum_univ_one] at h1 h2
    rw [hC x hx] at h2
    have h3 : (⟪b 0, x⟫ - 1) * (⟪b 0, x⟫ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · have e : ⟪b 0, x⟫ = 1 := by linarith
      rw [e, one_smul] at h1; rw [← h1]; simp
    · have e : ⟪b 0, x⟫ = -1 := by linarith
      rw [e, neg_one_smul] at h1; rw [← h1]; simp
  have := Finset.card_insert_le (b 0) {-b 0}
  rw [Finset.card_singleton] at this
  exact (Finset.card_le_card hsub).trans this

/-- Instance `n = 1` of `BDKS_Thm31`: the bound holds in `ℝ^1` for all admissible parameters. -/
theorem BDKS_Thm31_dim_one (α β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε)
    (C : Finset (EuclideanSpace ℝ (Fin 1))) (hC : IsSphCode (Set.Icc (-1) (-β) ∪ {α}) C) :
    (C.card : ℝ) ≤ (2 * (1 + max (α / β) 0) + ε) * (1 : ℕ) := by
  have h := card_le_two_dim_one C hC.1
  have : (C.card : ℝ) ≤ 2 := by exact_mod_cast h
  have : 0 ≤ max (α / β) 0 := le_max_right _ _
  push_cast; nlinarith

/-- Instance `n = 1` of `BDKS_Thm14` with the constant `c = 2`. -/
theorem BDKS_Thm14_dim_one (β : ℝ) (k : ℕ) (T : Finset ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin 1))) (hC : IsSphCode (Set.Icc (-1) (-β) ∪ ↑T) C) :
    (C.card : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) ^ k := by
  have h := card_le_two_dim_one C hC.1
  have : (C.card : ℝ) ≤ 2 := by exact_mod_cast h
  simpa using this

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
