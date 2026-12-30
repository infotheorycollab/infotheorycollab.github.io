import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Elim

/-!
# Strassen Rank-1 Rigidity and Small-N Thresholds (Section IV)

This module formalizes:
- Strassen's 7 rank-1 factors `(X_ℓ, Y_ℓ, Z_ℓ)` and the 3-tensor identity over any field `F`,
- **Lemma 2** (Strassen Rank-1 Rigidity) for `span {X_ℓ ⊗ Y_ℓ}` via the `4 × 4` matrix minors,
- The exact unsigned cyclic symmetry (Eq. 10) `Y_ℓ = X_{σ(ℓ)}`, `Z_ℓᵀ = Y_{σ(ℓ)}`, `X_ℓ = Z_{σ(ℓ)}ᵀ`
  with `σ = (2 3 7)(4 6 5)` (0-indexed `(1 2 6)(3 5 4)`), and rank-1 rigidity for
  `span {Y_ℓ ⊗ Z_ℓ}` and `span {Z_ℓ ⊗ X_ℓ}`,
- **Theorem 3(b) upper bound**: the explicit `(N = 9, K = 8)` parity-checked Strassen scheme
  of Wang–Duursma, exact integer syzygy, `M_8 ∉ L_7`, and `K*_F(2,2,2; 9) ≤ 8` for `char F ∉ {2, 3}`,
- Naive `N = 8` upper bound `K*_F(2,2,2; 8) ≤ 8` over every field `F`,
- (Theorem 3(a) and the phase transition are in `Theorem3.lean`.)
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators

section StrassenFactors

variable {F : Type*} [CommRing F]

/-- Strassen's 7 left factors `X_1, ..., X_7 ∈ F^{2×2}` (0-indexed `Fin 7`). -/
def strassenX : Fin 7 → Matrix (Fin 2) (Fin 2) F
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 0; 1, 1]
  | ⟨2, _⟩ => !![1, 0; 0, 0]
  | ⟨3, _⟩ => !![0, 0; 0, 1]
  | ⟨4, _⟩ => !![1, 1; 0, 0]
  | ⟨5, _⟩ => !![-1, 0; 1, 0]
  | ⟨6, _⟩ => !![0, 1; 0, -1]

/-- Strassen's 7 right factors `Y_1, ..., Y_7 ∈ F^{2×2}` (0-indexed `Fin 7`). -/
def strassenY : Fin 7 → Matrix (Fin 2) (Fin 2) F
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![1, 0; 0, 0]
  | ⟨2, _⟩ => !![0, 1; 0, -1]
  | ⟨3, _⟩ => !![-1, 0; 1, 0]
  | ⟨4, _⟩ => !![0, 0; 0, 1]
  | ⟨5, _⟩ => !![1, 1; 0, 0]
  | ⟨6, _⟩ => !![0, 0; 1, 1]

/-- Strassen's 7 output factors `Z_1, ..., Z_7 ∈ F^{2×2}` (0-indexed `Fin 7`). -/
def strassenZ : Fin 7 → Matrix (Fin 2) (Fin 2) F
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 0; 1, -1]
  | ⟨2, _⟩ => !![0, 1; 0, 1]
  | ⟨3, _⟩ => !![1, 0; 1, 0]
  | ⟨4, _⟩ => !![-1, 1; 0, 0]
  | ⟨5, _⟩ => !![0, 0; 0, 1]
  | ⟨6, _⟩ => !![1, 0; 0, 0]

/-- Strassen's 3-tensor identity: `∑_{ℓ=0}^6 (Z_ℓ)_{uw} (X_ℓ ⊗ Y_ℓ) = T_{uw}`. -/
theorem strassen_tensor_identity (u w : Fin 2) :
    ∑ l : Fin 7, (strassenZ (F := F) l u w) • workerTensor (strassenX (F := F) l) (strassenY (F := F) l) =
      targetTensor u w := by
  ext ⟨u', v1⟩ ⟨v2, w'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, workerTensor, targetTensor,
    Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases u <;> fin_cases w <;> fin_cases u' <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases w' <;>
    simp [strassenX, strassenY, strassenZ]

/-- The order-3 permutation `σ = (2 3 7)(4 6 5)` (0-indexed `(1 2 6)(3 5 4)`) on `Fin 7`. -/
def strassenSigma : Equiv.Perm (Fin 7) :=
  { toFun := fun
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨2, by omega⟩
      | ⟨2, _⟩ => ⟨6, by omega⟩
      | ⟨3, _⟩ => ⟨5, by omega⟩
      | ⟨4, _⟩ => ⟨3, by omega⟩
      | ⟨5, _⟩ => ⟨4, by omega⟩
      | ⟨6, _⟩ => ⟨1, by omega⟩
    invFun := fun
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨6, by omega⟩
      | ⟨2, _⟩ => ⟨1, by omega⟩
      | ⟨3, _⟩ => ⟨4, by omega⟩
      | ⟨4, _⟩ => ⟨5, by omega⟩
      | ⟨5, _⟩ => ⟨3, by omega⟩
      | ⟨6, _⟩ => ⟨2, by omega⟩
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }

/-- Exact unsigned cyclic symmetry (Eq. 10):
`Y_ℓ = X_{σ(ℓ)}`, `Z_ℓᵀ = Y_{σ(ℓ)}`, `X_ℓ = Z_{σ(ℓ)}ᵀ` over every commutative ring `F`. -/
theorem strassen_unsigned_cyclic_symmetry (l : Fin 7) :
    strassenY (F := F) l = strassenX (strassenSigma l) ∧
    (strassenZ (F := F) l)ᵀ = strassenY (strassenSigma l) ∧
    strassenX (F := F) l = (strassenZ (strassenSigma l))ᵀ := by
  fin_cases l <;>
  · refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [strassenX, strassenY, strassenZ, strassenSigma]

end StrassenFactors

section Lemma2

variable {F : Type*} [Field F]

/-- A `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` matrix has rank `≤ 1` (is a simple tensor `A ⊗ B`). -/
def IsRankLeOne (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F) : Prop :=
  ∃ (A B : Matrix (Fin 2) (Fin 2) F), M = workerTensor A B

/-- All `2 × 2` minors of a rank-`≤ 1` tensor vanish. -/
lemma isRankLeOne_minor_zero {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F}
    (hM : IsRankLeOne M) (r1 r2 c1 c2 : Fin 2 × Fin 2) :
    M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1 = 0 := by
  rcases hM with ⟨A, B, rfl⟩
  simp only [workerTensor, Matrix.of_apply]
  ring

/-- **Lemma 2** (Strassen Rank-1 Rigidity, `X ⊗ Y` pair): Over an arbitrary field `F`,
if `M = ∑_{ℓ=0}^6 c_ℓ (X_ℓ ⊗ Y_ℓ)` has rank `≤ 1`, then at most one coefficient `c_ℓ` is nonzero
(so if `M ≠ 0`, `M` is a nonzero scalar multiple of a single `X_{ℓ₀} ⊗ Y_{ℓ₀}`). -/
theorem lemma_2_strassen_rigidity_XY (c : Fin 7 → F)
    (hM : IsRankLeOne (∑ l : Fin 7, c l • workerTensor (strassenX (F := F) l) (strassenY (F := F) l))) :
    ∃ l0 : Fin 7, ∀ l : Fin 7, l ≠ l0 → c l = 0 := by
  let M := ∑ l : Fin 7, c l • workerTensor (strassenX (F := F) l) (strassenY (F := F) l)
  -- Explicit entries of `M` matching Eq. (9):
  have h00_00 : M (0,0) (0,0) = c 0 - c 5 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  have h00_01 : M (0,0) (0,1) = c 2 - c 5 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  have h00_10 : M (0,0) (1,0) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h00_11 : M (0,0) (1,1) = c 0 - c 2 + c 4 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  have h01_00 : M (0,1) (0,0) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h01_01 : M (0,1) (0,1) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h01_10 : M (0,1) (1,0) = c 6 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h01_11 : M (0,1) (1,1) = c 4 + c 6 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h10_00 : M (1,0) (0,0) = c 1 + c 5 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h10_01 : M (1,0) (0,1) = c 5 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h10_10 : M (1,0) (1,0) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h10_11 : M (1,0) (1,1) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h11_00 : M (1,1) (0,0) = c 0 + c 1 - c 3 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  have h11_01 : M (1,1) (0,1) = 0 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]
  have h11_10 : M (1,1) (1,0) = c 3 - c 6 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  have h11_11 : M (1,1) (1,1) = c 0 - c 6 := by
    simp [M, Fin.sum_univ_succ, strassenX, strassenY, workerTensor]; ring
  -- Helper for 2×2 minor = 0
  have minor : ∀ r1 r2 c1 c2 : Fin 2 × Fin 2, M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1 = 0 :=
    isRankLeOne_minor_zero hM
  -- Row 2 = (0,1) and Row 3 = (1,0) cannot both be nonzero:
  by_cases hrow2 : c 6 = 0 ∧ c 4 = 0
  · rcases hrow2 with ⟨hc6, hc4⟩
    by_cases hrow3 : c 5 = 0 ∧ c 1 = 0
    · -- Case 1: Row 2 = 0 and Row 3 = 0 (c1 = c4 = c5 = c6 = 0)
      rcases hrow3 with ⟨hc5, hc1⟩
      have m14_23 := minor (0,0) (1,1) (0,1) (1,0)
      rw [h00_01, h11_10, h00_10, h11_01, hc5, hc6] at m14_23
      have hc23 : c 2 = 0 ∨ c 3 = 0 := mul_eq_zero.mp (by linear_combination m14_23)
      rcases hc23 with hc2 | hc3
      · have m14_13 := minor (0,0) (1,1) (0,0) (1,0)
        rw [h00_00, h11_10, h00_10, h11_00, hc5, hc6] at m14_13
        have hc03 : c 0 = 0 ∨ c 3 = 0 := mul_eq_zero.mp (by linear_combination m14_13)
        rcases hc03 with hc0 | hc3
        · refine ⟨3, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc1, hc2, hc4, hc5, hc6] at hl ⊢
        · refine ⟨0, fun l hl => ?_⟩; fin_cases l <;> simp [hc1, hc2, hc3, hc4, hc5, hc6] at hl ⊢
      · have m14_12 := minor (0,0) (1,1) (0,0) (0,1)
        rw [h00_00, h11_01, h00_01, h11_00, hc5, hc1, hc3] at m14_12
        have hc02 : c 0 = 0 ∨ c 2 = 0 := mul_eq_zero.mp (by linear_combination -m14_12)
        rcases hc02 with hc0 | hc2
        · refine ⟨2, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc1, hc3, hc4, hc5, hc6] at hl ⊢
        · refine ⟨0, fun l hl => ?_⟩; fin_cases l <;> simp [hc1, hc2, hc3, hc4, hc5, hc6] at hl ⊢
    · -- Case 3: Row 3 ≠ 0, Row 2 = 0 (c4 = c6 = 0)
      have h3ne : M (1,0) (0,0) ≠ 0 ∨ M (1,0) (0,1) ≠ 0 := by
        rw [h10_00, h10_01]
        by_contra hall; push Not at hall
        exact hrow3 ⟨hall.2, by linear_combination hall.1 - hall.2⟩
      -- Any entry in cols {3,4} of Row 1 or Row 4 must vanish
      have hvan : ∀ r c_col, (c_col = (1,0) ∨ c_col = (1,1)) → M r c_col = 0 := by
        intro r c_col hcol
        rcases h3ne with h30 | h31
        · have m := minor (1,0) r (0,0) c_col
          have hz : M (1,0) c_col = 0 := by rcases hcol with rfl | rfl <;> assumption
          rw [hz, zero_mul, sub_zero] at m
          exact (mul_eq_zero.mp m).resolve_left h30
        · have m := minor (1,0) r (0,1) c_col
          have hz : M (1,0) c_col = 0 := by rcases hcol with rfl | rfl <;> assumption
          rw [hz, zero_mul, sub_zero] at m
          exact (mul_eq_zero.mp m).resolve_left h31
      have hc3 : c 3 = 0 := by
        have := hvan (1,1) (1,0) (Or.inl rfl); rw [h11_10, hc6] at this; linear_combination this
      have hc0 : c 0 = 0 := by
        have := hvan (1,1) (1,1) (Or.inr rfl); rw [h11_11, hc6] at this; linear_combination this
      have hc2 : c 2 = 0 := by
        have := hvan (0,0) (1,1) (Or.inr rfl); rw [h00_11, hc0, hc4] at this; linear_combination -this
      have m14_12 := minor (0,0) (1,1) (0,0) (0,1)
      rw [h00_00, h11_01, h00_01, h11_00, hc0, hc2, hc3] at m14_12
      have hc15 : c 1 = 0 ∨ c 5 = 0 := mul_eq_zero.mp (by linear_combination m14_12)
      rcases hc15 with hc1 | hc5
      · refine ⟨5, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc1, hc2, hc3, hc4, hc6] at hl ⊢
      · refine ⟨1, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc2, hc3, hc4, hc5, hc6] at hl ⊢
  · -- Case 2: Row 2 ≠ 0, so Row 3 = 0 (c1 = c5 = 0)
    have h2ne : M (0,1) (1,0) ≠ 0 ∨ M (0,1) (1,1) ≠ 0 := by
      rw [h01_10, h01_11]
      by_contra hall; push Not at hall
      exact hrow2 ⟨hall.1, by linear_combination hall.2 - hall.1⟩
    have hvan : ∀ r c_col, (c_col = (0,0) ∨ c_col = (0,1)) → M r c_col = 0 := by
      intro r c_col hcol
      rcases h2ne with h20 | h21
      · have m := minor (0,1) r (1,0) c_col
        have hz : M (0,1) c_col = 0 := by rcases hcol with rfl | rfl <;> assumption
        rw [hz, zero_mul, sub_zero] at m
        exact (mul_eq_zero.mp m).resolve_left h20
      · have m := minor (0,1) r (1,1) c_col
        have hz : M (0,1) c_col = 0 := by rcases hcol with rfl | rfl <;> assumption
        rw [hz, zero_mul, sub_zero] at m
        exact (mul_eq_zero.mp m).resolve_left h21
    have hc5 : c 5 = 0 := by
      have := hvan (1,0) (0,1) (Or.inr rfl); rwa [h10_01] at this
    have hc1 : c 1 = 0 := by
      have := hvan (1,0) (0,0) (Or.inl rfl); rw [h10_00, hc5] at this; linear_combination this
    have hc0 : c 0 = 0 := by
      have := hvan (0,0) (0,0) (Or.inl rfl); rw [h00_00, hc5] at this; linear_combination this
    have hc2 : c 2 = 0 := by
      have := hvan (0,0) (0,1) (Or.inr rfl); rw [h00_01, hc5] at this; linear_combination this
    have hc3 : c 3 = 0 := by
      have := hvan (1,1) (0,0) (Or.inl rfl); rw [h11_00, hc0, hc1] at this; linear_combination -this
    have m12_34 := minor (0,0) (0,1) (1,0) (1,1)
    rw [h00_10, h01_11, h00_11, h01_10, hc0, hc2] at m12_34
    have hc46 : c 4 = 0 ∨ c 6 = 0 := mul_eq_zero.mp (by linear_combination -m12_34)
    rcases hc46 with hc4 | hc6
    · refine ⟨6, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc1, hc2, hc3, hc4, hc5] at hl ⊢
    · refine ⟨4, fun l hl => ?_⟩; fin_cases l <;> simp [hc0, hc1, hc2, hc3, hc5, hc6] at hl ⊢

/-- **Lemma 2** (Strassen Rank-1 Rigidity, `Y ⊗ Z` pair): via unsigned cyclic symmetry (Eq. 10). -/
theorem lemma_2_strassen_rigidity_YZ (c : Fin 7 → F)
    (hM : IsRankLeOne (∑ l : Fin 7, c l • workerTensor (strassenY (F := F) l) (strassenZ (F := F) l))) :
    ∃ l0 : Fin 7, ∀ l : Fin 7, l ≠ l0 → c l = 0 := by
  rcases hM with ⟨A, B, hAB⟩
  have hM' : IsRankLeOne (∑ k : Fin 7, c (strassenSigma.symm k) • workerTensor (strassenX (F := F) k) (strassenY (F := F) k)) := by
    refine ⟨A, Bᵀ, ?_⟩
    rw [← Equiv.sum_comp strassenSigma]
    ext ⟨u, v1⟩ ⟨v2, w⟩
    have h0 := congr_fun (congr_fun hAB (u, v1)) (w, v2)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, workerTensor, Matrix.of_apply,
      Matrix.transpose_apply] at h0 ⊢
    rw [← h0]
    apply Finset.sum_congr rfl; intro l _
    have hsym := strassen_unsigned_cyclic_symmetry (F := F) l
    simp only [Equiv.symm_apply_apply, ← hsym.1, ← hsym.2.1, Matrix.transpose_apply]
  obtain ⟨k0, hk0⟩ := lemma_2_strassen_rigidity_XY (fun k => c (strassenSigma.symm k)) hM'
  refine ⟨strassenSigma.symm k0, fun l hl => ?_⟩
  have hne : strassenSigma l ≠ k0 := fun h => hl (by rw [← h, Equiv.symm_apply_apply])
  simpa using hk0 (strassenSigma l) hne

/-- **Lemma 2** (Strassen Rank-1 Rigidity, `Z ⊗ X` pair): via unsigned cyclic symmetry (Eq. 10). -/
theorem lemma_2_strassen_rigidity_ZX (c : Fin 7 → F)
    (hM : IsRankLeOne (∑ l : Fin 7, c l • workerTensor (strassenZ (F := F) l) (strassenX (F := F) l))) :
    ∃ l0 : Fin 7, ∀ l : Fin 7, l ≠ l0 → c l = 0 := by
  rcases hM with ⟨A, B, hAB⟩
  have hM' : IsRankLeOne (∑ k : Fin 7, c (strassenSigma k) • workerTensor (strassenX (F := F) k) (strassenY (F := F) k)) := by
    refine ⟨Aᵀ, B, ?_⟩
    have hsig3 : ∀ l : Fin 7, strassenSigma (strassenSigma (strassenSigma l)) = l := by
      intro l; fin_cases l <;> rfl
    rw [← Equiv.sum_comp strassenSigma.symm]
    ext ⟨u, v1⟩ ⟨v2, w⟩
    have h0 := congr_fun (congr_fun hAB (v1, u)) (v2, w)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, workerTensor, Matrix.of_apply,
      Matrix.transpose_apply] at h0 ⊢
    rw [← h0]
    apply Finset.sum_congr rfl; intro l _
    have h1 := (strassen_unsigned_cyclic_symmetry (F := F) l).2.2
    have h2 := (strassen_unsigned_cyclic_symmetry (F := F) (strassenSigma l)).2.1
    have h3 : strassenSigma (strassenSigma.symm l) = l := Equiv.apply_symm_apply _ l
    have hsym_prev : strassenX (F := F) (strassenSigma.symm l) = (strassenZ l)ᵀ ∧
        strassenY (F := F) (strassenSigma.symm l) = strassenX l := by
      have ha := strassen_unsigned_cyclic_symmetry (F := F) (strassenSigma.symm l)
      rw [h3] at ha
      exact ⟨ha.2.2, ha.1⟩
    simp only [h3, hsym_prev.1, hsym_prev.2, Matrix.transpose_apply]
  obtain ⟨k0, hk0⟩ := lemma_2_strassen_rigidity_XY (fun k => c (strassenSigma k)) hM'
  refine ⟨strassenSigma k0, fun l hl => ?_⟩
  have hne : strassenSigma.symm l ≠ k0 := fun h => hl (by rw [← h, Equiv.apply_symm_apply])
  simpa using hk0 (strassenSigma.symm l) hne

end Lemma2

section Theorem3

variable {F : Type*} [Field F]

/-- Naive 8-worker scheme for `(2, 2, 2)`: the 8 elementary block products `E_{uv} ⊗ E'_{vw}`. -/
def naiveScheme222 : LinearCodedScheme F 2 2 2 8 where
  X j := Matrix.single ⟨j.val / 4, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ 1
  Y j := Matrix.single ⟨(j.val / 2) % 2, by omega⟩ ⟨j.val % 2, by omega⟩ 1

theorem naiveScheme222_hasRecoveryThreshold :
    (naiveScheme222 (F := F)).HasRecoveryThreshold 8 := by
  refine ⟨le_rfl, fun T hT => ?_⟩
  have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
  rw [hTuniv, targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  change targetTensor (F := F) (p2 := 2) u w ∈ (naiveScheme222 (F := F)).subsetSpan Finset.univ
  rw [(naiveScheme222 (F := F)).mem_subsetSpan_iff]
  refine ⟨fun j => if j.val / 4 = u.val ∧ j.val % 2 = w.val then 1 else 0, ?_⟩
  ext ⟨u', v1⟩ ⟨v2, w'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LinearCodedScheme.tensor,
    workerTensor, naiveScheme222, targetTensor, Matrix.of_apply, Fin.sum_univ_eight]
  fin_cases u <;> fin_cases w <;> fin_cases u' <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases w' <;>
    simp [Matrix.single]

/-- Over every field `F`, `K*_F(2, 2, 2; 8) ≤ 8`. -/
theorem optThresholdFinite_222_eight_le : optThresholdFinite F 2 2 2 8 ≤ 8 :=
  optThresholdFinite_le_of_scheme naiveScheme222 naiveScheme222_hasRecoveryThreshold

/-- The 9-worker parity-checked Strassen scheme of Wang–Duursma (Theorem 3(b)):
workers 0..6 are Strassen's `M_1..M_7`, worker 7 is `M_8 = (0,1,0,1) ⊗ (0,0,2,1)`,
worker 8 is `M_9 = (1,0,1,0) ⊗ (2,1,0,0)`. -/
def wangDuursmaScheme : LinearCodedScheme F 2 2 2 9 where
  X
    | ⟨0, _⟩ => strassenX 0
    | ⟨1, _⟩ => strassenX 1
    | ⟨2, _⟩ => strassenX 2
    | ⟨3, _⟩ => strassenX 3
    | ⟨4, _⟩ => strassenX 4
    | ⟨5, _⟩ => strassenX 5
    | ⟨6, _⟩ => strassenX 6
    | ⟨7, _⟩ => !![0, 1; 0, 1]
    | ⟨8, _⟩ => !![1, 0; 1, 0]
  Y
    | ⟨0, _⟩ => strassenY 0
    | ⟨1, _⟩ => strassenY 1
    | ⟨2, _⟩ => strassenY 2
    | ⟨3, _⟩ => strassenY 3
    | ⟨4, _⟩ => strassenY 4
    | ⟨5, _⟩ => strassenY 5
    | ⟨6, _⟩ => strassenY 6
    | ⟨7, _⟩ => !![0, 0; 2, 1]
    | ⟨8, _⟩ => !![2, 1; 0, 0]

/-- The exact integer syzygy coefficients `(3, 1, 2, 4, -1, 1, 2, -1, -1)`. -/
def wdSyzygyCoeff : Fin 9 → F
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => -1
  | ⟨8, _⟩ => -1

/-- Exact integer syzygy:
`3 M_1 + M_2 + 2 M_3 + 4 M_4 - M_5 + M_6 + 2 M_7 - M_8 - M_9 = 0` over every field `F`. -/
theorem wangDuursma_syzygy :
    ∑ j : Fin 9, wdSyzygyCoeff (F := F) j • (wangDuursmaScheme (F := F)).tensor j = 0 := by
  ext ⟨u, v1⟩ ⟨v2, w⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    LinearCodedScheme.tensor, workerTensor, Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  fin_cases u <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases w <;>
    (simp [wdSyzygyCoeff, wangDuursmaScheme, strassenX, strassenY]; try ring)

/-- **Theorem 3(b) (Upper bound)**: Over every field `F` with `char(F) ∉ {2, 3}`
(equivalently `(2 : F) ≠ 0` and `(3 : F) ≠ 0`), the 9-worker parity-checked Strassen scheme
achieves recovery threshold `K = 8`, so `K*_F(2, 2, 2; 9) ≤ 8`. -/
theorem theorem_3b_wangDuursma_hasRecoveryThreshold (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (wangDuursmaScheme (F := F)).HasRecoveryThreshold 8 := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hcoeff_ne : ∀ j : Fin 9, wdSyzygyCoeff (F := F) j ≠ 0 := by
    intro j; fin_cases j <;> simp [wdSyzygyCoeff, h2, h3, h4]
  refine ⟨by omega, fun T hT => ?_⟩
  -- Since `|T| = 8` in `Fin 9`, there is a unique missing worker `j0 ∉ T`, and
  -- `M_{j0} = - (wdSyzygyCoeff j0)⁻¹ • ∑_{j ∈ T} wdSyzygyCoeff j • M_j ∈ subsetSpan T`.
  have hall_in : ∀ j : Fin 9, (wangDuursmaScheme (F := F)).tensor j ∈
      (wangDuursmaScheme (F := F)).subsetSpan T := by
    intro j
    by_cases hj : j ∈ T
    · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · -- `T = Finset.univ.erase j`
      have hTeq : T = Finset.univ.erase j := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hx), Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, hT]
      have hsyz := wangDuursma_syzygy (F := F)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hTeq] at hsyz
      have hMj : (wangDuursmaScheme (F := F)).tensor j =
          (-(wdSyzygyCoeff (F := F) j)⁻¹) •
            ∑ x ∈ T, wdSyzygyCoeff (F := F) x • (wangDuursmaScheme (F := F)).tensor x := by
        have h1 : wdSyzygyCoeff (F := F) j • (wangDuursmaScheme (F := F)).tensor j =
            -(∑ x ∈ T, wdSyzygyCoeff (F := F) x • (wangDuursmaScheme (F := F)).tensor x) :=
          eq_neg_of_add_eq_zero_left hsyz
        calc (wangDuursmaScheme (F := F)).tensor j
            = ((wdSyzygyCoeff (F := F) j)⁻¹ * wdSyzygyCoeff (F := F) j) •
                (wangDuursmaScheme (F := F)).tensor j := by
              rw [inv_mul_cancel₀ (hcoeff_ne j), one_smul]
          _ = (wdSyzygyCoeff (F := F) j)⁻¹ •
                (wdSyzygyCoeff (F := F) j • (wangDuursmaScheme (F := F)).tensor j) := by
              rw [mul_smul]
          _ = (wdSyzygyCoeff (F := F) j)⁻¹ •
                (-(∑ x ∈ T, wdSyzygyCoeff (F := F) x • (wangDuursmaScheme (F := F)).tensor x)) := by
              rw [h1]
          _ = (-(wdSyzygyCoeff (F := F) j)⁻¹) •
                ∑ x ∈ T, wdSyzygyCoeff (F := F) x • (wangDuursmaScheme (F := F)).tensor x := by
              rw [smul_neg, neg_smul]
      rw [hMj]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩))
  -- Now `targetSubspace ≤ subsetSpan T` via Strassen's identity on workers 0..6.
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  change targetTensor (F := F) (p2 := 2) u w ∈ (wangDuursmaScheme (F := F)).subsetSpan T
  rw [← strassen_tensor_identity (F := F) u w]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  have hten : workerTensor (strassenX (F := F) l) (strassenY l) =
      (wangDuursmaScheme (F := F)).tensor ⟨l.val, by omega⟩ := by
    fin_cases l <;> rfl
  rw [hten]
  exact hall_in ⟨l.val, by omega⟩

theorem theorem_3b_optThresholdFinite_nine_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    optThresholdFinite F 2 2 2 9 ≤ 8 :=
  optThresholdFinite_le_of_scheme wangDuursmaScheme
    (theorem_3b_wangDuursma_hasRecoveryThreshold h2 h3)

end Theorem3

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
