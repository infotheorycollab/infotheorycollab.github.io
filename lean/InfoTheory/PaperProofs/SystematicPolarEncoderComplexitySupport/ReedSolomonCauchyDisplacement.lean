import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCyclicFourier
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact circulant and displacement identities for the systematic Reed–Solomon map. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem cyclic_cast_nonzero {F : Type*} [Field F] {k : ℕ}
    (h : ((2 * k : ℕ) : F) ≠ 0) : (2 : F) ≠ 0 ∧ (k : F) ≠ 0 := by
  exact mul_ne_zero_iff.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h)

private theorem reedSolomon_ratio_pow {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (a b : Fin k) :
    ((ξ * (ξ ^ 2) ^ a.val) / (ξ ^ 2) ^ b.val) ^ k = -1 := by
  have hω := reedSolomon_primitive_square hk hξ
  rw [div_pow, mul_pow, reedSolomon_root_half hk hξ, cyclic_root_power_period hω,
    cyclic_root_power_period hω, mul_one, div_one]

private theorem reedSolomon_ratio_ne_one {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0) (a b : Fin k) :
    (ξ * (ξ ^ 2) ^ a.val) / (ξ ^ 2) ^ b.val ≠ 1 := by
  intro h
  have he := reedSolomon_ratio_pow hk hξ a b
  rw [h, one_pow] at he
  exact (cyclic_cast_nonzero hChar).1 (by linear_combination he)

theorem reedSolomon_cyclic_points_disjoint {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0)
    (a b : Fin k) : ξ * (ξ ^ 2) ^ a.val ≠ (ξ ^ 2) ^ b.val := by
  have hb : (ξ ^ 2) ^ b.val ≠ 0 := pow_ne_zero _ ((reedSolomon_primitive_square hk hξ).ne_zero hk.ne')
  intro he
  exact reedSolomon_ratio_ne_one hk hξ hChar a b ((div_eq_one_iff_eq hb).mpr he)

/-- The geometric-series form of the parity entry. -/
theorem reedSolomon_cyclic_cauchy_ratio {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0)
    (a b : Fin k) :
    reedSolomonCyclicMap k ξ a b =
      (-2 : F) / ((k : F) * ((ξ * (ξ ^ 2) ^ a.val) / (ξ ^ 2) ^ b.val - 1)) := by
  classical
  let ω := ξ ^ 2
  let z := (ξ * ω ^ a.val) / ω ^ b.val
  have hω := reedSolomon_primitive_square hk hξ
  have hK := (cyclic_cast_nonzero hChar).2
  have hz : z ≠ 1 := reedSolomon_ratio_ne_one hk hξ hChar a b
  have hp : z ^ k = -1 := reedSolomon_ratio_pow hk hξ a b
  have hSum : (∑ j : Fin k, z ^ j.val) = (-2 : F) / (z - 1) := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hz, hp]
    ring
  unfold reedSolomonCyclicMap
  rw [cyclicEvaluationMatrix_inv hω hK, Matrix.mul_apply]
  calc
    _ = (∑ j : Fin k, z ^ j.val) / (k : F) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [z, ω, Matrix.mul_diagonal, cyclicEvaluationMatrix, cyclicInterpolationMatrix,
        div_eq_mul_inv, mul_pow]
      ring
    _ = _ := by
      rw [hSum, div_div, mul_comm (z - 1)]

/-- The printed Cauchy formula uses the actual even and odd evaluation points. -/
theorem reedSolomon_cyclic_cauchy_entry {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0)
    (a b : Fin k) :
    reedSolomonCyclicMap k ξ a b =
      (-2 : F) * (ξ ^ 2) ^ b.val / ((k : F) * (ξ * (ξ ^ 2) ^ a.val - (ξ ^ 2) ^ b.val)) := by
  let ω := ξ ^ 2
  have hb : ω ^ b.val ≠ 0 :=
    pow_ne_zero _ ((reedSolomon_primitive_square hk hξ).ne_zero hk.ne')
  have hK := (cyclic_cast_nonzero hChar).2
  have hd : ξ * ω ^ a.val - ω ^ b.val ≠ 0 :=
    sub_ne_zero.mpr (reedSolomon_cyclic_points_disjoint hk hξ hChar a b)
  have hRatio : (ξ * ω ^ a.val) / ω ^ b.val - 1 = (ξ * ω ^ a.val - ω ^ b.val) / ω ^ b.val := by
    field_simp [hb]
  rw [reedSolomon_cyclic_cauchy_ratio hk hξ hChar]
  change (-2 : F) / ((k : F) * ((ξ * ω ^ a.val) / ω ^ b.val - 1)) =
    (-2 : F) * ω ^ b.val / ((k : F) * (ξ * ω ^ a.val - ω ^ b.val))
  rw [hRatio]
  field_simp [hK, hb, hd]

theorem reedSolomon_cyclic_cauchy_circulant {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0)
    (a b : Fin k) :
    reedSolomonCyclicMap k ξ a b =
      (-2 : F) / ((k : F) * (ξ ^ (2 * ((a.val : ℤ) - b.val) + 1) - 1)) := by
  rw [reedSolomon_cyclic_cauchy_ratio hk hξ hChar]
  have hExp : 2 * ((a.val : ℤ) - b.val) + 1 =
      ((2 * a.val + 1 : ℕ) : ℤ) - ((2 * b.val : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hExp, zpow_sub₀ (hξ.ne_zero (Nat.mul_pos (by decide : 0 < 2) hk).ne'),
    zpow_natCast, zpow_natCast, pow_add, pow_one, pow_mul, pow_mul]
  ring

/-- The Sylvester displacement is the outer product of a fixed column
and the vector of even evaluation points. -/
theorem reedSolomon_cyclic_displacement {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0) :
    let Ω := Matrix.diagonal (fun j : Fin k => (ξ ^ 2) ^ j.val)
    let T := reedSolomonCyclicMap k ξ
    ξ • (Ω * T) - T * Ω = fun _ b => ((-2 : F) / (k : F)) * (ξ ^ 2) ^ b.val := by
  classical
  dsimp only
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [reedSolomon_cyclic_cauchy_entry hk hξ hChar]
  have hK := (cyclic_cast_nonzero hChar).2
  have hd := sub_ne_zero.mpr (reedSolomon_cyclic_points_disjoint hk hξ hChar a b)
  field_simp [hK, hd]
  ring

/-- The displacement has rank exactly one, since its two factors are nonzero. -/
theorem reedSolomon_cyclic_displacement_rank {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0) :
    let Ω := Matrix.diagonal (fun j : Fin k => (ξ ^ 2) ^ j.val)
    let T := reedSolomonCyclicMap k ξ
    (ξ • (Ω * T) - T * Ω).rank = 1 := by
  classical
  let Ω := Matrix.diagonal (fun j : Fin k => (ξ ^ 2) ^ j.val)
  let T := reedSolomonCyclicMap k ξ
  let A : Matrix (Fin k) (Fin k) F := Matrix.vecMulVec
    (fun _ : Fin k => (-2 : F) / (k : F)) (fun j : Fin k => (ξ ^ 2) ^ j.val)
  have hA : ξ • (Ω * T) - T * Ω = A := reedSolomon_cyclic_displacement hk hξ hChar
  change (ξ • (Ω * T) - T * Ω).rank = 1
  rw [hA]
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  by_contra! h
  change A.rank < 1 at h
  have h0 : A.rank = 0 := by omega
  have hRange : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  let j : Fin k := ⟨0,hk⟩
  have he : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1,rfl⟩
  rw [hRange] at he
  have hEntry := congrFun ((Submodule.mem_bot F).mp he) j
  have hNonzero : (-2 : F) / (k : F) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (cyclic_cast_nonzero hChar).1) (cyclic_cast_nonzero hChar).2
  apply hNonzero
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, A, Matrix.vecMulVec_apply,
    j, pow_zero, mul_one, Pi.zero_apply] using hEntry

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
