module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Congruence

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
variable {M A Z : Op J} {P : X → Op J}

omit [Nonempty X] in
theorem reverse_triangle [DecidableEq X] {E : Type} [NormedAddCommGroup E] (v : X → E) (i : X) :
    ‖v i‖ - ∑ j ∈ univ.erase i, ‖v j‖ ≤ ‖∑ j, v j‖ := by
  have hh : v i = ∑ j, v j - ∑ j ∈ univ.erase i, v j :=
    (eq_sub_iff_add_eq.mpr (add_sum_erase _ _ (mem_univ _)))
  have ht := norm_sub_le (∑ j, v j) (∑ j ∈ univ.erase i, v j)
  rw [← hh] at ht
  linarith only [ht,norm_sum_le (univ.erase i) v]

theorem sqrt_norm (hM : M.PosSemidef) (u : J → ℂ) :
    ‖WithLp.toLp 2 (CFC.sqrt M *ᵥ u)‖ = √(Q M u) := by
  rw [@norm_eq_sqrt_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec,
    sqrt_adj, ← dotProduct_mulVec, mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hM.nonneg]
  rfl

/-- The sector inequality, expressed for every choice of the maximal
sector. Neither a unit vector nor an explicit cyclic group generator is required. -/
theorem sector_bound [DecidableEq X] (hM : M.PosSemidef)
    (hp : ∀ x, (P x).IsHermitian) (hi : ∀ x, P x * P x = P x)
    (hs : ∑ x, P x = 1) (hc : ∀ x, P x * M * P x = ((Fintype.card X : ℂ)⁻¹) • P x)
    (u : J → ℂ) (i : X) :
    let p x := ‖WithLp.toLp 2 (P x *ᵥ u)‖^2
    (Fintype.card X : ℝ)⁻¹ * (max 0 (√(p i) - ∑ j ∈ univ.erase i, √(p j)))^2 ≤ Q M u := by
  let r : ℝ := (Fintype.card X : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let v x := WithLp.toLp 2 (CFC.sqrt M *ᵥ (P x *ᵥ u))
  have hn x : ‖v x‖ = √r * ‖WithLp.toLp 2 (P x *ᵥ u)‖ := by
    have he : Q M (P x *ᵥ u) = r * ‖WithLp.toLp 2 (P x *ᵥ u)‖^2 := by
      rw [Q, quad, star_mulVec, (hp x).eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        hc, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      rw [@norm_eq_sqrt_re_inner ℂ, sq_sqrt (by exact inner_self_nonneg), EuclideanSpace.inner_toLp_toLp,
        dotProduct_comm (P x *ᵥ u), star_mulVec, (hp x).eq, ← dotProduct_mulVec, mulVec_mulVec, hi]
      rfl
    unfold v
    rw [sqrt_norm hM, he, sqrt_mul hr.le, sqrt_sq (norm_nonneg _)]
  have hv : ∑ x, v x = WithLp.toLp 2 (CFC.sqrt M *ᵥ u) := by
    change (∑ x, (CFC.sqrt M).toEuclideanLin ((P x).toEuclideanLin (WithLp.toLp 2 u))) = _
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, hs]
    change WithLp.toLp 2 (CFC.sqrt M *ᵥ ((1 : Op J) *ᵥ u)) = _
    rw [one_mulVec]
  have hh := reverse_triangle v i
  simp_rw [hv, hn, ← mul_sum, ← mul_sub, sqrt_norm hM] at hh
  dsimp only
  simp_rw [sqrt_sq (norm_nonneg _)]
  have hk := max_le (sqrt_nonneg _) hh
  rw [← mul_zero (√r), ← mul_max_of_nonneg _ _ (sqrt_nonneg _)] at hk
  have ht := pow_le_pow_left₀ (by positivity) hk 2
  rwa [mul_pow, sq_sqrt hr.le, sq_sqrt (Q_nonneg hM u)] at ht

omit [Nonempty X] in
theorem sector_dual_bound (hM : M.PosSemidef) (h : Z ≤ A)
    (hs : ∑ x, P x = 1) (hi : ∀ x, P x * P x = P x)
    (hc : ∀ x, P x * M * P x = ((Fintype.card X : ℂ)⁻¹) • P x)
    (hz : ∀ x, Commute Z (P x)) :
    (Fintype.card X : ℝ)⁻¹ * Z.trace.re ≤ (M * A).trace.re := by
  let c := (Fintype.card X : ℂ)⁻¹
  have he : (Z * M).trace = c * Z.trace := by
    calc
      _ = ∑ x, (Z * P x * M * P x).trace := by
        have ht (x : X) : (Z * P x * M * P x).trace = (Z * P x * M).trace := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (hz x).eq,
            Matrix.mul_assoc Z, hi]
        simp_rw [ht]
        rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hs, mul_one]
      _ = _ := by
        simp_rw [Matrix.mul_assoc Z (P _) M, Matrix.mul_assoc Z, hc, Matrix.mul_smul,
          trace_smul, smul_eq_mul]
        rw [← mul_sum, ← trace_sum, ← Matrix.mul_sum, hs, mul_one]
  have ht := tr_mono hM h
  rw [he, show c = ((Fintype.card X : ℝ)⁻¹ : ℝ) by simp [c], Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, trace_mul_comm A] at ht
  exact ht

theorem anticommuting_dual (hA : A.IsHermitian) (hZ : Z ≤ 1) (h : Z*A = -(A*Z)) :
    Z ≤ NormedSpace.exp (A+A) := by
  let +nondep : NormedAlgebra ℚ (Op J) := NormedAlgebra.restrictScalars ℚ ℂ (Op J)
  have hh : SemiconjBy Z A (-A) := by rw [SemiconjBy, neg_mul, h]
  have ht := hh.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at ht
  have hs : IsSelfAdjoint A := hA
  have hp := sandwich_mono (show (NormedSpace.exp A).IsHermitian from hs.exp) hZ
  rwa [sandwich, ht, sandwich, mul_one, ← NormedSpace.exp_add_of_commute (Commute.refl _)] at hp

def parity (n : ℕ) : Op (Fin (n+1)) := diagonal fun i => (-1 : ℂ)^i.val

def residue (n : ℕ) (a : Fin 3) : Op (Fin (n+1)) :=
  diagonal fun i => if i.val % 3 = a.val then 1 else 0

theorem parity_trace (j : ℕ) : (parity (2*j)).trace = 1 := by
  simp only [parity, trace_diagonal, Fin.sum_univ_eq_sum_range]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, show 2*j+2+1 = 2*j+1+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, pow_succ]
    ring

theorem parity_le_one (n : ℕ) : parity n ≤ 1 := by
  apply Matrix.le_iff.mpr
  rw [parity, ← diagonal_one, diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (1:ℂ) - (-1)^i.val
  rw [sub_nonneg]
  rcases Nat.even_or_odd i.val with h|h
  · simp [h.neg_one_pow]
  · rw [h.neg_one_pow]; exact (neg_nonpos.mpr zero_le_one).trans zero_le_one

theorem parity_anticommuting {n : ℕ} {H : Op (Fin (n+1))}
    (h : ∀ i j : Fin (n+1), H i j ≠ 0 → i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    parity n * H = -(H * parity n) := by
  ext i j
  rw [parity, diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases he : H i j = 0
  · simp [he]
  rcases h i j he with he|he <;> rw [← he, pow_succ] <;> ring

/-- Every real multiple of the spin-x matrix is covered by the nearest-neighbour
hypothesis below, for arbitrary edge weights including zero. -/
theorem spin_lower {j : ℕ} {H M : Op (Fin (2*j+1))} (hM : M.PosSemidef)
    (hH : H.IsHermitian) (h : ∀ i k : Fin (2*j+1), H i k ≠ 0 →
      i.val + 1 = k.val ∨ k.val + 1 = i.val)
    (hc : ∀ x, residue (2*j) x * M * residue (2*j) x = (3:ℂ)⁻¹ • residue (2*j) x) :
    1/3 ≤ (M * NormedSpace.exp (H+H)).trace.re := by
  have hs : ∑ a, residue (2*j) a = 1 := by
    ext i k
    by_cases he : i = k
    · subst k
      let b : Fin 3 := ⟨i.val%3, Nat.mod_lt _ (by omega)⟩
      simp only [Matrix.sum_apply, residue, diagonal_apply_eq, Matrix.one_apply_eq]
      simp [show ∀ x : Fin 3, i.val%3 = x.val ↔ b = x from fun x => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩]
    · simp [Matrix.sum_apply, residue, he]
  have hi (x : Fin 3) : residue (2*j) x * residue (2*j) x = residue (2*j) x := by
    rw [residue, diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have hz (x : Fin 3) : Commute (parity (2*j)) (residue (2*j) x) := by
    rw [Commute, SemiconjBy, parity, residue, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]
  have hh := sector_dual_bound hM (anticommuting_dual hH (parity_le_one _)
    (parity_anticommuting h)) hs hi (by simpa using hc) hz
  simpa [parity_trace, one_div] using hh

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
