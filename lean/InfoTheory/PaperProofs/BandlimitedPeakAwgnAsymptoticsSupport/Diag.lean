import Mathlib

/-! # Diagonalizing a covariance matrix; cubic bound for the logarithm -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open Finset Matrix

lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  set f : ℝ → ℝ := fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) with hf
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (x ^ 3 / (1 + x)) x := fun x hx => by
    have hp : (1 + x) ≠ 0 := by linarith
    have h1 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)
    have h2 := ((hasDerivAt_id x).const_add 1).log hp
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      rw [(hd x hx'.le).deriv]; positivity
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [hf] at h
  norm_num at h
  linarith

/-- Orthonormal diagonalization of a second-moment matrix `K`, in coordinates. -/
lemma exists_diag {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    ∃ V : Fin n → Fin n → ℝ, (∀ i i', ∑ k, V i k * V i' k = if i = i' then 1 else 0) ∧
      (∀ i, 0 ≤ ∑ k, ∑ l, V i k * V i l * K k l) ∧
      ∑ i, ∑ k, ∑ l, V i k * V i l * K k l = ∑ k, K k k ∧
      ∑ i, (∑ k, ∑ l, V i k * V i l * K k l) ^ 2 = ∑ k, ∑ l, K k l ^ 2 := by
  classical
  have hH := hK.isHermitian
  set b := hH.eigenvectorBasis with hb
  have hort : ∀ i i', ∑ k, b i k * b i' k = if i = i' then 1 else 0 := fun i i' => by
    have h := (orthonormal_iff_ite.1 b.orthonormal) i i'
    rw [PiLp.inner_apply] at h
    rw [← h]
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  have hmul : ∀ i k, ∑ l, K k l * b i l = hH.eigenvalues i * b i k := fun i k => by
    have h := congrFun (hH.mulVec_eigenvectorBasis i) k
    simpa [Matrix.mulVec, dotProduct] using h
  have hquad : ∀ i, ∑ k, ∑ l, b i k * b i l * K k l = hH.eigenvalues i := fun i => by
    have h1 : ∀ k, ∑ l, b i k * b i l * K k l = hH.eigenvalues i * (b i k * b i k) := fun k => by
      have : ∑ l, b i k * b i l * K k l = b i k * ∑ l, K k l * b i l := by
        rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
      rw [this, hmul]; ring
    simp_rw [h1]
    rw [← mul_sum, hort i i, if_pos rfl, mul_one]
  refine ⟨fun i k => b i k, hort, fun i => ?_, ?_, ?_⟩
  · rw [hquad]; exact hK.eigenvalues_nonneg i
  · simp_rw [hquad]
    have h := hH.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag] at h
    simpa using h.symm
  · simp_rw [hquad]
    have h1 : ∀ k, ∑ l, K k l ^ 2 = ∑ i, (hH.eigenvalues i * b i k) ^ 2 := fun k => by
      have h2 := b.sum_sq_norm_inner_right (WithLp.toLp 2 fun l => K k l)
      rw [EuclideanSpace.real_norm_sq_eq] at h2
      rw [← h2]
      refine sum_congr rfl fun i _ => ?_
      rw [← hmul i k, PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
      congr 1
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_pow]
    rw [← mul_sum]
    have h3 := hort i i
    rw [if_pos rfl] at h3
    have h4 : ∑ k, b i k ^ 2 = 1 := by rw [← h3]; exact sum_congr rfl fun k _ => by ring
    rw [h4, mul_one]

/-- Block-wise rotation of an orthonormal family is orthonormal. -/
lemma block_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J n : ℕ}
    {s : Fin J × Fin n → E} (hs : Orthonormal ℝ s) (V : Fin J → Fin n → Fin n → ℝ)
    (hV : ∀ j i i', ∑ k, V j i k * V j i' k = if i = i' then 1 else 0) :
    Orthonormal ℝ fun p : Fin J × Fin n => ∑ k, V p.1 p.2 k • s (p.1, k) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j, i⟩ ⟨j', i'⟩
  have h1 := orthonormal_iff_ite.1 hs
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h1, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj
    simp only [true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact (sum_congr rfl fun k _ => by simp [mul_comm]).trans (hV j i i')
  · simp [hj]

/-- Sum of `log (1 + ρ λ)` over the spectrum, in terms of trace and Hilbert--Schmidt norm. -/
lemma sum_log_le {n : ℕ} {lam : Fin n → ℝ} (h0 : ∀ i, 0 ≤ lam i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ht : ∑ i, lam i ≤ n) :
    ∑ i, Real.log (1 + ρ * lam i) / 2
      ≤ ρ / 2 * ∑ i, lam i - ρ ^ 2 / 4 * ∑ i, lam i ^ 2 + (ρ * n) ^ 3 / 6 := by
  have h1 : ∑ i, lam i ^ 3 ≤ (n : ℝ) ^ 3 := by
    have hS0 : 0 ≤ ∑ i, lam i := sum_nonneg fun i _ => h0 i
    calc ∑ i, lam i ^ 3 ≤ ∑ i, lam i * (∑ j, lam j) ^ 2 := sum_le_sum fun i _ => by
          have h2 : lam i ≤ ∑ j, lam j := single_le_sum (fun j _ => h0 j) (mem_univ i)
          have := h0 i
          calc lam i ^ 3 = lam i * lam i ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = (∑ i, lam i) ^ 3 := by rw [← sum_mul]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ i, (ρ / 2 * lam i - ρ ^ 2 / 4 * lam i ^ 2 + ρ ^ 3 / 6 * lam i ^ 3) :=
        sum_le_sum fun i _ => by
          have := log_one_add_le (mul_nonneg hρ (h0 i))
          rw [div_le_iff₀ two_pos]
          refine this.trans (le_of_eq ?_); ring
    _ = ρ / 2 * ∑ i, lam i - ρ ^ 2 / 4 * ∑ i, lam i ^ 2 + ρ ^ 3 / 6 * ∑ i, lam i ^ 3 := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
        have : ρ ^ 3 / 6 * ∑ i, lam i ^ 3 ≤ ρ ^ 3 / 6 * (n : ℝ) ^ 3 := by gcongr
        rw [mul_pow]; linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
