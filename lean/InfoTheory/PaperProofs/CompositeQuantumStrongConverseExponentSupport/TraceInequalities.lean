import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.MatrixFoundations
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Scalar Young Inequality and Schatten-Trace Hölder Inequality -/

/-- **Scalar Young inequality** for `α > 1`, `t = (α - 1) / α`, `p ≥ 0`, `q > 0`, `λ ≥ 0`:
`α * p * λ^t - (α - 1) * q * λ ≤ p^α * q^(1 - α)`. -/
lemma young_renyi {α p q lam : ℝ} (hα : 1 < α) (hp : 0 ≤ p) (hq : 0 < q) (hlam : 0 ≤ lam) :
    α * p * lam ^ ((α - 1) / α) - (α - 1) * q * lam ≤ p ^ α * q ^ (1 - α) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set t := (α - 1) / α
  have ht0 : 0 < t := div_pos hα1 hα0
  have h1mt : 1 - t = 1 / α := by simp only [t]; field_simp [hα0.ne']; ring
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [Real.zero_rpow hα0.ne']
    nlinarith [mul_nonneg hα1.le (mul_nonneg hq.le hlam)]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [Real.zero_rpow ht0.ne']
    have : 0 ≤ p ^ α * q ^ (1 - α) := mul_nonneg (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq.le _)
    linarith
  -- Apply weighted AM-GM with weights 1/α and t = (α - 1)/α to a = p^α * q^(1-α) and b = q * lam.
  have hw := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg zero_le_one hα0.le) ht0.le
    (Real.rpow_nonneg hp_pos.le α |> fun h1 => mul_nonneg h1 (Real.rpow_nonneg hq.le (1 - α)))
    (mul_nonneg hq.le hlam_pos.le)
    (by simp only [t]; field_simp [hα0.ne']; ring)
  have hlhs : (p ^ α * q ^ (1 - α)) ^ (1 / α) * (q * lam) ^ t = p * lam ^ t := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq.le _),
      Real.mul_rpow hq.le hlam_pos.le,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq.le]
    have h1 : α * (1 / α) = 1 := mul_one_div_cancel hα0.ne'
    have h2 : (1 - α) * (1 / α) + t = 0 := by simp only [t]; field_simp [hα0.ne']; ring
    rw [h1, Real.rpow_one]
    calc p * q ^ ((1 - α) * (1 / α)) * (q ^ t * lam ^ t)
        = p * (q ^ ((1 - α) * (1 / α)) * q ^ t) * lam ^ t := by ring
      _ = p * q ^ ((1 - α) * (1 / α) + t) * lam ^ t := by rw [← Real.rpow_add hq]
      _ = p * q ^ (0 : ℝ) * lam ^ t := by rw [h2]
      _ = p * lam ^ t := by rw [Real.rpow_zero, mul_one]
  rw [hlhs] at hw
  have hmul := mul_le_mul_of_nonneg_left hw hα0.le
  have hrhs : α * (1 / α * (p ^ α * q ^ (1 - α)) + t * (q * lam)) =
      p ^ α * q ^ (1 - α) + (α - 1) * q * lam := by
    simp only [t]; field_simp [hα0.ne']
  rw [hrhs] at hmul
  linarith

/-- **Schatten-trace Hölder inequality** for PSD matrices `A, B ≥ 0` and conjugate exponents
`p > 1`, `q > 1` (`1/p + 1/q = 1`):
`trReal A B ≤ (Tr(A^p))^(1/p) * (Tr(B^q))^(1/q)`.
Proved directly via the doubly-stochastic overlap matrix `M_{ij} = |⟨u_i, v_j⟩|²`. -/
theorem trReal_holder {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    trReal A B ≤
      ((matRpow A p).trace.re) ^ (1 / p) * ((matRpow B q).trace.re) ^ (1 / q) := by
  classical
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set V : Matrix (Fin d) (Fin d) ℂ := ↑hB.isHermitian.eigenvectorUnitary
  set W : Matrix (Fin d) (Fin d) ℂ := star U * V
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hVstarV : star V * V = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hVVstar : V * star V = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hWstarW : star W * W = 1 := by
    calc star W * W = (star V * U) * (star U * V) := by
          simp only [W, star_mul, star_star]
      _ = star V * (U * star U) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUstar, Matrix.mul_one, hVstarV]
  have hWWstar : W * star W = 1 := by
    calc W * star W = (star U * V) * (star V * U) := by
          simp only [W, star_mul, star_star]
      _ = star U * (V * star V) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVVstar, Matrix.mul_one, hUstarU]
  let M : Fin d → Fin d → ℝ := fun i j => ‖W i j‖ ^ 2
  have hM_nonneg : ∀ i j, 0 ≤ M i j := fun i j => sq_nonneg _
  have hM_row : ∀ i : Fin d, ∑ j : Fin d, M i j = 1 := by
    intro i
    have h1 := congrFun (congrFun hWWstar i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hM_col : ∀ j : Fin d, ∑ i : Fin d, M i j = 1 := by
    intro j
    have h1 := congrFun (congrFun hWstarW j) j
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Express trReal A B = ∑ i j, M i j * λ_i(A) * μ_j(B).
  let a : Fin d → ℝ := hA.isHermitian.eigenvalues
  let b : Fin d → ℝ := hB.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hA.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.eigenvalues_nonneg
  have htrAB : trReal A B = ∑ i : Fin d, ∑ j : Fin d, M i j * a i * b j := by
    have hA_eq : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * star U := by
      simpa [U, a, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.isHermitian.spectral_theorem
    have hB_eq : B = V * Matrix.diagonal (fun j => (b j : ℂ)) * star V := by
      simpa [V, b, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.isHermitian.spectral_theorem
    have htr : (A * B).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) * W * Matrix.diagonal (fun j => (b j : ℂ)) * star W).trace := by
      rw [hA_eq, hB_eq]
      calc ((U * Matrix.diagonal (fun i => (a i : ℂ)) * star U) *
              (V * Matrix.diagonal (fun j => (b j : ℂ)) * star V)).trace
          = (U * (Matrix.diagonal (fun i => (a i : ℂ)) * (star U * V) *
              Matrix.diagonal (fun j => (b j : ℂ)) * star V)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * W *
              Matrix.diagonal (fun j => (b j : ℂ)) * star V * U).trace := by
              rw [Matrix.trace_mul_comm U]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * W *
              Matrix.diagonal (fun j => (b j : ℂ)) * star W).trace := by
              have hstarW : star W = star V * U := by simp [W, star_mul]
              rw [hstarW]
              simp only [W, Matrix.mul_assoc]
    rw [trReal, htr]
    have hdiag_mul : Matrix.diagonal (fun i => (a i : ℂ)) * W * Matrix.diagonal (fun j => (b j : ℂ)) =
        Matrix.of fun i j => (a i : ℂ) * W i j * (b j : ℂ) := by
      ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hdiag_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : (a i : ℂ) * W i j * (b j : ℂ) * star (W i j) =
        ((a i * b j : ℝ) : ℂ) * (W i j * star (W i j)) := by push_cast; ring
    rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    simp only [M]; ring
  -- Express Tr(A^p) = ∑ i, a_i^p and Tr(B^q) = ∑ j, b_j^q.
  have htrAp : (matRpow A p).trace.re = ∑ i : Fin d, (a i) ^ p := by
    have hp0 : (0 : ℝ) < p := by linarith
    simp only [matRpow, hA.isHermitian, ↓reduceDIte]
    have hcyc : (U * Matrix.diagonal (fun i => ((if a i ≤ 0 then 0 else (a i) ^ p : ℝ) : ℂ)) * star U).trace =
        (Matrix.diagonal (fun i => ((if a i ≤ 0 then 0 else (a i) ^ p : ℝ) : ℂ))).trace := by
      rw [Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul]
    rw [hcyc, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re]
    split_ifs with hle
    · have h0 : a i = 0 := le_antisymm hle (ha i)
      rw [h0, Real.zero_rpow hp0.ne']
    · rfl
  have htrBq : (matRpow B q).trace.re = ∑ j : Fin d, (b j) ^ q := by
    have hq0 : (0 : ℝ) < q := by linarith
    simp only [matRpow, hB.isHermitian, ↓reduceDIte]
    have hcyc : (V * Matrix.diagonal (fun j => ((if b j ≤ 0 then 0 else (b j) ^ q : ℝ) : ℂ)) * star V).trace =
        (Matrix.diagonal (fun j => ((if b j ≤ 0 then 0 else (b j) ^ q : ℝ) : ℂ))).trace := by
      rw [Matrix.trace_mul_cycle, hVstarV, Matrix.one_mul]
    rw [hcyc, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_re]
    split_ifs with hle
    · have h0 : b j = 0 := le_antisymm hle (hb j)
      rw [h0, Real.zero_rpow hq0.ne']
    · rfl
  -- Apply discrete Hölder inequality over Fin d × Fin d!
  rw [htrAB, htrAp, htrBq]
  have hconj : Real.HolderConjugate p q :=
    ⟨by simpa [one_div] using hpq, by linarith, by linarith⟩
  have hsum : ∑ i : Fin d, ∑ j : Fin d, M i j * a i * b j =
      ∑ x : Fin d × Fin d, (M x.1 x.2 ^ (1 / p) * a x.1) * (M x.1 x.2 ^ (1 / q) * b x.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (hM_nonneg i j) with h0 | hpos
    · rw [← h0, Real.zero_rpow (one_div_ne_zero (by linarith : p ≠ 0))]
      ring
    · calc M i j * a i * b j
          = M i j ^ (1 / p + 1 / q) * a i * b j := by rw [hpq, Real.rpow_one]
        _ = (M i j ^ (1 / p) * M i j ^ (1 / q)) * a i * b j := by rw [Real.rpow_add hpos]
        _ = (M i j ^ (1 / p) * a i) * (M i j ^ (1 / q) * b j) := by ring
  rw [hsum]
  have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d × Fin d))
    (fun x => M x.1 x.2 ^ (1 / p) * a x.1) (fun x => M x.1 x.2 ^ (1 / q) * b x.2) hconj
  have hLp : ∑ x : Fin d × Fin d, (M x.1 x.2 ^ (1 / p) * a x.1) ^ p = ∑ i : Fin d, (a i) ^ p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp0 : p ≠ 0 := by linarith
    have : ∑ j : Fin d, (M i j ^ (1 / p) * a i) ^ p = ∑ j : Fin d, M i j * (a i) ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hM_nonneg i j) _) (ha i),
        ← Real.rpow_mul (hM_nonneg i j), one_div_mul_cancel hp0, Real.rpow_one]
    rw [this, ← Finset.sum_mul, hM_row i, one_mul]
  have hLq : ∑ x : Fin d × Fin d, (M x.1 x.2 ^ (1 / q) * b x.2) ^ q = ∑ j : Fin d, (b j) ^ q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq0 : q ≠ 0 := by linarith
    have : ∑ i : Fin d, (M i j ^ (1 / q) * b j) ^ q = ∑ i : Fin d, M i j * (b j) ^ q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hM_nonneg i j) _) (hb j),
        ← Real.rpow_mul (hM_nonneg i j), one_div_mul_cancel hq0, Real.rpow_one]
    rw [this, ← Finset.sum_mul, hM_col j, one_mul]
  have hnonneg_f : ∀ x : Fin d × Fin d, 0 ≤ M x.1 x.2 ^ (1 / p) * a x.1 := fun x =>
    mul_nonneg (Real.rpow_nonneg (hM_nonneg _ _) _) (ha _)
  have hnonneg_g : ∀ x : Fin d × Fin d, 0 ≤ M x.1 x.2 ^ (1 / q) * b x.2 := fun x =>
    mul_nonneg (Real.rpow_nonneg (hM_nonneg _ _) _) (hb _)
  calc ∑ x : Fin d × Fin d, (M x.1 x.2 ^ (1 / p) * a x.1) * (M x.1 x.2 ^ (1 / q) * b x.2)
      ≤ (∑ x : Fin d × Fin d, |M x.1 x.2 ^ (1 / p) * a x.1| ^ p) ^ (1 / p) *
          (∑ x : Fin d × Fin d, |M x.1 x.2 ^ (1 / q) * b x.2| ^ q) ^ (1 / q) := hhold
    _ = (∑ i : Fin d, (a i) ^ p) ^ (1 / p) * (∑ j : Fin d, (b j) ^ q) ^ (1 / q) := by
          simp_rw [fun x => abs_of_nonneg (hnonneg_f x), fun x => abs_of_nonneg (hnonneg_g x)]
          rw [hLp, hLq]

/-! ### 2. Spectral Pinching Inequality (`ρ ≤ v * ∑ Π_j ρ Π_j`) -/

/-- **Pinching inequality**: if `{P_j}_{j=1}^v` are orthogonal projections summing to `I`
(`P_jᴴ = P_j`, `P_j * P_j = P_j`, `∑ P_j = 1`), then for every `ρ ≥ 0`,
`ρ ≤ v • ∑ j, P_j * ρ * P_j`. -/
lemma pinching_le {d v : ℕ} (P : Fin v → Matrix (Fin d) (Fin d) ℂ)
    (hPherm : ∀ j, (P j).IsHermitian)
    (hPsum : ∑ j : Fin v, P j = 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    ρ ≤ ((v : ℝ) : ℂ) • ∑ j : Fin v, P j * ρ * P j := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  set Q := ∑ j : Fin v, P j * ρ * P j
  have hQ_psd : Q.PosSemidef := posSemidef_finset_sum Finset.univ _ fun j _ => by
    have h1 := hρ.conjTranspose_mul_mul_same (P j)
    rwa [(hPherm j).eq] at h1
  refine ⟨(posSemidef_smul_real hQ_psd (Nat.cast_nonneg v)).isHermitian.sub hρ.isHermitian, fun u => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  have h1_im : (star u ⬝ᵥ ((((v : ℝ) : ℂ) • Q) *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp ((posSemidef_smul_real hQ_psd (Nat.cast_nonneg v)).dotProduct_mulVec_nonneg u)).2.symm
  have h2_im : (star u ⬝ᵥ (ρ *ᵥ u)).im = 0 :=
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg u)).2.symm
  rw [Complex.nonneg_iff]
  refine ⟨?_, by rw [Complex.sub_im, h1_im, h2_im, sub_self]⟩
  simp only [Complex.sub_re, sub_nonneg]
  -- Write ρ^(1/2) u = ∑ j, ρ^(1/2) (P j u) and apply Cauchy-Schwarz!
  set S := matRpow ρ (1 / 2)
  have hS_herm : Sᴴ = S := matRpow_isHermitian ρ (1 / 2)
  have hS2 : S * S = ρ := by
    calc S * S = matRpow ρ (1 / 2 + 1 / 2) := matRpow_add hρ.isHermitian (1 / 2) (1 / 2)
      _ = matRpow ρ 1 := by norm_num
      _ = ρ := matRpow_one hρ
  let w : Fin v → Fin d → ℂ := fun j => S *ᵥ (P j *ᵥ u)
  have hw_sum : ∑ j : Fin v, w j = S *ᵥ u := by
    simp only [w, Matrix.mulVec_mulVec, ← Matrix.sum_mulVec, ← Matrix.mul_sum, hPsum, Matrix.mul_one]
  have hL : (star u ⬝ᵥ (ρ *ᵥ u)).re = ∑ i : Fin d, ‖(∑ j : Fin v, w j) i‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (ρ *ᵥ u) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
      rw [star_mulVec_dotProduct_mulVec, hS_herm, hS2]
    rw [h1, ← hw_sum]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hR : (star u ⬝ᵥ ((((v : ℝ) : ℂ) • Q) *ᵥ u)).re =
      (v : ℝ) * ∑ i : Fin d, ∑ j : Fin v, ‖w j i‖ ^ 2 := by
    have h1 : star u ⬝ᵥ ((((v : ℝ) : ℂ) • Q) *ᵥ u) =
        ((v : ℝ) : ℂ) * ∑ j : Fin v, star (w j) ⬝ᵥ (w j) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [Q, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w]
      rw [star_mulVec_dotProduct_mulVec, hS_herm, hS2, star_mulVec_dotProduct_mulVec,
        (hPherm j).eq, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    have him : (∑ j : Fin v, star (w j) ⬝ᵥ w j).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    have hsum_j : ∀ j : Fin v, (star (w j) ⬝ᵥ w j).re = ∑ i : Fin d, ‖w j i‖ ^ 2 := by
      intro j
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hsum_j]
    exact Finset.sum_comm
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Cauchy-Schwarz: ‖∑ j, w j i‖² ≤ v * ∑ j, ‖w j i‖²
  have h1 : ‖(∑ j : Fin v, w j) i‖ ≤ ∑ j : Fin v, (1 : ℝ) * ‖w j i‖ := by
    rw [Finset.sum_apply]
    calc ‖∑ j : Fin v, w j i‖ ≤ ∑ j : Fin v, ‖w j i‖ := norm_sum_le _ _
      _ = ∑ j : Fin v, 1 * ‖w j i‖ := Finset.sum_congr rfl fun j _ => (one_mul _).symm
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin v))
    (fun _ => (1 : ℝ)) (fun j => ‖w j i‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-! ### 3. Compound Matrices, Araki-Lieb-Thirring, and Trace Monotonicity -/

/-- **Trace equality for `A† A` and `A A†` powers**: for any matrix `M` and `α > 0`,
`Tr((Mᴴ * M)^α) = Tr((M * Mᴴ)^α)`.
(Follows because `Mᴴ M` and `M Mᴴ` have the same characteristic polynomial, hence same eigenvalues!) -/
lemma trace_matRpow_conjTranspose_mul_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) {α : ℝ} (hα : 0 < α) :
    (matRpow (Mᴴ * M) α).trace.re = (matRpow (M * Mᴴ) α).trace.re := by
  classical
  -- Use SVD / characteristic polynomial equality: charpoly (Mᴴ * M) = charpoly (M * Mᴴ).
  have hA : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hB : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  -- Both have the same multiset of eigenvalues (as roots of charpoly)!
  -- Wait: Matrix.charpoly_mul_comm gives (Mᴴ * M).charpoly = (M * Mᴴ).charpoly!
  have hcp : (Mᴴ * M).charpoly = (M * Mᴴ).charpoly := Matrix.charpoly_mul_comm Mᴴ M
  have hrootsA : (Mᴴ * M).charpoly.roots =
      Finset.univ.val.map (fun i : Fin d => (hA.isHermitian.eigenvalues i : ℂ)) := by
    have hspec := hA.isHermitian.spectral_theorem
    set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.isHermitian.eigenvectorUnitary
    have hcp_diag : (Mᴴ * M).charpoly =
        (Matrix.diagonal (fun i : Fin d => (hA.isHermitian.eigenvalues i : ℂ))).charpoly := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary, Matrix.one_mul]
      rfl
    rw [hcp_diag, Matrix.charpoly_diagonal]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hrootsB : (M * Mᴴ).charpoly.roots =
      Finset.univ.val.map (fun i : Fin d => (hB.isHermitian.eigenvalues i : ℂ)) := by
    have hspec := hB.isHermitian.spectral_theorem
    have hcp_diag : (M * Mᴴ).charpoly =
        (Matrix.diagonal (fun i : Fin d => (hB.isHermitian.eigenvalues i : ℂ))).charpoly := by
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary, Matrix.one_mul]
      rfl
    rw [hcp_diag, Matrix.charpoly_diagonal]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hms : Finset.univ.val.map hA.isHermitian.eigenvalues =
      Finset.univ.val.map hB.isHermitian.eigenvalues := by
    have h1 : Finset.univ.val.map (fun i : Fin d => (hA.isHermitian.eigenvalues i : ℂ)) =
        Finset.univ.val.map (fun i : Fin d => (hB.isHermitian.eigenvalues i : ℂ)) := by
      rw [← hrootsA, ← hrootsB, hcp]
    have h2 := congrArg (Multiset.map Complex.re) h1
    simpa [Multiset.map_map, Function.comp_def] using h2
  have htr_eq : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef),
      (matRpow X α).trace.re = (Finset.univ.val.map hX.isHermitian.eigenvalues |>.map (· ^ α)).sum := by
    intro X hX
    simp only [matRpow, hX.isHermitian, ↓reduceDIte]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, Multiset.map_map]
    change ∑ i : Fin d, _ = ∑ i : Fin d, (hX.isHermitian.eigenvalues i) ^ α
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re]
    split_ifs with hle
    · rw [le_antisymm hle (hX.eigenvalues_nonneg i), Real.zero_rpow hα.ne']
    · rfl
  rw [htr_eq hA, htr_eq hB, hms]

/-! ### 4. Weyl Eigenvalue Monotonicity and Trace Power Monotonicity -/

/-- Decreasing permutation of a real function `f : Fin d → ℝ`:
there exists `e : Fin d ≃ Fin d` such that `f ∘ e` is antitone. -/
lemma exists_antitone_equiv {d : ℕ} (f : Fin d → ℝ) :
    ∃ e : Fin d ≃ Fin d, Antitone (f ∘ e) := by
  classical
  -- Use Tuple.sort on OrderDual ℝ!
  let e : Fin d ≃ Fin d := Tuple.sort (fun i => OrderDual.toDual (f i))
  refine ⟨e, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun i => OrderDual.toDual (f i)) hij
  exact h

/-- **Weyl's eigenvalue monotonicity** (via Courant-Fischer subspace intersection):
if `A, B` are Hermitian with `A ≤ B`, and `eA, eB` sort their eigenvalues in decreasing order,
then `(hA.eigenvalues ∘ eA) k ≤ (hB.eigenvalues ∘ eB) k` for every `k : Fin d`. -/
theorem weyl_eigenvalues_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    {eA eB : Fin d ≃ Fin d}
    (hAe : Antitone (hA.eigenvalues ∘ eA)) (hBe : Antitone (hB.eigenvalues ∘ eB)) :
    ∀ k : Fin d, hA.eigenvalues (eA k) ≤ hB.eigenvalues (eB k) := by
  classical
  intro k
  -- Orthonormal bases of eigenvectors in EuclideanSpace ℂ (Fin d):
  let u : Fin d → EuclideanSpace ℂ (Fin d) := fun j => hA.eigenvectorBasis (eA j)
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j => hB.eigenvectorBasis (eB j)
  let s₁ : Finset (Fin d) := Finset.univ.filter (fun j => j ≤ k)
  let s₂ : Finset (Fin d) := Finset.univ.filter (fun j => k ≤ j)
  let S₁ : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (u '' (s₁ : Set (Fin d)))
  let S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (v '' (s₂ : Set (Fin d)))
  have hu_li : LinearIndependent ℂ u :=
    hA.eigenvectorBasis.orthonormal.linearIndependent.comp eA eA.injective
  have hv_li : LinearIndependent ℂ v :=
    hB.eigenvectorBasis.orthonormal.linearIndependent.comp eB eB.injective
  have hdim1 : Module.finrank ℂ S₁ = s₁.card := by
    have hli : LinearIndependent ℂ (fun x : s₁ => u x.1) :=
      hu_li.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℂ (Set.range (fun x : s₁ => u x.1)) = S₁ := by
      simp [S₁, Set.image_eq_range]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hdim2 : Module.finrank ℂ S₂ = s₂.card := by
    have hli : LinearIndependent ℂ (fun x : s₂ => v x.1) :=
      hv_li.comp Subtype.val Subtype.val_injective
    have hspan : Submodule.span ℂ (Set.range (fun x : s₂ => v x.1)) = S₂ := by
      simp [S₂, Set.image_eq_range]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have hcard1 : s₁.card = k.1 + 1 := by
    have : s₁ = Finset.Iic k := by ext j; simp [s₁]
    rw [this, Fin.card_Iic]
  have hcard2 : s₂.card = d - k.1 := by
    have : s₂ = Finset.Ici k := by ext j; simp [s₂]
    rw [this, Fin.card_Ici]
  have hdim_amb : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by
    simp [finrank_euclideanSpace_fin]
  have hdim_sup : Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≤ d :=
    (Submodule.finrank_le (S₁ ⊔ S₂)).trans_eq hdim_amb
  have hdim_inf : 0 < Module.finrank ℂ (S₁ ⊓ S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    omega
  have hinf_ne : (S₁ ⊓ S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_inf
    exact lt_irrefl 0 hdim_inf
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  -- Expand x in the eigenbasis of A (supported on s₁) and B (supported on s₂).
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hA.eigenvectorUnitary
  set V : Matrix (Fin d) (Fin d) ℂ := ↑hB.eigenvectorUnitary
  have hxA : ∀ j : Fin d, j ∉ s₁ → inner ℂ (u j) x = 0 := by
    intro j hj
    have hmem : x ∈ S₁ := hx_mem.1
    refine Submodule.span_induction (p := fun y _ => inner ℂ (u j) y = 0) ?_ (by simp)
      (fun y z _ _ hy hz => by rw [inner_add_right, hy, hz, add_zero])
      (fun c y _ hy => by rw [inner_smul_right, hy, mul_zero]) hmem
    rintro _ ⟨i, hi, rfl⟩
    have hne : eA j ≠ eA i := fun heq => hj (eA.injective heq ▸ hi)
    exact hA.eigenvectorBasis.orthonormal.2 hne
  have hxB : ∀ j : Fin d, j ∉ s₂ → inner ℂ (v j) x = 0 := by
    intro j hj
    have hmem : x ∈ S₂ := hx_mem.2
    refine Submodule.span_induction (p := fun y _ => inner ℂ (v j) y = 0) ?_ (by simp)
      (fun y z _ _ hy hz => by rw [inner_add_right, hy, hz, add_zero])
      (fun c y _ hy => by rw [inner_smul_right, hy, mul_zero]) hmem
    rintro _ ⟨i, hi, rfl⟩
    have hne : eB j ≠ eB i := fun heq => hj (eB.injective heq ▸ hi)
    exact hB.eigenvectorBasis.orthonormal.2 hne
  -- Compute Re⟨x, A x⟩ = ∑ j, ‖⟨u j, x⟩‖² * a_j ≥ a_k * ‖x‖².
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hparsevalA : ‖x‖ ^ 2 = ∑ j : Fin d, ‖inner ℂ (u j) x‖ ^ 2 := by
    have h1 := hA.eigenvectorBasis.sum_sq_norm_inner_right x
    rw [← h1]
    exact (Equiv.sum_comp eA fun i => ‖inner ℂ (hA.eigenvectorBasis i) x‖ ^ 2).symm
  have hparsevalB : ‖x‖ ^ 2 = ∑ j : Fin d, ‖inner ℂ (v j) x‖ ^ 2 := by
    have h1 := hB.eigenvectorBasis.sum_sq_norm_inner_right x
    rw [← h1]
    exact (Equiv.sum_comp eB fun i => ‖inner ℂ (hB.eigenvectorBasis i) x‖ ^ 2).symm
  -- Helper: (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re = ∑ i, ‖⟨eigenvectorBasis i, x⟩‖² * eigenvalues i
  have hquad : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian),
      (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re =
        ∑ i : Fin d, ‖inner ℂ (hM.eigenvectorBasis i) x‖ ^ 2 * hM.eigenvalues i := by
    intro M hM
    set W : Matrix (Fin d) (Fin d) ℂ := ↑hM.eigenvectorUnitary
    have hMspec : M = W * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star W := by
      simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
    set y : Fin d → ℂ := star W *ᵥ x.ofLp
    have hy_coord : ∀ i : Fin d, y i = inner ℂ (hM.eigenvectorBasis i) x := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [y, W, Matrix.mulVec, dotProduct, Matrix.star_apply,
        hM.eigenvectorUnitary_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h1 : star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) =
        star y ⬝ᵥ (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *ᵥ y) := by
      conv_lhs => rw [hMspec]
      simp only [y]
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hWW : (star W)ᴴ = W := Matrix.conjTranspose_conjTranspose W
      rw [hWW]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy_coord i]
    have hmul : star (inner ℂ (hM.eigenvectorBasis i) x) * ((hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) x) =
        (hM.eigenvalues i : ℂ) * (inner ℂ (hM.eigenvectorBasis i) x * star (inner ℂ (hM.eigenvectorBasis i) x)) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, mul_comm]
  have hAx_ge : hA.eigenvalues (eA k) * ‖x‖ ^ 2 ≤ (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re := by
    rw [hquad hA, ← Equiv.sum_comp eA (fun i => ‖inner ℂ (hA.eigenvectorBasis i) x‖ ^ 2 * hA.eigenvalues i),
      hparsevalA, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ s₁
    · have hle : j ≤ k := (Finset.mem_filter.mp hj).2
      have heig : hA.eigenvalues (eA k) ≤ hA.eigenvalues (eA j) := hAe hle
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left heig (sq_nonneg _)
    · have h0 : inner ℂ (hA.eigenvectorBasis (eA j)) x = 0 := hxA j hj
      simp [u, h0]
  have hBx_le : (star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)).re ≤ hB.eigenvalues (eB k) * ‖x‖ ^ 2 := by
    rw [hquad hB, ← Equiv.sum_comp eB (fun i => ‖inner ℂ (hB.eigenvectorBasis i) x‖ ^ 2 * hB.eigenvalues i),
      hparsevalB, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ s₂
    · have hge : k ≤ j := (Finset.mem_filter.mp hj).2
      have heig : hB.eigenvalues (eB j) ≤ hB.eigenvalues (eB k) := hBe hge
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right heig (sq_nonneg _)
    · have h0 : inner ℂ (hB.eigenvectorBasis (eB j)) x = 0 := hxB j hj
      simp [v, h0]
  have hABx : (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re ≤ (star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)).re := by
    have hdiff := (Complex.nonneg_iff.mp (hAB.dotProduct_mulVec_nonneg x.ofLp)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
    linarith
  nlinarith

/-- **Trace power monotonicity**: if `0 ≤ A ≤ B` and `α > 0`, then `Tr(A^α) ≤ Tr(B^α)`. -/
theorem trace_matRpow_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) {α : ℝ} (hα : 0 < α) :
    (matRpow A α).trace.re ≤ (matRpow B α).trace.re := by
  classical
  obtain ⟨eA, hAe⟩ := exists_antitone_equiv hA.isHermitian.eigenvalues
  obtain ⟨eB, hBe⟩ := exists_antitone_equiv hB.isHermitian.eigenvalues
  have htr : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (e : Fin d ≃ Fin d),
      (matRpow X α).trace.re = ∑ k : Fin d, (hX.isHermitian.eigenvalues (e k)) ^ α := by
    intro X hX e
    simp only [matRpow, hX.isHermitian, ↓reduceDIte]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_re]
    split_ifs with hle
    · rw [le_antisymm hle (hX.eigenvalues_nonneg _), Real.zero_rpow hα.ne']
    · rfl
  rw [htr hA eA, htr hB eB]
  refine Finset.sum_le_sum fun k _ => ?_
  exact Real.rpow_le_rpow (hA.eigenvalues_nonneg _)
    (weyl_eigenvalues_mono hA.isHermitian hB.isHermitian hAB hAe hBe k) hα.le

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
